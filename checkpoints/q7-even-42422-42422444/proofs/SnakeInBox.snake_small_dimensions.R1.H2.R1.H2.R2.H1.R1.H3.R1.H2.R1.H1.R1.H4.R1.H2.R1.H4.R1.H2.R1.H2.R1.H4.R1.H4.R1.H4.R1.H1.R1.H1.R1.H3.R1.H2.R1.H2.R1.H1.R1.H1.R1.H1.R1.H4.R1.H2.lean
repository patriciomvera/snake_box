import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810733699665920028) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 14227767354) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 16845094944) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3293443) (lf 12348801056) (lf 3293443) (lf 3293443))) (node (node (lf 9887580933094851559428) (lf 123155772080156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 981901273039798344) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1130534361105285182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424567)) (node (node (lf 5704491029) (lf 954862082686664756) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007363) (lf 1044909887320735752) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 121506572230797) (lf 8265006136212335362102) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 1130500272888872972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2007251) (lf 828759098391920660) (lf 2007251) (lf 2007251)) (lf 13690683403))) (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 139653278580794) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1130507971215212582) (lf 6376005711) (lf 6376005711)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 647175) (lf 1116992774689718326) (lf 647175) (lf 647175)) (node (lf 8781505959783715651750) (lf 1867848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 1130534363923857512) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 1237015) (lf 1035926877187407924) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040927463) (lf 5682272791614206427148) (lf 16040927463) (lf 16040927463)) (lf 864776899690758172)) (node (node (lf 4228112407) (lf 8486457137089800208438) (lf 4228112407) (lf 4228112407)) (node (lf 1614019) (lf 1130517865612050452) (lf 1614019) (lf 1614019)) (node (lf 8121147447) (lf 1044916484390502420) (lf 8121147447) (lf 8121147447)) (lf 981890277923356683))) (node (node (node (lf 9463472261) (lf 8265006121918684200988) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 8043735284817523802176) (lf 15637815433) (lf 15637815433)) (node (lf 123159329751244) (lf 1130531061228175402) (lf 123159329751244) (lf 123159329751244)) (node (lf 3277083) (lf 8781505959779352690736) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 1671340) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 1867980) (lf 3557187603) (lf 3557187603)) (node (lf 14832853149) (lf 792708304429383688) (lf 14832853149) (lf 14832853149)) (lf 3490133)) (node (node (lf 2214764553) (lf 8265123228703135580212) (lf 2214764553) (lf 2214764553)) (node (lf 12685058221) (lf 1130488177992351752) (lf 12685058221) (lf 12685058221)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999)) (lf 100067101294603)) (node (node (lf 2617548835) (lf 1117018064128245814) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1103489670912180246) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056411) (lf 1071957876451164182) (lf 2056411) (lf 2056411)) (lf 963886877818667092))) (node (node (node (lf 4899020805) (lf 8043735265026314502172) (lf 4899020805) (lf 4899020805)) (node (lf 95668988559498) (lf 123158187999296) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430134419) (lf 134703329247300) (lf 14430134419) (lf 14430134419)) (node (lf 3309863) (lf 8560226103384309628990) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 1117019162968784998) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (node (lf 105785658228184424664121374) (lf 882806691161735176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440993)) (node (node (lf 981871590655615114) (lf 9372062981116543303732) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117039) (lf 1130514566271811592) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449944113) (lf 765693303332274196) (lf 7449944113) (lf 7449944113)) (lf 954862086377865268)) (node (node (lf 160531180961796) (lf 1116998268757737530) (lf 160531180961796) (lf 160531180961796)) (node (lf 126458200178882) (lf 1130531060154433562) (lf 126458200178882) (lf 126458200178882)) (node (lf 140754603163886) (lf 7674611231267590848538) (lf 140754603163886) (lf 140754603163886)) (lf 1867787)))) (node (node (node (node (lf 548869) (lf 8264952078723155656732) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 125358687567930) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 1130500274499485732) (lf 114912724082885) (lf 114912724082885)) (node (lf 3547567) (lf 1044939574134423584) (lf 3547567) (lf 3547567))) (node (node (lf 112710479126669) (lf 15302098972) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 981902372551442504) (lf 7449468967) (lf 7449468967)) (node (lf 14430134423) (lf 1130534361507938372) (lf 14430134423) (lf 14430134423)) (lf 3391803)) (node (node (lf 99516339626131) (lf 1116991671687921716) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841255) (lf 1117018066544164954) (lf 105015642841255) (lf 105015642841255)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (lf 3416479)) (node (node (lf 990895282651873428) (lf 9371810780636921724982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691389105) (lf 1130517865075179532) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056371) (lf 882806691967041556) (lf 2056371) (lf 2056371)) (lf 119856096297018))) (node (node (node (lf 1597587) (lf 85766739279900) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 1144050653250650170) (lf 15637815463) (lf 15637815463)) (node (lf 7449862223) (lf 137999850127398) (lf 7449862223) (lf 7449862223)) (node (lf 3162391) (lf 101166210596902) (lf 3162391) (lf 3162391))) (node (node (lf 1302673) (lf 119858310889530) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 16643981384) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224209946) (lf 7674512142180183867400) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408201)) (node (node (lf 84023517546408279781031942) (lf 981896881033134132) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 1117019166726881382) (lf 16711622837) (lf 16711622837)) (node (lf 15504007335) (lf 7010456379322219577356) (lf 15504007335) (lf 15504007335)) (lf 954848888546885643)) (node (node (lf 12819095707) (lf 8486466144289054965814) (lf 12819095707) (lf 12819095707)) (node (lf 1663171) (lf 134700240994326) (lf 1663171) (lf 1663171)) (node (lf 7986798679) (lf 792716001010778134) (lf 7986798679) (lf 7986798679)) (lf 1116998268757737479))) (node (node (node (lf 10000375941) (lf 9150449837458353291292) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 9371900858127027437632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123159329751184) (lf 1130507971886301232) (lf 123159329751184) (lf 123159329751184)) (node (lf 3391773) (lf 1071961177267748926) (lf 3391773) (lf 3391773))) (node (node (lf 3288473609) (lf 1117009267364134996) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 17047322750) (lf 12148170915) (lf 12148170915)) (node (lf 14832804045) (lf 936823494652723208) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 1269787) (lf 9150566944242804670516) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 140203773452495) (lf 6493929535256949604372) (lf 140203773452495) (lf 140203773452495)) (lf 116559775957003)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 134700241502230) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2105589) (lf 936831192174034966) (lf 2105589) (lf 2105589)) (lf 1144030862041055243))) (node (node (node (lf 9664798852) (lf 116558702215196) (lf 9664798852) (lf 9664798852)) (node (lf 103915728511141) (lf 15302393920) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647124) (lf 16443179102) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309867) (lf 8560199085085080240196) (lf 3309867) (lf 3309867))) (node (node (lf 10403094675) (lf 1144050656337707128) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 119861129461846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332689952801) (lf 1044936277747367944) (lf 53332689952801) (lf 53332689952801)) (lf 3457383)) (node (node (lf 18143888236565) (lf 954863182198292534) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 137997836861448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 663601) (lf 882786895388737556) (lf 663601) (lf 663601)) (lf 1116991671687872523)) (node (node (lf 15369281699) (lf 119852807815226) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874249) (lf 134701314785312) (lf 57729796874249) (lf 57729796874249)) (node (lf 17249067257) (lf 7674728324857902694426) (lf 17249067257) (lf 17249067257)) (lf 16643981323)))) (node (node (node (node (lf 286739) (lf 9150395794262824747036) (lf 286739) (lf 286739)) (node (lf 12282290339) (lf 14630469690) (lf 12282290339) (lf 12282290339)) (node (lf 121509793800333) (lf 1130517866685792292) (lf 121509793800333) (lf 121509793800333)) (node (lf 3178765) (lf 1071971067906097184) (lf 3178765) (lf 3178765))) (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1008926169741606984) (lf 12819243183) (lf 12819243183)) (node (lf 16711950551) (lf 1130534361910591562) (lf 16711950551) (lf 16711950551)) (lf 3211583)) (node (node (lf 117108525670533) (lf 8043645206227906461748) (lf 117108525670533) (lf 117108525670533)) (node (lf 855785096552530070) (lf 136354072559706) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9003056068993060733092) (lf 828743704692031500) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3441023)) (node (node (lf 1302559) (lf 1116992771199664182) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545776) (lf 1130488178797658132) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1126034062429536434) (lf 1071957876316946452) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 1138746))) (node (node (node (lf 872488965) (lf 1008892084880883740) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 1035933474257174592) (lf 12416589989) (lf 12416589989)) (node (lf 1695947) (lf 1130534359494672422) (lf 1695947) (lf 1695947)) (node (lf 3293463) (lf 7674728331454972461094) (lf 3293463) (lf 3293463))) (node (node (lf 1433739) (lf 125357211877440) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 14362968150) (lf 11879686289) (lf 11879686289)) (node (lf 1126020867820241098) (lf 828744803935240200) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3342667)) (node (node (lf 100066162565266) (lf 8265096207105371308084) (lf 100066162565266) (lf 100066162565266)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032807) (lf 101164465258508) (lf 8121032807) (lf 8121032807)) (lf 1008892084880637963)) (node (node (lf 2214830097) (lf 1026940574022451254) (lf 2214830097) (lf 2214830097)) (node (lf 15235375299) (lf 1103473178237517846) (lf 15235375299) (lf 15235375299)) (node (lf 206716307161192) (lf 936831191234117654) (lf 206716307161192) (lf 206716307161192)) (lf 1144019867797536832))) (node (node (node (lf 13221666949) (lf 125354795139100) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9371909865326282195008) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130517867491098672) (lf 6107603027) (lf 6107603027)) (node (lf 3277089) (lf 114361558089808) (lf 3277089) (lf 3277089))) (node (node (lf 5436219409) (lf 14631141466) (lf 5436219409) (lf 5436219409)) (node (lf 819754100241744018) (lf 8265123246295321624660) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690034767) (lf 828753600028393480) (lf 53332690034767) (lf 53332690034767)) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 9371954894725486215220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 1103478674856214536) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407076245678) (lf 693635708623208468) (lf 131407076245678) (lf 131407076245678)) (lf 136350985551883)) (node (node (lf 12013854883) (lf 112163071459386) (lf 12013854883) (lf 12013854883)) (node (lf 14430101699) (lf 137999044313114) (lf 14430101699) (lf 14430101699)) (node (lf 2007229) (lf 765696601867157530) (lf 2007229) (lf 2007229)) (lf 1008926169741606923))) (node (node (node (lf 352267) (lf 117658213859356) (lf 352267) (lf 352267)) (node (lf 846773498580123788) (lf 9150620994035402981440) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916693) (lf 134706147819630) (lf 14295916693) (lf 14295916693)) (node (lf 3260721) (lf 1044949469739335760) (lf 3260721) (lf 3260721))) (node (node (lf 12013723795) (lf 7822239241346715402292) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 15302574166) (lf 1499191) (lf 1499191)) (node (lf 193520556703776) (lf 855758702299824136) (lf 193520556703776) (lf 193520556703776)) (lf 3359091)) (node (node (lf 10477894764999764770828) (lf 125356539854902) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9371810785588483047582) (lf 1130534357481406472) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 974931) (lf 1044916484389994516) (lf 974931) (lf 974931)) (lf 963870381587218443)) (node (node (lf 12148121765) (lf 139646433034298) (lf 12148121765) (lf 12148121765)) (node (lf 50033081278531) (lf 138000520839200) (lf 50033081278531) (lf 50033081278531)) (node (lf 17249018049) (lf 936842186350477344) (lf 17249018049) (lf 17249018049)) (lf 954857689472204828)))) (node (node (node (node (lf 1138821) (lf 7822239228152575868956) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1117015860944044090) (lf 15503646887) (lf 15503646887)) (node (lf 990904631520952460) (lf 1103478676869480486) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3293453) (lf 936849888569327652) (lf 3293453) (lf 3293453))) (node (node (lf 7527046280383705464964) (lf 954863188104085558) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 15033172040) (lf 16040452267) (lf 16040452267)) (node (lf 136354475983060) (lf 1130534362313244752) (lf 136354475983060) (lf 136354475983060)) (lf 3375425)) (node (node (lf 954848892909928580) (lf 9150449850652492824628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 15302656096) (lf 106115288719541) (lf 106115288719541)) (node (lf 61029942616103) (lf 7674512144379207122956) (lf 61029942616103) (lf 61029942616103)) (lf 810733698323546123)) (node (node (lf 6375612447) (lf 1144026467752984630) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620096901296) (lf 1103478675661520916) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2007221) (lf 8560199058696801173524) (lf 2007221) (lf 2007221)) (lf 139647305891898))) (node (node (node (lf 2483134469) (lf 864776895194464284) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 125358017347648) (lf 15637880997) (lf 15637880997)) (node (lf 6510223433) (lf 1130514568553513002) (lf 6510223433) (lf 6510223433)) (node (lf 3522841) (lf 936842187290312746) (lf 3522841) (lf 3522841))) (node (node (lf 1695919) (lf 126455380754504) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1117012568046501978) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 6272586614173472079880) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342673)) (node (node (lf 963870386419851410) (lf 9150539922645040398388) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414162721943142426) (lf 1130480481410842632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15638257893) (lf 828753600296828940) (lf 15638257893) (lf 15638257893)) (lf 1116978477548142603)) (node (node (lf 4362346513) (lf 123157516910646) (lf 4362346513) (lf 4362346513)) (node (lf 117111747289283) (lf 1130500273559961622) (lf 117111747289283) (lf 117111747289283)) (node (lf 17249018041) (lf 882806692101259286) (lf 17249018041) (lf 17249018041)) (lf 117661435084811))) (node (node (node (lf 188423) (lf 1144000075715379228) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 9150566950839874437184) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916739) (lf 1103512762401538096) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 1071984267011932264) (lf 3162407) (lf 3162407))) (node (node (lf 11879456905) (lf 1867948) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 123159530176596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 7674611221371986198536) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 120407194837147) (lf 1144039661758300212) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251522628260181950494) (lf 1130507969201946632) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 909417) (lf 7010456383720266088468) (lf 909417) (lf 909417)) (lf 98965375221812)) (node (node (lf 8338730055520019054755) (lf 1008911876090232890) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14362984642) (lf 138001058578458) (lf 14362984642) (lf 14362984642)) (node (lf 69826438225983) (lf 936833390257373210) (lf 69826438225983) (lf 69826438225983)) (lf 1144034160575987723))) (node (node (node (lf 1400971) (lf 9150566931048665137180) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 15302492232) (lf 3288719403) (lf 3288719403)) (node (lf 14295802005) (lf 1130517868430622782) (lf 14295802005) (lf 14295802005)) (lf 3506485)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 9371981935014948159574) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 8560172030501967134728) (lf 1859683) (lf 1859683)) (lf 3408249)) (node (node (lf 1279039888305586188) (lf 918839889314185270) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 1130485979237498892) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987)) (lf 12214951990)) (node (node (lf 15369412773) (lf 963886874261880890) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 138002265882656) (lf 120410416455883) (lf 120410416455883)) (node (lf 3195139) (lf 1071953475719790624) (lf 3195139) (lf 3195139)) (lf 1116987276057837596))))) (node (node (node (node (node (lf 90117) (lf 918833290499489820) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 1117009263874179130) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300426) (lf 134705744511008) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3318163) (lf 127555697704992) (lf 3318163) (lf 3318163))) (node (node (lf 1206973497100812292) (lf 9150593952646429409308) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228243499) (lf 1035944469373550664) (lf 4228243499) (lf 4228243499)) (node (lf 1540295949585891350) (lf 134703328510020) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3506487)) (node (node (lf 3556941829) (lf 981883680853540916) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 9150593986731289870426) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 121506572181645) (lf 1026926280371077174) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 134702523580428) (lf 175926222913568) (lf 175926222913568)) (node (lf 2007219) (lf 7674638249566820237332) (lf 2007219) (lf 2007219)) (lf 116553870163979))) (node (node (node (lf 1335435) (lf 9150404801462079504412) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 15435874362) (lf 15637733541) (lf 15637733541)) (node (lf 7449747535) (lf 1103489671985922086) (lf 7449747535) (lf 7449747535)) (node (lf 3260687) (lf 882806693175001126) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 105564659515450) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 136354743648328) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 5838659603) (lf 12080185396) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 139653010145376) (lf 16711622839) (lf 16711622839)) (node (lf 131407277777063) (lf 6125012663782550487052) (lf 131407277777063) (lf 131407277777063)) (lf 85771235688476)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 134700107284500) (lf 13624713411) (lf 13624713411)) (node (lf 8523800679) (lf 8781695095570539806740) (lf 8523800679) (lf 8523800679)) (lf 1008911876090232843))) (node (node (node (lf 10000343173) (lf 1026926278626246684) (lf 10000343173) (lf 10000343173)) (node (lf 15637880969) (lf 8265096213702441074752) (lf 15637880969) (lf 15637880969)) (node (lf 1008921229322190992) (lf 1130534359763107882) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293467) (lf 882809992917844030) (lf 3293467) (lf 3293467))) (node (node (lf 3288473613) (lf 981901278542774356) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 136354744336504) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 101164196823048) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 153933775552532) (lf 1026940573888233524) (lf 153933775552532) (lf 153933775552532)) (node (lf 12685058205) (lf 134699301470216) (lf 12685058205) (lf 12685058205)) (node (lf 8523735143) (lf 1044936278015803404) (lf 8523735143) (lf 8523735143)) (lf 11543199755)) (node (node (lf 2885984291) (lf 1144039661892517942) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1130514567211335702) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105595) (lf 855766398881218582) (lf 2105595) (lf 2105595)) (lf 981901273039798283))) (node (node (node (lf 4899086345) (lf 8265096193911231774748) (lf 4899086345) (lf 4899086345)) (node (lf 97318390292645) (lf 9150593972437638709312) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 138002266783818) (lf 14698569923) (lf 14698569923)) (node (lf 3162411) (lf 1044939574134685758) (lf 3162411) (lf 3162411))) (node (node (lf 1543675923) (lf 1144040760733057126) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424395685918) (lf 909828288926007304) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490145)) (node (node (lf 981870491076804746) (lf 864791188308705334) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117023) (lf 1103496267042521096) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449747505) (lf 792714901499150356) (lf 7449747505) (lf 7449747505)) (lf 963869282075574283)) (node (node (lf 160532187619332) (lf 1144019866924613690) (lf 160532187619332) (lf 160532187619332)) (node (lf 57729796874309) (lf 1130534358689366042) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153061709118554302) (lf 765696605356900378) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 1867915)))) (node (node (node (node (lf 286727) (lf 1026919681556381724) (lf 286727) (lf 286727)) (node (lf 10847144907794593103878) (lf 1144031961552699450) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301387) (lf 134702523777060) (lf 121510062301387) (lf 121510062301387)) (node (lf 3383707) (lf 1044942872669356064) (lf 3383707) (lf 3383707))) (node (node (lf 112711552868493) (lf 1117018062383415324) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 1008923970718318664) (lf 7449600047) (lf 7449600047)) (node (lf 1761431) (lf 1130517869235929162) (lf 1761431) (lf 1761431)) (lf 3440955)) (node (node (lf 117108525670547) (lf 1144013269854797876) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 1144039664308437082) (lf 100617327796375) (lf 100617327796375)) (node (lf 128108474179749) (lf 6124985642184786214924) (lf 128108474179749) (lf 128108474179749)) (lf 3359103)) (node (node (lf 990895282651873420) (lf 981884780365283382) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744825) (lf 137998105296908) (lf 141300197744825) (lf 141300197744825)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795)) (lf 123154631229498))) (node (node (node (lf 1597603) (lf 112160655491100) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 954868679756546112) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 1103509463195516966) (lf 14027448523) (lf 14027448523)) (node (lf 3211543) (lf 1044936279760633894) (lf 3211543) (lf 3211543))) (node (node (lf 1433745) (lf 15302230074) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 17046683720) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 666607517949919240) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3539273)) (node (node (lf 100615985488019) (lf 13691682868) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 1144040764491153510) (lf 16711688377) (lf 16711688377)) (node (lf 16040911015) (lf 7231817308207136849932) (lf 16040911015) (lf 16040911015)) (lf 954848892238331932)) (node (node (lf 12819095703) (lf 117659958689846) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 137998775877654) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 101165136347158) (lf 7986798647) (lf 7986798647)) (lf 1116998270033264704))) (node (node (node (lf 11074117765) (lf 9371810766343270563868) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279761125512) (lf 8043744292016778559552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123159329734800) (lf 1103489672657010736) (lf 123159329734800) (lf 123159329734800)) (node (lf 3440925) (lf 936856486981271620) (lf 3440925) (lf 3440925))) (node (node (lf 5435957257) (lf 1144031964640034902) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 8043744303011894837332) (lf 12148170899) (lf 12148170899)) (node (lf 14832803997) (lf 74773099184136) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 50029859676187) (lf 9371927873127721943092) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 1103473177297993736) (lf 35738356244535) (lf 35738356244535)) (node (lf 140203773452463) (lf 828744804740546580) (lf 140203773452463) (lf 140203773452463)) (lf 117659287601163)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 137998776385558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2105565) (lf 8560226081394077073430) (lf 2105565) (lf 2105565)) (lf 1008923970718318603))) (node (node (node (lf 1138699) (lf 9150539909450900865052) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1117018064799334464) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 16845832286) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178801) (lf 936856480941473860) (lf 3178801) (lf 3178801))) (node (node (lf 12013707411) (lf 819754092120686644) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1026943874704867414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 193520556818512) (lf 1071957875511640072) (lf 193520556818512) (lf 193520556818512)) (lf 3285391)) (node (node (lf 18143888236557) (lf 963870381587251254) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287656622) (lf 1103509461182251016) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047094321) (lf 909808493555613716) (lf 7047094321) (lf 7047094321)) (lf 1144013269854748683)) (node (node (lf 99517413499043) (lf 126450682888250) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477237857751474184) (lf 137999849668640) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 17249067233) (lf 8560172040397571784730) (lf 17249067233) (lf 17249067233)) (lf 16644137080)))) (node (node (node (node (lf 548883) (lf 9371756723147742019612) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 1117012562409111610) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769924) (lf 1103509463061299236) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3195149) (lf 127550328913952) (lf 3195149) (lf 3195149))) (node (node (lf 112711552966797) (lf 954862088592457780) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 14630469704) (lf 16040468655) (lf 16040468655)) (node (lf 16711950549) (lf 138002668699728) (lf 16711950549) (lf 16711950549)) (lf 3277119)) (node (node (lf 117110136348821) (lf 8265006135112823734324) (lf 117110136348821) (lf 117110136348821)) (node (lf 828762948696850582) (lf 139652607492186) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1099004218327990436) (lf 7010429357724455305228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506559)) (node (node (lf 2214846491) (lf 954875283403079734) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231151800) (lf 137998641659924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2040053) (lf 7674701299961603538964) (lf 2040053) (lf 2040053)) (lf 136347495383047))) (node (node (node (lf 2483101701) (lf 10469457948) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 12885491776) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 1130500274902138922) (lf 16040714443) (lf 16040714443)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153))) (node (node (lf 1695883) (lf 12886310976) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1144031966787518550) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126020867820241050) (lf 7674521149379438624776) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178833)) (node (node (lf 117658348609682) (lf 1026937275353301044) (lf 117658348609682) (lf 117658348609682)) (node (lf 1414164371814629418) (lf 9372063008604333998182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7047274569) (lf 855760899175350284) (lf 7047274569) (lf 7047274569)) (lf 1008892087766876188)) (node (node (lf 4362346525) (lf 119858981978166) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (node (lf 206716307161192) (lf 1044917583901622294) (lf 206716307161192) (lf 206716307161192)) (lf 117653516124167))) (node (node (node (lf 13221798021) (lf 1035913683047874588) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 8265123235300205346880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 138000521216048) (lf 6107619411) (lf 6107619411)) (node (lf 3178789) (lf 1044949475108126800) (lf 3178789) (lf 3178789))) (node (node (lf 9731940489) (lf 1117012565899018330) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 7674593206973476683784) (lf 69825498701915) (lf 69825498701915)) (lf 3539291)) (node (node (lf 85232590831888008332066826) (lf 1035953270701211700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 1130500272620437512) (lf 69823350956063) (lf 69823350956063)) (node (lf 139654017433774) (lf 6125012668180596998164) (lf 139654017433774) (lf 139654017433774)) (lf 139649520484363)) (node (node (lf 15235080355) (lf 954868679756480570) (lf 15235080355) (lf 15235080355)) (node (lf 15503843523) (lf 1130494776270176282) (lf 15503843523) (lf 15503843523)) (node (lf 1810621) (lf 101165404782618) (lf 1810621) (lf 1810621)) (lf 14630469643))) (node (node (node (lf 614411) (lf 8265123215508996046876) (lf 614411) (lf 614411)) (node (lf 846771849111306380) (lf 136352327729216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 138004682702958) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375413) (lf 8781695128555888640080) (lf 3375413) (lf 3375413))) (node (node (lf 14161207443) (lf 8043600170231632674868) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1117018066275729494) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305041) (lf 8560145008904202862600) (lf 15101305041) (lf 15101305041)) (lf 3424627)) (node (node (lf 1279039888305635348) (lf 12214288438) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019320927797406) (lf 1103463281961631756) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 974899) (lf 828752501322055700) (lf 974899) (lf 974899)) (lf 1008906378532012043)) (node (node (lf 11611185285) (lf 119860458373178) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 16443179040) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248821441) (lf 855780690384781344) (lf 17248821441) (lf 17248821441)) (lf 981879287236476956)))) (node (node (node (node (lf 1204357) (lf 7896026204447548293148) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 1144037459110920250) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990906280989720716) (lf 1130500274633703462) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3326221) (lf 8781505953182282924068) (lf 3326221) (lf 3326221))) (node (node (lf 139271) (lf 981884785868357686) (lf 139271) (lf 139271)) (node (lf 12819226791) (lf 1117015860944044104) (lf 12819226791) (lf 12819226791)) (node (lf 16644751572) (lf 138004279394398) (lf 16644751572) (lf 16644751572)) (lf 3408193)) (node (node (lf 954862087519248530) (lf 9371810779537410097204) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416639157) (lf 1117018066946818144) (lf 12416639157) (lf 12416639157)) (node (lf 13208400242012188368994) (lf 666609716973174796) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 810733704162213916)) (node (node (lf 2080595991) (lf 7896161326730020814902) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 134702523645972) (lf 1597507) (lf 1597507)) (node (lf 8523817079) (lf 936830092662407188) (lf 8523817079) (lf 8523817079)) (lf 105562444988480))) (node (node (node (lf 4630618117) (lf 7822284264148849655836) (lf 4630618117) (lf 4630618117)) (node (lf 15637717129) (lf 13691781184) (lf 15637717129) (lf 15637717129)) (node (lf 12396644407632502259728) (lf 1130517867088445482) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162395) (lf 882806693846089776) (lf 3162395) (lf 3162395))) (node (node (lf 927837191354318986) (lf 1409096) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3691421747) (lf 1144034165810774106) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 7231817306008113594376) (lf 15101305051) (lf 15101305051)) (lf 3375445)) (node (node (lf 2214780949) (lf 9371900851529957670964) (lf 2214780949) (lf 2214780949)) (node (lf 12953559221) (lf 1103463281693196296) (lf 12953559221) (lf 12953559221)) (node (lf 16712016103) (lf 7453232280287582666764) (lf 16712016103) (lf 16712016103)) (lf 1116978478823964700)) (node (node (lf 6510092321) (lf 9371954895824997842998) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311491) (lf 134702523662358) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016057) (lf 936849887629803542) (lf 16712016057) (lf 16712016057)) (lf 119860458774618))) (node (node (node (lf 319495) (lf 1008918477186793500) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 9371927879724791709760) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 1130534360165761072) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 7674728344649111994430) (lf 3211559) (lf 3211559))) (node (node (lf 14026940553) (lf 136354744074360) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 15302557780) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451407) (lf 8560054936911655288840) (lf 69825364451407) (lf 69825364451407)) (lf 3342687)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 1103489669972656136) (lf 106115691372719) (lf 106115691372719)) (node (lf 909393) (lf 7231817312605183361044) (lf 909393) (lf 909393)) (lf 112162266054667)) (node (node (lf 1351717) (lf 125357210992698) (lf 1351717) (lf 1351717)) (node (lf 15436726466) (lf 1130507970409906202) (lf 15436726466) (lf 15436726466)) (node (lf 1720444884563640414) (lf 828753601236353050) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144034161448697946))) (node (node (node (lf 1663115) (lf 9371927859933582409756) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 126457528238152) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 138001460740158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522869)) (node (node (lf 1220629) (lf 9371765743541136310324) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 136353804124246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 7674755336560062316552) (lf 15504023779) (lf 15504023779)) (lf 3424633)) (node (node (lf 86322065875085) (lf 7822284278442500816950) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1130488178260787212) (lf 175926223028272) (lf 175926223028272)) (node (lf 1666396739890462770) (lf 7674593213570546450452) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116992772475125814)) (node (node (lf 15369281669) (lf 981901273039798330) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 134704133701664) (lf 120410282221763) (lf 120410282221763)) (node (lf 3219847) (lf 104465953177632) (lf 3219847) (lf 3219847)) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 155653) (lf 7822230220953321111580) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144030862041055290) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981896882577490058) (lf 138004682096672) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3449251) (lf 130854232637472) (lf 3449251) (lf 3449251))) (node (node (lf 95117487743109) (lf 9371954881531346681884) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468971) (lf 14227767368) (lf 7449468971) (lf 7449468971)) (node (lf 1540295950055694358) (lf 1103509465208782916) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3522871)) (node (node (lf 5704687637) (lf 1008905279020417076) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091735) (lf 9371954915616207143002) (lf 105015777091735) (lf 105015777091735)) (node (lf 1035953273856082082) (lf 5682263784414951669772) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 105565330604086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 1130507969470382092) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056419) (lf 8560081965106489327636) (lf 2056419) (lf 2056419)) (lf 117653516009483))) (node (node (node (lf 1597579) (lf 9371765730346996776988) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 16643981370) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 1130514568285077542) (lf 6375989323) (lf 6375989323)) (node (lf 3293455) (lf 909828290939273254) (lf 3293455) (lf 3293455))) (node (node (lf 81605370723245044590002182) (lf 11543314490) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 15435874376) (lf 4362477615) (lf 4362477615)) (node (lf 1558297154224275530) (lf 6493920521460625080328) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359043)) (node (node (lf 5838725143) (lf 1116991671688036404) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 9372063005305799114848) (lf 12953526453) (lf 12953526453)) (node (lf 15638257831) (lf 6272586616372495335436) (lf 15638257831) (lf 15638257831)) (lf 112160655245323)) (node (node (lf 6375858207) (lf 9371900852629469298742) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1130534358286712852) (lf 14161584323) (lf 14161584323)) (node (lf 8523800663) (lf 693636808134836246) (lf 8523800663) (lf 8523800663)) (lf 12885426187))) (node (node (node (lf 11074084997) (lf 8486367050803601473564) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 116561118134336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912791199888) (lf 134702523875376) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326235) (lf 936853188446388286) (lf 3326235) (lf 3326235))) (node (node (lf 5435957261) (lf 125358554054740) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 15436709990) (lf 3691405347) (lf 3691405347)) (node (lf 15101305037) (lf 855758700152094728) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 153933775552520) (lf 8486484157588052852788) (lf 153933775552520) (lf 153933775552520)) (node (lf 12684992669) (lf 137997836353544) (lf 12684992669) (lf 12684992669)) (node (lf 8523735119) (lf 5682272796012252938260) (lf 8523735119) (lf 8523735119)) (lf 105564659515403)) (node (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1103496267982045206) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056413) (lf 8560145016600784257046) (lf 2056413) (lf 2056413)) (lf 14227767307))) (node (node (node (lf 9740205138888510980100) (lf 1026937273742688284) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 9371954901322555981888) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 134704134553680) (lf 14698569875) (lf 14698569875)) (node (lf 3195179) (lf 8781695118660283990078) (lf 3195179) (lf 3195179))) (node (node (lf 1812127763) (lf 16644407416) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 8265123247394833252438) (lf 103915996881045) (lf 103915996881045)) (node (lf 105785658223678075989245982) (lf 936849886690279432) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3514795)) (node (node (lf 981871590588432522) (lf 100060390441014) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833775) (lf 1130517864806744072) (lf 140200551833775) (lf 140200551833775)) (node (lf 860241) (lf 101165002129428) (lf 860241) (lf 860241)) (lf 981883680853491723)) (node (node (lf 11611185315) (lf 13690798138) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 134701180551200) (lf 44535120437257) (lf 44535120437257)) (node (lf 140754603163838) (lf 936849887898239002) (lf 140754603163838) (lf 140754603163838)) (lf 136354743648267)))) (node (node (node (node (lf 155659) (lf 8486313007608072929308) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 1008926169741606970) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 138001058660388) (lf 114912724082829) (lf 114912724082829)) (node (lf 3178761) (lf 114355518177312) (lf 3178761) (lf 3178761))) (node (node (lf 95118293049477) (lf 1144039660147687452) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 14362001480) (lf 11879702699) (lf 11879702699)) (node (lf 15101255893) (lf 138002266046538) (lf 15101255893) (lf 15101255893)) (lf 3506491)) (node (node (lf 117110136283283) (lf 864790089333997620) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 126458467762266) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099005867797004484) (lf 6272559594774731063308) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 1035927976699035702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744817) (lf 1103512759985618956) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859763) (lf 101165002637332) (lf 1859763) (lf 1859763)) (lf 15301959738))) (node (node (node (lf 873787397950750852) (lf 954848888547131420) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15637880999) (lf 981890277923422272) (lf 15637880999) (lf 15637880999)) (node (lf 1712335) (lf 1130531060959739942) (lf 1712335) (lf 1712335)) (node (lf 3227927) (lf 1071957877524906022) (lf 3227927) (lf 3227927))) (node (node (lf 1695889) (lf 1409082) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1144050653250650184) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287405265141786) (lf 8559955857719852957704) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162443)) (node (node (lf 118209782145171) (lf 7896161325630509187124) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 16644866168) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1071984270166999206) (lf 7674539165976971395084) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 963856087935844363)) (node (node (lf 104464276209814) (lf 9371909859828724056118) (lf 104464276209814) (lf 104464276209814)) (node (lf 1859779) (lf 1103472078725873686) (lf 1859779) (lf 1859779)) (node (lf 7986667575) (lf 855766396733489174) (lf 7986667575) (lf 7986667575)) (lf 1144019866924613639))) (node (node (node (lf 13221601413) (lf 112160655605788) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230536) (lf 1026938375670251584) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728595) (lf 1130514568956166192) (lf 1728595) (lf 1728595)) (node (lf 3490077) (lf 1044942878038360132) (lf 3490077) (lf 3490077))) (node (node (lf 3288604689) (lf 1008926174841929818) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1026938377012428884) (lf 12282388643) (lf 12282388643)) (node (lf 14832738461) (lf 1044909887320227848) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 50031738724379) (lf 1026943872423166004) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1130494775062216712) (lf 69823350956091) (lf 69823350956091)) (node (lf 139654017630414) (lf 7674521155976508391444) (lf 139654017630414) (lf 139654017630414)) (lf 123156845821963)) (node (node (lf 15235063971) (lf 9372062982216054931510) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1103509462121775126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2105533) (lf 1044917583902130198) (lf 2105533) (lf 2105533)) (lf 14362001419))) (node (node (node (lf 106507) (lf 9371900838335818137628) (lf 106507) (lf 106507)) (node (lf 846773498580123812) (lf 1144039662563606592) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 186922681532436) (lf 134705745166440) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211569) (lf 1044942872669569092) (lf 3211569) (lf 3211569))) (node (node (lf 14161191059) (lf 7084369478396991160372) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 123159664394326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556818464) (lf 7231979435594699227144) (lf 193520556818464) (lf 193520556818464)) (lf 3482023)) (node (node (lf 15944730714125) (lf 981884780365168694) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 1130531058946473992) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1657385142991847472) (lf 936830091722489876) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 864791193341919286)) (node (node (lf 125905692565667) (lf 589882) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532530700077006856) (lf 138000118136864) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17249067201) (lf 8560226083593100328986) (lf 17249067201) (lf 17249067201)) (lf 17046683659)))) (node (node (node (node (lf 548899) (lf 819740897981153308) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 1144034160575987770) (lf 12282355879) (lf 12282355879)) (node (lf 936861435992506508) (lf 1130534359360454692) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244301) (lf 1071984262045827104) (lf 3244301) (lf 3244301))) (node (node (lf 6346382602072256233604) (lf 981883686356729908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 1117012562409111624) (lf 11745452199) (lf 11745452199)) (node (lf 136354475983060) (lf 1103509466014089296) (lf 136354475983060) (lf 136354475983060)) (lf 3309887)) (node (node (lf 117110136283269) (lf 1026926280236859444) (lf 117110136283269) (lf 117110136283269)) (node (lf 855785096552431766) (lf 9372063002007264231514) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1099005867796758692) (lf 7231790286609372577804) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539327)) (node (node (lf 2214846487) (lf 981896881167351862) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231151792) (lf 1103472078591655956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2007269) (lf 7674728321559367811092) (lf 2007269) (lf 2007269)) (lf 136347495383051))) (node (node (node (lf 4630585349) (lf 1116978477548388380) (lf 4630585349) (lf 4630585349)) (node (lf 15637815461) (lf 1116998268757803072) (lf 15637815461) (lf 15637815461)) (node (lf 1958095) (lf 138001058709546) (lf 1958095) (lf 1958095)) (node (lf 3424537) (lf 936849888971980842) (lf 3424537) (lf 3424537))) (node (node (lf 1433759) (lf 1116998272247857216) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 1008926176989413466) (lf 12953460881) (lf 12953460881)) (node (lf 1126020867820175514) (lf 675614717204676616) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211601)) (node (node (lf 117659959222418) (lf 8486457135990288580660) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414164371814629402) (lf 139654620758136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8121032777) (lf 882782497342226444) (lf 8121032777) (lf 8121032777)) (lf 125354795687964)) (node (node (lf 6509830173) (lf 9371927874227233570870) (lf 6509830173) (lf 6509830173)) (node (lf 46734143692867) (lf 1130496975025029142) (lf 46734143692867) (lf 46734143692867)) (node (lf 25233924214) (lf 828753600967917590) (lf 25233924214) (lf 25233924214)) (lf 126453166161992))) (node (node (node (lf 7231862348606289805445) (lf 10469572636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342097980609806346) (lf 1026940574693539904) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14430150867) (lf 1103509463866605616) (lf 14430150867) (lf 14430150867)) (node (lf 3195173) (lf 127555697705054) (lf 3195173) (lf 3195173))) (node (node (lf 11879456909) (lf 125359359361120) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 9150566961834990714964) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701911) (lf 8560036922513145774088) (lf 69825498701911) (lf 69825498701911)) (lf 3162463)) (node (node (lf 85232590957989897477251082) (lf 15302295604) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 134702523547656) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144045712428351662) (lf 6272586620770541846548) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864790088797028363)) (node (node (lf 12013887651) (lf 963875879145439290) (lf 12013887651) (lf 12013887651)) (node (lf 15503909059) (lf 1130496975293464602) (lf 15503909059) (lf 15503909059)) (node (lf 1153058959936684220) (lf 855768595756744730) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 14630871130))) (node (node (node (lf 1155211) (lf 1026940572277620764) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 139650862661696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804037) (lf 1130511271360757822) (lf 14832804037) (lf 14832804037)) (lf 3391797)) (node (node (lf 12013756563) (lf 8264961099116549947444) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161687) (lf 1144039664040001622) (lf 65425170161687) (lf 65425170161687)) (node (lf 17248821457) (lf 7453367386077380771848) (lf 17248821457) (lf 17248821457)) (lf 3252619)) (node (node (lf 1279039888305635340) (lf 1116992771199549494) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 1130484879725854732) (lf 1581121) (lf 1581121)) (node (lf 811091) (lf 7674584206371291693076) (lf 811091) (lf 811091)) (lf 125356540518454)) (node (node (lf 15369347237) (lf 1671226) (lf 15369347237) (lf 15369347237)) (node (lf 1486237360290619402) (lf 16845832224) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1157564758855778496) (lf 936845484885409824) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 125355869569052)))) (node (node (node (node (lf 1335429) (lf 8043600157037493141532) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 1867834) (lf 11879637157) (lf 11879637157)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 3162383) (lf 828755801064947750) (lf 3162383) (lf 3162383))) (node (node (lf 647185) (lf 1035927981396901942) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1144037459110920264) (lf 16040452263) (lf 16040452263)) (node (lf 16644833494) (lf 138004682096734) (lf 16644833494) (lf 16644833494)) (lf 3440961)) (node (node (lf 954862087049461892) (lf 954862082686779444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 1144039664711090272) (lf 136901614297269) (lf 136901614297269)) (node (lf 15638257891) (lf 8559955859918876213260) (lf 15638257891) (lf 15638257891)) (lf 85765799510027)) (node (node (lf 4228112411) (lf 8043735279319965663286) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 138001058529300) (lf 5033730115) (lf 5033730115)) (node (lf 8121147495) (lf 8560226080294565445652) (lf 8121147495) (lf 8121147495)) (lf 954868679756480523))) (node (node (node (lf 4630683653) (lf 7896071240443822080028) (lf 4630683653) (lf 4630683653)) (node (lf 12416589961) (lf 1117004870659801152) (lf 12416589961) (lf 12416589961)) (node (lf 123709085573325) (lf 138000118562858) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195163) (lf 936849889374634032) (lf 3195163) (lf 3195163))) (node (node (lf 1187857) (lf 136350985551944) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 15034056800) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 7674539163777948139528) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 1543675913) (lf 8043744285419708792884) (lf 1543675913) (lf 1543675913)) (node (lf 12953559213) (lf 1103464381204840456) (lf 12953559213) (lf 12953559213)) (node (lf 16712016101) (lf 828755799320117260) (lf 16712016101) (lf 16712016101)) (lf 1144000075715018763)) (node (node (lf 87046201075363972919820304) (lf 1035953270835429430) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 138001058545686) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153058410180968632) (lf 101165136855062) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 1671179))) (node (node (node (lf 1122313) (lf 1035940074951065628) (lf 1122313) (lf 1122313)) (node (lf 95669055742090) (lf 1026943873228472384) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698602707) (lf 134702926594110) (lf 14698602707) (lf 14698602707)) (node (lf 3227943) (lf 8560172060188781084734) (lf 3227943) (lf 3227943))) (node (node (lf 14027202705) (lf 139653278957694) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 1144039663905783892) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364418639) (lf 828759097586614280) (lf 69825364418639) (lf 69825364418639)) (lf 3375457)) (node (node (lf 120407194820755) (lf 136351522422836) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372703) (lf 1130511267736879112) (lf 106115691372703) (lf 106115691372703)) (node (lf 909361) (lf 7674539170375017906196) (lf 909361) (lf 909361)) (lf 112162266767412)) (node (node (lf 1315079680977813508) (lf 1035933474257109050) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15436792002) (lf 1130514567479771162) (lf 15436792002) (lf 15436792002)) (node (lf 1720444884563640382) (lf 828755800259641370) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 15033171979))) (node (node (node (lf 1155085) (lf 1026943870812553244) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1671240) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 1103509464806129726) (lf 1761367) (lf 1761367)) (lf 3359031)) (node (node (lf 29139004465171) (lf 864790088797077556) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503480342) (lf 1026943874973302874) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15369789635) (lf 8560199052099731406856) (lf 15369789635) (lf 15369789635)) (lf 3449251)) (node (node (lf 103914386186389) (lf 7896071254737473241142) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 137998104789004) (lf 175926223028256) (lf 175926223028256)) (node (lf 2056437) (lf 8560036929110215540756) (lf 2056437) (lf 2056437)) (lf 1144014370239397942)) (node (node (lf 99517413499013) (lf 1008922871206674490) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416439491) (lf 138002668584992) (lf 120410416439491) (lf 120410416439491)) (node (lf 3227907) (lf 107764488110112) (lf 3227907) (lf 3227907)) (lf 810733698726395932))))) (node (node (node (node (node (lf 286725) (lf 8043591149838238384156) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 981902372551442490) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1103478676735262756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3514795) (lf 104459913379872) (lf 3514795) (lf 3514795))) (node (node (lf 95118293082253) (lf 1035953269090598940) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1117009263874179144) (lf 4228243495) (lf 4228243495)) (node (lf 1761491) (lf 1103512763743715396) (lf 1761491) (lf 1761491)) (lf 3359035)) (node (node (lf 46732801187861) (lf 12080070708) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 15302606938) (lf 101717107859607) (lf 101717107859607)) (node (lf 128108474425541) (lf 666609712812425228) (lf 128108474425541) (lf 128108474425541)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 9150449851752004452406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691421873) (lf 1130514566540247052) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056403) (lf 855785094202769428) (lf 2056403) (lf 2056403)) (lf 119852807700491))) (node (node (node (lf 1335443) (lf 864776894657544220) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 17046683706) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 1130517866820010022) (lf 7449731147) (lf 7449731147)) (node (lf 3326223) (lf 936849888703545382) (lf 3326223) (lf 3326223))) (node (node (lf 1187979) (lf 13691617338) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430800) (lf 1144040757645852744) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1558297154224275482) (lf 828743704423596040) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227973)) (node (node (lf 5838921751) (lf 954875283268862004) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 15436906598) (lf 136902151184565) (lf 136902151184565)) (node (lf 16040911075) (lf 828747003226963980) (lf 16040911075) (lf 16040911075)) (lf 954848888546885639)) (node (node (lf 10671579287) (lf 8043744286519220420662) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1130488178931875862) (lf 15235326147) (lf 15235326147)) (node (lf 8523800631) (lf 6272586621870053474326) (lf 8523800631) (lf 8523800631)) (lf 12886040640))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230564) (lf 9150539929242110165056) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1008921229322190992) (lf 138001058758704) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3375389) (lf 1044939579503476798) (lf 3375389) (lf 3375389))) (node (node (lf 2214731785) (lf 14228488276) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 16644669560) (lf 12282405043) (lf 12282405043)) (node (lf 15101304989) (lf 882780298318970888) (lf 15101304989) (lf 15101304989)) (lf 3408215)) (node (node (lf 153933775536136) (lf 119858847760436) (lf 153933775536136) (lf 153933775536136)) (node (lf 864795044384964764) (lf 1103472077786349576) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69826438291535) (lf 675621310113693716) (lf 69826438291535) (lf 69826438291535)) (lf 13691617419)) (node (node (lf 11208532131) (lf 9150620988537844842550) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 1130517865746268182) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2056381) (lf 8560172038198548529174) (lf 2056381) (lf 2056381)) (lf 1117009263874179083))) (node (node (node (lf 9731907717) (lf 8486457122796149047324) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 1035953271506518080) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647172) (lf 138002669437008) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244331) (lf 7674755369545411149892) (lf 3244331) (lf 3244331))) (node (node (lf 10134659219) (lf 17047060606) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1026940576169934934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 101164197330952) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 1286173) (lf 112162400321590) (lf 1286173) (lf 1286173)) (node (lf 140200551833759) (lf 134699301978120) (lf 140200551833759) (lf 140200551833759)) (node (lf 860209) (lf 855765297221861396) (lf 860209) (lf 860209)) (lf 12080734260)) (node (node (lf 12148056227) (lf 116553870278714) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 137999715434528) (lf 57729259970569) (lf 57729259970569)) (node (lf 140204511707326) (lf 8560145018799807512602) (lf 140204511707326) (lf 140204511707326)) (lf 15435874315)))) (node (node (node (node (lf 286731) (lf 98966515908636) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 125358956036154) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1103489671851704356) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227913) (lf 1044949469739221024) (lf 3227913) (lf 3227913))) (node (node (lf 112710479093893) (lf 9150620974244193681436) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 1144031961552699464) (lf 11879702695) (lf 11879702695)) (node (lf 16711868629) (lf 1103512764146368586) (lf 16711868629) (lf 16711868629)) (lf 3522875)) (node (node (lf 99516339626117) (lf 7822284277342989189172) (lf 99516339626117) (lf 99516339626117)) (node (lf 855785096552530086) (lf 9371981937213971415130) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1099005867797004452) (lf 6493920523659648335884) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408255)) (node (node (lf 990895282651824268) (lf 12214403126) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 1130534357749841932) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1728691) (lf 1044936278552674324) (lf 1728691) (lf 1728691)) (lf 475147))) (node (node (node (lf 1089541) (lf 981870486714007580) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 1008911876090298432) (lf 15637733513) (lf 15637733513)) (node (lf 16040730831) (lf 1103512761730449446) (lf 16040730831) (lf 16040730831)) (node (lf 3277079) (lf 8781505954281794551846) (lf 3277079) (lf 3277079))) (node (node (lf 1302667) (lf 136350985551930) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 14228750420) (lf 12953460909) (lf 12953460909)) (node (lf 120410684874907) (lf 6493929528659879837704) (lf 120410684874907) (lf 120410684874907)) (lf 3195211)) (node (node (lf 118209782210711) (lf 8043735278220454035508) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 17047519358) (lf 34638576050203) (lf 34638576050203)) (node (lf 1908841) (lf 765688905285763084) (lf 1908841) (lf 1908841)) (lf 981870486713761803)) (node (node (lf 2214846493) (lf 8265123229802647207990) (lf 2214846493) (lf 2214846493)) (node (lf 14161633475) (lf 1130493676490096662) (lf 14161633475) (lf 14161633475)) (node (lf 2039929) (lf 882787994900365334) (lf 2039929) (lf 2039929)) (lf 1144019866924613643))) (node (node (node (lf 11074183301) (lf 1008892084880998428) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432214152) (lf 117660629778496) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5839167571) (lf 1103496269726875696) (lf 5839167571) (lf 5839167571)) (node (lf 3522845) (lf 936859785516154954) (lf 3522845) (lf 3522845))) (node (node (lf 5436088337) (lf 125358956707930) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 9371909876321398472788) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 828752500516749320) (lf 53332690034775) (lf 53332690034775)) (lf 3391835)) (node (node (lf 50031738740763) (lf 123157382692916) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 1130496974085505032) (lf 69823350956087) (lf 69823350956087)) (node (lf 139654017630382) (lf 8559964871516177481748) (lf 139654017630382) (lf 139654017630382)) (lf 1409163)) (node (node (lf 11476983971) (lf 105557948629050) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 1130534358420930582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007261) (lf 747682203089240090) (lf 2007261) (lf 2007261)) (lf 1144031961552699403))) (node (node (node (lf 221195) (lf 8043744272225569259548) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 126456722931776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916741) (lf 138004280049768) (lf 14295916741) (lf 14295916741)) (node (lf 3244337) (lf 8560226109981379395658) (lf 3244337) (lf 3244337))) (node (node (lf 10403111059) (lf 918834391621746740) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 9371954913417183887446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457250336) (lf 7674701293364533772296) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506545)) (node (node (lf 18143888187405) (lf 1008906378532044854) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 1103512759717183496) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 974947) (lf 81370168950804) (lf 974947) (lf 974947)) (lf 954863182198259723)) (node (node (lf 125906229436579) (lf 136347495497786) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 134701985955872) (lf 1663051) (lf 1663051)) (node (lf 17249018081) (lf 101166210138144) (lf 17249018081) (lf 17249018081)) (lf 810742501396086812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084369465202851627036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 15033172026) (lf 15503581351) (lf 15503581351)) (node (lf 990906280989769868) (lf 1130496976098770982) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 7526974222789667537028) (lf 12081004596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 1144034160575987784) (lf 12819226795) (lf 12819226795)) (node (lf 15034138836) (lf 1103512764549021776) (lf 15034138836) (lf 15034138836)) (lf 3350935)) (node (node (lf 810733704834072708) (lf 105565196386356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855784546461073558) (lf 1035953273654001760) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892455) (lf 7453151215494289850380) (lf 1892455) (lf 1892455)) (lf 94568469200907)) (node (node (lf 4228128799) (lf 13691699254) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 1103473178103300116) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007253) (lf 7674755343157132083220) (lf 2007253) (lf 2007253)) (lf 136348770959418))) (node (node (node (lf 1409392645) (lf 1144000075715264540) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1008918479602712640) (lf 12416491657) (lf 12416491657)) (node (lf 1712209) (lf 1130507971483648042) (lf 1712209) (lf 1712209)) (node (lf 3490073) (lf 7674755355251759988778) (lf 3490073) (lf 3490073))) (node (node (lf 1695903) (lf 116559775957064) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 14631403610) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224362949183415074970) (lf 8559964864919107715080) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244369)) (node (node (lf 117659959279767) (lf 116560312827956) (lf 117659959279767) (lf 117659959279767)) (node (lf 1414164371814563866) (lf 1103458883646619656) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904835916005) (lf 936825693675978764) (lf 136904835916005) (lf 136904835916005)) (lf 10469212171)) (node (node (lf 53330676293661) (lf 1026943872557383734) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459205866317692932) (lf 1103478675795738646) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 25233924200) (lf 855785094336987158) (lf 25233924200) (lf 25233924200)) (lf 116561923440651))) (node (node (node (lf 73735) (lf 1116978477548503068) (lf 73735) (lf 73735)) (node (lf 1342104577880973322) (lf 119859653066816) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14698586323) (lf 1130531061630828592) (lf 14698586323) (lf 14698586323)) (node (lf 3227941) (lf 130854232637534) (lf 3227941) (lf 3227941))) (node (node (lf 14026940557) (lf 15033794656) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856916) (lf 9371927890719907987540) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909938767) (lf 828755799051681800) (lf 52232909938767) (lf 52232909938767)) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 1117018063994028084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 138001058430984) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144045712428351662) (lf 828747003763834900) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 98960878764043)) (node (node (lf 15235113123) (lf 981890277923356730) (lf 15235113123) (lf 15235113123)) (node (lf 15503909071) (lf 1130500273828397082) (lf 15503909071) (lf 15503909071)) (node (lf 2089087) (lf 882790193923620890) (lf 2089087) (lf 2089087)) (lf 1117012563684425818))) (node (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 9372062987713613070400) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1130514569895690302) (lf 14832803989) (lf 14832803989)) (lf 3424565)) (node (node (lf 14161240211) (lf 8486322028001467220020) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 126458199326806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140752589652176) (lf 882780300064096264) (lf 140752589652176) (lf 140752589652176)) (lf 3375481)) (node (node (lf 1279038238836817932) (lf 1144014369366425654) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 1103464381473275916) (lf 35738356162593) (lf 35738356162593)) (node (lf 811059) (lf 8560027921910960783380) (lf 811059) (lf 811059)) (lf 12214255627)) (node (node (lf 12148056197) (lf 139651667968058) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 138001460477984) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3187075) (lf 1044931877552914464) (lf 3187075) (lf 3187075)) (lf 11544002588)))) (node (node (node (node (lf 1597573) (lf 8264961085922410414108) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 136354743648314) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 138001058676774) (lf 5436465227) (lf 5436465227)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 385035) (lf 12215222326) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 126459138850888) (lf 16040583343) (lf 16040583343)) (node (lf 16644833492) (lf 1103512766159634536) (lf 16644833492) (lf 16644833492)) (lf 3506497)) (node (node (lf 954862087519248516) (lf 981883680853655604) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526455) (lf 126458870415456) (lf 12953526455) (lf 12953526455)) (node (lf 128108608643239) (lf 8781316788803793485836) (lf 128108608643239) (lf 128108608643239)) (lf 864776894657298443)) (node (node (lf 6375596059) (lf 1026937275487518774) (lf 6375596059) (lf 6375596059)) (node (lf 11880144581317376901187) (lf 1103489670777962516) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 8121147479) (lf 8781587009179482718228) (lf 8121147479) (lf 8121147479)) (lf 963875879145439243))) (node (node (node (lf 4630814725) (lf 8043645193033766928412) (lf 4630814725) (lf 4630814725)) (node (lf 15637881009) (lf 1144026468424073280) (lf 15637881009) (lf 15637881009)) (node (lf 123709085556881) (lf 1103509463463952426) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244315) (lf 1044936280431722544) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 123158993928288) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 1117015866581385312) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 8559982879317617229832) (lf 14832853197) (lf 14832853197)) (lf 3424597)) (node (node (lf 2214780937) (lf 117659824472116) (lf 2214780937) (lf 2214780937)) (node (lf 12953559197) (lf 1130485978969063432) (lf 12953559197) (lf 12953559197)) (node (lf 136355080093924) (lf 7453250294686092181516) (lf 136355080093924) (lf 136355080093924)) (lf 98967589650443)) (node (node (lf 1335331) (lf 15302311990) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1130507970141470742) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089211) (lf 1044936278686892054) (lf 2089211) (lf 2089211)) (lf 963886874261880843))) (node (node (node (lf 1140924421) (lf 13691486236) (lf 1140924421) (lf 1140924421)) (node (lf 94569476931722) (lf 8486511185782886891584) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 138001461477438) (lf 14430134467) (lf 14430134467)) (node (lf 3260711) (lf 8560199081786545356862) (lf 3260711) (lf 3260711))) (node (node (lf 936845489248239752) (lf 15436447846) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103915996995733) (lf 126458065109076) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364418591) (lf 855785093397463048) (lf 69825364418591) (lf 69825364418591)) (lf 3408225)) (node (node (lf 711654513434574986) (lf 139650057355316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200686117047) (lf 1103492968507588616) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449944145) (lf 8559982885914686996500) (lf 7449944145) (lf 7449944145)) (lf 954862082686615563)) (node (node (lf 160532187619362) (lf 12885426234) (lf 160532187619362) (lf 160532187619362)) (node (lf 15436792014) (lf 137999044821018) (lf 15436792014) (lf 15436792014)) (node (lf 1720444884563509310) (lf 7453250302382673575962) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1117015860944044043))) (node (node (node (lf 9887580933094851559428) (lf 8486511165991677591580) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 136353133035592) (lf 7449485359) (lf 7449485359)) (node (lf 1540295950055694418) (lf 1130531062570352702) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3408183)) (node (node (lf 3557007381) (lf 98960878813236) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091763) (lf 8486511200076538052698) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789603) (lf 936823495592640520) (lf 15369789603) (lf 15369789603)) (lf 3473785)) (node (node (lf 103914386186381) (lf 8043645207327418089526) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 1130496974353940492) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2007267) (lf 7674611227969055965204) (lf 2007267) (lf 2007267)) (lf 105557411708939)) (node (node (lf 125906229502117) (lf 1035944469373550650) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 16442441760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3252619) (lf 114361557975072) (lf 3252619) (lf 3252619)) (lf 7084360458003596869660))))))
set_option maxRecDepth 524288 in
private def p29215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d5637a86209e432d5c09f8bf48cc70a6c2e385c30b7e3c822fbc5f717be068c5d345f78336067c5e5400b84fe0a9c797866b001601642fb866317692ebe037807117a9026e14d85c70b8616fc04d836f06e60c0c1cc46298e0a18a204dc1ab01362ebc5f3813f181a08ac5a4409b8356026c5f88bb9027e2d4c1158c4681370db414d80751e823d4c0e1828500e206a40d58191016e171c13685bf01363d54181836b06ea3cce153866b0bee198e3318254813701d42e0809b019a03447998bfd1e762fe27aac0750b82158c5de8c6700b23ccc79d8c629ea730cc61a822d1e7f158462046418dd61902799c28500e2170421388d104aa19942fd861f014a03345e884a318013c462e385c30b7e02a4790450d850a01c46268bf9191a03342148f2e86db171c2868f3300ea0db4788829b1e7e09b47a0c1cf04c13cfe7888c731e6b16fc1c48f2b86060daa788cf351e213ae675c82a69e2330c47888c5b1e561434799826518860a04038805b0b7e327479480a50c4217fc32e88bd05e23cfa795c50d1e22316c60285bf018e2dc479581ab1e823cfe79f836a9e83162411e83129e570a442df82af06dd3c461b68c151862070479980750a1a171c151826d052e09840138f4517c601bc7958f11019a3012788c27b00b616fc0528f2f0c420dd42ff836b0cba0bc4104436d9e6614342df826704d6310c62d807104f20db40c881ab193a2f3c6028f2900b2033405286210bfe19747888c311e5e22f41ba82f106d53c461b681911e6614341338c4300e209ac62d8279193a3ca40d58bcf00b2301406680a50c3a17dc33582a70b7e0dd4788836a8cb33d0432c4ba585360c4a1b6cc0506da3d4c5b8436d974a04fc1b64f53846e31ca7a8c2a71d7208227a7c7050cb13cce79980af1e9d3cce2868f4b180a171c79982731e9e06ac5e7813f1ea13d3e2868f4b052216fc7a74f5184662dc27a7cf3f06dd3d36383863c9e672e3c2868f4b180a0304799829100da17042df826304c23054013802b00723d145f1816b00fe18442fb863b1e9a0dbc05b81ab080e32745e78c9101ca128c0a94f4d8a1a3cfc7a5c5c704e209d403c82971e9307241304f478e0e187a791c5c70b8616fc791416180ee05827a2c1a91e392e960a0813f174a2f3c7a1c0e7026118be31786eb0cbd3d06382860c9e7f0e246394f3d8b8e170c1b9831f07313cde03c8f369e77103420146038c061982286c50d11b13ce633080a50c061892798c5c11e613cde14b825c9e6b3014799c1910b82064c0ca8be3179e3b3e03b8f30917b0714104436d86da2f3a286c5bf117a0dac792850d016202d413b829b05220a5c6188c5b1886016c0388ecf193a17040d1819f179e2f8c798c0ef02c93b3e1ba8c9d1e523cbc0648b711d9e01a2797c2a7014a19ac382861c9e573ca464e450d917a16fc1b585c70b8617042c2857d06e602bc05b81a9193a3cac64884070746143428982391e5b08d41cc4f2b97c6170425188d09e5317042128f279d7a3242792c5bf01523a0e0558372917b22f42e1857d0a7a0c8c2de48bd917a3a0c4724f2381560364790c39906dd3b3e2c2857d008a011c2894e838a5e0d2474385bf11cd328674185b0917b22f47908ca10b0a14c445c8ecf0a593c8629a8ca0917b22f479088e10a663282790c585043214b278fc1f91d753c762e08f1b80ee0592743c59b1d0d3c461818c7286db0c14639436b86da02d41b54ecb816e0dba342c4390a6a3b2a304c6090d093ba616b81d39dd21a1a0e8c1d103a61642385c4690c0f1b042da86070e01182e2cd8f110c161c2a78cc1b509d93c5e044841a9e2b05340b94f138d820af4303867905ad3c462cd85de9e1f1be4786c7090ce93c1e2cc8f068c17182c37b85b49e17113c2344f098b5211fa783c2c705d13c1607d82d69e0715e416b4f018b3616d277fc1cd00593bf60db84ec9df7182c34c4ef98d7e11a277bc6e30c0e1a7c1be4ef588a2129a779c5a70bbd3bc60dd837c9ddf182c34c837c9ddb1a6433ec70d0cf919de0db837c8c0b19dc1be86050d393bae3858ee98e1a19ca773c2bb05ad3b9609382fa8de71bcc2bd4ee38c961afe37e86be8d9b1b3438686468bc716fc2f146378c0e18da770c6bb1dbf1c343664edd8c0a1a0417d4edb898e062a362c70d0d893b6676985909daf192c76ac6fd0ced3b4e01380290a093b4619f85d49d9f14c410c88b89d9b13241df84129d9716c4764c4eb08971bec37e86e088831104056844a9d8f16542864ec58bd216f2761c5a7069e0be2760c07903920a5c12d4ebf85c203ac08b4ebd80f610c41d484069d771664192833b05cd3ae632c87050cd53ade2df85ed1d6b0cf42ea4eb388623ac61ed851d8a3a1642757c0b3005907360e581cd0b213ab621883d89d57131420b44ef89a613ba36ac7050da93aa607381189d4f131420d4ea58b7e289a751cb6109462da2750c59903f214521ffc07b07460ffa74fc42d1d3b0e841ed4e9b885a112274cc42d07b53a5e06d806887ff102421583fe9d2b10b41ec4e93840607bc0164e91899a0d142ea4e8f899a1752746c29904b93a2e2c385811d1313142ea4e878b663a162ee8e838dee3a06386870a9cff167c2da4e7d8b4216d273dc45908b600b273cc2c306960cca73bc1cf052a086a73ac4cf08a6129255fc439157d) (ReplayFast.packedGroup 6 0xa866248c3704f216fc05c82a1053a30847dc8f588543312464082a11f87317c2b0822d18fd3ef60508bbf04c20a64640813f18be15845ac8f9f848631fa7a0c261186d17ee05085c70b863e7c2fd8fad0b8e162418b8311042a3d0410f831f04da3f127cfcfad0b8e16241ba8fc51f860c5c18882151e823e7a2a3cf8917b6151c7de8fc386ea3f347e18ea49f7b170c2e38f751f122f6c2a385fb872a3f222a3c5471eea2f5c7c48bdb04fa16242df82f1042a2f4c187831f0bf60a645f18bd106ee3ef453a4fc58b7e22b4473834d116517ee02d8bd5175e17ea2a3cf891eea171c2e18fc5072a151a7e2cbdb1f5a171c2df85c31e823f147e588ad11ce0d34459831f07213f2e2e38fca9f8b2f6c2e38fc51f9709b410f8bd89f933f344ef4fc58b7e3efe7e788ac9f5b171c03c807504e21d3a2a3cbd11f122f4c02d8f7517ae2f6c13e85bf032e0ddc06689df0f4a29d41538f2f06aa19bc20e86f50cba08347c6854717c53e267ba85bf1f42026c7c48f8706dd3e267ba809b0b8e170c7c483989f3f087c1364f758b1216fc7df8fa11f8a3ea40508fad03523dd41b78313055e08642a78f9f11bd3ea67d48fbe9f8b3efc7d0857d0b1216142df88e7055e0dac1b781ab1fa63f441894fbf9f7e15f42c485850b7e3f145ed8fc9055e3f347e5834d1fa60c3c7e8c21d04523f427e9c57d0b0a16fc118823f1fa3143c5974fcb9f7e3f145ed8fc9055e3f3415485891fa208647e5830e9fa316fc2a78f6d17c53f267e28bdb1f7e15f42c485850b7e239c1a683551166227c18f830f043a08a428788d89f8b3efc2c485bf01423f1411283171f923f341578fcf91ce0d5444f4fcd8b7e3f341a5835514e93f362df89cb069a26127e4c5850afa3f14118823f0a1e02842c48225062e3f2c4df8fbf05460b0c7e483349f9716142be8231047e143c7e38a689f930dec77dcefb0d0d3f1e15788d89f8b02847df85890b7e0c447e282af11ce3f1c44f4fc58b120c447df85bf1f8a261453a8fc786aa317a7e2c58906223efc2df8c5f069a0d2c4e54fbf8b123a9445682af0552277c7e28fc901423f1c1888fbe9f8f15f42c28fc69f1f3e3c2964fc98afa16145ec8fc7846208fc2878a1c9f8b16fc1b781a91f532f645e88fa1047a2e4c7d44fc3869e25ca7e0cf0f05a93efe4b9834f18bd3ef62ec8bde9f77096433386f50cba311c7dcc5170a993ea67d48ba69f6f06ac1894fb58b4a13542ef4fb3857a0b527d8c13f17ed3ebe63b842719013eb62df8fa11f5706a41b94fa9827e2d027d3c23107293e9633d86a30e0616d2050c1a701413e8e03b85c101d205ec0b14fa1853e0a4404d4f9f8a860db27cec2c306aa0cd27cdc5bf1f330a7c7cbc42f0aa53c8e0548f229d473a8c5a04f958546026c7c9c29f1f2316fc7c7c4350aa53e362df85529f1710bc05d4b938b7e06ac1828372972303a47a24b7b97262e445ba816916f52e460b7816b17212e4e5c98bd102da2df27c4c29f0b7e3dd47c3c0b70aa53dd62df8f749f0706ac7c14f858546026a7c1c30502613de615e8f789e8f09540528f470cc93e062e08ebd18713dfe37a865c8c1f1bd43074f7d8b823af45b04f7b9d7a30927abc059014a3d5c0944f7985aa074e0e983349eef1c343434f7586de0c7c1b94f73827e2fe22fdc1c50bf622f27b8c0b706e53dbe06680c916893db62df8a6f0a8629d27b5cf0f0b653da62518c3c9ecf16fc4e585431389184e383861281370db42ae809a9ecb00541fb4f63809602527b0c0411e953d66038805b1eb13d7e32d87070cc93d567aa865c9ebb016c6234f59838a311c2fdc5fb0cb53d4e30e87050c213d2e06980689e7701a4798c5c70b8a0104021818c8bff10ac2ff4f118c42029262bc1bf04c1311e0e2820a8bff01d42e08f3a8137026c2ff8b530cdb031c5f845ff80160db46238c1b0b0a15f412182370a5a315c2878519164d026e04d807506da3cf40058c1b0512016c33680b5032206ac0d48bd700de029431085ff0cba311c7a98c570a32082c0df81c504c230ca336c09b00ea002c60d836d1eb23c44619866d1e623d2a336c1c50512016c2e085bf01422f5c336820b1d7a313462984a31eb7150c589466d81422f5c79e828900b619742ff86210cda0292788c0750b7e0a5c12e826706de0dcc130831f003a3c4403482449eb301bc0388bd718663c7414b802704c13d2e79e828900b616fc05286210bfe19747a582f106e6311c14b8c33038a082c28c8c571ea7090c7a94f4b80b6082445e81bf18660a5c1304f3180ea3cc45f8409b86da3cf40058c1b0512016c7a58b811e6e01b46198f591eba3d6c04d80a49e63064c0ca8bd71e622ee27aec1c500da0a2430f85fb8bf6199412a4f599eb22e027adc06d032202947acc0c117e13cf62e084271e433af4626409b813602845eb866d833e314a050c0771e61026e5dc81a318a5002e2df829b0016064479e836e80170db4336809b0b8e170c2df800b07320dac1868c47177a1584790822f18dd002e7a58f37053616fc181822b06d60dcc1ba81ab01423d4c0058b7d16f204fc59c4f5397e22d4c286c13f1771002e03880c3001502862e080a1084e3af4286466d81363d2c79b8f5306d9198e03f82a70c261c1c336409b8136087c04d8663035608847908bbc8c5b1bd43164f578c5a)) (q (ReplayFast.packedGroup 6 0x14362a28bd7189206ac2868bf097af151405b80b50b7e2f5c79e855318b52f5e02f8fe30a8a30cc1418ff517ae0cbc604cbaf0322015c6044c158b7e400a12cc283065e005412c4545816e02d42df85530a8a301402b8ff500be15140058fe317be2fdc5d7816517da06442e0832f1d4a17645e984271813029430f87070cca095a2a2c05f016e02d42df8553001615141bb8fc31901151602f80b70b7e02d42a9800b0b86171c1ca8fe317be3fd460485451fda277a2a2cff500be3f8c5d7819100ae1512604cff500be3f8c5d7819100ae32042a2cf2f0b7e151453a4be38c3a0292451c377065e228a5efd00704fa30da02fc0b7016a16fc2a9805e97a30cbc50646018b82109475e8c7680bf017c0d58601174f2e9c144828b18412e9e6188287190118065d3805f03563fd40c880b5015e015c3008c3117c6320464e8f2900de029430e87050ca62f446218261037e072460a803303c12f467fa8be300de064402b8f29014a187c383866517730cbc0e282528c032e9c02f81ab1fea17043008c2918f62f7c5dc8c3d065e2f445edc42717a73af46464bd1977230f40e28ff517be01bc0c88057014a187c383866504b12ee67fa8bdf00de064405b80b5015e015c2e08261005606fc2038c8d084e2ece7d88f388c032e9c02f81ab0b8e17042df85c318ae0e545d98bd1177218045f58c21184a306c2ec8bd297ab0ddc52d46018c02170c2e381ab072a02d405785c10b7e06fc0e08f4104c230242ec8bed18722f4e1bb84a314b51806214819100ae01bc05286230dd61b5c31086f50cba170c2e381ab072a3ce410482f117aa17645e9860117f2128c7fb4bd58a2e10a40c880b7016a02bc63b8c370946098401583e108fa150c2724bd38bb218041bb8bd31fed180603784290b8216fc52d860117a7128c6264bd18b86171c02f81ab072a10a47fa8191016a02bc2df8bd317b62f445eb8bd50bb20ddc13087af037e18025d9c5c30b8e017c0d58c57072a10a47fa819100e22ecc5e98bdb17a22f5c0e283770c01315e0b28429174e017c0d58191016a02bc02b806f014a188431186f50dd6197436b8bb317723db45f58bf717f22fb42ec84a304c213940138c5708fa0bc409a4f6d88522e9c0c8805700de02945d98bb90c461bac36b861d0e0a184402f81ab016a3fe42ec8f6d094630e47f4900d170d3fe603780b5186e3fa48068b849edb064405b80a909c2139c2748f6d1fe7112461d4f6d9fea02d42e385c50b8216fc7f4818b036a21ea5dcc0b7016a02bc2e083ef080e00ac1308f80976710a45d3819100ae01bc052861f0e0e199402f81ab00de2eac6108f4104a92eae2df85d9065e289a5bcc5c116f22fda5d3c05f03563fd405a85c1018e032405f80cb17a22fdc6008bf116fa2ff47f485ff17da2de65fc832f0946284202fc05f1fea064405a80af00ae2e9c5d98bcb00de3db47f98bab176a09840158541179e0a247fc8f39019202fc5bc8bb89ff302dc7d8c51707b53ce679c820a9757017c5d9828117963fcc7b68ff5174e01bc0c880571756031c7a34f6d816a02bc0df81c504c22ed202fd00f00bd1a4e34980a480bf017c7d84be7816a154a300c28900ae032405286210dea197410585171ed9150605b80b51f19017e09f8c011fea2f4402f80b7016a16fc5fa83891ff2150404d405fa00204fc05b80b50b7e0dac178805f05123fe202fc05701ca40545fc84a3084a01bc0c880b700ba315c33086d90c4a18043188643014a04a40a98f6f00be11f40b38be703820f641cd8016a02b170475e5013839209d2807c349201d3fde2e085bf1fee0d2c1a78a14a02317042df897f14b60d544eb4f41816a02bc0df81c51e81403e0908ff503594036018816b00fd402e621825f1829402603880731f01401e14182791891401605b80b50b7e109c64e90038a56155a800c13f17d53ffe1458c4298af02d405788bd0412315c5f64ffd827e30027fdc4291e513d567aa820c9ff3154c6024ff78b8216fc4da834d12d91a4e31186eb0d253fd60a4816496f33fa45bc4ff38b82109475e8bc29fe316fc1488faa8cd31b643344f4983560c3a604cc09186601e47a44fef860a3eb27f6cfed17c5097e0e4825e9fdb0cbc62146a78dea1a9a7f5c1c904e13e0e0738f829fd301d4132825c9fcf0a4c2a94f539ea602927f2cc33065e3122795c5bf1e553f8e03c81ce9f1f0a541c1425f80f2098c12f4f638b0a16fc7c74be7818e02fc5f88be71ec62df27f0c32f04a53f7e22984cf094d3f762df8fdb83523f66148836e9faf01c41294fd583520c5a7e9cf1d01d2063a7e8c34d06f51a2638486889f9f1ae434b861a8c3319a436c86189f9b166c26986849ec701d406a826b1ec50a5637d869c839f073c14a82609f973f2449b8101101d3f2607f810510d13f1637586229f7b11443854fad8b7e0e241b54f898b3616ca777c70f0d9f1c2436746879dde1a1a37dc6fd0df53dd631280a4977f1b2c37287128d7b1c2435e45fb82760b5a2a3c2bd05ad05962df8f751f12151c05085fb18922efc5fb8165016a02dc09f8c5f16b2154c1218c810543158463f4165814217ec5df8bf7032a01646248fad0b82059401380291f7a30dc1508f9119023f1420e8427080e31da7e2c27900e20334052861f18be15843838c7f0cca08b412a81c51841) (ReplayFast.packedGroup 6 0x29430e87050c22194c2168c931932176450a832f1876405c12f82610062304400e8027037e077403f82d301fe059c08b8ba09fdb1c1c3574beb80f20a3405d440380f6100a5d7cfed07e5005612b806f00ae170480f8bb3175e31ec610819f1d7a31dc7f38ba7014a187c38386af002a0fca5d9c5c10842107c5e94baf833a407c12b806f00ae3f9c5d380a50c461bac36b8baf185230c42ec84e109d22faa5d7c5c11d7a01bc0ce8057014a187c38386af04ae16fc5d99025065e2854816819d00de095c30f87070c7a0cbc0ab80e100be2ebc817c48b0265409630f87070d5e095c03790251f212ece037819d00ae00561cd8015176540b61fb9028a057015c052861d0e0a183403280071e71407e12b806f00ae170420e901f18f6067c75e843518ee2e9c052861d0c3e1c1438386110cca1abc1f98009002a40ac12a8c36a0572df40418b84a03f107412b806f00ae17042df819d086a2e9c052861f0e0e1abc75e9027203e409419783f7142a40a62ec8c8ca04b10dc2e285c10b7e40942ec83f315763e045be8416a03f015c12b8435083a01bc0ce8ba7014a409c02f861f0e0e18f431186eb0dae40a431086f50cba0e6c009801502ae0cbc80f847d07ba145c105501f833a107405c80b3050a408c5e58c3d04c2122c80f50278c3e1c1c332806f1f22096481350298b8216fc6148c091861409e30f87070d5e107412b806f07e63c9a812c3f71919408e2ec84e497a310dc2e185c509ee095c2e08c9d180a3e442748bd0a0432e145be8c36a03f009c0994bf78b7e40120c9c1490b7e064c2fb8bf7061a0dca80ec5c1080f01ec203501b851e02ea80bcb8916fa30ea806cc4316fa2e3a7f3c5bf1fcd3dce2df8f72a0170a3c7c64ff98a9a2de602b8b78850b067403782849fdb015c00480649fd311f47ab4f918c421bd432e8c4300f2073c6188349174e017c02b900b051a07041308209004e0bc41798131179d3dce14e8552977309f41438c1a850b03941798f5684af170475e828504ae031c6004b7d851a3fa212bc285191a095c63d8b7d050a026c5d5c05f0b7e0a44806836e84af2df41428c9d084e01bc02b819d0516029430f87070cca2eac7f1825718792eae5be8285193a109c037819d00ae0a2c052861f0e0e19946148bab177230f25d5c28516fa3274213806f033a015c14580a5175615746294bab8c3a1c14308828500de0a347f48bab1715322e178837299030db46404bab8062020a142c5c11d7a128c1428fed0946322c61c8b7d1755322e5be828509460a34626855d19210a165be84a319223dcc61c82851ff6067c0378057191602940638bf899172df42518c911ee630e4142805f0b7e188437a865d175631dc1b982f11f22322c6124f7396fa128c6488ffb033e01bc7fc8f731f753fe606480bf189a3fa45c34fed9f4231da645c30d19153f860378fe09f77015c03c81cf04c2309401581bf05122eca7c8c05711792eae5d58c909ee702cc5be84a319223fec0cf806f00be015c2df81cf04c2309401381bf0512029431086f50cba0824178813106e63f0c1798c7696fb170475e8ff916fa01bc02b85bf1f2210bc7b98277053a0a646148c3d038a3eea7b9cf731f233fe4646806f00ae16fc64980cb083e3e4405c8277053a0a7c14c8c2918f630f40e2819d1fd940361c48c6a9ff33e442518b7d00de170475e8299053a09dc05c8057187230940e285bf1f753fb67dc8f389f6309c44514b938b8e01e412e8261017607247d84b7d97262df47f64f73885e3e325becb7d1ee60a7c7b64f73a01a128c5c98c8b9ee63f0a5c9c14f1ff2322c63d829f172631aa645c06f0b7e0cbc61e8079039e0a646458261185232340df8287202e40667cb8c92a02f015c2df80cb083e3ce428b84350aad3fe65be8f6d053e3fe2807c4330aa53fe62518ff9201b10cc7c64ff998ee0a7c7fc5005853e154a7fccb9318c52df6251814f00de16fc1978f6900f2073c14c8261037e322c7cb8b7c9f63035c13a4c8b80f20a64130802b0b8210cc2034b7d80ae16fc6458c25086a032c21082870aae2de628b8f388bff10bc286c5bf0532154a02fc1650a1a0324063805f17e217fc79a8bf48bff143406380bf16fa032c5fe85ff00be3f8c5f68b79180114362868164975f2f3c5d78c80981317645894baf81ca0cbc0ab450d80be3f8c5d78541016a02dc2a2836d050a143479a8c34975f150402f850d1f6230247fa8fe3175e064402b80a51ff23cd40d58bbc9ff3188c37586d70c3e1c1c357863d175e06442e08ff902aa054c0099005065e3af41fb8c76a00b187c38386af07e63e027fcc1910b823fe4801cfff20033af41fa8c769fff17047fec32f14213fe661b8bed187a310c2ec81b509c1189e31380a484af0cbc12b4fc39796128c5e14c15993a128c79345458a8a0a0c1428c15190115167f18c37182a15127a0c5451e8130266048fc31fdb3ff45e54fc3981217042518ebd17f204fc5e14c0980be30247d8c0b7016a17047c68ffb200a2f4a604c05f1fc63da40d58f6d05060cbc7fa8c089e4f17047934f6d8b8231ec75e84a318ed3da67b48f809e8330dc1428c80977b2fd409f8bbc9e53029430e87050c1a0192752c479093d094e19781570022094a62bc16b187a21ee2e085bf0bb2128c43d4bd7894613922a2c2831ffd))) (q (q (ReplayFast.packedGroup 6 0x275c1bb8c0087e7094c19782570b8216fc50a800909ba281c00a85c70b860fcc1ca828a87e716242458316802700540048013084a314a145cff72021094e00482531ff6327421385c117a50a1679e8c5a84a700240e78f81084a30f20e7c41d0a19002600a8253013616fc129829f0012073c7cb8bc7184d073e14581cf04f2017c2df8253053e0dcc178800900de015c45e86610db21894052819f2031073e145800904a60a7c7cd805f0b7e0dcc178836f06ea015c61d8079039e098461381bf04f63d42129c28b002a095c03780570b822eac1428fe317be029430f87070d5e400c1298009175601bc02b828b002a0a147f18bdf014a188c37586d704ae310c61b8bbd07e63cfc29283de87e7310c12b847d20462f42129c009175601bc02b828b002a0a147f18bdf014a187c38386650c7a151412983f318f1094e12b806f04a515167f18c3b07e710bc7b9428580122eac12b806f00ae17045bc8ba7014a187c31087070dea1abc32e828507e631e46108ebd18ee311c1fb8517073a3a7c63a43f384ae3ffa142c009175601bc02b8b79174e029430f87070d5e095c2e0828518f2308475e8c770a8a3a7c63a839d07e51516052861f0e0e1abc28b8f651e710a160048bab00de015c5bc8ba7014a188c37586d7002a095c02f82851862305c613842d18522e4c2ec8baf09c10a165d5806f00ae2de45d3828b04ae17042df8bb30a8a187405c85171eb60a141ef4bb396f20a2c00a82570b8e17042df85c318862f442ec839517aa2fb230ec0a50c3a1c143358c1105e23fdc153454580f20a2c2a2826096f32eac00a806f0b7e10d45bc900717662ff46104bb380de015c052861f0e0e199431e825704a52de621a8b790a1a30da5bccbab086a0a2c13e850d1f02305c0378057014a187c38386af086a095c2df854d1eca2de22a2c1bf1e690a2e00a828b01360a2c00480151f363142145c009002a31440378057189206742a28c5b0516029431186eb0dae10b46248c5b033a095c02f8c530326176461984e117262ebe27387db81563a6a2a2c009002a314421782570b8214342a240099766002212cc32f05e625b2009c5c11e41002600a80130136004c5d782591756004c5d787db175e158c0098ba700de015c052861d0e0a18346208f271862002403283e519120e841ec828588fa122c1428bce801301bc02b80a50c3e1c1c357825700120fca620cbaf0026310412ccfe31e821f6c0ce806f00ae029430f87070d5e19947f1801304ae2f447aa825898832eac0098baf174e1f6c00980b90166310413081bf1e6a158c6184f3580de015c05286210dea197412b8f2f04120bc47fb4c4180de015c052861f0e0e1abc332801304ae158c12ccf2704b2310a5d7c015002617046248c5b1d7a3134629819d00de015c14580a50c461bac36b861f0e0e1abc30e87050c1a095c2ec84e108722eba009cf9300262f1e21a8f7280272eac79a843500de16fc0098c210a1a09ec5fe8c36802701bc02b8f3504fa029430f87070d5e18f421a82570b8216fc2a68bc7065e055c009801116f20fcc7bd4bc78b7e10d42a6855305322f1c29083e918813cd600a806f0b7e31240ce84350a1a3dcc6198c1b17722ff60e28ff8978f01bc2df8c171f7240aa3edc563190115167f28a10832731248008c5a802b095c02f85c1002a0a3c0c9841d17663e347fd8faf1925064e0c98015051e095c02f85c10b7e15141b9830d178e3ebc3ed4bc7885a1f6e5fe813f178d15160c98015051e3f8c12b805f177a3e347dd8f350a8a1f6a7ddcc7901ba3eec05d45458b820cbc80087890a891f6e2e085bf188630dc61d85d901ba1f6c05d4bbd977a3fcc5ed8bd1200317042df832f0bb228527f9c435085a32625dec42d1875151605d80dd1931064e00a828f00be15140ce81928a8b151400a805f0b7e0a3c5de4545802a151463d8f359fc6095c5e8c5c11fe5151603780571e6a00541478545014a187c38386af04ae170480590010c461bac36b80151fc6095c2e085bf17a2176450a84e1065e13a45f6500b9e6a402c00a4f35802a0a3c02f85bf203e2ef61b98f35061a2ef280fcbab002a3f8c21a8f4104ae01bc02b85c1014a187c38386af200200547f184351e8201bc02b80a504ae17048138f551fe73ff461e4f558b8216fc6044bab833a067c63d4015802a095c7aa8bab0522017c2df836f071217046338faf81ba1f5405d4f5597560054148805f0b7e0dbc1c4842d18cd2eae00a8bf5086e17142e184f71eaa2eaa5fac05f0b7e0a441b7838917e93d5612b85c109d22c02608cf550149077614088bc802b17040ee8015083a3f9c75e8fae802b077463d801503ba31e406e8c2104ae01bc02f8057033e30447f38ba7014a187c38386651f7602ec1468c37038a09527ddc5c10fa9304600a81dd17b710b463c41dd83ba17046088ffb17b63272608c41d1fcd07760ce806f00ae00540ee8fe7174e029431186eb0dae095c2e08c111ffa170475e819d00de017c5f58ff31f020a347dd4beb992630f406e8bea9fe7067412b805f0b8216fc2ec87db09c2139c80f80bb051a3fca80fc1490b8e171406e80d5202e2ff40c58f9182d621ea608c19d00de015c052861f0e0e1abc33282571f223c9c12cc25907e507760ce801504ae01bc02b85c10b7e02cc05c8435174e) (ReplayFast.packedGroup 6 0xc4c0d5836f03260abc79b419384ba004c0b282910b8216142df8241032614b41b6828b09462c4c198c54316190a2e6148c3d19360a0428c8f5884bf1a5c358425d84b201fe00980731fde17dc12e807f047a059412e801307120a8c1a480090b822d147518b4f14ae2844198837b0d361c2433a831b0bf6251a03fc25f16fa08f40048b41168a3a8c5a48b3901ca00e40b580c100fe054c30887050c7509760098fef001208f459f425980122d5a009cff50025064e2df8192802700240098259168208ac5ec42598026002412c80131fc6171c12e828b0a1a08ac110826d18c60cbc2e08c6b094622a2286c28b065e09740098fe300120a84286821f16ad14362e385c104da22a2150c0091d450a2e0098fe300122d3c1158c3484bb004c1138009044a2d5a12ccb590456317a00ac0791d19004e0b28015002631dc12c8c7b0946317c0048b590afa161411b825d050a144c2ff85c70b8209b44674285808e3a5a12ecc79189200245ac856b1f3d09660048b5904b2090c62f425999020a8462440a58532155a009c5c30b8e00541ca8013014a31345fc8377191a00245b08c910b8e17142e085bf0bb2296c4f1814d10963cc4105cf4b0315029600a80130416170c2e38015072a004c0528f61001217042df8b71168a3a8c5b483770bb2296a052c5c30b8e0e542e285bf031609641bb80a504ba016c3d685d9185109662e385c5031609642e183950b12301460084a310f614341458b7b062e010c073831b022d02961bb825d084e02945c5816b108d09762e08c9d171e128c0b5883e84b300245b88b450c022da2105c5c30b8e0e5460d8bf1050a316c02d80a518a5073e02d820a814b2ee40ce806f0b8216fc25185d914b606ec0dc84e1014a3f1436b401384b200545dc819d00de004c6128c4d17f2016c1bb80cd039e3cba009c01504b20a642df8f870b8e01e414c825d04c2072413a81cf0b86171c1ca8bb9033a01bc2a2861d01a6004a30ec009169a2d147b7805b06ee3cba2a2c0090b8a17042df85c316a62fc462980d3094602ec21784f718a213a45298a0d069a2c121f9c0b717cd096600a825900122d842e385c3072a2fe41f980d3008200240348b6087e730e462685c71f6109661f982588a83188c05243f38b86171c00a839507e615040208e968a83171c2e282710316150419785450c3a128c4518c008c3b170445445458b822fc45c08c5302d6128c41745418b8230cc5bf8bed187a05ac1bb84a3107d0fce00485c1169e2d4c5a28ea3065e0fca286c5c70b12170c18783910515096612c8f610b86171c00a83950b8a105c0c585c10a1a0cbc2a284a313e514362e185c509ee30cc5f68c3d18760ddc2748a3684b300245a7832f0a1900560b28259002a00245b0823d18c500562a08015015202d405786211e76189400e804104c21872312c0a900d118762e08625065e19745e89001105e1874602465d894630045c5816b106518966218b7f18ae2fb2310c0090b8e17145b88ea316d22d148008b4f16fa062c300cf91167115062a080148a8b2e2c600816b105514362e185c509ee00242e08ea316d22d945a284e9141909660048600802b3ea4312801500f20a34004825916b2320406c80bb04822f6c2af8c7e84b301bc312801500f20a345be825f0b12067431e82590a1a0c5c2a282410b8a105c310865d1ece0bcc613855f1859197661882f30cb915162c285448cbb170460a899484b3002412c8b608c7b037421680ba8a1b005403c828d0a1a098212cc00916e2109c5a6805b04b1189600a8435051a3e32310c5c5082e17042df8fc313e62aec1aa89948a1b009c2c4850c84b300245a68b6516922ce41438039018a095e7a98082802b002412b801502ca09643008589062e16fc1978621184a2f0c64882f3205225da310c32f0b120c5c2e08a110c42128c7e182f31851188619789728c0318045ac461f902a0d3c4134259802a05942c48257062e30dc60b8bb518860bcc12c4545848214b212cc5c10b7e30f47b485d9136900560b282570a8a10d400a82930b8a170412c80d9017601d420b861f1eda1eea30fc32f0f21180611e8c5e84b3162418b80090b822d3459f8b591d4609622a2c2930b120c5c0048b4f186e305c5da80d905e610d43bc80ba84af095c0b286010916151230ec16b171d143628681308c0300242e08b59065e3a8c50845458b1204dc286c23d061d095e0048b4f047a30d2129c4a318d5064e7b1854e817f3f747f8838906250026004816480bf03540c74015885e3f9a004c009018e03245f880150012031c5fa40158012032412b80150a1a017c0c98c5280bf017c12b8009019202fc065801504a602f42e08545170a01d421680bb055223422a2c5c104ae3ff4286c009019219b400480bf2042002405f80cb002a403402f82570b8216fc2868c0917d5143612b8009019202fc0658015085a094e6288c791932405c8008c92802b00542178fe70012032433640158012032c05f80c9017a017c6288b89052601d4009c4350175002600a80130136004c004841d17ed004e12b85c104a63ff400943f386ee275a009c00900263fec63d40138012004c14e85bf083a154a009c0090026180463d401387e6170412b8253065e004c02f8c290a1a25b41798bcb091604da286c32f04ae17042c4830f063e)) (q (ReplayFast.packedGroup 6 0x14bc2874d5388a211a23b0c07b00ee12f46a9472b8e56040407f87608e571c6c082872a9ddf16b47724edd8cf219847854ec588a204146e7c4691b4b0b5c6aac6750d8522f603a8021003201dc45e81849aa7115c25b4d4580ea01e41394d21846209c23d8c7b105e635146d2816f1a4134a62f685e49a470d0469447b180ea01dc6e78d5302de348a3bec07500f201dc6928dd102de35523b6c7b10efa0d343b647b186960d543d84ebf80f601dc759c45d09713a8e15782709a5307c41394c9b80ea01dc64d8d289a6716847514c9b9936359c0b68d329bab3b743884d299a523752756c5a105863a8e17d85b50c121c0a5f6c59917d93a7e22484169d3701ec03b8e8d88ba12da6acc021015e04c2696c16f02d234b2350c6a10e2130b619e8c2c9a5335640b78d28993705a40b58d129933134c3c44575809a02620ebc56f0aea11fa0eac1d503ae1642648c401080e323625f8c1a834b0a1c0d28f109913168c2ee4b89886a0f7a131c26317113206022806898ff2ebc73e4c7b9dde129a17ec4350bc10bde17b857305f931e61d685e10a4e0f6a63bc4a307ed31d6027811c8c33020430c8fd698c714ac10d4c5b8bde175262bc29106d1314e03c82970175314607a8f1a989b14042c84c4985660cf404582708273069c0778138982b10c460a4c47858e0d0c1744c43891a0f22620c0d5013130f676a869c98771334049818e98730a441b94c379d02176a61acfb5186713b4618c66d0e2530b61578398985307c41734c278be21752612c4c30ba930862cd8fbc98371174259411f81d2057a08dc11f0036046a60bc6490dbd30561d483da982317042ea43cf812609d21e3c3c7003e0f3a604c0d7013130162c685129803134c27644ad89b212b25fec45708f50cde1a6833697f307fc1764bf7877e11ea5fac33b03f20bba5f8c2bb069e0bea5f6c33b0ba92fae16382ea97cf0efc2894be38d163b542a34bdf8d7e1a2a5edc6df09d52f5627f802c8953134c2544bd380de01cc5be845117a33be43684bcf837613c25e5cbbd05ad2f1e088847a978713fc27e802c977b15cc2da4bb988d203ec0c74bb588ae12c25d9c5950ba92ebe14a837c9757044c1764ba7853e15425c9c10702ed2e3e7bb864697170af419c4b898392096a5c2c06f00da06dc0ba4b818df616d25bec45109552dee14b8faa96f3174c2094b7187420f625b6c32f06b12da6201840707463a9a314c6290c212d961f3806496c3131c0c740418082025a5aec293085e15425acc45d09612d5e0d380ef02bd2d4e05680ab0aa52d3e07a815e969b069c0984b4988ba12ec2584b4582be058407b84b09577122c09a8abb1d292d062938590967f14142c84b3989961752582c291056d2aee1808a15875a0eac2c849f386860b9a32cc659039d22f608e84cb031522a6245813491470b1c173487b88421a52415c3a109163a523ddc1ab01751eb62f585e487130e241b4479189921752333c1c304aa199c0f0470d8232047c07582e68e13014c1e44707826600a41ec4705857a0cca37ec2d51e1a1a6c1bd4443885a110a1c5c38b0ba91bd61d083c88de700ac1e546f1853e1552376c02704091bae0e682048dd310d474e46e58b32164c19646e386d61b6e1b4829f0bc11b66359843a8daf0e841e646af80e2070c35746cb8d1e0df2364c3a7074a1642360c19f0d291ae62f585e08ccf195c33346b18cda13aa331c27b018600e43314253834a094a357c2791e65198e036866284af01b412b46ad80b63ce2352c05b18211a8e1d48eb280cb015c032415180de0542104c05b0411020e036808284ab01c412a415380de054a0abc06f02ad05560378154841f016c107420d80b60832094c05902510fd603983f4810301b404043f780e60fda350c6fd0de51a5e37e86c88d031bf434046358dfa18d2324c7090c91005e37a80168caf1bd432b46958e0a2f8a349c7050d591a3e35186a08cf71a8c34746758d4619ea327c6a30c9d18e635186388cdb1b9437146658dca1b2a330c6e50d811936372864c8cbb1bb4374457b8e1a15ea1cfc70d073d195634b86da8ca31a5c35c463b8dd61b5a318c6eb0ca117e638385f88bfb1c1c32a457b8de215ea1cfc6a5073d005e2fe80168bf317e400b41dd80b60772312c5931d89188e0278ebe813301d404c450f8b2a143a175c59905d50bb62cc82ec880301ec200440580f61012130c07904c1096e03c825a8bcf16fc2f345e18b7e17822f2c5bf0bc912ce2e084b2896b170425a44b78b8212da258c5c10961025e03a8096812b01d404a45158b2a1452288c5950a21144e2ca851288f7165c23d42e98b320ba2177c59905dd0b9e2cc82e68b7b164c2de415f80ee057a0b1c07702c512e62e084b880ff0fbc03f462180123df230ec3a91d5918060048b688bff00245b245fb80122d822fbc00916b915160048b528a1b00245a744d780122d321cbc00916910e3e0048b4486db002459f433180122d020c3c00916d906160c385d303090a2e1a0826c84bb09f40668377054d094e0c98f570252136c31880bf06b1064e26c84d70d260d6205fc6d90d2902861cb85cd071d01fe009858900fe028405f407f80260a442df807f06e602dc7d685c10b0a064c58982590482154c296833106d9064e0b2801300fe3eb4129407f80260a442c485bf00fe) (ReplayFast.packedGroup 6 0x44160299103809e11ea764cec91f111bf61a786fc9e2f133478b510180a60f3287fc105214143f66d2846ca1f713542ed50e586420c3a5eac5150a1e0f0c5ea4e7da1ca39f287cc07d02f143de6d28fc2a1eb1b0c31c8142a1e70c8c2de4faf85760b521d7c3af1f5d43c608390a0a1df012c04b50ed854609b2850c571214142761a7909c87630ec428250eb88561002874c3a908621002365c6cb0e29439e0fa826ca1cb0aec7e050e3971e417a870c10717a5437e2df8590a1bb10ac22450db855e01a4124508b867a422a86cc5b70df23c342a382d7057625ca806d00d0b69435e085802c9e1f3c3c2db50d5880e10ac20d506180f600b408b9060a1a706d442150d189aa2b9a867c1b3217d433626483c1178d2e06345859b1701432e19e8c26a19303a408b50c7887213c2862c1b721870d2c63f50c18bd2179285fc34f18fd09961338265048942f6013802904c202e420350a7816a02dc85350bb83520dba85cc6cf17b542de014801f02392ee65dc85b69f7b166c7de50b584320c3a62dc59318b542ce22f802c9f1f3e3c2da4fbd820a3ef2858c5a7069e1772857c0fb02920632856c3b1080d2ee626686f90d7a2ee2855c5ed0bc142a62a38f0f1f11429e130802b080d429629a85b0a147150c2988e868d0b1a1449150a18b6a427e37c8f039e1a1af4781509d8c0a3b9a83cc53d20f1426e29b9030a133168c2a185daa12f150c53750959b22158c6c550938a862b7a806d00d0df142462308590a11f3b7c36e508d82023ef2385c44f0e15181e303846c984f164c613444b89e2112c2db4c3589aa0d340db8c34a1170abc13a50898d961b0a843c5390a1d1c2e2cf870aa10b014c20d5017a02e39f2841c3c321030804289507f9b0e36442ec8d8c9913150c644507d83ea144a83dc34d1ef141e60fa8514a0ef07d428750759b1635942748d8ca04b40942365073836e05ca60bc1b709e2305c0b95071815602a4130802702bd41be0f98274a0db0ac413a4f039e0611a27c9c4c71f25001613e8004a0d710cc648451b8b46146a0d2c05b03492db61418b6ca0d300e40414fbb833e3eea75ac5971d6940ee0628080895b114c25643f7883e0fda01bc0372075400e26690028c3303bc30c4c63853a318a833c34f1de52d360778b4c97eb0c945fa4bdd80de17040398ebd17b941962e081630052058405b84070352004a7b2c3411ec9418e201840108ae41861d1847aa0bf01bc0388b8aa0bb3b5c16b505b8b1e0c4a82cc34b036e359a2d4c5a90b3e16945994b298a6614d45944aa38a862a9254fcaa30a622a7a020c0d30081415e0218ea8a0ab115c2595053818a108c12b50518b221b24827c503005932862cd8ca10bb541361d08e9487ef0e741fb504b8a4205421dbc03f07c60eda7e2c3411f8941260d583708a9f071c10d454d8a9a02e42a75047808e01a2822c4cd031d185630a86578cae0782821c4c908f5119e2288466a06708fc81950418b2a373a69dc06d00e634ea81fc66d09e140f61c184f10cda1a7a24ac53d092940ce118850e89e713cc819503b82de030404050398b1611ea81bc49f093a40d6264845508f540ce27a85d4a06313ec763502d827e341a814c1c10411146e2a1851aa04f150c1a78c88a04b1b0c33a82daa04707143564f5d85023d72810c03904ad407e2d08f6b1dcd406603f85fa9f4b3e942a350178df23c347734d4d9a9a04fc6b6501189f6143a7eec5991fb9403678682da9b7336e409f8dfca01715e42b9847e97ef11542648bf6a00f166c2ed50038126106a776c1c11dd93ce679c85b6a00318142a34fff86423d9a37ec2bb0df93ff61a483169ff704ec6584dab9b5604fc0a08d4a9b57359409e8daa9997083c3178128996732cc09d8ca8996b04fc7004cab996a332c09d8caa9ff3339c6de813d1b193fde194811c986f30dc36e4ff58bbe1ac635887129fe70dec7f7c68f0e2930ee1a28c3a9fcf3c3416b4fe5827e05046a64fe19daa1b827eec3431d1d3f5e26085d49f8b07fc602cc0505cd3f0e0828f0a9ddb09ec35646699dda0df230cc1a7205d185e75783da82a310d41ed4005865e185c0a880050022186230bc6430c8219a430b8fe1000e02027ddc4a302ad186613c86189f73066c07281289f6301640d18f749f5f0ec42c84fad82f6047a7d5c4bf07f22d627d4c1bb1f3f2ebc2db4f9b8176035c7c9c34503162d840748f1a9f2310fc27b4f8d88660ec4200480b901603fc08288649017202c08089329f0f129c366c6cd02e93ad622a85909b9f17cc75a45718ae215cc6e74f81898e13da694c35f1a513df622e8c1509613dee1958f669ee70b2c08682ec9edb0d1404982709ed30d3c1be4f678be216f27b1cf630e9d3d9603a807903fe09ca7b1c07500f20abc7adc1f104dd3d660f882ee8cb319640324f5580ea3aaa7a8c1011e153d2e19d82e69e8301ec03b84c109693cfe0938dbc9d3f02cc053807b00ea3a7a79ec4cd082d355e6b28d5702d6344279dc4bb1a5d3ce637c8f0d0a8d3cd60828c9b9f4a0b5a3d8c77d19360cbc3d84f3383ea09ba798c2bb01fe0b5a76dc33f00ea01dc76d4f2f86aa3a1a3d8c07500ee1ec464d4f278df23c347d94d2f80f601dc25a477d80f21df4697816b02da3582697c77d00ea01e468681691a5d3c8605880af00f616fc1b980129df3)))) (q (q (q (ReplayFast.packedGroup 6 0x169c6ea8ef29e53015c7944d49828204fc6a45269a4b21a6a82ac4bd20a9499e2f6833f0b2e2ce276ecedd0a8d49961a485e4a4c716946ea8fb4a4c33b5c0b9525f9fde474292ec34b24a5496e2d7849ca4b31a249294fdf829a3f7a92bc1071dcd495615d921aa4a70af419a447f889e11fa928c1491f39493e2608c26a49b150c72b524b82760df2666c13d027633322bdc2bd0af5492625e85d485f30b0c1a582f8a48f40e4289524583aa09825b6c19d16d9468e04991a2a2cb0d0c8b252438be63e02834c0c320d126ae2f489aaa48312ec60d51998982466291fcebd00253e6e2638f9a84a7016412942ab85660aac05d523d898613da91ac5eb245312ec27b4da59f860af46d2443d8bd610f491484f6a45b06cc90b49ab8bc20a7c2f2443d9356265c21e85eb245a178414f8551113e26fc29d923183ea4042916d0c1135727244cb898f0a6a48b44d592350df23c3426285eb0b7e48c444f8341068a23e44108973247703fc2a3522d932e263c26285eb0b7e1de43d686b9091a0a7c24889a322fe27240d48535183616dc4d986f908a21af42348105245948e60218068a46f07c413a52358b3e16c2614c341185148ce2a585e296bb2d742f152318baa16544df522f820e151a916c8f90b32227c915c3410ba948a62628996a44f159c1c152259e2a488e76b8546a4432ebc2d9521f8bd616fc2ea521d857a486e07f8c9aa4330fe4258521788a204042348ee31e2948561b18361017530f661e91d0a42709d413982ab04c1484603b80750315483e03a807b0831483603b807b096d482e60a8e99082548260968312a40f0c4410f8316a40b46ec8484789865e128c3c45203877e3b1a900c63f0c5a3ee28ffc4fb23fb086489851fb89fa0ef47634005818600121e4c5150a1e13f41e44caf828204ec65751f98b1a0c428fbc33f16c136f61e28dbca3eb13fc0f6850ea3e7063c0c580e918e9474e028811ca0a70b3c78d4af9a3a629da01dc03b20a516a62d48af89d27080c74951eb8686063c0c5810923d53fee6d58cc31ff6329a7cacf950a8947c61df841aa3df0ef48f6c45908f547ae03b802ca3d317340c751d980f647628f3c5c12376478a8f2c34b11f546660ad9198a3c711742c84fd38baa3f4c0c544478152111a8f0c1a70265477e0298ec6a07700ec81d51dd83523c6a8edc18b031e01dc7a280e91722014400991d9874600b2202c40509fa0e8c28951d7852e09827a2c02b004e170478d8f45016e407680e8012a3ab11ec246858f08b639ec0e3860586260c3c0d5813285ab181416a4e9386863a4a5f8c5a717e1474e514834b139947461a6837c9d5f119426091a1096610040ad8eaea39b05642594e939d2646fc8e651b9a37616428d5d1ab2371473e147852ca39b04241744965869a25928e5c3a1237d472618991c781e616428e2c0ab01520dba8e1c50f0b1a13f427f82ed2383042401651bf85920b2c0164dbd86860ef46de51bb859a46ea2abc0ab015a155a8dec45d234146ee167802c9d0b166c7424dbd822646da65acce7196a36f28dcc9e106aa261a52dca51099e296a8dbcf7305da0b2401651b582260bba8d9c461059e16428d8c45309b23c2279ec0931e7946be1a6834f12d546b64e9835512f546ae1a7834d12e946a652c84d314c5316e2638c5aa34f03ac0768590a34b0b3c18751a3899a10628d0c4c109613e2615e82bb12dd3c9e7938f88a33f03a40c5519d869a32228cdc08703153e4e05d80871f25466623284b295f3167457c5197868a024c0fa8272a32b118c20051878042461a8c9c0ab01520dc28c8c3a107b9463e1268c81048d3ff62d28ffca31b17cc5f6518ba2f20b9a8c4c34f06f5461e00c811d228546161118312a3070c9c1c951819fde177263dc5a509b2114c63d85daa2ff10fc21e80baa2fb1644827c501209d3ff63628e8108a6136424085df02423ff28bdc3b908f52efe5df8480a2f3079c0fb802ca2ef117c62646938d261842822c08f208945d615d810505ad30ce61985de8ddb013c3765129865644a261bcc3709d945ce7788c3d987a0b5a8b8cf0d0c6545be00e8027023936960828da4a2db0aec7624e859d0a16d28b5c2990bda178a8b4c0f30269111e05b8446a2cf117c2c85165821e080c176516389aa42628b0c34921810636026818c9ef714f47bd50f7820a43da8afc45d226145760828d52a2b706ec1c15159803a00ac1e45157808e09228aac59509f616428a9c3bb0a254546266801f011e0f0c86a514f880e105a8a6c1330629452e27f81e90a25452621991209f4f3e9c1c951478a6a24828a2c5351245450e03b80750319076627f81d8a1ab435420c514181ae112289fc3bf227b0e8c200513b8b36326a89cc21f0b7942e626790b91ce944de26a86b1200d44d610c84fb0a7214b2782c44d0af23c127f9cff30bb944ce27f84fb0c2d44c6296912f886a0f62896c4d519413c16782847aa25714ec2de51298a763d9a5dcc4511771449e26a8f18a24b0e8c202512389a64262890c5e90bc1447e29a8aa0a23b3c3c16d511b9e62227a88cc1b502e5434626990d0a22f0d3c7da509d81fe06cc84e51158a061642888c4c92221444e034824ea223023c1e0841aa21f0aec64d510d89b22baa82ec2bb01fe41740bb510b89fe07a42875109819a3bb2883c4bd08ae) (ReplayFast.packedGroup 6 0x18347a78f5d1a1a3af422e9244813b02dc0548d1b084a345c04e83e710fe345204ec09d1a36028c30684251a2e0ea4032802f006a345430e84091886111a051cf4f01464c1c68593090a2e3d740e78d0d037e02d413053099a36109460a8d16a60f341c983813f0006340c68f8d11045a089468e8d0f0ad63464295848b25414bc60668d0690574bc468e40039a0e02dc2fe80031a3a04fc68183ab9a2216ec2458b7107b2127424d83ab098611ea001d3011a164bec14481911a0e031c4158002a6034c04688482b87ce0fa468a882b1a314c1e1078ca2a60b40b465153039a1e08946885301844a158468752ff9a264bf60d592fb9a0e332e09f8d02841f08ac688400f83420164179800d1e223d5c7bf8011041d0036006800f199518be107862f1f714be668f85fd8852346a0f0c5fd03c1471e07891c6a5ef346497ac4211a354bce01992eea5e3090468752ef81960192811cd0f1e4308f46884d57860e344228cc0712045000e28c80031e41196611b8d108007000c007865884bb090c68841bd97c6494a0cbc25d06ee065c0de4087868a021c0c7416f82de355a972c9c314da0d2c51052b7a56e260c1aa89daa56f0d3c1a68970a463121c2c84af9a3562be28f5c98106aa2762449ca471092041c48c47f1a3760c423f7c8930fe204143f7489381fe040444951cd898247328a1c4cd082544ce6dc8ce09fef173c2e485930b2e13dc24f4f21851240aa746c1a901f135be02692b69ad74b742c84d61820a04044094bd188a22f44252496f869a0d3c4b74d5181b648e24b2c34f12c929464d28a0506962922505ca0b135a0d2c5284d4d837630f2691c01d00560f32652c1b71e291ec608987b08e471f8c391874e8f6b086412647238e4614bc652853124621ed2652c5350e451ec61a184cb22851e6e0fc90868f1b1144080846880f301d403c8d228f1313241df920e8eb3131c90f411d8ec201d401280210032008c08c811d098247aa39ac07b00ea105a391c7eb004a008400c80230c2e14bc39187330b7a1c8c00c80b3004a0f6403a8077030a00842478ff68e67172c2e692108e4702cc01283d9091e44a4059802507b214bc391832304321e3424583148e4744a49788733015e00840988019014e01a4059852f08921c8c194824f03e21d3a391c0190042046405380690e561cd46a683e90f361d64391856b0f611cd6652856b19511cce89480b1015e0da497891290032008408c852f014e01a43c4872b015e04c479080b3004a0f642c9802305a21ccc11284870b2244cc39a477d80ea01e42e682728e671ccc05980b100f601dc31285bd0aa6172c746877d20fe22123c4c0b1014e0ca42de85cd25de4b923bec07b00ee359c6b78d510f1235aa399c0790efa358439081bb0e654bc605980250fd612441ec52ef83e20ada976cdfb027e36da61ec2bd18794bae05880af06d11ec60d980ff1ac51e3605880af0c4a0dba3bac0b1014e0ada39ac07500ee06143ba87350f621e32974c41511814b9e23c83cca5cb02c4053807500f2093c13982b69d4701d403c874f067a3a8a971c58d061d4b867bb9252a5bf305474c8416a5bb00ac01482d0a07313241df903917cd4b6e23184b0a0270d14049815b02b200b496d90131ed94b6e90c82aaa1030f1484052d984e64b5e06a8096a5ab13fc0f68be6a5a70d040f8826ca3030d348c091d081fb0b0407e82d6a5a30d3493491d0a58b0f9496252cf8b2a164c10c853ea59b164c2cb849aa597032c0648c4ea593406c2964f6b8b423dac7d7529b881a035c94d52c781a20a9a962cc852587014c95b4c59851209ec62c52c183824afe13d81cea57b08e45aa52bb84360912910c5a124414ae602386d6a56f16542cb86d6a56b21ac08288109c8f38ac6df82f31c8d43b61a58e7906f609448764b398b2e0d1459c52b3a34e00b2958c0fb1e711bce00e86f2a40b481401652af8b763a92924c5970b8249225dfc5a5177e177a693c5d304e119c680e83a3002505be0b786711a4d4ab607480ed09654aae265847aa5530c6c451416f82de349a953c59905d2171c2c852a58bca1532951c29904c14a8621683de9baf08641234d358bda48542f24d2b9a5605b40b48d349a5734ac0b78dd69ab7356c0b58d689a4f34c40b48d268ce305b46e9461580721854834463186760b8c1cc41bd837a18c4338529fa34e045a0a9c0e502a54a7619f818aa27b102489e529b8856111291ec48d209a48f26a7c13f1a9d4a668328330a52f0a1c34a5295815202dc222513d885644f291ec5f324794a4e0af929180364a426a4c2c3066932be6a48caf19493496038806f1a491abe6878d090d5e3432948c02907954a3e015802905a21b22946c5170382073a43fc4090889211643f81bb10894a2e27d85370a1d478607791e0a513010c08e5287826e04d40549285803601a2941c43107520f8241ec1bb036a20f2442c88514ca06d44254885837606cc442508789f6421a940cf61048949fe25d84b2a4fb039c09a527b835604da93cced71e2949de25e8c1aa4eb014c1025273865207e493982e70b9a16f2939c58d0a1d311e0898c468d431a842ef4f2f8a8614c4797527189ba1502935c33b24d549be19d81f924d549b6894832b0a7a3ffc73b824686330c64783526b8632228a8b0c05323b13bce8b0837c9bab)) (q (ReplayFast.packedGroup 6 0x1b6c2f24bf9884a31da5e3c18b009206225d5c0ed21652dd65e181ff0a252dce1a081ff236d025e0248096965303fc0a191711dcd2c3e50a83dc92fb46bc4be49cda3562732586c4d3186d2bfe276908f09492a7e5948a9e936b337471e83e51c7514465e1851090ff0d2c0d9922090f73ebc77590b090570d048df82ec8fab0f04821465f8b96106a18cc33b24d6013c18c463b8cbe167457f863b0b4226bc89a8afc8e0f06cc7cf46af868a062232fc65f0c761ae232fc63b0b362c2c2cd85a1136a167489a8b0e8c7718ec32f46a786822fe232fc59b162519661a081f1255118ee32c863b1602197c352c4c5156d197e2f585490a9616843ea89b30f5a34a41b3834914ae3e7c0d984f710ee3e6c46846598b3a2c3231dc5351525189e014801f022d17f6080810510111466272886101fe24ba272c101020a201a271cdbb1b1604f467244318be60cfc1c9441d89c6115c25e90b500ee139419f815b083a10c428c8eb5093914665e18507178d13965ab831089c70c440d38ece886314fc20ec5f11ffe4394114839087eb041c789846c87c3170425f83b78b3248aa1d5c5bf1f420dba1c4c343175507f60fe811505d90bce20984190533035c04a41838ba63d2c17780eb0092060c04b84c9023109de0fa908684c7046c7fd425d881e4492070c0cd01c1083e19f8394841b172c8f44209835206120dfc40d1812007c87540cf819e21ea0d2c33b0631067e02691d8813f13a4271400d806a0f9497740038006340c04f930480070034001902e81df139c24e40e184fe3c4204fd023013e038468f409f84ba3474391809f1a32036c001842d01764bc41518d0705320a7c68983770cb21aba070c25d0ac2347204fc25d0ad63472032c3a12095004606e8010801b03840068d0b0a56149468f93011a3900be1b490ab06e500360778d03005e03bc681800d05e6344c04f80e10a2e067c0d282f10006344403283891a1d019604f92f1033e038428b85191a1a03bc681800d05e6344c03281a585220a5c6878d0d25e214620cfc19f194600340778d03034a344c179820f1a1506960cf8ca3083a008400181a501760a7c97c41a581b64bda070c02907b603bc681801b015a01a4982400d81de340c04f80e10052003420e8431085a346c68b8d19034601cc0d28f5708fa0f740068d1b01de340c20e81a3085a34640d2809f0862345c03980591eea180c21a8d1f0a2e157c68e8525041a342a006c01b001a34640cf8e971945067e07792fa801b346c0d2802907b6145c1ec846108fa03bc681809f01c22dd45b981a308423d5c037800d1a0a342c07a81e081e70bcc10440ef81de02e4001848b0e0d03be0cf8d1704ee03bc0798029088d067e13b802907b206fc2eb83ab1a3e109c010800304ee02ec05e82631a16016c0778d0500de027c23e8d1b033e128c2a0863b09c906fe00181bf1a260edc0968372876f0eac68f84270042000c13b80bb017a06fc68982631a1603bc682809f00520f8428b8d1b00de067c64586a4875700840018277017602f41318d0b01de3414079809f0052009c68d819f088e345c21282611a1a146428b855084ef098c68583ab083a016c0778d0500de027c2188d1b1a2e067c251862704be09da1d5c1a5075509de20e83f4837f03bc68280e1004e09dc1db86410bfa10cc0df8d1a8bfb09dc07980f116ea2dcc5a0855104ed06fe68b8fbb065e06fa223c407080212fc25943b784ee03bc682819d00de027c1318d0b00b60edc2a0841d0cbe009c2a885171eba06fa1dbc021000602f40d280bb085e346213bc021000609dc05e81a501760eae2168d1884ef09dc245802907b909de28b8d1f01de34140ce82631a16027c01382611a1a17f428c42639aae03cc078802716ea2dcc10d81e18a5216420dfc2611a19027e04f81bf1a3e09fc98141bf886a027c13b852b0aa1027e68582811a1a09dc032c02704c100be0d18d1a80230a4c7c540039a36000c651802f002234640d293071a16064405b80a9084232040348d09003e011c1ed8d150a2e0f8c04f8eed1055000e01780111a3202dc1f283e91a2a347474e85210006347a017c0111a324bd40328ca3002234646838d1b09d20694017809f260e342c0c880b7015232040348d09003e011c0e08eed07b234543568d0f0512090468f8d1d03c206fa04fc0111a3206949838d0b016e01cc037809f1a2e34141d481a70352340c689800f08fa0f62032cd0700ca01bc68281a7199501969838d0b00ca004468c81a5005e4c1c6858191205506960678d06805f145c01781a5194507861d493071a160a1c68981a920d506fe0088d19260e342c02d8191016a345c1ce843b0d6e1acc3538695076e0a0413d8d091a1a098c68741a5816e02a41ed809d803e01a2017c517032202dc04e83db182a0e8468b8d1500e600ba04ed30700ca342a017c0351e5100460178d0f00223c84651402f81524c1c685827b0022328c0348c81003e00bc68481c1013a073c051c1e10cb5027628b8e98802340b468180111a3a02dc1d540118022031c6834065850e4bfa008d3071a16346c04e819116ea2dcc0328d1700e6000c68f92fd1a2606947bf80111a06122c897802915763442008c28705e61a94104851700223fa45c44065a60e342c05a8b7516e6305430e8517227a345401a83e700ca) (ReplayFast.packedGroup 6 0x11ec5da83a3227a306c0a487610b82165c1df87d5223e16dc37c86890ada179c1a492531f52277a2b6c56d23762d022b6c32d0a42380c72a84e91ca5107625e8c1b0b82165c2f690ab083a17940d48f7d02be149c07a923089df123c25e8c1b02922ed422a847b14e613bc1a485e7086644fc59644ef83760df434d868924a6289220ec5ed16190a568e882951e0105960db903c824310744ae9145083a25740b2894f0242245c0dd85b70e0219b485a441d883a255444b89230bd205944a7843904ee256c2a685330b7217a44af854309de15b4151853d03ea41e47398285049d13be0b2894f0242245c377866d179d120626a8ff4883b1074495444d869639fa20ec41d124605944a78439120e164c09089170376225c74885bf0b82257c4a384ef1a321b9a20ec955112e203c0b2894f0242245c0db8923087213c436f86bd083a24fc247893702021e3460b89470292323220ec16508fa125c1df907887db135488b8c311df90c868a48550824305944a783ed127e1a144af84d5024225748a28ca10273156c764412192560fb449f8121128e114c09c8321177223e209cc1391ece14dc4aa413987da24fc0b2894f0d0a257c26a895b0a9a4932090c4bf0b820fb449f868512be16940b2894f09aa1d9c09c88f91ffe0c842268121177e12041a486970dc23c6424b880f08ae2ed482a841d219a0fec8dd4121827223e41908121097e0fb449f868512be05944a784d51246125c21c8bb507f23044728444d897e0fb422684b107f20fec1ec4c118892036c65a4139897e0fb449f868512be05944a784d505e2049c5dc844d096604e449190b31b9a16ec79f4bb987da24fc0938165129e1a144af84d5177e0d54483468592561a144ae85932106133425f84c9101e251c49b890707da24fc0b2894f1fbe1b4435f878c8d0b2ee41f6893f0b3e05944a78947099e1a125dcc92b097e25542ca9082961b0cfc92443ed82ca253c1f6895d228a2c342df85c112be251c2cd8c10961b0fb44ae892b161a203c6138c9d128e225c2f6833f01262ce45dc8936993b17b41f6895d161a203c49584cd08ba12cc48385e51a5205241a488f920d61be43448d48984f225c1f6895d161a203c19f892b12be309c4a3845d239a46f41fd84cd09663eac3b38093055641bc8094c278b3605944a78c1189a61a12354c33f1a210fb68b885f10b262c34407892b099a0cfc0b2894f1246123c49b83ed076625542ea909b0b7e17044ad854d12be251c2a184d319390fb60b2894f087217c42c984cd067e304435483ed0012309a608c6bd08ce30444a34b0d925605944a78b0d0dbe4392586d08f126e2c344af86bd12aa165444b8eb7097e1e344a3508f961a257c2cb892b0992420e75b8896a0d716848414b0d961a257489c90e6961b423c87386df227225744958b0d0b4641aa586c64902ca253c0da8b0d128e12fc60d814912aa05cc07d810117ee24da8b8d0b3124544e637086fb0b36420a873c165129e43960da90b589e210e449150a5824e40b2851c1c92545420e8528922a05b0d5416192629cff0b0c77746838b4a0d347e88fef0bbd16b6262921e86ff13ec5f3416582ca255444b827712b617ac4af85ef12ba17cc48b90a3069a241a0b2c5ad12be0dfc4ae859b12aa225c4958595098a241c341893f091a248c49b90a50df21c0c35e868f1cfe203c0b289171e1706cc8e84e7f9d2217044a38d53192703ec61d46839256225c4aa837f12ba1a0c2d6895f1926225c4aa85951256241c8168e91122e39fc4074e9789f614dc945913922610dfe85a89170b5a257c248893f0b4a124c49b85930d06255444b892b120e0d346498e91101e06cc0808f0b0d761b0c740868f06fd324e2c285c12106251c26c86011d2e324a85ac491127e16b44af8955205a225c49585850b8217147c89083128e01a426c8600a16714cc835508f8a8641ae894895aa05b25542ca8897205a373a817c5951d110dfe2ee855d06fd05960b2902e8d0710dc49584c509ed16b681685ac8ccb06a40b045ad8ece41ac4ae8493218226ac2488937069224fc22784f7125645fc1b388f9120e16b409382c305f61a0c3328482a0d741ac47c85e50bc20a7c1b3876709ee45fc495506b8b7e1eb41a48955205e225c4958595122e3a4463f81b3101d40be4aa9041112d40b6262892a8e170404385451183d214420b2c80f0b820594483814d128d39fe0d98e7f052a4742815c33d055e439a811c5371ffd3fa608381729faf0f1c1e6804d1d553eee2a18b309c0b4bb466f4dc19c0a370409f8cea9f3712fc1fd83bb08313e2e21784489eeb196c30990689e8f2924083884a9e5311e46514f2180e23d1a788c05125cd3bae96e8a149d9f17047eb4e3b836a2ca60938b2885b30af416c4d578a7a3ffa68fcdef1b6a04fc6684d1d848a228e14d821a863b0c744514b8f829a06cc1a58f15171e35221c0c1bb0701346e02c80570289346634791d09a2f4b8c2964d15869a3ed253cc3e314f1344e01591309a230ad41cc4d0f81fe041441d4d0d9f660b6c685c0ff020a20b2684c6270a0a3b4c00e81169a0f17c419d91829a0b15242f04d038962058a665c34318b5328e02890b70799322e50a83d898ef007401381189887009c015915917aa0f32084c10f0212413a61bc2e318e9302629d90f28db7))) (q (q (ReplayFast.packedGroup 6 0x294408390a1139a0fd41d990792079221619e8341068a037c1b585d320d62214248832d023636da442c8ed067a0d1444288ed083a23ac19e8341068a037c17a85d303760af447a8c1b029249743458ed50d020b5c09d8bf091eb06cc40f48ed867a0d041a280df05ea1074475845d0ba60df434d86891fea494a20ec8eb067a0d041a280df05ea0dac20e88fb0ff60d3447688f5036e1fec4ba88f091db1fec4788491023625ea20ec8eb067a0d041a280df05ea0d2c20e8c7f130606cc409441d91d60cf41a0834501be0bd41b5841d1276204c4b084910236358482c8950883b23ac19e8341068a037c17a834b06d6046c20e8491102225ec49c441d86820d1406f811b11d60cf417a834b06d610744988809036617f46b3441d86820d1406f811b11d60cf417a836b0ba641ac47685a7069606ec8e891811b5a107434f8df30cda158c27848ed869606ec6b348eb867a0d041a280df05ea0dac475891b11da1ffc4878355139e2464248811b122604040da8d66939f0d0419e88eb11da246c1a280df05ea260e2d385d30b6a1be460d868924a125ee19681011b0d23ae19e8341068a037c17a845d0ba623ac4bd833d0ba63df413b898292f70cf41a0834501be0bd44e7849114ee46ac4bd49cf8ba6306c0a48341068a037c19e82f5139e29244258105110a278e9118fe8939f0d1419e8f9d0d163b546878546930f14f483b497b867a037c1a283411126261c15e85d3183605247748d4891d723ac40b90f112f523ae2d085b51f4a1be47a386891fea3e7217ac5d320d60bd44f189630b4e274c47e8827020e0aec08d921b1dce278433c8491139e27640da90611aca16ec6b842f586d60bd44b2890b0ffa241448088eb069e06dc4bac11b0202359a4b2c36b0236342c4ba832d0b7625944bb8a1b13e22214859cee71ae2418433c49659a16410c6b38d7112ca25bc830869f244d418631b866d028e0fa42785043837606cc418497586d635946c38885037625ba17ac36b09220cb417a88eb12d225d478ccd0b21410bd617a890b0ffa433c48442f582360aec6858d4b1b0e0bd41a78f1914513536293855081bf123c06f4381943a29a47e88b2e81bf439c7d583450ba617442e680df18f241ba06fc5d321ce42cc866845d01be418425840df8ba6117425890e708ba35348218409081e42cc3ea85d3068a41ac8af833d1a3248348dd8381238a037c1158316870317441a285d321ce346422e87d52166483486691bb06822554835833d0b8e01a422e8c1b1efa05243518219062e09241a481db1ef212341c08a16a2bf439c7d585d31a32117490682a9056208948dd80bb062e06a460d4d4d891a0cf407d90cd06823532859c341067a0cb419e85cd216649dc8a2c5e5227306a436d50b3867a0d142e9906b219a0dac859903d1b6f361c6fd813b1b6d42ce19e90e7068a174c83590cd1a323c44859911786d643ee81e8e04a0c3174c1a285c70ba2346487d906120d6123422e920d2272445c16787d50059445e2e685d10ba60d1422e906b227216348378fab1a32483419e85c71e22445c01686ef0122106c89f8315238a112289fc2291fc609ba89cc5d10b8e1644189851f0761445e2e885c701d646cc189851f1da541862e385d10ba60d041a290fb20d6418488ac2191ef9418622e8313059e3bfc83087d5220e010c12550fb88ba0b340e8906b0625439e8668ac085070a1c1418e1ca19b2ed486683bf21d143960348ffa81e707047ba80f2a19b174c22e847b210242d627d8f7ca1030d141a085d10b8e420494f43e187c22c82859c5d31aa23d8420d488187c229840d98880a0f7076c83d4f8d9f1a12c2847c16923a1420e1d983f48c170d34305506f88ba306c2f290df03522d3a6a6ca1d14d2048458c8d4d165d41ae5ab8c1a95bb2b74878888ca07b4adc97250139112048459690f115b53fd60a484b29f230d349294f8b8b0616242c792449e7f16342c4858f03aa3f8c951852c9e33326c4854eff9a0612da764c3551f693abe2d0859b135939ce1e28ac09b9b06ec14a40f3850e03ca692c5a521f534661fd92da928f009c4a34ca18f6222f249fc58b127d00160ce8004993b0fa497946858afe1a12629c0dd1f1507f61a081fc984f13248bd4c17897648622d4c5af0b51241e2628906982317ac6824bb5897a2ed25dcc06d1a492c3629e9272952316fc21a85c11d7a40140094a89898647524afc5bf20a125761a191c292b70b3c8e4494f867a484a4a3c01b1d5d24fe231915e926f171c8ed492b86c245aa491c5c123c516a62cd85a8922f0b3488a49078be63e4247cc3a123d9203e5448a9709aa2a423b3c61d209a105a377c04f1dfd0c2e014802b061604c409a80b507aa086a185c30b14290e3602683a3081e0f2a1c3c387071a1752342c58d0b0a2c3a277c1110216413a20ec13d1bf608f466243e1836a06ec423438191b20e04246848f0bea12f460d8149176a43a41f081211ef228721c0c455097a11ec24787610b2e306c5da913d074610742b68fab077e103c3ea84ef024246fc86f86851da605742938c790bce17341a48f7305d208dc1c082a311b2037c629827087032cb488f85b70e061a3c1c08a688d0b115425e847b176a0e8c3b091bf0b82165c8be8f7c8adb12f48748bb489df12f47be841d097a0b4c277848f08aa) (ReplayFast.packedGroup 6 0x18dc390c66d0c5306d40a3814302e605e427880cb006618a47dc46fb867a159c13b89da8ae713ec840456781be0d1407e85fd094a17342b3882f20861c6c1a485731936166c3d445738ae616d4380866d18021ea22b3c5fd094a06dc2b383831f1e1a6c2b98fe68acf159c0db885b0b6d1b9e0ea826e8daf354c7708ef482cb159c0b2460b836a3c54325864f0df61b9c2db856509e117f61a08120894b129406f8345068217f430585188bfb0d041a280fd0e4212942fe8727067a243c0dd8dcd12762144298893504ee24ca305c72106820d1407e84a50bfa1c9c19e81010ffe06ec305881310a21b5c298880c8daf0d141a08277101517f62fe8930894b0d0439080df068a174c07d85c70dae255422a847b23de2fdc1e288ef0eba1292390c6d701f6037c1a2833d0ba6171c41289191236115423d91ef078a1c8425280ff102d1c8607f8720894b11548dd8eb522aa2f0c2528161123b02dc1ed491b867a0d144128d0e923320941a2833d01fe210a485c69b24ca3bc2435c4fb0a25182e269860a90a317349328f9e905349a41be4825868a209407f882910d616dc29a885090d706ec38087030cda1a3c2788569070520a60828825037603fc414859d1f1e06ec2ce85b510b71c04336856909e120a61a280fb10522fdc13b885c90530d1413b8866904b03f41a2810501f6174c07f886308aa11ec43e83bf10b51c9e07e834506820cf43828727104a03fc4184825868a0cf41a087050e4e20a429a8824905303fc41448258b6e1c0433681bb01fe13c421c88288e4f0d041a280fd120a1ff447f81b7089710e429a844a8daf0cf41a083450dae1c1407e85cd0e4e20c40dd8c7f217e0d243d4c5e5106d1c9e19e8341068a1b5c38282f101fa173407f8905036e31fc85f83490bca246a382c82701fe23f236bc33d068a1b5c16185a10682048490d88468daf0d2c1618c7f027634ca30fc04104dd13966b0886d01fe24ea26dc1db202112962c6858b084f04b407c441d829a0de608389e286af07d456041b9816246ec0dc435380a6142c36b4333835e187a0f0c1e503e600b20d7c825035e212a0dccba50fe106c60e881e104320b420d7c355102d053e4889217121d03f606f83450682124424681af06ae03f40d8814f10f2248c43582d91069053e2cd85b50df23c34686814f1e3220b20a7c59b0b6a1c0c34786f90d123c3415e834d0a8e107414a860b1fa20ccc74281050a32053c0dc84db04fe070c3938f20836320443fe859b0b6a0d343818e850d1e15747e840fd86ae06bc2488341091a037c23e80fd03660d4c1bc89090362240a1bcc1b3242e0a544a4435392720a5448040fd836603fc61e8379213a0d441a980fd14061e0c4fd859b0b6a44ec7c786f90dee1c042bc82c10c921b3c740863702f2050c06182531eae401c21384a481fb0d4c1a8909d01fe06cc61e90a10ae21e544f78a131aa61aec3618e810c7219d40a3814301fa018c1298f570bb6109c5e8437981fe06cc3d4871b06fa284c34d86bd1aa50d5e0d7848d0922037c1a085cd06ae13944858107214224642f28349020e428406f81b3123a284c2a386730cf23c345848f770c9a1a6c382817906f2094403e82a31e6524760d981072112354a48cca29245a2c52485c7a906921eb407f8a0515ae20162a381b324f11ea60d980ff0e36280c9128ad48e370df434d869d1e1a1bec5e544e589ca24ec48e89390bca06cc1a485351f3d139608084e51216240c2f281b30f1a0d2484444e589ce1c6c2f2834909ca48b44a4471ba45a252a272c4e50c7616d40d98bae89cb354c0a686bb0cc23ddc3808bbd06690d5e0d7848d0922037c1a283410ba617341ab88071026204440287fd100217842f2829f09ca354c3308701094d139625383490e361c0c347837d0276200c27b917f06ce3ab43fd4357868212441a2848d01be0d5c43444a78a6a16da1abc4e706ae21e4417863b09ca3e921abc3571e3220d21abc2d921fe248a16ccf131aa506be246849101be0d141a0833d035e0b6441d884921fe1ffa16cc48d0b9a048416c90f1148229244e980ff03a7179415e814d0a8e0d240e942d9891a12442e68a59148e248c53b89e11aa617940a686bb06924b820d7c33d06820d144b081af1222243c48c81b1820230820d7c96112ea2964523892313c21ea40a684510f1a485c35d86c3035e06c476f8f770c9e19d425584a724a62e4c16c842506ae40824bac9610b3603fc7d290a113a5258641f883b10923ef43ff49518a8e06cc9304923a56a040407f89389237479448548fb81fe1a8a47ac0f9209d18a6314808291db0d2c6a44825869a0d2c41248eb836e4742442cd71199a36ca2afc55f1bea1584708455f8ad6157c6fc46a3836630f21facdd11b4e04fc65c42f58b5e127a06fc0df0ba609dc7be40df81be0bd41a285d318362d5c1fa9115062910765c08f9081bf0bd41a280df06820c8c80943f585ea11741a285d31836052425883f501be0d0419e85d10b8e17341a491c51fb642ec0d4829b169e057c00d841d0d4601a487989550492076c7bc8d0d0cea1c0c5108f01143d10762e885d318360d140d48b4f216a248a1fac45d0ba617442e685e10bca41bc1b284b10866353217ac33d0ba6173417a914518350bd606f834506820cf417a88eb083a22141a5834d104a)) (q (ReplayFast.packedGroup 6 0xf3a345c11306864aac343c58f05d10636028818c83af1a5c0eb4677852e3e2a333c43913c9071e27f81c70a1d05b6333816d02d635b2333c00302d234da31ccfe304d900160b580048c5317242e883988c1701f413a45fd815e0dba20fc59f1d5d020e20f843b1f9e020a2d5ce7b08f515ce8b39204833b06745b6832f0d223d340aa44d18b8213422b3c5eb246513462c884a788ca118c01644a58b1623d212ac53d21e507160e2828104a911ae90f849c87e30d047ac43ef8866100219ac06f0d810cce05480b7089106be19981af106d0be68868b1c84af134c2678a8e84a7165c3c8420780864aca0aec15d183504c60d5813082cb0374224414f9f762cd20a5c58f08b2116c8bc838882071b2c64440fd8b1a14b206fc09321a9030e1b2923280fb12940818345112203f425280df020601f42fe80c3143203fc4028b028187030c03e84a501be040c2fe81b70b9a03fc1038547187a3c344858b148187037c08184a5142601f42fe847d0b9a053c2bc82bb057e0b0407f81b702ca0b6c06182570d3d030e07f81b702ca0b6c3c987951de20e0c1a4827d05f21b7c37086490c6a05cc0bc81430296030c01c8fb91eae094c3158aff07e217e217cc1b71802179451442578c6e193439041658cf23c34336890b180228a20a7c0ff0f2606dc16b91730cf23c3431b864d0cda1a6c0b981790706052c061827d13de3bf40a384d100c2095a081c07d0bfa03f41a28341067a123c19a8165020606dc2e6811b01fe3594191814f040e25a484e8ee70d0e2812103c0ff094d053e16c915d0d7a242c4b2410382ca0cd41a285cd0682053c247807d0bfa046c23582bb03763b14433882d0b560d2c1f78ef122e60b54344869d020639e434082f9040e199a235c46b103243cc29e886488d73b1415e88151a160c8c0dd8d6487df06ec34d890b0e4d059603e833501be0d141a0848f0bfa059441782bd10c2046c0dd810522e635941a583231039059619a8341068a123c03e85fd01fa037c0db816513f6046c28c860b064635920b2c5fd020e0cd403e81b706820d1424780df023605944f482bd22e635941a58323131505961a08345091e046c2fe8107066a01f40db8d650b7605946b8433581be03f41a28341091e01f42fe833510e62b44506857315f90cd624783ef106227f4083811b036635941918f89066a0b5a1f7c6fb029a03fc4a8407d8bfa129407e80df068a0cf42e9856713b2294c4208a63029a123c521922f020e114433986791dbe19343308b7d172611ac1f7807d0766106451b456781be0cf42b38a550ace037c19e8345094a29642478a4113ae20fc2fe8573a10641e22b3c33d094a29cc2b3833d091e29122b3c33d06820d142fe867708fa1c146a986c30d7a18e436f916d22ba1b0c3278675020a151c16d8629104d0cd66aa8d5285b306d490b414f8682048407e84a5068a037c0a7856706820cf42e682d913c2296415e814d0ae6224c523868b066a0d2436b91a90bca29da345c68b0d7e354a2b9c33d094a053c16c8a6b147a15cc5fb46879e1a242a253d22319490b6616c80fd094a037c0a78567144a17342a386730cf23c347bb864d0d36129c0a68b03036e23ac58a85471e1a1a6c2e6926506f9129e9298f9120e60d242f28b2485b303fc2b3414f8d0e053c2b384a701fa0cf43d480ff0ffa123c16c8a428ffb151c33c864d036a3c523d4c4a70ace1a1c0a788050ace03fc0a74687829e159c25380fd068a0d0419e868701fe1ff429d848f023627f46a981b30d861ea46b847fd836e14ec247811b1ae205944f3878d0d861ea6347922682cb10e40b246878e0a276c945909b091e076c1d9902513a5053e2b384a701fa0d0419e814f120a23f447f86870dbe1af43c6848f12011a1e0db90c6829f159c07e80df06820cf43438913091e06d40a74687868203f42b384a70b9a30242478687245a24c2343c14d036e1a1c90b88f08d0f0d2c34388ec894f17342b380fd01be0d141a08c090a7609dc247811b0a32129c3d489031282247c47981b7069635c41be90610d3d1ea63d48a0d13d225b40db90b28f53151c786869b15fa26c43aec34b1de1182e15e8ad1133a0d2c8b944a7867a129a2b3c4a501fa037c1a28341067a17342b3882f10f220fc4398807057a302440e848f069614648b94567868a129430585cd1812159a393c82d23a221b22b3c33d06820d1407e84a50ace1c9c3ae87fd0ff60d2c0dd880106fa1a7c33690c68ebb0cf41a0834501fa129439385670eba20d4411834b03763bc434f866d218e215a3aec34504ee123c3ae881522da20b23aec2bd1d8a2192393c8311012220c24786fb90c619de08282d88c1709dc4454567904e1ffc42482bd0ffe3b14247883a894f09dc52a44a58bfa12942b385470cea1c0c25385fd0ace129406f83450b9a1bec30586770a8e3c3434d8ef106920d342f288588cef151c786869b0cf219342e6867711d632941a485e5152d182e06f833d068a1bec2b384a51072182c51646fb81fa0cf451785fd0ace0af425280df0df61d740a687268ebb03f41a2884e8e4f18ec64d46fb8bfa12942b385470ce63ddc15e833506923e4407e85cd0bca2a722b3c0fd142e17f4252833d0ace1bec80b89628df70d1425285fd067a159c413847d05e21bec4ee859d201a16d437c87010c92) (ReplayFast.packedGroup 6 0x45416e904f1236344c4f8447386823dcc2cc83b9078246fc4af847310552d06699807909920d040f88f730b3214c468b86cb022a0b748278471168214b2699c1f11fc608941454b4196a601a40c38b409a2f01e40f883b9078211e44154d0d9ec209d24fec0b713f927c62df89f09487290c685c79b11b132e62c7845b08b245e417549f1a09e27c2652c343236917f605885fc9937170474d845d22f91c1e53687071119322e163831b04320c4c2cc812d22ee45e263fc531069e1c1c3fb4c4183ee01441774c3d8b1e30866138c00982f275c8bc82ee8d4b12ec3524c018592275c3ea91be97fb131c8fb80e925392f7e46c8ac10b42324c8874389855e2302101c5cd04d907be08983892556080c0f74bd58bd63e025e8c12717e12e9e5a78b5d84d63102592c5ed04a62b0258ac5b51f1e1be4151864921f209d219ccebd08250b0e161833895a309dc4604a8396ba0e5253bc1b509e100be217802e94931eb45d386b8948709dc56046398c720922429c59d10a528fe2c58a77178527de51f834b13ed20064c681f703ce20024c6c34313e60bbc08791be90030d0c40091bf05d12166027802c8c0f0b2442c45318b5e1c8c2978a490a622a7c29a898d0b42290c8fa90771d42163427e83b30d4e03ec4eb8607150526a64ae850f0b1a4592429c59f0b4226a2298ca490a5e14c429a8aa1148607d459285148a632924521853515a22a0c5248aa103ea14bc28a83b310a614c44c6901701f630ec58a48539492263415d8852979712ec5e54a47948e09b2429c10721f914c62988852931b03e4298898c950714c454141ef83de39ea5dec4fb240623025d2c3bd0592275a585cc3b1581246e2cb891a954f035c8774a979616133c57a4a598b424952524d11f04ee290e29a88ba924316542d648ff91fe056436d48b987e60dca41fc4bb1dfd0e2e2f5883e86bf168415d8f34861b088411b831281f32ef449085bf223e14bc1af827703ea41dc28a8a430b1616341df8a49098617ac5168ba517962ce40b0830d08f203e21afc9210716292452c835f117129664908a490bd62a9c48f48b9a23e2ef454b8921098607a439181fb1cf616fc2ca852f23f6487c56b91bb068e042c284847a8717447c1c585310a6a22e2524ca5924b514262ca850914912f2e2c58f8d0d712f1e1a28bb2977b29645d7c5af09352e962f5891e970302b415b4aa7a23e14bc10c8a5916762a9a5b6d1a702312d3e025804f031d2cee27d83a122612ca6127830304912c961df8b158a622b12186c305061a224a54bc31b03f22fac23c8a9695a314c48a34a9783f22a5a490ca590a6a14c4490911f0a5e2b4458a4aa7954e447a58ad11f0a6a14c45538aa495a30efc1de91ff14f52a9e297903094b314d4298911f15a22a92490c9210a6214d45524921a23e14bc27d892114b247f2518c4c70be63b424f5c4a7096125ee52c8ad69243447c5688b150a6a14c488f8aa7124249bc518897b13d52c760fc92a8962b14c488f8ad121fe2b7a57fd0ff118d2b462ca84fb226a0f5454891b315a12b5e0fd81e900592b46391852f210e442c0fd802c952f14bc28a4a8f89fa13fc4eb438b89f63be21c2c38507152a2e4eb8b7293cf279c0094a7782164aaa384c3a10e11298e0d9884494b30e8476347099d8e1c242874a4988de1642523d0ef04e1290e391852f0a2a143c1e28bc294830eec7634a3d8a2a0eec5ea4a37982a3a6420a4a2f9da6469a516c3670bc928a676991b2943307541364a0d8976175204cc01b01310be617c8afc94072f1c04c929c93fb1b849499054896f115c25e8eff01d212da4f8ce7b0b2106b609781ac93d3165c2e084570b21279e80c8f9493cb010c23d49e38b2e39ec8dc49e180fa09ca4ebc11513ad27766dd813f19c9276e029915693b310b464549d7821a00b24e9c959243a28824e7c80b2141273614882931a2d262e0a4925892f70d344bd43fd8962305c92183fd21d5260e08585aa92f73c04381868f1d0a15841bd49758cb223624b2c95b0c0915662b28559226d117e22f917c92c7203c26984d91515052e3d8814a92c30d144a8c093099a062a4a5c12724c5250609384d91ba924e615792812115083e2f9820e92630c941f84923898a0eda366c6cd0955247e95285e2923711548be4919869620ea489c2a9056202ea487c5bf24cd24163a7921491ff47743d648fd9e364a7247acd6b080123be6498ee6864344844d58321176923ae94783ca8acf0d942b34669869606ec3348e7e90270d144094209841a1b6c10485e4848f092c44582469127092c1238047111703640344883a3c2062243ccb4d031121b696e8c8a90cf3e0405d80d716c1218e0d4818890b702dc2a8485998ee0bb2428c1b31651213e0488272908349fc8ca84b4907f11743d691cd0dc520ee0d980ff200120e6182927a902b17a440a4837867e16fc9274831968a12d2416cc111a69209613092a3052e178a3c6c14d0f1a2f7c6a448158b7e3f72409c09304e520367368e69094637aa404cf7d0935201677b84f09003043c8e047a981ce04ca3c9d1c702651e46263918c8e4f13148c647218be60cfc1cc46cb8d960bb21c4c1130712163c95547059986339c2748ce48df704fc09d8b3a8dc312f45fe46d78eb2127a365c58f08f51b060f883888d230aec87b43cf868a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f41e283bd237e462c957882a85eb26fc158c5310b4216c437c8f0d06be0ac417a887102420424239846d0d7229242f5842f09ee1314460447398fe239a236c881218622b217ac2b106be14c42d085b10e061a3c37b8e810df21a2416e807d08da166408481f108e61a9c876883305ea280484686a5243d1a9e2d08881218620cc5478a0088e70b7424682dd08da07c403e82b106be1684440847310fe07f47b283bd078a217c498882a88e70ac4239446d85ba01f4158835f0a6216842d887030d1e1be478685af065a04847d78ee703b63f24246888107060a8c2368277090511b629885a10b621be47868c2085630d7c29885a10b621bdc74082b108da042435386e3115a0d2c46f8c8911cd1a9e29888ad06963ea446b446d85620d7c29885a10b621c0c34786f91e1a0b74090875d16150ac61af85310b4216c4381868f0dee3a0437c868905ba16bc03e846d021207c415886d721da0bd65119027144d0ac6236810905620d7c29885a10b621bdc74082f50dc62c9c8138b2e88db0ac416e807d06be14c42d085b10e061a3c37c8f0d0b5e0cb40908faf03b611b42ca827709060a8c8c4849f0eb245d4571446d8a6216842d886f91e1a1b2c09042b186be14c42d085b10df21a2426582b103de044c50e88ed02921aba158c4cb05ba115403e85310b4216c437c8f0d0b5e0cb409088ef1f5e3b9c0ed80fb10f24aac5608277078a120c15890e486bf22cc29885a10b621be4786835f108e3cc409086bd05ba16bc03e81f114d2277c522908d0202295c23683b3180a3a84289823f0b1a09d43538049023203a4920849e93bf07c443f8a3a86bf16bc1af810914de29a436b8a751e5e277a1afc2dd0a6216842d886f91e1a04845348ee706be28ec07d8bf714892c2e8ba88c68ebb123446b875d115928be5178118951f040458a49a983de127a36bc1ef0686165436b46e38f5a17ac52480b70dc524c607d8b1490a73d944d442dd85ba2eba3bcc28f04351d3e1e789968d973b9c07d8b0a85bb0b7436589bf113e1de436083bf132d1b060fa841f8996144c923914b09fa044486b42dd85ba1b2c20f86c10242405c07d84cb11b247bc1ee46c191b207be0fc81ee890709b413a8e7725010b76365841f10a614c42d886f91e1a0b740908ee701f630ec558812709961bdc36286f91e1a120c8c88f0485bb1ec408986c103e20fc40f782dd15811b2e365874f083e214c29885b10df23c34438812090ff2f9c3c489308e9f1b2c43f81f90e9e23045f38931951e40e243fc8d90d9716bc24e86cb10fe07d420f88530a6216c437f865d024224c441089c5087a486c4e585770a3524c680b80fb2072296442f46cb90fe16bc365849c83fb0d047b989310a2616340fe46cb83ea130c3658a61877a0f1423c8a608d970d047b98931022a1b2a545cf6523f647d428a83c5151530864448f31024121fe4df8531111229a443f8a1c98030bf463c4bdf8b1e30025dec5eb09ed273614789cc94870cf48cd44b78046290a04fc421013d07be25b87b103dd2eae25f8d18928f00a44a349378b8a24da5bac5eb1459290627e8a4096e711646134b418b8e09ca530cf6516e5290e00e8c42819f0664067409f8332027a007c287001d065e0668196931b0fa496249319eca2dd226dce931319107e20f89bf0a7209dc5de441f8212048420f8bdf0a72136c73e441f883e2eba421c8430366434c5304843908606ec43e441f883e236429c8bbc90e3446c3fb441f8b5e127413b8a430a6204242db8931083e1bdc33e843d01fe21c4423844d1065290e084827712a924c629890d90241181e028870c896f1ec46de4473943a222453489bf218a2c621c0c08b20d90bb600f809100a24352145c1b31ed1042668581f102120a2c1928931055e12dc0248043227e091214bc2af12620c9408a84b68517042468581f1068209dc2cc8a4300f211cc427823f079e0a2c13a860704c2024405c82970702257c1768119175600a480e8eb092bf0f548df43818cb20d042cc83810b5a257a427c1f106820fc461482c913e21c34048827384ea213c13949f190260f3c427c2a904c10e062988659070111ce6858a4300f216bc0f883411ee6213c22a89f10b7e11cc81a811512360f5460044b783e20a2c7f184b693e319641a0836b13e230a42c48253091a17d24f8c4c9068207c47b980790b320b740fe8c9b247e246a427ca431a1616bc1a08599109e16b424e495f95e229a450e89bf0cd22c62427cd0b0cb209dc20fc5310703107c2d986f70e063a0434783810aba40f42ee8b2e85bb163c16e8c20896f30a40f882451ec201a47ad80ab1f15126625b8401016e047c82a43398b5a1262084c95f1a1607c41a08599148601e408483f118523cfc4278813003e1c32084c3410b3216bc08485ad093d04265d785af0a620d040f88d3304ee0f544f88079109e0bb40848607093e2d04139809106712d0613080ab055248e431c410980f207c41e791a302120aa4807852c867313140f8834105da1664409828b023208f40748187248213cc19c484f8682166479f884f237d27c61a08599079a024402882731e7e0bb24afcd0b068216bc2cc8a4300f2257c1f88c29022a16248df83b913e20f5424e49f189921234279861d0825257e03c84c9068207c47b985991a662d042df84730d96) (ReplayFast.packedGroup 6 0x2e94289433b8156086a192c0b917010c660878f6105f3036413a42e991da330a16cc0b501520ada11ac2b72575087645588c5119e235416c87f4840f170c51441a599d2380c09f8dbe82130be48688a9680ff01fc084410f990201a402182ee80ff16242e1807f06760c9475d82e9046618c2084c32500fe043c19d8599021249ac18c82c704420c4c034812d014e28548c5410982123d8c400801f00fe0cec03480ab01520ad41cc80a10bda0dca084c10900fe16647b18f1f03f22fd42c682c9040e010c5b683bd0a25042646c807f067607c41578d0c80ff0cec2cc832500fe04249358319034a3b6c26385f30e4210c41ae835b1fa62d748bf9242834b042403f8325188e49ac24f8a8b1ffd042603f83250676042439081a50b120b9c10e90152031069603f879102133d8c0d2807f064a0cec40081f1055e00ac6528108834b2364586807f064a23641c1849e82130e4424f407f86760c94084858905ce01fc80a8109864a042449881a5021217cc192833b0b323094163926b0676239c10e8312834b04242f9832506760e64338810903f2069411a8727078d08d608483250ce2257c19d823513ae07e43938aa111024a54222842f0d7230e24afc33b02120c942f983928ce304241928931055e19c2498c33b0be60e62338c3250212069419d82ef1e9616342cc8a750a2623620d2c48d021d042619282590211060e2e285c1002619c4513407f802617ec7ca821d00fd04260d28b0d064a069408488d90676432c0f8908b0702060a0d2c1a50cb2069419d8b1d11b1140612785250489069624f8109021e1154192833b0b323d8c2419037021a069428086ef05c22852280c3251e9621fc164853f162a0ab460b41a587aa1402084c325021e0cec498926b058e04242478fff11ce4612084c931058e166450a8319034a49ac0f381090c2e043424f4109a4d6043c64581090fd524c6498895f064a3d9c545c2351515257e08783251ece123c19d82ef0e1a007c82590ab184244a41ed4931893e257c7b1833b064a2c2c0f381f712620e840fc823508822a72585cb0b12be0ab47b1832506763d2c60b858d180a144c29f4c179e96092c164821a96173d8c192810f06760f5424f85018a023ad416582c9182d257e24f8325021e0cec58582ef17ea079c613833b05de07dc7b1833b12be0ba2585c32518820b2417082451616310408a8f63237e0f540874c41821a04547b18325021e0cec1738f1f1236079c613c53f162930864778d06980b31048e54bed894633f2442c8850282353a423c847196d1a2e35c842f1491117e848845f00590c9e01483cc852f382c67c813f1b8d043e14b8c05021e0cec193868b092e308439082351ecd2e9e4388dc08d171ec4241868a821f0a5c602832717da043c39084c706760bbc5d391f6821f0a5c0878c0517da0c9c2188721098e17c419d859918422d740c581a91fa5308619389f30b12332a5f6c297180a17c4193833b092e132c08982e90b122fb2602c29706761664192849d098e1c84218849b0226311c0c48ff114612f7e220861d085a10640448448852f0c9414b4a83999a32da4efd2151505211e6e583e51b8d0a5e423833b052e277c15a89d71516127258ac24d1617228c05045238a46091214bc847052e130c5858f4b0b124632585c847052e130c5858b15049a187480c918c962b17cc19d821d07312c2e14b833b0be63cb2551c1f911b10a5e24e85af052d24c68df89308d0f1a1c23d4a9d91022a82547c4c908310e462f8912907212a2e19d83270be20e6253ac05116d929be02883cc91db23b46ff4a61881643aa423c847093528fe58688d8944f106c2014a238052007c08c49638e1a0bba45cc8ef06663a0c2244165885a0592407c29f1171095e4b1880f04ae2a721c8cd1d0721280610f91309103220450083e907c63382500cce907ca39324efcc8100d2045417749d78be63442241c4790772120a4e5c3bf088127160e08f75257d14062c685010a0624c64eb82e891ff2e24890484189762102477c0b91ee123b61f28dfc91cf0b9c174804f1d510a5e4238325052d237e0288f110052046214bc8df052e239246fcb2d067607fc47248819ca633941f38e4a90f329847e241ff9f8a07fc303c60705dd21c65518aaa908f2c3419385f106763f1c1cc4833865244aa418c5c109822eca415cbc323763ad2409c789077e28fa025d0390f120efc26491ef21aa012c2d592d5012a02b406b84071d991d765ba84bb0d7220c4219840110821d3e014815e8dc70f3c409828d2489056e5ac8c1b07f6056c01646d79f22423c2a346cb853a178a357d0b10aba4622353d039077e4b5410085aa8d4b17ac47f41eb83d620aa26dc3bf0dc1120e5ef82e888db0dac62f443d89f63ad21c1c68b0f620ef426d435f9016359217ad03917ce0b76088810b17850ac680191d91e7907f629885af05ba0ac44c285b70dee1c0c740868f06be20840d98383113e0a8c03e82f504ee2714239832d03fa10f423641fd930a06cc44f8277138a16740fa807d03fa2a3c4d1447384ee07d4241435f856214c42db86f71d0216bc1af8109138a26fc4c286d708db272c8ce897286bf0ac444f82dd056226fc4c281210a6216dc381868f03ea0d7c4dc848d21fe268a1afc1bb07060a8c3a741fd9eca07c403e8f731516)) (q (ReplayFast.packedGroup 6 0x28ba0f1c07906520fc451f411580f22c344ba886b022a01e40a5c815000d045603c81150cb228fa08ac115092e001c03c8b0d0b7e21ac2f4892311b10456003807900fe078c0a5807908e22c34343811510d617a42df84c9076e166412982df0b221de4190809483c717a405786da829721ac264807906522c3461e8cb903f1043e8bf8eaa81bf3b8c7a8407980a2043c1a182a503de052c435810f099a16642df879903e2078c03c83cf0dc6007401581eb109e08fc22e895d14de037a0f7c10f068601440f782a5800e196458e88da83ff129c1fd91a083df052c087834310d6166419c414b80a221ac08781ef0f62044c0a587d506862dcc30391b6821f043c00386590f3104ae0958e8d240d07e617581e70f15043e0fc87990b320d0443585ad054a043c61482c907e207c432c81ff12c6010c29f82e6821f194c08742a580fe07c432c886b00a20a940ffc34110fe07fa179c5d30ae600b41d883a705e506b605d836703591e6602888e48f1b172c2f041f983f2014459641f98b3207e41a0886b0b5a07c443f849e86372eac22e850521bd07e6028831b03f2236a18dc31b00a2236a18dc79910d621fc18d805100fe127c2628f7d0f191e66429886a8f1b228445787f9119222d4469834b0f191e46110880100d1148e14f879886b726ac2a84311814e01a2172c45d0ba61e64835831083bf077c948883e80cf019c163879106260b94473410f87e203ec614834103e21964028807f091e0454291835b021d0476021811d0db521ae5608051161a2b1a087c2c7059214fc08747d79a56356c00147ab9fca32ca365c21b11461b2a3cbc6f30d92141200ac0151e6e178a3bdc369123d1cee0288ac6854b0a9453545238e761e5c3bd87ab171e1f5a152c2a5163511ae0b081a90bc9014603f80510cb207f214cccaf1ac6330409e8da881db11d4235405191b207e403f852306362c741638beb13e6174c460887f05320144289858b09fa02543c882150f320c445ab84b280a323640fc852306362fac460887f00a20b1c4f9811901ce0a6403f80ed0a0e47e48e28b05222503b646c81f90a460c6c5f588c110fe014416389f3023203b458e85c70b32164214cc8d903f2148c58e85cd10d630042894095a1aa012414c8095082602b4856486b91b2148c46081f906362fac163887f163a171c2e689f30b32300453a485390fe126a400d1c5061d1e4616389f306263d243c84799a17612ca3c8c2c7061e01fc5f58fd90626415c122478ba54e11ec1d385048ef30ee41d78a8f05322de20adcebf02b51db61a485cb0bc9194e25e8f7c8a4701fc0fe4173836605ca170c52312de47aa152c9c1143e19a4579428b982a2ed2086c1bb1009001e03f878b03f2019c19481fd000e0434429823f079e2b1a003c07f00ce0ca40fe8b3505a61e2c03f836b03f2019c19481fd15f21e442a6814f1c361db400386531e9e1e641708c890e1e1c54344868f051614cc732823f045a39049698e2f054a09448148e7914491db60fe876d0ef21e660fe8a7285c307f41708fef0f310a2e4c8828b10ad1e664e3828b111d1e463cd878a8ef323843bc87f88f1701fc033832903fa2cb23bcc8a1069e06cc081461f847a187a3b6c1fd11d11d1e8e680ba8e4f04fc6e2470d8172086a343c47911bd181e0f888da867722145418cac80cf019c586833a80cf01fc0338341021917f62fe8355069e27422fec967069a25e219dc06706822362165d0dd0831077e89289fd20c501ee7a084a70965019e0ef8b0d00ce30a446c406780f6019c0ef858918b5077e0ef854d00fe07f41b582ca821f0b9c123833b021d077e03d868700ce01fc0ef85fd00f61a1c03384c70c0e23e424d46078bfa01ec343860700cd1a1e2f788328c0f044c24d45fd80fe01ec248806707aa077e40081fd0fd501ee033807b10024844266860680f700ac03385fd03c601ec52088d880f7019c2fe802b03c601ec51f81de8ce3424c57141e383e227c203dc3d50bfa019c266807b07422f7c20941df935214fa003c1df000e078a2fec5fd00fe18c60fe8ac68c0f01e43a3407b80f60ea440045fd961a2b02291ca1b14ca0d2c4dd4483941625f41aa91af13a90e46291824e86334b6413642ef94a246b41a6834f12d10b9e127877904950b860fe814f166629c485889c6846b2afc53f411d816a02a411a410d83fa2392033c10d021e019c08e896303e204340878067023a2a8c4b1411d821a043c7b080d9246e047455182e6823b043408780a700ce46fc08e84c305c247bc46c42e1821a043c03f9193023a124c23c82e111b221ac0fe8b530595043608680250166006401083190232047424683d8821b043417783f103e21c3400f811d072212442f7883307b90e460ff807f06d643ec1c1c48b09350bbe51f82ee86e7170450642ef821a01fc1b588d903f2181c435854d03fa0b2e57c814f1c910436086811d00fe124c1f8848d24fa0dac0fe8af91c09043608e84c3021a0bbc34381f909062b02086c479022a043446c81f91786144a08ec07f0596029c2fe810f063204746ac8e05196a1db43c58c990f310c666ac8ffa85970dcc165884f03fe2b02165c37303e20c641f8887908ee0e0c2478c2900fe0b2c09a9116870730a42c4807f0bea0eda1b9c373147e127a1b9caa305de0b9c46c835b8b1a) (ReplayFast.packedGroup 6 0xc7c2f88799985a23623c6c069208e27922afc5370b7907fe2af8e0f1c2a158c6fb418b868a024c8d181ff0316414c1d7435b86b644820b6c16d1bb205b46968d5c8f1700741008091129d04e609c912c8efb170425f90ca837307d413b807d037209cc0488bc322a600b21c0d00307020b2a3b3c5930ecd1de60fa902b1fc624e23b3c5bf0bd23a42213c2cf084d1d6694192db07b91d3e2f782548a7317cc12a88e4859334a489a843505920ab42a942c9843213ec2ca8539226a2a444ad897b05911d1e26a873a8d0b1a148c88ec68e7713ac618909885bb141c16e41b9803600a409681b90fe11cce29b85bd213640442e184fb0b2608644ad83a115ad1bc624785730ca6081493a91028dd70eec1e191ba8dc7150c59741799dae05e2364c891020e2b82165c2cb0881189e31388f88d53086429d8315234a4b8c296848b07e604ca2f3c14d1291092e10c80070bce31d4944824a8cd30b3c90446598c4e0f72218c62716e506362658111031a4aaa1aec2af11b50b7e8d2914c813317cc39084310d520ab41ae82df0131148e2e082190a46478425986538b26181e2c5858f12c918168f090548a470864189831520b6148c07e45e7859e039c2e944198c3a1d9c20c45e383aa0c622e9c2190625046608c831280bf017c15b442788c2109a2cec0910b5506e60dc859c8b4323e40f041dd96ea07722cec91d06dd15ee00c8025079a483a2bac1e522c23d540f04573804e0b341088604840f081c1364519879a29bc8224511899a023c84244a581260d142668c3b094a062a26dc61d2285129e0f281f313060782252c0e923a50bce5a7820485bf115c16f409985e6026478d44998fee0a944634097812e09ca240c2190a091016202894c883f223452c89c2880b21f479889b687fb03b456043fb856a0ab475180ba87e324cc773899e80f7130403d4023803a008a1dbc5f32451002e1d580b70b7e0dac10c86f10016089c79582588363001c0d843a7800e1baa1c4c37514c5008e011851086e71694240434382ce1462190c74f21d50b7e76d84c707fa1d1a10ed0ff15b5077e2618457043a077c16f4251a5ba0eba0ecc33f1d9d03b65688040811b17043b08457237101062d7808d06e6010446081d9068a32842df841f078a0ef48dd85310b2a11e4237859109fe141c5e1827301da3d84096833a818b0ef41e287612376251c5e189e8808303141b980410b5e17d40ec88c1068a35141288479083d09462658345167220c420280131f42218c1b741d98b5e127c062c0c506e6131c2df85eb178e2302062c321091a031456485310b5216cc37b86c506850316298808d06420dcc4608345098e351420f848d0b5216cc37c8689078a0ef48dd8007128e115c259802d029208440ec825102422e2c4fa4083818a020a190c00706410dce562859d000e048442f921d13e9025e024809686872b1455b91b115610d06229857a86732abc09082a510bd0ca605c8eca85bb162c16e92aa86432abc18ed0ff0241067e1e283bd1055026604c819e85e7131c19f8a0280830e2402042df843a1b82164c5391bad0b0e7f1850f23ea475c9714041811a010419f88c104da09d418f8f61040f3f8c1224041811a230419e826d04ea3f8c020831f0489067e2638bfd11f902364cb82070a62165416488c103fa023416184cb1d6e16840cf42c3811a07f446082c90b4214c481582c31256067a161c26122b2452a0cfc5b30dee3a0413b8abd156e2b148918ac8811b23040fe808d20aa052429885a10b661be4344902b04a20b0c4fa408d9182081c4a381fd068a20c43be82df0a2613048ac894f033e02344f542c9840e131c2ca82c9068a1d6417981fd080a373c009880f06370abc04d42f38592081c1a2859503de07f2164c207059207f2175c007112d0b966828d3485bf13fc5e1808d129d0b2619f8595146207bc2c284050a26004c49b8f250ae90a960838571213e16c210ec6270931081e29880070b6e1be47868206842b3c3c92b42078242217c798899683f3174c13a41f78382185204bc319012e02ac13041f196ae3f5408f41ef8be60dca0f5c6c9029507768bf83650f5907160ee8f5f0389079e29385e683c710bc2f1414b839a2cfa08ec5bf03aa209203cc58d0949012e26d804a80cf130c8f7405186c6057a003c06700f2014419488330b8617342f4848f000e0b1c10c8313063a239c3998c8a80a30144033879904ee2cb203cc06700f20ca441985cd0bd2001c163821906263c1c08cc0e70c0901e60338051023a01fc028807900a20464033811d8f36196446d41198e76019c00385bf0bd6248c028879b11b50456026827280f328945398afb139219a4590406780f22c344ba807900ce052c435406783d6047400381e303ce01e408a832900ce2c342cc81f70446046410390f283d701e458681e3023a001c16381e70cb204541948067042a01fc24892a905ca08720f3c079091e04520f1c11d000e0b1c32c8079065204542488b0d10d616647838beb0b8e174c0f381f714523a7c179411d80f2045424781e318ee047432c886b161a12442478599058e0c6c10e411d80f2045424781e3161a16fc2cc811d03ee28ba08ec079022a0ca424781e30bd2288c31285bf023a0edc825878c823b01e408a8329091e078c63b85e90b7e2c3403f8599023a))) (q (q (ReplayFast.packedGroup 6 0x33a052c7f51c4e108405480830d6e1ad43078fed0c26029470f80d501b234e46f780371af2033e36b8d1e814b1fd47138c1d183e09f413f82791c4238b470e80a51a7241a470b81c904ce388c02980cf0b8e37ba133c3f72076128425181670cca376a067c0ad014e0e8401683db0a4e469a052ce1d0fea389c0698cd1014a38ac64e8e1704ce3b02052ce2d0fea389c032809f801a388a000c7f51c4e38a421080011a72034c0418cd100ae1fd47138421017a1acc19a8d1f0c32376a041c09f0fea389c05e843a80031fd47138e290842027c05e806d000236d402c81a3061100066f7806d0fea389c7148421013e029423e84f5019e000430e80831c4913d604f87f51c4e02f436c40a59c52066403687f51c4e108404f80bd014a0c2634a86d8814b027c24587b2813f1fd4713809f1c560fa466880d90ad6387a04fc7f51c4e02b43fe83090a4211f424584f5182a36d471480d901a634ec02c8e1f1a7237bc3fb86110daa033c04f82790bae029470e47fd815a38b471487fd1c462dc42458db500b2068c68f87f51c4e108c05e80d901a6387c69c827f00da3d4c3fb47fd8fea389c1f28cd101b2158c70f47f7a0d208ec70b47f581b633446f780a91a3e05046bc86d789161ea22e3c0371af113d66688e2707ca3a7471141c78a6e071a268c54d1cb112be6498f38892b001c499441183ea03b21e1c3cf21463db218dca4115ae28f20e3c5930b82426c27d83c30dd6164426881c7127d0bd613b81f505ea145418d807d23210ebe0fa82f5063601f428484968637165412e81f505ea14548fa85d5082209ca17ac2f504ee13f4283831b098a482a18dc53d063601f424e431b8a7a0974129849e85eb07d45f3853d04ba165424f8e8900fa126a12ec5bf0b0a17042e3827703ea41dc2a685130016004c12e809b84ea090411f8258801716242df831b01360eac1b5800b047e3eda0f6c595012607b47488585126e41f20f6d1970b8630ec1a2895101d201dc049859505ea07b41dd8f9b23460ebc8538c5085eb30ec1a2895101d213d41e7828d068a254403b8c3b01d228f417a85c3012616540ac924508ba12bc087849489eb3c6c05480b7214e3cf427a86d68eb310e485c46f1a14e3c7236bc4491e791ac61a680930d621a6c78686890a8e42bc92946b19fa20a8c4a883cf029241ea0bcc0ff1e6206d40bc46a9863e30b2349d08b216e078214fc4c50bd6160425986b90bca06a414f8559a2fe48d209cc4d50ab204e2343c4d50d6234921cec007024102061ce8bf90d26020232cc47923a50f3623783cc8ca7001c4ac46058a7e2a7c6c745b1867e16542df85ed1d1d16a615d834f22e5168627d8537140116760828f031215159e0dd8567091e2a322b3d25f1a29155607f87fc8a7330445ba856701750c4600c831084031a3c33a867b0dad07b610081ed0059148e13d9028821304240c74389908a0e240da8a5e8a171fd446a81b7116104560298114881713bc95543878c3a4a848c88412864f0dac009430b90da0f62184c52117110ba620585d485bf276427b42c9875e43aa158c5ef1245095e00d8326842335b4664813d1b61065e1ef83dd015a02720c5c53f153e380a095d0951b01019e033812b093a17a4604412b80ce23fc24e4109a33e4a22033c0670082127424b810918121aa429d85cb0a4604ac08c858d01fa44c41e99004825730242e5853b0ca6010423d88930de2168401482cf252204ac7ec824d231e3d8414280ad229d0426020806707be02e405b836f05bd019e10c849d11b223fc24e81970b7a17341588219093a065c2de85cb00ce1104084818b1e5222043ac87b0831712742de85cb0b9a142a084c497088201040c58687021218140d288430591042642181088317062c22087f704ad065e24b822f0452088c1c38539068a065c13a817b20a9065e108804104321274033822f04520e1c29c810b022200b40b384410b263ca42a687b105d226d450a830b061238146e08cb506ee065c2ec8a5a8a73125c1a284cb0a17220c7fd4387845e086432c849d0b260f741858ffa831718147fd4067893a084403385bd03160e1a158c227044234320c5c4970b9612742c9850b0222042c794802d05620ccc0c5450b812608321c3c497086208641ee42578212095c67381411b19019e10c822904460f3c32c8497044608bc10884c900ce16744074067843208a411183cf086212742c9821100cd0b266fe8a791bfd04260848e0080cf0f04237806700590266217855480cf0b3c76c40418f32355c24d831f10021e6429c80670592010404c8c81015a0f7a04cc31f00ce14e43cc8d291002130c3bc82c90082142c0fd824d070e026491e865915110e1e2ca8387240501062618815008220cc6a883bf1ec23a9a285c5a901f20c7c0ed81fb0a162a2407d85b10df23c3416d81209067165418f824500822f9c1c3c38725c52006400879880cf1e646ab849b0f32355c2ca831f093a17cc3bc8067067e3a3c04c4067843219640334825808214261df851480cf1e646ab849b043208443cc880100ce130c29c881503f616ac8dd8508902b40e4020480f80aa16aa29cc799063e20043bc85389003355c24e47f9827e2eea3cdc3fd15851e6618f879b0be61e623fbd19111011e6e3cd849c8fe303e474347b18a9a21c412b8e568f37) (ReplayFast.packedGroup 6 0x2b1c0f688e48813046c391872b1b1d0ffe40583ef97362e742ea4265a2d209942c843cd9c761a4456c43c9887229da02dc05b252d05560aa8819020a1fea1dbc3dd07be00ac386437395ea28241a68a4c86c7189c1ec434194420d044ac41c78a8e285a04ac431012900de41e81b5006d05a66d78cc7027a35a2025c16900961354583814d1fbe31ec367855b17b505a602583b702722cb461a8a690efa2362025c3b702d20d341aa813909aa0dcc21c83630d0e13ac36f8f0d0d9e3f7c0e3807f0792059c090922f0a8e3ecc07d81db00964a2c56f43c99e1a0484917854711ca2b8407d8030838f29cc3d3909714ae071c4c2437382d20d341aa813909aa16942eb83730e1e176c519898f1552408c4384373876e05a41a681391e1a1b3c7ef8373245e151c7d980fb03b640e45158a81150e1df445b437382d20d341e4416989aa16947da870f0e263c34344866d1dfa0dcc619843902d20f261e4800712190f2603f812082d3494c0b48546876f30d41e48167147644a41db43c982722b1a1dbc3b7079229ec8b187130cda449a1e4c36315890ede42e836310990e960038934865b001c196438b8646001c2478066853f0a7c550436388721d1a1b0c5c10de10cd61d283cc865f0d148cd426581e209920a9c19b02a500c63c48030859312fc90c4023804e008a022c0450f2102362cb808c858708dc30f415b897e056a0e9c10703a506e607f9118818b2a844c782c9018a41e445d40c58e9e031429e82552216355c2e683230586421c43882830e4622ec139804d079206e424b42c383ea22ea062c3230a7a123c5558255221617346ab874f065e07d413b9079058609cc13685090f620f1406292d6865f229454c856714650b265558aa9065e215416489ec865f035445d432181f216da17fcfb30a8e0b7e0ed80fb210e2052164c5311e4e42a40ed80fb020e421c40a8a84855707d417a80ec853f0abc81581f524d90a0e31284d084130c8c399405f8b9a172c02f41e38b2a3ada0afc13d19d105662dd8d8a80631324353402f82be00bc0188bb50dc2102491a4031805e056435c854b0bd6179479d803124fe06a42ac40318062117424d402f83c600c4017875d0c61078e0ac86b90a963cec25d8bd503c6163c25891cd22fe43a20f1c15f1e762f5401781e30506077420682088507078c0ac8bd502be1ae42a585eb0bca304479d85c110820b240d485d110cd078e0188bb51692126a0afc00702be0a0c08d845703c50a0e0af8031005e0e2c0f184570935078e2f585e5005e44e493f415f82b21ae42a58f3b16ea48d48bf815f0062001c85b849b21d62d220afc48d0c3a2ed2018c1590a76056460885eb0d72152c0188f3b246a45fc42084bb0922164c2f2802f0b8218940af91990d4a0bfc16f415f82b200c479d84bb0d72152c91a917f1822057a018c5eb245212ec2f281a9006212d20efc533110d0566345923480a3343c3ff402f80a248d401784bb02b202a4483815f850621020acc02f1e7634d2028c7ad02b23cec1b0833f005e17ac1b1886700a2241403f8907121e48d485b90ea82b348d4028802f120a03743908bb516920cac24d402f9a5217ac05c80b7246a00bc0f140519e7617ac25d85c1067a2ecc190815900a20a7c258815f1a0a452400381df1011057e0ac8f3b053e057a0acc4bb065e12c479d9243064205641558361067a17ac694802f10ce3eb403f917f179646642e088f50b2e1a4a197cf3b24860c840ac82ab06c234a4017807f0b82160422e830a853f12ec14f8eb682bf12ec2f5832100a212c419e84010052057c05483b7105a277a028c46500a21792190c33d0bd612ec93f84b52156118c74583ee855717ac10781e305550c265f380ec86033d8494e429388ae12cc370910721910a0e1908b4484cf0a14640851484cb0c0409a421da3be143a0e4c4fd0a25069e5bd8270833b49ec2f241939712368a0aac10101fe23c2099cf61021103560f68410819f0124074817b022d030610e839c80a7426c94580530de9029e67987271c1102961a687f0813f0d3c7f9408381560a4c9644081891644ba01ec4a107fd00c621583a921d24a6c6488a61083100066f780010062334401e8db5027648e46bc403d8c3200c4668800101064a147148d790002411c711803d1bb605a47b080691a72007c06080811c4a307460f848b026604d405b8607088d020e0188cd1000248e2018c05d0282347c6bc80e70062122c08c88a880f7001c08d403180ba38a40a08d791a3e039c063807b1a7200c404182c70cb2388c24591e11bb605ac040861d1c49020e02e81411af2347c07388a880f701740a08d791a3e039c0638057010622a40d38ddb0356388405a804900ea38a40cc80e705e20b3416391bb025e045c0b3807b013e3874141832f014a281c25183a91c490296197806f03260cbc0378155033a1904938409f84ca096a041c58d1a3e307460f848b0f2500de093881680031fd47138e29000213a46f740018fea389c71484210002029471283a9006e34e406980d519a2387c13f80831c5a1adc1f7860f081e027a01bce290fea389c21080370c36194404140379c5200040528e250752029c0678cd101b2387c6f7827f04f238b470e83ef1d7a41a401b84bf1c2e35e495681c910b1033e6f780cf028235e2067c05d0152)) (q (ReplayFast.packedGroup 6 0x39cc955404d891e007600585bf00fa00740fe85ed04a60ff40fa800b003a07f42df807d164900762068455003a17b40268597023a16fc03e85ed04a6013c04282af148d013e22a82af04de349c882404d803a002c02682af0b7e01f42f6825306ea123400385d708aa11f42cb811d0ada0b0c815846b1d7a103c4758eb70632291c1388aa70472087c05680bd046a3bac1ed848b08ee145c027807500f20a04153829880f337c46bf814119b101d6337866b1efe1b547ae8e391be2378471b8199084a2f5a027ce331c620f9c669404d8b7e01f400e85ed04a612342b6846b046a11041cc92d71bca01340b58d40803b1234005832d07c20134005832d091a0f8403a801d00ee001c2df84550b2e1324218804f022e00b46818bf7206a07340ea838d13c1013e0038431099212341f085bf08aa165c01380e901ea2fdc81a90df0a0a013c7d5815d16b23ac429381e7227a315c0ff404f82c206a40f3401d891a0074027804c80eb12341f0800b065a49dc03a8079091a081c0264075800e16fc2cb80750b1a4a7c03cc007091a002c196807524ee0f846e98d6500f23d8403d80ff0bce242203dc32d1046212441a8ffb069603c40988dfa80f30ae40b788111046212441a834b05aa37ec0ed867713c101d624683e100160cb4003807500f210c40c584c9077e482a03cc3e1065a013203ac5bf087a2cb2026c441046a37fa023cfeb04e9002e005820300ea11542cb8047009a01e450a814a809b011c0058203091e01d422a859700f608e404b807b0016123c10180470472013402484cb00ea002c03e8007117a129c2cb8a14812f07ac026ca9f009901ee005820308aa165c03a8045008e025a024c0470016080c247807508aa165c024807b012f3ad41d6814a80f71234022823704720e3c02680f907c101162df804504b10126023807f009201e62e186a88093002c101807508aa165c75a81eb1a120122026cc6f046e061a024c45508f6172c3544047801607cc10c8075008e0124026802100f201ec1eb859700ea04b418b84c90cd20e14246800b08aa03a4010807d04a631340e6848f0bea1324005815b06ca435404581ac80f301d40238eb50b2e002c22a81cd009201f40268219025a0c5c264866901360084101847b00f2025c3328b59071a348204dc10b187501360238049099201d448d848d1d3d01261018ac0808f1704005807507aa0f5c75e901d09160c3412c830313cd002e024800b091e40d41fe8ac6801711d403e800b008e09d47b08638808f01f46a282030b2e026c7b0838d008e175412c90190606004a023c04704060e340268075009211542cb85c3189a41441e5812d084e024c03a85c31d6a2ed42948665062d026e22a800b008e1234101859713c20a3492289e10b0a17045a08fe30a5a1bcc75e8c53082d002e024820300fa11540cf85c508f6026c17881c50b7e0e3400983ab07e6002a0e2c375055e09b413a8fe31ec2135c1cb85450a4609ec7b78eb8833f011c03e80490406123c6a2819f04da1e6c03a8eb50a3e11542cb90350faa414411f8668833f01f46a2804700ea3ad428f84550b2e245c101848f0092025c48d87d50f35045611f830e812f04b48eb8316808f080c247853f008e01f422a804904061f5417c848f09162a7c19d404780921154023847b0b8a025a023c0490406123c03a8115153e011a08ac5970f2e3ad2023c07d08aa17140c3847b008e0be204bc049040601d403e84550b2e3ad43cb92ab142a067a024c07d012e00740244097840601d422a8597022a3ad4166809703a2120204bc2cd022a01f417c8479038a01d475a82030a0a0f5c22a85970a3a01f46a2802d021603a4246809702ca092204bc07d08aa165c23b8c910826025a0e2c48b00ea045475a82cd00fa0be423c8203091e0bc422a85970a06075474c8aa10a7e2a7c42381c5059e0a5a0e2ccdb038a3352167c3e5027e383a166c11500ea0eb475a4115891601f417c847905e211f41cb85f706da00fc02c811500560e6c1398fa317ba0cc47dc80e50c5617e40e081c309ae3f8c2864115822a09642e081511d7a004c7c283032032151208ac36d04b21704178847d0a2e3af400983031722135c80c83310382151413d862e80f73ad4277807a812f045404b42c783aa2782103c4c905d9080e245807508aa09748aa81f5040620545fb848f158d080e03a825d091a01f40fa8207091e11542cb84771d4a2ecc28a822d063e08fc18b85f504060d94922420780ea097475a84ff00fa11540fa8207078a0b1c23d8049809209ca163c48f0b9613241558ac6840f01d422a825d22aa3ad427e807d03ea3514415848d025a19a417c848f040e08a428a88250a1211e411a844109c5081e0fa8206833f14140a58115803a178a03ac58d00ea41f408a416b82d6224208ac2c7059a0b3c03a8ac10992483c0279035005a045c1d491a280eb045416682cf082201d401683b90b12067c5604411891a045423c847508222dcc74f91ba88230b34167811523b201f423c8475031e123c22a8d0304e607d42208411046a05b442f4411858e0ae42084115859a01f408a404f80fa115404887d5009e09ca210c0a10be9104607c83fd0b6e076c7e0895485f33d8417c8068881f2a5449289ef1536155442b407b88f201ea0adc007220e056c149440d965a) (ReplayFast.packedGroup 6 0x1ec39740858fd2124c3f4806f00e602143238edf1eee02845be84ab08a612443df40a1800e00543b28097a0be1e1a042c007002a004c037806d012e0214397876517261f0a04bc013008201bc036871f0eaa2e4c3ce4085802601bc03680bb000e1c6403dc07b0e51013e00a8013008201bc039806d009e1f6439e87af010a025c3e440858fd2013c009873d00821ebc00a87d900de01cc036848f0f9e01c62298084809f013c00a87e900de01cc03580710fa2028456c80bd0c8e3b7c256848f0f9502f6027807100d601043d1806f00da02ee0d9817481431f4402087a300de01cc036809788a202160d986cc80e30054038806f00e61f4c5be84ad0f8a12343e640718da619ec020806f00e202143d2406b80261cda027c0130e6e010400a87e900de01cc036804f0fb21ebc0db86cd08a2114c3e4848f0f9d013e003801500de01cc0278b850c8e3b7c25487d2809f0054020806f00e61d543d084a90da6193c0dc4015802a1fb4027802f142e1fa42f4806b009e01043bf8b850c92242a035c04f00261c72027c013002a013c035873d000e1c6482f8689005e1cc43f485e9121501ae00381210142001c07f8120809f1284009804100de013c38f8007012e1d5200ac013002a1cdc037807100d62e143238f77010b0cdc3c7406b80821e9200ac0410fd2004c088806f00da01c439b878f0f4a1f7419b868d0c9a1ef415881211726124c3e240138fd201040098015010a01bc00380bb0e861cfc03592d0817702143a2406b8e9a06ec3a24015802a02143a94015810a164c03780710b7e001c2f480bd2292037c86089ab002a2ee46f1806b04a2374422381bf1922101c6f0845709d22b6409087730d221f2a035c36700d602ec037807117723774069830507e9037e2f48085002a037c0368071218226ac0d48369064634f205ec0850bd201bc0398071017a00546ef40bd810a02f406fc5e90b7e164c0bf81810ba902f62f4807300da01c400a8d3e810b1ef40f687e0802702141a28c5b00e601b403885c117ba004c5bf80bd170d004e5ee8f450b82024c80491d704c2004c05c8402810b001c24987490e7e04140508742808301043f4849300fe021419f84c7026601cc0388c5b0b822f7428685fb017b42f41b0408580821fa403f8085022202f438c873f2196040425d8bd30ec902f608884910136037c05e409b80de01b438b809b0e9504468328bdc81bf131486540bd80de01b439287b90137037c5c9408580821fa4249807f0ebe1ca407f80a10f05010604d80410fd2001c3e980bd022201cc03781131cea12a40368117092e1f3c4878d29010a1cb208bc48f0f89044e36886d30d2e19ec82f91290fce044c3c2848f0f05044e22984cf1e110446039875f091e1d8c3ac8756817b01ec09040a197c6417a04dc0410fbe1f4404d87cb08a601bc039800709560484369867b20be285a04dc07f091e048456c807b820a2f4a020c07b00821fa2042c1790ee1010600380410e861df43c040418be2164c02081d9024201bc036905f0d1a19345c9809a808301043ee80850f8a417c33d8715091e1fb43bb8ec90f9902162f885930ebe123c04240418b8201ac02087c4810b1dac3b181d900961c62020c48f008101ee037806d000e01ec04287690f2a417c346864d01421ce45c987c70b2e12f475b875081431f9419f85ed1061021600380850e7e1df43ad40858b2617b40ec808501371c5c3be8724810b17040378085097a432c3a18097a1c606e2042c06f00da025c0bb80850c95025e08387490efa1eda042c6bf1daa3b9c16b857908d234a43b7407b800e01bc03687df024220dc3988d2920ba1dca027c7a10f5e00bc3d1404d8b2e127a023c1c7024100ee01d84cb00fa0624026800b009e011c1b5404f809e011e023803b00fa11540c681130216021404b82af00f5025e751904e810b3a8c02384cb08f200ec521807d08aa0634089810b091e002c2cb809b1dd600b437781d121b501ee005807d08aa165c75a82d103962862027c479091a01f4265803b08aa06341058047022603ec247804d0016165c19681fd15f2390c66f804f07ca39141978443085a3bac22391a2809f28d45568a9b132216a44924047891e00ec265804d0016123423c8047065a07f457c846c808f290c18085f7066217040b3848b1d7a18841b682a12346054c22186450bfe097c1fb403b891e013c089817b0216044403b800b08aa165c023803b209e01ec44582591d6a0b440e582c680f701f4005804d009e05ec023803b00f607f41b5808515f2317a042c077009e0444085904f022605ec00584550b2e3ad416881cb0dcd01ee0d380a08077011c027817b0222002c5a68077009a01f42a6807b0136021404b888b08e62a7c72c8dbf1a8638fc7018e4d1ca601640ca827f0075025e03d8085008e002c5a6804d017a025a042c48d008e013c0bd810b09960134005807d066611040428f1d1eda094c5bd8420817b01dc03d809b008e220204dc6c10a7d025e2a68ba6810b0374165407b88f2013a023c00b065a013c0bd82af00fa09c4005832d009e05ec157810b00ee01f4845804703c20f5413080b505163c6a027c45525560e84027407980d2034c0c7404f88aa4aac247848d001630ec02783cb03ea11045a6807d01da0be411a80758f560842027cc3b08aa)))) (q (q (q (ReplayFast.packedGroup 6 0x4606f800f056a02bc008857f0a5e0fcc29640b181620f9c10140b182d22d6c0a08b9e809b003c15a8593047a48e4041804d1ec247da041c5cf0b2a17442e485970b32046c1ff40118b920b92007c0b101be16542e481150eea0b64008823f001e037431e8b0524660802007c0df00220904114823f022a02c428b847d0b9e164c632804d16aa0004065814f18ba14842458c711776108c0074011822a037c3ba82d901060adc06c80110162027c37281a998da31941f48b54810715fc05c808280230b643ba857f01ba00448e782b6829f0b641488b0506e203745de41158162037c2e785d10b92164c2cb8599022a4bac10881a903560cb40268bf3177613dc94a813b12c2053a11ac2351775084615489131a0a0dc208ac11501621b9208ac5c90bca02c462e859303fa2be205ac593009902c6058812f016a037c2e7857f0b0617242c985970432174c516823f0a5a127c7cb84f68163037c2bf8583042202c405c8291051e045404142118b26084402685cf0b9213da108c5cf0b2a165c06e863d016615ec22240df81be081e2c985950a7d053e08d83ee81bf16542c9821106ba084406f82070b2615340a7423596aa04fc5f942078b26165454f414f829e327a06fc2070b2a164c11a87ad0d722a7c63680df047a0d9c0088204846b164c2cb82110b2a17242cc8adb12ae2c6c2ce8a6a8423165c03785310a9a327c33885990639081e2ca87e2840b32545b5809f0dd20f946424203967a1bec5a14201a07a3172062c5a506aa3b9204fc0c5013d07ae2e1838a822321ec2ae86fc813f027c55240c582222a8427d89871175027e45d809f053e044204fc39d018a027c45d81eb1e1a044453e8aa1131e215483c9257077e2a120f5c70f018a08044c79027146503160f580c4813f07ac04f80c585e2001c0628120813f08042d188bb03d6145c4c7800702420444438809f053e28ca04fc87b013e076c15183cf14f9080655581eb9176044455085e905ea29f20b3d19d04021c52088caa903d62a8445d839d02222a8453e818302ce07f20ffcf6b05be407a0f5c8bb15422aa400381eb131e29f40f6885503962a14005849c83d7001c09085311ed6407c53e81db01f607b481c885503962a120f3cf6124722d82066d0270199069e1a286b0823f3cc47f083c880df069c19087010cda047c037809503b22b645228869036e431c54241d9800e0c720e5d0f1024106b62888204823f001c08f80d5018101be03781a681bf0cb4636406f80de17ac0878007068a06b40178b7501be14e417e8a48835b131c8c34181800e2252087c007023d01f60ed818080df03042f5809500fa001c2df806f068e40ba037c06f00fa0baa037c00700fa0ff40ed806f06421be478687ef05b501be03783fc80fb001c0d380f9175e0ce43d6836500fa2dd42f584c51242030c8bf84f6818713142bd408b982217ac0618b75005e14e48bf808b16d2043a037c1db00dd069e0fe8095839617b41558094823f2bfc0904095839623042d8811f1a5202540ed81ac812b001c04a8531000e069a04ac37f0612132440a83bf0129075627d86f51d8d072e46c833d0bda16fc0e582530181072e69481ca839b16dc37c8f0d1e61072e00381be838b16bc29f41bf87fa076c4aa8e7d137d047e0df81c5023e2b020e3c53107fa076c7b589be838b17b425f8eb71a5e160416484b30bca42ac90a82b318920f0c83841bf823e23620c0c181112d06b6003819e834f1264090419f824239f444f419590060404493411f823e16bc017849e823f17b42ca81d9097a00bc0039055032a1b8414980cf023e03b419991f0832b0efc2b640cda162419c214834f05761a3c33a860906f60df47d78ec3019a06640bd418d904a0b74184418b877a07220c3c21923c20c5a0c1c4c504ba41020c0cfb3114d016e003893a808b16240228c0c8027004c02d417f80264422070c01301c105ee0098eec82f3004c7d84177802617e20bac0130a81005e009801682df004c356416b8cce285a0b3c2f10189058624e800b093d05760568f230305056e0d490c082a70044890414b836621ba098cb13092204b689488fe823b1a446d2896c822f21dc8788ad2822714c42d986f91e1a3ecc50841118bd60aaa06fc0ab015a3e4a05ec0ed22a2204c18440bb820a3c0a050c48922d102762e485d1072a1b92040c48b010200a49668aba8137148429f4097986e0b8c37640858752111a01ac03516c901ee372826480e714c459640718af22efa037ce7d132d01b60dd8ad880d73a6406d809c8083024c8fb401584a6046c04991f28027005400985b70a62004a00ac00702421be4344905f0f1d004e0208013002a1d12009c0150026001c39f401380d600543f4806d05a6004c3a681b701fe05e43a0832300de01b46988dd3019e3592009c0150fd2004c249849101361d22027cefb1fa100563f4801300e60054003808500f6123c027872f0e621c643968e750da619ec82f871c809f021400380150082048402787d10f422e143238f77012d013e02080850fd201ec247806f00da013c3d1879f099e114c0da8f86809f013c04287e900f6123c037807300da028403887ca81432e140db864d0d3e3bca03dc007024202143f4804f0bd20054020807b01421f0c56c85550f05028687087d10b3a1e8203dc0150026) (ReplayFast.packedGroup 6 0x1c008818312520194588803303060ff40ed80951626166c0894011802201945888095162603e40038943141e21d407f90a880672c040328b11073a004407c80951626027479381db07fa42a407d8097010640e4019409d812e01945888095162604e45034097873a0194588809f022e00440328b1106421c04336800b07921fca041c0650103045c588407381761b7a032c0110be20954583403181fe0414430402b81f6041c0188ad480230044588802b000e019440381cb125d019608b802b80ca00ac2988073006203ec1ce901f136501ce1fe81db000e24a47b5899480cb019404f85350302226c3f982151185019601580070a62226c0ff8894805700ac4d8403382722b9a015c531000e250c0e68874802300ac008849115d100ae0088493026200ac0198861133a0aec79886730cfa03144fd403380220474015c007128624a40c1889480230194008848f000e00ac7bd8942805700ac04f83c9023e1b7c05d899c80573dec43a40118056004401940659ef62bf2019c12d162500ae04f8007127a269c572811f10dd00460038011005623cc093902d120500ae008802b01fe2074852882e805713542d2802b103a049c77386730d8a1212015ce3b224e1b7c786854712d90046003812110e626bc15d8f310ce619f40628a16801b025c006400f8056051a006c011001a15fc7fb800f006608ac296806a806717247fb800d0b9e17445dd8d5107de04ec5f9400f8b2a164c29f8517001a08ec121822f001a003c7b08c0b188a00044e28b82805702ec3194011802202d200acad9020a0482008c5970022003400785cf0ba217242cc84f701b648e411b822b1ec2079c13a87ef17322e545cb81f70005004600685950b2e0044632809f002a0f8c95c8c60802b003c622800d0b2a164c00a8c6c802300340078c450b2a164c0088015847614fc605822f0a2e00044e28f61170500462c9859518da2a7c00680db001e14ac8c7400d813e003400a800f0b2a164c0158b4b00222d6c0198249168e14fc28b89c51ade2cda019c5950b2e00ac0088b5b07424402008c01100562d8c1f18b6b257a00440158b6307c62dac2ca85930a7e14845b784230a2e0034068801516962d1c04b817b167a068c5b3402b802200ac04b8bc5027e2fea015c00d002a0f941f4802b1856308c0328563185d00ae1f2802b131a08e4630859706a500ae00683e5002a004400785950b26165c124853f0056303c1d0809714de2eb409e8b948057145c13d83e5001e4b2c960865b0c06184c0158521012e321c5e0842302f2320a015d0690b2e16642ca8ca3078e173c6b784190006122c09e8b76801b0054008800f0b2a164c2cb8c4f16a23064006860d1e9e027c1f283e9189631541a980650a7e301c62c928c801b003c0068c4b0b9e16542cb83c7074235bc53784191732122c09e8bb6802b004401585950b2600540198a9f192900ce1168c64802b020c1168073001e005401585d101020dd418f8e7704da02c462a8c13187e00cc13c81c3258e195c3374081810608b400a802b013a39dc18380810ad6003c0644081801e004462a820501010276041822d001e00ac2e8807304da02c462a85c90ac6027464f8b29254902c62ca85930a62236a04ec00f0b9231542b18c9f053a153442d877a8107003c039802b040e093a039c00f043e311410f82230ad631b200ac09d16d6003c00a8b50805701cc01580110a4a14ac64a80818ac6327a039c02b001e149462a402b801e00ac0088565189d00ae00885610ad614ac64b4015802215ac5b140118022164c2ca80728023020c00a800f0b2a164c008853f16520924451802b1d310046040801101b2020c0618015001e145c06580b10c520914967829b209208d2058c00f045a025c05880c997de04fc5db40b1816203242148425185e323c4e2929b1719032606480d717d22ea40d1817a81af03240cc817b027e2ec2065cc03012e032a040c0111f32020a008c083002a003c2e485e10102004459440818b92178400a800f0b2a164c06f853f0722164c2cb849f010217242f0842f0b2e01bc08a80d71a6a1b9208ac00f0ba209d42ca859311b5037e217800f049214ac631802b07b5036604180c318d22ffc0a0813f17463e0c5e440c396d62d0c5b3809d033216542c98b6b0a7e145c00a8b47001e2d445a589c502fe2cdc212929b16bd02761168b548107030c0418015001e093c1248219001e0272061c083002a003c04b85830a4a140418b809c81632eb409f8be4812f164c2cb83828107081c0418b6b0b9e300c06c8386810717241038c7d001e31542e8839518060ddc2ca8a38810316542c9859701860ff43f54015a586020c11c801516d608e42ca857f0b92087c0408c9f0a5a178402640818afa02045e6813f1805005621680830afa037c040809f0106173c2ca85d10afa17242cb8599016230dc04b811b002a03a4197844481bf16542bf85930a5e2a7c10f852c81370f9c04f40838b26165c24d848b046901363718b26802316542c9809a801f4b3400780df0b2a17442cb82b5009a0044112822916aa31b439183d7203604541ea809f252a0f9c041851918c104560d4809e8023037c1eb800f07f602bc026800f056a0ab42e885c90022045411f8b5507262fcc3dd87f8822b01345b58c0301b3122c065c13f1799)) (q (ReplayFast.packedGroup 6 0xc402a81f3000e02f421884c901221cd48dd804903ea496c0f2808d029a15d41118313234a022c8f0834902fd0246019805503ca07cc05e8031009207d4111823b04b2496c00384310fc6278c0ee817b25c502361118031017a188c08c40558066132401880bd00920e1c01980d5006202f400387e300aa023421891ba811b00cc01884c9017a0124048841880ab00c406a87e30b5e02340488161006613241e0841b087e007c0188219017a043c86a805508ae07c493f408d806600c42d78161000e02f421880d500de086419086f700920604827808d0022058c045817302fe15bc1b98ffd0315060601980310b5e058400380bd01aa01bc10c8049011605ec0c3817f06e6167c0c0818b93a622320c0c033006216bc0b080bd08b6022c024806f01aa08640bd818702fe0dcc19086f71ffa49fc008417f86421bdc07c803302f241540088ffd15e105ee00380bd006610c4037832907b105e605e806f0e0d05d6008817395e20c8437b80070b3e3ff41a041719bce398c2518e5e82d310c474a410f8066132491c8b730dc23d8486a40d5806600c405e804904ee062c1ee40bd817a035401880f9000e048446c84af143903ee1a28093070103b622b8010817b0354019803101f2001c05e83bf03b607a40fd814d01f6447409040d59582035446040c18066001c0b4406f80620c8437c8f0d00de00cc00388ad01da236203ec00700fa0ff2037c03100de00cc005879880df0c7c3bc40338182043c0ec81f500661bfc32e86f91e1a14c413b839d00de05c479c82d70aee281428d89fe82e3043c06080d5000e3f2a052cfd10aba02920b4c8ad01db0bfc09040bd817a03b41bf87610319055e3708010829f102c032414d8992483c2d5414b896200420a3d0550021050e17885fd13ed04fe7fa81bc827b3234008404f809e3e4209cc1ed155d04c64e48a2506aa2cd2019c321006504b62f784f6824b276c12483350191048e21a80d8823b32ec2518cf4822f0d148f9411583be027a089c4910bde041c60888fe820f001c2df88ff18120362006c00d04a103960068eea81bf003417440d9801a0c2a06bc00d03dd03460068b0e8197003422f40c9801a0e9a062c00d0f25030e00685ac817f00340d840b5801a48c2058c00d1d21027600691b2812f00348f34095801a469a043c00d09e5020e00681d0810300347584065801a1642030c1bd142d015e6e18e07027e33c2023c09f110201062168362806300cc003803103b607d40cf403b883210b48a04033806203b4019803b061214243c482dc807700c4076803303da043a019c0310076001c0768531024200cc0ff89728077001c01d812113462964434403b8a62001c09082a510423f2480f403183fa236403f81bf00760254020803100fe027c20f8f01008e1be47868404808f3f340088f010df2192402384c908ae12cc0a481b91111011e04a880b15ba3c0437c8f0d139e0fc201dc0410b5e127c01d849c8083011c02084c70be6025402b80fb010e0abc10788ef088a13da02bc53100ae00c48548a1c808300342f9833d00823a4404989611e8a2e447d3827280af025459740478a6200c444481cd001a00c4444833d038e07bc00884c51b9e41942988971029a4a645f0824317b100c603f8954805714cc04f4011960e234400881ed156d005e85b83dc8023027c00880171612005c008802b03ea234a015c017002200ac01880071572130c21883bf06fe482a008c877008e03fc01584e70c7600440d9900d0e363e3c2da8a59243a486c13e86f90dee1c0415f82c10c921b1431b8d1b028e050c30a8063034205c40ab863f0c86190431680bf02ea04a41ac84dd201500460088a56808f001c43b8011122200ac2738017129218ec2da87030d1e011c7858b13112a17ac1558942808f001c481403190ee005c003802b09ce00441a180311222252449781b30c7601bc38585b516261be43808295217e192431b81730286066c072920102ad00c604080178056124400b80310926015c0d98861008e00ac348881d0e9e21d202bc02b0922005c0188493008e0044522869112fe1d3c52a40318022052c5254017808e00ac2498031000e046c2488d650b76005c56580bb0c66051c19189a7057643f41f38d70802f0044003802b0926046c02380311aca139c041805700c2018c19180650c661a6c3638143024e048c092897f133a20746d28fc321ee15c422786bb0d8615dc15f864f02e6055c31f86450c82005c32a83b5073e11fc21284e102ea0d441be4083800e00ac249811b008e00c46b285bb0bde051c31990f300cb00c47868ee70d7a3f0c4ce4047800e00ac023874f1285011e0038047127a00444888807036600ac4798127092624bc1a190f51ea1011e248802a806714c495890388057004452b8033000e00ac40381b71206011c5898a93089610e44a485e9128601941a5825511e501960038807036e2012023c02b000e201c4818033128606dc1a68103128a09dc44a402b806621dc0db804716262a4c21c844b005613c436f8f0d0bd2019412a8f311365019691d8a0e80572c2450988d3157200ac21c81b70a8e40fc33c404791f62842019cafd000e04840088a1714a621cc47d8b130022294c003812110e6285c48c89af01fe011c33a88cd0e060c8455a8b030bd20eba008c8d10066) (ReplayFast.packedGroup 6 0x5a4090405b82ce05d4031805b024a2b6452283ed1345016e0ba89a3024a002c02d800700e2018c2f48a4515b206dc0ba816708fa067408d81271a8e1fbc0ca82f515b501c603183cd02cd016e0ba89a500c62b640b38e3b00b5018e0ba816700c6002c08980071276269409288511489018e092800702ce1694522817501fe23c41a78127036601c47b4810309ba137c34e86990c6a1a04740814505f60bdc8588063058a0a240b740ff801604940ba8167148a06cc84e80ff029e16ec003811b08fa05ec4d085430056064a0bdc99f04ee22620a7c007029d05d6092800b064605ec003811b0e9e29140ba893282f7059c23e849682eb06cc0bf4167824a002c522817502f62b343e0899b0a7a001c19182090c4a24b457b8acf02ce27e20bdc00b024a05d4522800702f6267c24a832309222b640db811b02ff03fc6b2417b801605d40bd8323134505ee092800b0a7a124403680070236380c2048d65005603fc0aa8209074905d6092800b148a05ec003892d213a3cc45678f0d02e90436061810c82f705e40928ad9148a06cc00380c3100a2f3c1a586df1e1a3cc448041798922002a0bac5e90226242c56c41738646002a092c00b06560492007c0d7001d049600585f1185a049446c4169802a43f2067c53d0015008e25b8022812f03a406780c1012e10520aec5c504b2319c7b0815c82c738643318e3c82c3134c045415d850a036c165414b81861cea048c4d3012230540a541259ef6002a020c01d0081047600e927d22d211ea019c03302a604740ae809b024a32f20aece67094637a208ec0d501a604720a9c15301aa034c67b415399fe026c7354033822a203406b8032829f046c6b2400f820a003a016c00b005a426a0a6c00b0a6e2cec84d413fa3224a8472180d71c8901b60368a44821714ec005404f8d06013c26c8149028d011e0768046817f4aac0a7810b017e03f2098c61d082600ee01d844080fb163421a852c80df337c03780d7016e3a74721406f9bf6337c70281411e86361a00ec48f003a01ba019cded1ce2128c737401d891e00745fb807c803b123c00e81f508ee04c41df837f0066482a098c48f00f9049667d84a319fd03c60788e4e823f36646d084a31abd004605080108233363c08c91911b11046606992a11b1501c60388dd4822b34045f68cbe821f124c00540f99b7604ec6ff40f19ca2128c6f2402d8e4611bc27d83bd078a14bc2478b3b042600b407c8065012a03c480885a104423fea07cc5c31d2d00c6018848f209900c6037803104ee0072023c08d029500c6023803113962a7a023c04700621c8c297802b08820efc4de81eb21e5011e01887230a5e0bc4015833308820efc58b800712a611bc23c848f15ee0a1409b81271c760db408a80f91656054c2f48767008e049207cc00712a62bdc15d8b1709aa252c7fc834f0656299a018c493005600c2077c49b0bde16f424d409f87d6027a06bc3e5013d018e031809e81ab0fa404f40d387c6027a061c439013d03062508f1a802312cc00840bd896a0042052c4b90021025e1fc801081231304008408d897a0042045c45d0021021e2e08010810713340d3407f81a60572030c5bf064d015606d8266809748e423d8496809303941ed40478b7e020c365402f81ca0542006c0610241002e1ce800d005e002c0248047069a015441d804a806300c4598404b80622242024c03114e5011e0188a24805f00c459a400b806200740058b21006201f40c18b2c801700c402a8a250016139c024400b8062007419e800d0fd628940058ae100aa224400381210d922b1c59680d7175612fc3c58047164211749178679027e193409880971786046c21381490371002e018840d0062003400e8a25166a22440178b2100962bec00589c9013e01fc08f8120805f00c400e84bd0b824104596400d80620034512401d80622392006c031000e048415e8055005e2c8400e8a73112203fc2aa82d7002219e43269119029234a4018802f1642007453985ed00aa224400381210b7e272471d8afb0bc23acc6468433001a1002017c031144a00c4037801d14e600bc26181e311c90076018806f003a2c842f588e505ea2b1a00ec031144a001c0908055112206dc00e8ae10d9248bc20e83791dba3c34008814915f61a6c60d876d06f9007601888e5003a03ba03ec031158d00be018802f002217ac003812100aa22440e98ae080df00c4596405580621032024c0311642004444880070aaa0482023c031166a2c840258afa80670eec0e4403180de07f401983210df23c3401880c0806701bc019809f017a00c40038347008e030c0188b19017a01bc285844a808f01bc19087030d1e00c446e88b1014a22aa019c3210df23c3403e803180620d5c1fe4031806602f4018804900aa07d492d808b0bd607cc00384310992021c39a91bb03ca39ec0238239043e0e1c30e91fd096213e40ba408b806600c405e84c9010e012427b925a810f00cc05e80310092001c0b44047806602f4018804901f201540fa925b03e6132400385af011a31bc045843f010e380c0348269008e33a43da847902821812045c033006202f402484c9070e00cc0188055000e02f421884c90e6a078404680f91ca601240fa925b04324694045834902f21fc42b18e3f04d61062046c08d00aa07d40e2408d8066))) (q (q (ReplayFast.packedGroup 6 0x204003801d004603bc02f85c30b9617345208e9f0226006c024807900f6022401a854e8113093407c83da80f73d8496f4079805e033c00e802300df145444982e7043602ac8234049805e033c0fa82f905cd00ee01780cf0a8600ac0e3402f810202244db8089005e01bc024803b00f201ec0a589bc80f301e40dd8089005e01bc024803b000e055404884ed0dba3a0484c808f9342041447b408980f201bc024802f0076001c2d3834f022e06ec6198091101601ea03cc081028a01240ac802f00de00ec03c810500f6052c054407b800e024408d826300d641d203cc007025901be04084970093007401d8197000e007401785d700763fec79491330092001406b83df1712339c67588ef0bb201ba024c01d00764a82020c17f05fa0f6a01ac0b9009100be01a803b0b7e001c017818a806b00ec040803508fa2c8c06192a1000900d6020865301022c8c57a80c3003a00d456d405f96461104061800480830204020816300f6001c00e8159028a04b40618105000a110408481bf0361010623e803b034e01ea01dcac1011201040408131003a042c07785cb00760074888805f00d203ec26d80f916e1017e08580ef222217342e580ab1e2e11e403c805e8113010408580ef000e037421b8093027e023c0448f171e52083202fc05f01f5023e21b810b01de001c0478d2324ea411c4498f2901f6085c02f408f886e042c07785c30cbe3d8404780fb02720a3c24380c9048d03ee0858007049a093c10981ac8127042c07785cd0b96024c8018f3d07463c440c740dd8082020408580ef0b96001c07d8081000a1f6c020810b01de17342e5800701ba04cc126824f04260bca06ec0dd0271010608b80c30102042c07785cb0082001c4058118808300140038040827f020424b4131821603bc2e58007187603ec794801d0261045e0408b1881f7024c252811701f504660038109823604060d08d648123058404840f3818622fa073c1a91645020604080e702f2002c0cb83df11de04fc66f40e7800e002c08780e70202046c0bc81191a963fec7b08003047609041178d731b0203cc000410189ca05541a7805102020562073c17b01de020407380cf001615340268dc08103043c04040e78016053c7b084c7021e001c0738d5102120d147df8db68353150c58f40f7833202dc0de40f581ee03d40324143828606a44cc4125899e13645914023819e07a40114113819e0c6a036c12500d9014609280508017044c0054107820e002a0a1c12502850116092804482b7056c00541c9824a0ca201bc125006d01860928060838f0a0c00541c59d2e002a02fc12500bd014e029800a837f1d9c00541bd86b6002a0dcc55f001506de09288b28367082400541b1824a22c20d7c12505c106ae0928482835304942fe41a791fe002a0d0c1251085067e12a800a833b04947ec419b824a06ba0ccc1250db50656604800a8327049417741919356002a0c6c1252389062e890800a830f41e40054183a182002a0c0c625001505fe2f4800a82f717bc0054175824a205a0b7c12514d105a6092898482cf04944254163824a293a0acc1251489053e092836a828b049452e4139824a0ada096c125122903fe29b800a81e316ec00540ef8b7a002a063c1251301028e092898880f7049453640738b72002a01cc125104d00d60398bce804f2bd42698aea802700140098d830072367401a822b046e35ec6ba81c11ec2000c013802b258100d607780348073056400540358016001401a85bb1b3900d601a800b000a0c8c654809b025a365201ac005045635ec11b8d750382004c6c182431b3a3d8400185611b3e009c96085171711009e01c80a28027002c002823f00261244249823d19523674078809b0c3a36541d08fd68027001411e80ef0016049400282251af608c46ba80350c1a3d3c06381c1047a0c8c5d080ff026e04d441c8191004e366c6c98013050e10940e780f100f6365c28b83b081ff001411e8074806b002c0638005047a32a411f8d9d064600d407f8d95003a04b65b880b7026e01d2063c005047a32a40638d6c81ff001411e80ef092d03c60058ca9000a16ec0788d831b3a026c6ca9191167614ac2b08d9e81e303c400284fb206503e6092832481e3001411e8d9d1952026c6ca919101df122c03a40eb82722b6a074c0e901d5016e02d886481d7016c40c40e9932607b444c401180160c8c5a6801081cf002c263812c8153049453340818016124429d80ee80e30f7c1ed801d216d010e32c8f290a0e0252002cdff000e0014672814113ba362c245861d23c21ea407880b7028e42dc1ec400580160494003807101f2362c0218dff24723d8444580ab0152350471e80810226124c944916f023603a42638de504160d141b7825b1c8a001471a408180e203e46c58081092e48e405680a907b218740148047018203c2040c00b000e01c407c8d8b003a046c04085bd0b9617340994081800e01c407c8d8b247202b400e928901d6118485b8c67010101c6092800b000e37fc0388d8b01ce007424880151ec206d40dd8d4100a208342de822f047609040b1800081cf002c073800700e2362c8f08f61092e4a1c0c2874f1015039e005812523c2001c0388dff18ce124c1888f61250e0e2c0c2853d04120e240158e5280e3039c944801d0f5202a491c406395b2) (ReplayFast.packedGroup 6 0x6da004c001118d000e0058003066600140bf819880070004003800b03060d2424b80191ec2002400e801f000a009c01180250052048400a8013000600b40698d7d1aee07dc6c2402d830a1f5c87e82bb103d00a600080070016060c1a4849700323d84004801d030a008c061801302da014440285150341007e000815915b201b40618804803b05fc600801c80130004004800b092e05fc600815b0b7e019407a80c10115007600080070b7e025494440098002002c24b80190046163c7b080250012003413792e902fe0bf4042401982fe0bf4243800d010a00cc052400d800a05fc0ad8198801316fc0bf8c01016a19dc0c14001801a000400d801d0012041a006c0010036001407b4001800a007400c800101b601a400f8e948003006400e8021001a053c014847908ea00c419d8001169a00f408f8171022a06ac0a084cf1c2500a600e8019005a0034273814f037606d40b1802f006e132c014811d099e015a01bc03902ce42940ba402f805e066a016c007071e00b2017c01d0356006400684e70052133c3008007005900a600d8087028e011c0ab817d0051006600e8021001a053c01785870b16163c2378471014203b422c80190356133c01b81530675006600c8037804e44c4068402f8042053c01784c908ea050c00c80251ec2008c0fc851511b100be010801d000e0034273814f0c3a018406c80ad016e04dc017803708f2411c03a80a700ae03542748cc4806f008400e804b003100be00e80070c3a018406c80b7026e02b40598123008e00bc010800d09ce06ac2678037028600ec23d804b012e00ca01dc02108f2411c19d80d5195500de010801d1c1a37240dd813b006e004c23c80be805f0074003928307ba0184072400d801a043c0d7400d821e00740068aec805b10b406c400d873a043c7c48a1716461694016804f005e0234006402f8b4a114c09286a10bbe075c388400d96460b4c0108a17029e051c0008149001a20a4929867b0e2a177409d85611b8900b606389411dde051c4c5867e80230aec38787110e2a3c34340868f05ae492c5f8400180220002013c22b0001009611e8000804708dc000402181e2000200dc0730001006600c801b01a6035c679401b99de026c73040199cb633b406a8e5c802f014c52081c4801315240c5400582e60006002801d0002001400e802501660f62000c001001605fc2df801b000e067c03340058002002c24b817f05fa00140c8818b07aa1542002c00103020104290818a80030e74000817b003606542a68005033e043c0bc8007009a041400b8d90800b006c000810f02f6067c002805b000205ec00d8195021e067c2a6867118e602c4560400580360004087817b033e2312000c0050002006c10c810b0f6a273400485d301fa01f42a940098036000410c810b000a1ed412c8009033a0062004c01b000e02bc09780088033006c18a92e309160312002c001000a008400d80070622006400e81950b86019a00cc10b1ec2006c077824b041900160008021000a10dc6a880db089202cc00c81a1000e0d7a00cc01b000e00740ae8066800b00040028021000e006400e811b018600540804021803606e427d80ff210e170c10e8ec70442053405a802306221baa00cc01b000e0c4424b8021001306cc03340018036001c00c801d0002002464082330442036c2ab8669000a4a24061801502550026004801b005a329c00c847d05e2122c60a8cb119ce338c02c80e3034604a4212862d004e05943ed809919ba330c0708cea804f00242a68026805b006400d800103b6011400e800718ea02741d68e9902a200240134001801200b40178001199d00b600c848b003602b421683d1086a072418a803b1ec2089c3059047146e00b201dc00919ce1c146758cdf0bb22c8a000c0190036122c004847d05e2001c74e807107b60e6c0178ce11962339c653803f00b2068c07181290c5605dc0e081c300023f8c66b402f80320f6c00f800700e23a7460a848b003a3d84034806b082a155c0c6800500be04840b58db720fe04141a68158801300640048e99003a001c85b848b1b55002600c848b000a035c6dc8019000a0354245800900ba001c7fd8043034900b622080f30009009e38280e719d500862c385c504b201fc3c640198032033c34240198036001c2b9802d0032019c6358125004d006600c8021004a185a016c4970036001c043814700ee019a014c0df0881006e00d802d026a04dc01480b707b100b6245801b805e033c02a81b909f63b1c2e585c30076006c23e8181010218745b883d301662b5c07a80bd024a125c0168e5480ab0154017803b03ea006c23e80cf076e0f7c07c824c80ab006c23e8196807700bc0679087221601ba00dc02f0036058c01d908700f100ee01781f5003606da011c01d03a9006e01780cf003613ec7639087004600740168479167636fc6c7822102bd008e00d8081092e00bc06781b909f63b1c1d9908703d208742e685cb0b86020400381d51d3e044c065809501ea0ae403180c3000a062402a8262803700bc00d8af700f2076c0fa8023113a001c0888120804700bc067818111c5006e01780cf0302020401d801b135a008c577404981761a6c01ac6df0057456c2b48bce804700bc0678181010200ac061800522161f6c45c821b1c8d006e01780cf0302)) (q (ReplayFast.packedGroup 4 0x340bc810306fa1a74340800f000204140ac808f17a22bda007c00102f205ec0048121020a005c40580eb11890036000810d0029002e000812100120414001819280130e740058009000a05a2005c009001a003c0058009000a227a005c00b003a004c04181ed1439004e00d80131b4a27d2009c01315610076009800b00120074002896b0d46206a00ec01b001200140bd8da5132e0bd44b8401b8012001400cc0011345004e0bc800d0012003e00289b8801b00240008005001a1a6c05d89a2801b0004002800d01d2267a006c0bb0069002e0008009000600340bc800b000a269402489ba801b00040048003001a00144d2400d8006002400680051b4a25da006c009000600144d6400b8012000c00280a2801300040048159057643f41d981b7030e05ba004cee71e1a1a6c3398e810d5e0004001800900163b9c786869b0cf219b4567817900562b62005c0011dce19cc33e8127089a2fc450240099dce19e43308f0d0d3619b43398e8105763f0c87e8003001205e400586af1645002e0dd800f179d002600d80030d5e2acc57a82f51195000e0008003001a00241e3817f18021c22004c0010016125c09e8003076605fc00982f50011004e0008007000a000c005849704ae348c16885bf02fe300405a40098012119c35e88d71216) (q (ReplayFast.packedGroup 1 0x484082800315c600040058121001204140ac800d0276050400c801121622fc406686810d561a741bd85610ac6027a006c0010012048408281590016) (ReplayFast.packedGroup 0 0x42001c00280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29215 : (runProg 6 (evenMask 217) (s29215,get4 s29215 0) p29215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s29215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4940 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R (R (R Z5547 u53 53) u93 93) u117 117),Z909,Z909⟩,⟨(R Z1920 u117 117),(R (R Z6340 u80 80) u111 111),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3325,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3325,Z3325⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5038 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1141 7),(R Z5664 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6600,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3575⟩,⟨⟨(R u12 Z453 12),(R Z5330 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1370,(R (R Z5819 u53 53) u117 117),Z1370,Z1370⟩,⟨(R u121 Z2547 121),(R Z6881 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨Z687,Z5436,Z687,Z687⟩,⟨(R (R Z1631 u28 28) u64 64),Z6060,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2952 121),(R Z7118 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4379 u38 38) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4962 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R (R Z5576 u50 50) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z6416,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z313 7),(R Z5220 u22 22),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1177,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),Z1177,Z1177⟩,⟨Z2295,Z6712,Z2295,Z2295⟩,Z3619⟩,⟨⟨Z493,(R Z5358 u100 100),Z493,Z493⟩,⟨Z1427,(R (R Z5848 u53 53) u117 117),Z1427,Z1427⟩,⟨(R u99 Z2645 99),Z6901,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z4072⟩,⟨⟨(R u7 Z722 7),Z5468,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6152,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z3022 57),(R Z7170 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4984,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1015 84),Z5609,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6488,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3446,Z7704,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2384 126),(R Z6782 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3713⟩,⟨⟨(R u12 Z557 12),Z5390,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1544 126),Z5968,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩,(R Z4195 u22 22)⟩,⟨⟨(R u1 Z814 1),(R Z5497 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4556⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5013,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5634 u53 53) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z6538 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3505,Z7789,Z3505,Z3505⟩⟩,⟨⟨Z387,(R Z5305 u22 22),Z387,Z387⟩,⟨Z1322,(R (R Z5784 u53 53) u117 117),Z1322,Z1322⟩,⟨Z2425,(R Z6840 u28 28),Z2425,Z2425⟩,Z3760⟩,⟨⟨(R Z649 u93 93),Z5417,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1588,Z6008,Z1588,Z1588⟩,⟨(R u56 Z2885 56),(R Z7070 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4276⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5519 u93 93),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6288,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z3258 u111 111) u123 123),Z7338,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4945,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R (R Z5553 u50 50) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,Z6360,Z1951,Z1951⟩,⟨Z3339,(R Z7459 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z288,(R (R (R Z5043 u50 50) u53 53) u117 117),Z288,Z288⟩,⟨(R u7 Z1148 7),(R Z5672 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2219 108),Z6628,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3591⟩,⟨⟨Z472,(R Z5338 u93 93),Z472,Z472⟩,⟨Z1378,(R Z5826 u50 50),Z1378,Z1378⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,Z3875⟩,⟨⟨(R Z701 u80 80),Z5442,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1637,Z6084,Z1637,Z1637⟩,⟨(R u121 Z2960 121),(R Z7129 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4967 u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),(R Z5586 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1997 7),(R Z6440 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3422,(R (R Z7594 u28 28) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5227 u22 22) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6743,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3653⟩,⟨⟨Z519,(R Z5365 u38 38),Z519,Z519⟩,⟨(R u84 Z1435 84),(R Z5855 u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u99 Z2655 99),Z6923,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z4083⟩,⟨⟨(R u71 Z745 71),Z5476,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6174 u80 80),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z3032 57),(R Z7191 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4461⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4989,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),Z5616,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6500,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3452,(R Z7740 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z340 7),(R Z5275 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5749 u38 38) u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2391 126),(R Z6788 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3719⟩,⟨⟨Z599,Z5395,Z599,Z599⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨Z2868,Z7042,Z2868,Z2868⟩,(R Z4215 u22 22)⟩,⟨⟨(R u65 Z843 65),(R (R Z5504 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R Z6222 u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z3200 126),(R Z7284 u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4587⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z5017 u53 53) u117 117),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z1113,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1113,Z1113⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6558 u28 28) u111 111),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3524,Z7806,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z418 65),(R Z5312 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,(R (R Z5792 u53 53) u117 117),Z1337,Z1337⟩,⟨Z2463,(R Z6846 u28 28),Z2463,Z2463⟩,Z3789⟩,⟨⟨Z653,(R Z5421 u93 93),Z653,Z653⟩,⟨(R Z1600 u93 93),(R Z6020 u111 111),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7074 u80 80),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,Z4307⟩,⟨⟨(R u84 Z894 84),(R (R Z5524 u93 93) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1837,(R Z6298 u80 80),Z1837,Z1837⟩,⟨(R u126 Z3291 126),Z7372,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R (R Z4715 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4950,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1968,Z6384,Z1968,Z1968⟩,⟨Z3372,(R Z7482 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z292,(R (R Z5052 u53 53) u117 117),Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5680 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2274 108),Z6672,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3608⟩,⟨⟨Z484,Z5344,Z484,Z484⟩,⟨(R Z1390 u123 123),(R (R Z5833 u53 53) u117 117),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2610,(R Z6891 u28 28),Z2610,Z2610⟩,Z3883⟩,⟨⟨Z705,(R Z5452 u100 100),Z705,Z705⟩,⟨Z1654,Z6108,Z1654,Z1654⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7136 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R (R (R Z4408 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4972 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z5593 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6448,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3428,Z7607,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5241 u22 22) u50 50),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2342 u111 111),(R Z6754 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3670⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5375,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1464,(R (R Z5864 u53 53) u117 117),Z1464,Z1464⟩,⟨(R u56 Z2671 56),(R (R Z6936 u28 28) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4095⟩,⟨⟨(R u12 Z769 12),(R Z5482 u50 50),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u65 Z1704 65),Z6182,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7197 u80 80),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4996 u50 50) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5624,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6516,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3472,(R (R Z7760 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u93 93),Z5761,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2403,(R Z6808 u28 28),Z2403,Z2403⟩,Z3737⟩,⟨⟨Z620,Z5402,Z620,Z620⟩,⟨Z1562,Z5986,Z1562,Z1562⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7053 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4247 u22 22)⟩,⟨⟨(R u65 Z851 65),(R (R Z5510 u38 38) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1802 99),(R Z6236 u80 80),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u126 Z3206 126),(R Z7295 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5025 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u118 118),Z5645,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2166 108),(R Z6566 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3548,(R Z7846 u111 111),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z427 65),Z5317,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1341,Z1341⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6853 u111 111),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R Z673 u30 30),(R (R Z5425 u50 50) u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1604,Z6028,Z1604,Z1604⟩,⟨(R u57 Z2940 57),(R Z7080 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4335⟩,⟨⟨(R u84 Z901 84),(R (R Z5531 u93 93) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1882,(R Z6308 u80 80),Z1882,Z1882⟩,⟨(R u126 Z3303 126),(R Z7429 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4927 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4956,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),(R Z5570 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1975 u118 118),Z6406,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3378,(R Z7526 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z296,(R Z5212 u22 22),Z296,Z296⟩,⟨(R u71 Z1171 71),(R (R (R Z5689 u53 53) u100 100) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6688,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3614⟩,⟨⟨(R Z488 u76 76),Z5350,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1421,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1421,Z1421⟩,⟨Z2620,Z6896,Z2620,Z2620⟩,Z4059⟩,⟨⟨(R u7 Z714 7),(R Z5463 u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u80 80),Z6126,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7161,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4979 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R (R Z5602 u38 38) u50 50),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u56 Z2047 56),Z6472,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3439,(R Z7679 u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5253 u22 22) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5730 u38 38),Z1235,Z1235⟩,⟨(R Z2347 u111 111),Z6767,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3696⟩,⟨⟨(R Z545 u67 67),Z5380,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5956,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u84 Z2696 84),(R Z6961 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4115⟩,⟨⟨(R u12 Z775 12),(R (R Z5490 u53 53) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1743,Z6192,Z1743,Z1743⟩,⟨(R u108 Z3116 108),(R Z7249 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4519 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5001 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),Z5630,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2117 121),Z6530,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7768 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5770 u53 53) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z6824,Z2413,Z2413⟩,Z3756⟩,⟨⟨Z629,(R Z5407 u50 50),Z629,Z629⟩,⟨Z1579,Z5996,Z1579,Z1579⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7059,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4268 u100 100)⟩,⟨⟨Z859,(R Z5514 u93 93),Z859,Z859⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z6256 u28 28),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨Z3231,(R Z7302 u80 80),Z3231,Z3231⟩,Z4647⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5034,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2177 108),Z6584,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3569⟩,⟨⟨Z436,(R (R Z5323 u53 53) u117 117),Z436,Z436⟩,⟨(R Z1363 u28 28),Z5810,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,Z6861,Z2507,Z2507⟩,Z3859⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5432 u38 38),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6036,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z5542 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,(R Z6328 u80 80),Z1899,Z1899⟩,⟨Z3319,(R Z7443 u80 80),Z3319,Z3319⟩,(R Z4935 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4941 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,(R Z5549 u93 93),Z910,Z910⟩,⟨(R Z1921 u117 117),(R Z6342 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3326,(R (R Z7451 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5040,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1143 7),(R Z5667 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z6618 u111 111),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3578⟩,⟨⟨(R u12 Z454 12),(R Z5332 u93 93),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1372,Z5821,Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨Z696,(R Z5437 u50 50),Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6062 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2953 121),Z7123,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4964,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3386,(R Z7589 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5222 u22 22) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5696 u50 50) u100 100),Z1182,Z1182⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,Z3620⟩,⟨⟨(R u12 Z497 12),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u84 Z1429 84),(R (R Z5849 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2646,Z6919,Z2646,Z2646⟩,(R Z4076 u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5469 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z6158 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3029 57),Z7172,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4985 u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),Z5610,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2078 u100 100),Z6492,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3447,(R Z7733 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z337 7),(R Z5269 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5741 u38 38) u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3715⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z5391 u50 50),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1545 126),(R Z5970 u80 80),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u56 Z2830 56),(R Z6999 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4199 u22 22) u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5498 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6212,Z1757,Z1757⟩,⟨(R u126 Z3195 126),(R Z7262 u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4559⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5014,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1103,Z5636,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6548 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3517,(R Z7794 u111 111),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z389 1),(R Z5306 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5785 u53 53) u117 117),Z1328,Z1328⟩,⟨Z2426,(R Z6842 u28 28),Z2426,Z2426⟩,Z3762⟩,⟨⟨(R Z650 u93 93),(R Z5418 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1589,Z6010,Z1589,Z1589⟩,⟨(R u56 Z2888 56),(R Z7071 u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4279⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z5520 u93 93),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1830,Z6292,Z1830,Z1830⟩,⟨(R Z3259 u123 123),(R Z7340 u111 111),(R Z3259 u123 123),(R Z3259 u123 123)⟩,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4946 u50 50),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z940 u20 20),(R Z5558 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1952,(R Z6362 u28 28),Z1952,Z1952⟩,⟨Z3341,(R Z7466 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z289,(R Z5045 u50 50),Z289,Z289⟩,⟨(R u7 Z1149 7),(R Z5673 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6656,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3593⟩,⟨⟨Z473,(R Z5339 u93 93),Z473,Z473⟩,⟨Z1381,(R Z5827 u50 50),Z1381,Z1381⟩,⟨Z2602,Z6888,Z2602,Z2602⟩,Z3880⟩,⟨⟨(R Z702 u80 80),(R Z5446 u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1639,(R Z6092 u111 111),Z1639,Z1639⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4968 u38 38) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),(R Z5588 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),Z6442,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3424,(R Z7595 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R (R Z5704 u53 53) u100 100) u117 117),Z1210,Z1210⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6745 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3660⟩,⟨⟨Z531,(R (R (R Z5369 u38 38) u53 53) u117 117),Z531,Z531⟩,⟨(R u84 Z1438 84),(R Z5856 u50 50),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u99 Z2658 99),Z6924,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4084⟩,⟨⟨(R u71 Z748 71),(R (R Z5477 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6176 u80 80),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z3033 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1020 84),Z5617,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6502,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3454,(R Z7743 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z341 7),(R Z5284 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2393 126),(R (R Z6790 u80 80) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3722⟩,⟨⟨Z603,Z5396,Z603,Z603⟩,⟨Z1554,Z5978,Z1554,Z1554⟩,⟨Z2869,(R Z7043 u28 28),Z2869,Z2869⟩,(R Z4219 u22 22)⟩,⟨⟨(R u65 Z845 65),(R (R Z5505 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),(R Z6224 u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z3202 126),Z7285,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4595⟩⟩,⟨⟨⟨Z194,Z5019,Z194,Z194⟩,⟨Z1114,(R Z5641 u50 50),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6560 u28 28) u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3545,(R Z7809 u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z421 65),(R Z5313 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,(R Z5796 u50 50),Z1338,Z1338⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6847 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3823⟩,⟨⟨Z654,(R Z5422 u93 93),Z654,Z654⟩,⟨(R Z1601 u93 93),Z6022,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u56 Z2897 56),(R Z7076 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4311⟩,⟨⟨Z895,(R (R Z5527 u93 93) u100 100),Z895,Z895⟩,⟨(R (R Z1843 u35 35) u44 44),(R Z6300 u80 80),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R u126 Z3293 126),Z7375,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R Z4716 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4951,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z947 84),(R Z5564 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1971 u118 118),Z6394,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3373,(R (R Z7486 u80 80) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z293,(R Z5198 u22 22),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2280 108),(R Z6680 u111 111),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3610⟩,⟨⟨Z485,Z5345,Z485,Z485⟩,⟨(R Z1391 u123 123),(R (R Z5834 u53 53) u117 117),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2611 u118 118),Z6892,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3885⟩,⟨⟨(R u7 Z707 7),(R Z5454 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u80 80),(R Z6112 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7140,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5594 u53 53) u100 100) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),Z6452,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3433,Z7625,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5724 u38 38),Z1222,Z1222⟩,⟨(R Z2344 u111 111),Z6759,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3689⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5376 u50 50),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5868,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u56 Z2672 56),(R Z6937 u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4096⟩,⟨⟨(R u12 Z770 12),(R (R Z5484 u53 53) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7200 u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4477 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4997 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u22 22),Z5625,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2095 57),(R Z6524 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3488,(R Z7761 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z361 71),(R Z5290 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R (R Z5764 u53 53) u117 117),Z1288,Z1288⟩,⟨Z2404,Z6813,Z2404,Z2404⟩,Z3741⟩,⟨⟨Z621,(R Z5403 u50 50),Z621,Z621⟩,⟨Z1563,Z5988,Z1563,Z1563⟩,⟨(R (R Z2875 u117 117) u120 120),Z7055,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4251 u22 22)⟩,⟨⟨(R u65 Z853 65),(R Z5511 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1803 99),Z6244,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u126 Z3209 126),(R (R Z7297 u28 28) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4635 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5029,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5648 u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,(R Z6568 u28 28),Z2171,Z2171⟩,⟨Z3563,Z7848,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z428 65),Z5319,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5805 u50 50),Z1358,Z1358⟩,⟨(R u108 Z2491 108),Z6854,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3837⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5427 u53 53) u93 93) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1605 u93 93),Z6030,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2941 57),(R Z7085 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4343⟩,⟨⟨(R u84 Z902 84),(R (R Z5534 u38 38) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1893 u38 38),(R (R Z6310 u28 28) u80 80),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z3306 126),(R Z7435 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4929 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4957,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u67 67),(R Z5571 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1976 u118 118),Z6408,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3380,Z7538,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z303 7),(R Z5214 u22 22),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1172 71),(R Z5691 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6704 u111 111),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3615⟩,⟨⟨(R Z489 u76 76),Z5351,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5841 u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2634 u35 35),(R Z6898 u111 111),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z4060⟩,⟨⟨(R u7 Z716 7),Z5464,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z6130 u28 28),Z1659,Z1659⟩,⟨(R u57 Z3019 57),(R Z7164 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4981,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2052 u38 38),Z6476,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3441,(R Z7689 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1239 57),(R Z5731 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6771,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3707⟩,⟨⟨(R u12 Z547 12),Z5381,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1539 126),Z5958,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u84 Z2701 84),Z6965,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4116⟩,⟨⟨(R u12 Z777 12),Z5493,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1744,(R Z6194 u28 28),Z1744,Z1744⟩,⟨(R u108 Z3117 108),(R Z7252 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4524 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5005 u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5631,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z6532,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,Z7771,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5301 u22 22) u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5775 u50 50) u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2415,Z6827,Z2415,Z2415⟩,Z3757⟩,⟨⟨Z632,(R (R Z5408 u53 53) u117 117),Z632,Z632⟩,⟨Z1584,Z5998,Z1584,Z1584⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7060,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4271 u38 38)⟩,⟨⟨Z864,(R (R Z5515 u50 50) u93 93),Z864,Z864⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6260,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4648⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5035,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5658 u38 38) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z6592 u111 111),Z2187,Z2187⟩,Z3570⟩,⟨⟨Z440,Z5326,Z440,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5812 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),Z6869,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3860⟩,⟨⟨Z683,Z5433,Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6040,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7102,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4364⟩,⟨⟨(R u84 Z906 84),(R Z5543 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,(R Z6330 u80 80),Z1902,Z1902⟩,⟨Z3320,(R (R Z7444 u28 28) u80 80),Z3320,Z3320⟩,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4942,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R Z5550 u93 93),Z915,Z915⟩,⟨(R Z1922 u117 117),(R Z6348 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3333,(R (R Z7452 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z285,Z5041,Z285,Z285⟩,⟨(R u7 Z1145 7),(R (R (R Z5668 u53 53) u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6622,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3579⟩,⟨⟨(R u12 Z456 12),(R Z5333 u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1373,Z5822,Z1373,Z1373⟩,⟨(R Z2556 u117 117),Z6885,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩,⟨⟨(R Z699 u80 80),(R (R Z5439 u53 53) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1633,Z6068,Z1633,Z1633⟩,⟨(R u121 Z2958 121),Z7126,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4965,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5582 u53 53) u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z6428,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3388,(R Z7591 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6737,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3621⟩,⟨⟨(R u12 Z500 12),(R Z5361 u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u84 Z1431 84),Z5852,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u99 Z2649 99),Z6920,(R u99 Z2649 99),(R u99 Z2649 99)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u7 Z725 7),Z5472,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6168,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3030 57),(R Z7173 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),(R (R Z5613 u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6494 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3449,(R Z7736 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5271 u22 22) u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2388 126),(R Z6784 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3716⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5392,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1546 126),(R Z5972 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u56 Z2833 56),Z7037,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4203 u22 22)⟩,⟨⟨(R u1 Z823 1),(R (R Z5499 u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6214,Z1758,Z1758⟩,⟨(R u126 Z3198 126),Z7263,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4575 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5015 u50 50),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1105,Z5637,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6550 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3519,Z7796,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z5789,Z1331,Z1331⟩,⟨Z2427,(R Z6843 u28 28),Z2427,Z2427⟩,Z3763⟩,⟨⟨(R Z651 u93 93),(R (R Z5419 u93 93) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1597,Z6012,Z1597,Z1597⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z7072 u28 28) u80 80),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,Z4283⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5521 u38 38) u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,(R Z6294 u80 80),Z1831,Z1831⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7357 u28 28),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩,(R Z4687 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4947,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),(R Z5559 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R Z6364 u28 28),Z1954,Z1954⟩,⟨Z3351,(R (R Z7480 u80 80) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z290,(R Z5046 u50 50),Z290,Z290⟩,⟨(R u71 Z1158 71),(R (R (R Z5676 u53 53) u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2269 108),(R Z6664 u111 111),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3595⟩,⟨⟨Z476,(R Z5340 u100 100),Z476,Z476⟩,⟨Z1384,(R (R Z5828 u53 53) u117 117),Z1384,Z1384⟩,⟨(R Z2607 u118 118),Z6889,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3881⟩,⟨⟨Z703,(R Z5449 u100 100),Z703,Z703⟩,⟨Z1641,Z6098,Z1641,Z1641⟩,⟨(R u121 Z2962 121),(R (R Z7134 u28 28) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4400 u50 50) u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4969 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1005 84),(R Z5590 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6444,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3425,(R Z7596 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5707 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2321 u61 61),Z6746,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3661⟩,⟨⟨Z535,Z5373,Z535,Z535⟩,⟨(R Z1443 u76 76),(R (R (R Z5858 u50 50) u53 53) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2661 u123 123),Z6927,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z4087⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5480,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6178,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z3034 57),(R Z7193 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4465⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4991 u38 38) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1021 84),(R Z5619 u50 50),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2083,Z6512,Z2083,Z2083⟩,⟨Z3456,(R Z7746 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z342 7),(R Z5285 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5755 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2394 126),(R Z6791 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨Z609,(R Z5397 u50 50),Z609,Z609⟩,⟨Z1557,Z5980,Z1557,Z1557⟩,⟨(R (R Z2872 u117 117) u120 120),Z7048,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R Z4227 u22 22)⟩,⟨⟨(R u65 Z847 65),Z5508,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z6226,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z3203 126),(R Z7290 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4607 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5020,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5642 u50 50),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6562 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3546,(R Z7815 u111 111),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z422 65),Z5314,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,(R (R Z5798 u53 53) u117 117),Z1339,Z1339⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6848,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨Z657,(R Z5423 u93 93),Z657,Z657⟩,⟨(R Z1602 u93 93),Z6024,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7077 u80 80),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4320⟩,⟨⟨Z897,(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),Z897,Z897⟩,⟨(R Z1844 u44 44),(R Z6304 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 Z3294 126),Z7390,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4719 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4952 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z948 84),(R Z5565 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1973 u118 118),Z6400,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3375,(R Z7488 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z294,(R Z5200 u22 22),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5685 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6682,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3611⟩,⟨⟨Z486,(R Z5346 u50 50),Z486,Z486⟩,⟨(R Z1392 u123 123),Z5837,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2612 u118 118),Z6893,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3886⟩,⟨⟨(R u7 Z710 7),(R Z5456 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u80 80),Z6114,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7147,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4977 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1009 84),(R Z5596 u100 100),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6456 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3434,(R Z7647 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z330 71),(R Z5245 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),(R Z5725 u38 38),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2345 u111 111),(R Z6761 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3690⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5377,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5871 u53 53) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u56 Z2683 56),(R Z6938 u80 80),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4100 u50 50)⟩,⟨⟨(R u12 Z771 12),Z5487,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1714,Z6188,Z1714,Z1714⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7217 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4496 u100 100)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4998 u53 53) u100 100) u117 117),Z87,Z87⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5626 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2112 121),Z6526,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3489,(R (R Z7766 u28 28) u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5292 u22 22) u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5766,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6816,Z2407,Z2407⟩,Z3750⟩,⟨⟨Z623,(R (R (R Z5404 u50 50) u53 53) u117 117),Z623,Z623⟩,⟨Z1566,(R Z5990 u28 28),Z1566,Z1566⟩,⟨(R Z2876 u120 120),Z7056,(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4263⟩,⟨⟨(R u65 Z854 65),(R Z5512 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1805 99),Z6248,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7298 u80 80),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z4636 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5030 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5649 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2173 108),Z6572,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3564⟩,⟨⟨(R u65 Z430 65),Z5320,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1360,(R Z5806 u50 50),Z1360,Z1360⟩,⟨(R u108 Z2497 108),Z6857,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3854⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5429 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,Z6032,Z1606,Z1606⟩,⟨(R u57 Z2945 57),Z7090,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4348 u50 50)⟩,⟨⟨(R u84 Z903 84),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z6312 u28 28) u80 80),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R Z3315 u120 120),(R Z7439 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R (R Z4931 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4958,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨Z3382,(R Z7568 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z306 7),(R Z5217 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5692 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6708 u111 111),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3616⟩,⟨⟨(R Z490 u76 76),(R Z5353 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1424,(R Z5842 u50 50),Z1424,Z1424⟩,⟨(R u99 Z2642 99),Z6899,(R u99 Z2642 99),(R u99 Z2642 99)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u7 Z719 7),Z5465,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z6132 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3020 57),Z7165,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4431⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1013 84),(R Z5606 u38 38),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2058,(R Z6484 u111 111),Z2058,Z2058⟩,⟨Z3443,(R Z7692 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z334,(R (R Z5256 u22 22) u100 100),Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z6774,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩,⟨⟨(R u12 Z548 12),Z5382,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1541 126),Z5962,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u84 Z2707 84),(R Z6972 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4119⟩,⟨⟨Z782,(R Z5494 u50 50),Z782,Z782⟩,⟨Z1746,(R Z6196 u28 28),Z1746,Z1746⟩,⟨(R Z3119 u123 123),(R (R Z7254 u28 28) u111 111),(R Z3119 u123 123),(R Z3119 u123 123)⟩,(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5007 u38 38),Z141,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5632 u50 50),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R Z6534 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3501,Z7774,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5302 u22 22) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1317,(R Z5778 u50 50),Z1317,Z1317⟩,⟨Z2418,(R Z6829 u28 28),Z2418,Z2418⟩,Z3758⟩,⟨⟨Z638,(R (R Z5413 u53 53) u117 117),Z638,Z638⟩,⟨Z1585,Z6000,Z1585,Z1585⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7063,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4272 u38 38)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5516 u93 93),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6272,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7333 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4659 u53 53) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5036 u50 50),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,Z3572⟩,⟨⟨Z446,(R Z5327 u93 93),Z446,Z446⟩,⟨(R Z1366 u28 28),(R Z5817 u50 50),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2541 121),Z6872,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3861⟩,⟨⟨Z684,Z5434,Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6044 u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2950 121),Z7105,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4368⟩,⟨⟨Z907,(R Z5544 u93 93),Z907,Z907⟩,⟨Z1908,(R Z6332 u80 80),Z1908,Z1908⟩,⟨Z3321,(R (R Z7445 u28 28) u80 80),Z3321,Z3321⟩,(R Z4938 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4944,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z5551 u93 93),Z935,Z935⟩,⟨(R Z1923 u117 117),Z6358,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3337,(R (R Z7458 u80 80) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z287,(R Z5042 u50 50),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5670 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z6626,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3589⟩,⟨⟨Z459,(R (R (R Z5336 u53 53) u93 93) u117 117),Z459,Z459⟩,⟨Z1375,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1375,Z1375⟩,⟨Z2589,(R Z6886 u80 80),Z2589,Z2589⟩,Z3868⟩,⟨⟨(R Z700 u80 80),Z5441,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1634,Z6080,Z1634,Z1634⟩,⟨(R u121 Z2959 121),(R Z7128 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4966 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5583 u53 53) u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6432,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3390,(R Z7592 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5701 u100 100),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3635⟩,⟨⟨(R u12 Z503 12),(R Z5363 u38 38),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1433,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1433,Z1433⟩,⟨(R u99 Z2651 99),(R Z6922 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z4081⟩,⟨⟨(R u71 Z742 71),Z5473,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z6172,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3031 57),Z7176,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4987 u53 53) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),Z5615,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2080 u120 120),(R Z6496 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3451,(R Z7739 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2390 126),(R Z6785 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3718⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z5393 u53 53) u117 117),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R Z1547 u93 93),Z5974,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2842,(R Z7038 u80 80),Z2842,Z2842⟩,(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R u65 Z840 65),Z5501,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z6216,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z3199 126),Z7270,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4583⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5016,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,(R Z5638 u50 50),Z1108,Z1108⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6552 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3521,Z7803,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R Z5790 u50 50),Z1336,Z1336⟩,⟨Z2454,(R (R Z6845 u28 28) u111 111),Z2454,Z2454⟩,Z3764⟩,⟨⟨Z652,(R (R Z5420 u38 38) u93 93),Z652,Z652⟩,⟨Z1598,(R Z6018 u111 111),Z1598,Z1598⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7073 u80 80),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4300 u53 53) u117 117)⟩,⟨⟨(R u84 Z892 84),(R (R Z5522 u93 93) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,(R Z6296 u80 80),Z1834,Z1834⟩,⟨(R (R Z3263 u111 111) u123 123),Z7368,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩,(R (R Z4695 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4948 u53 53) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R Z5560 u50 50) u93 93),Z943,Z943⟩,⟨Z1957,Z6370,Z1957,Z1957⟩,⟨Z3353,(R Z7481 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z291,Z5049,Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z5679 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2271 108),Z6670,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3596⟩,⟨⟨Z483,Z5342,Z483,Z483⟩,⟨(R Z1389 u123 123),Z5831,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2608 u118 118),Z6890,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3882⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5450 u53 53) u100 100) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1653 u80 80),Z6100,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2963 121),(R Z7135 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4971 u93 93),Z35,Z35⟩,⟨(R u84 Z1006 84),(R Z5591 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2013 71),Z6446,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3427,Z7604,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5233 u22 22) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2339,Z6753,Z2339,Z2339⟩,Z3663⟩,⟨⟨Z538,Z5374,Z538,Z538⟩,⟨Z1461,(R (R (R Z5859 u50 50) u53 53) u117 117),Z1461,Z1461⟩,⟨Z2666,(R Z6934 u80 80),Z2666,Z2666⟩,Z4091⟩,⟨⟨(R u12 Z759 12),Z5481,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1703 65),Z6180,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3071,(R Z7194 u80 80),Z3071,Z3071⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4995 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1022 84),(R (R Z5621 u53 53) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2086 57),Z6514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3458,(R Z7754 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5286 u22 22) u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5760,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,(R Z6796 u28 28),Z2402,Z2402⟩,Z3735⟩,⟨⟨Z615,(R (R Z5399 u53 53) u117 117),Z615,Z615⟩,⟨Z1560,Z5984,Z1560,Z1560⟩,⟨(R (R Z2873 u117 117) u120 120),Z7051,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5509 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z6232,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z3205 126),(R Z7294 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4619⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5021,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5643 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z2164 108),(R Z6564 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3547,Z7835,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z424 65),(R Z5316 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,Z5801,Z1340,Z1340⟩,⟨(R (R Z2478 u46 46) u64 64),Z6851,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3831⟩,⟨⟨Z663,(R Z5424 u93 93),Z663,Z663⟩,⟨(R Z1603 u93 93),Z6026,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2939 57),(R (R Z7079 u80 80) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4331⟩,⟨⟨Z899,(R (R Z5530 u93 93) u100 100),Z899,Z899⟩,⟨Z1871,(R Z6306 u80 80),Z1871,Z1871⟩,⟨(R u126 Z3302 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4921 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4953,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1974 u118 118),Z6404,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z295,(R (R (R Z5204 u22 22) u53 53) u117 117),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5686 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6686,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3613⟩,⟨⟨(R Z487 u76 76),(R (R Z5348 u53 53) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1393 u123 123),(R Z5838 u50 50),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2613,Z6895,Z2613,Z2613⟩,(R Z4055 u22 22)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1657 u80 80),Z6118,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7158,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4978 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z5601 u38 38),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2030,Z6460,Z2030,Z2030⟩,⟨Z3437,Z7673,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5248 u22 22) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5728 u38 38) u53 53) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2346,Z6762,Z2346,Z2346⟩,Z3691⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5378 u53 53) u117 117),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5954,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2694,(R Z6941 u80 80),Z2694,Z2694⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z774,(R Z5488 u50 50),Z774,Z774⟩,⟨(R (R Z1735 u38 38) u50 50),Z6190,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7248 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4515 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5628 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 Z2115 121),Z6528,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3491,(R (R Z7767 u28 28) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5767,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R Z6819 u28 28),Z2412,Z2412⟩,Z3754⟩,⟨⟨Z625,(R Z5406 u50 50),Z625,Z625⟩,⟨Z1568,(R Z5992 u28 28),Z1568,Z1568⟩,⟨(R Z2877 u117 117),(R Z7058 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4267 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5513 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1808 99),Z6252,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z3211,(R Z7299 u80 80),Z3211,Z3211⟩,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5032 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5652,Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z6580,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3566⟩,⟨⟨(R u65 Z431 65),Z5322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R (R Z5807 u53 53) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z6860 u111 111),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3858⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5430 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z6034,Z1614,Z1614⟩,⟨(R u57 Z2946 57),Z7093,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4355 u53 53) u117 117)⟩,⟨⟨(R u84 Z904 84),(R (R Z5541 u38 38) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1897 u53 53),(R Z6316 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3318,(R Z7442 u80 80),Z3318,Z3318⟩,(R (R (R Z4933 u22 22) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4959,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R (R Z5575 u50 50) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z6412 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R (R Z5693 u50 50) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6710,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3618⟩,⟨⟨(R Z492 u76 76),(R Z5355 u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1425 84),(R (R Z5843 u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2643,Z6900,Z2643,Z2643⟩,Z4071⟩,⟨⟨(R u7 Z720 7),(R Z5467 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1680 u35 35),Z6138,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u57 Z3021 57),Z7166,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4435⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4983,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1014 84),(R Z5607 u38 38),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2071,Z6486,Z2071,Z2071⟩,⟨Z3445,(R Z7695 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5261 u22 22) u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5736 u38 38),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),Z6777,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3710⟩,⟨⟨(R u12 Z551 12),(R (R Z5386 u53 53) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1542 126),Z5964,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6976,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4191 u22 22)⟩,⟨⟨Z811,(R (R (R Z5495 u50 50) u53 53) u117 117),Z811,Z811⟩,⟨Z1755,Z6200,Z1755,Z1755⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7255 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4555⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5633,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z6536 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3503,Z7785,Z3503,Z3503⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5303 u22 22) u53 53) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1320,(R (R Z5779 u53 53) u117 117),Z1320,Z1320⟩,⟨Z2420,(R Z6839 u28 28),Z2420,Z2420⟩,Z3759⟩,⟨⟨(R Z646 u93 93),(R (R Z5414 u53 53) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1586,Z6006,Z1586,Z1586⟩,⟨(R u56 Z2884 56),Z7066,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4275⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z5517 u53 53) u93 93) u117 117),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R Z6284 u111 111),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7337,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4667⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5037,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1139 7),(R (R Z5661 u38 38) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6596,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3574⟩,⟨⟨(R u12 Z452 12),(R (R Z5328 u93 93) u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1368,Z5818,Z1368,Z1368⟩,⟨(R u121 Z2542 121),(R Z6875 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3862⟩,⟨⟨Z686,Z5435,Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),Z6056,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2951 121),Z7113,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4371 u93 93)⟩,⟨⟨Z908,(R Z5546 u93 93),Z908,Z908⟩,⟨Z1919,(R (R Z6338 u80 80) u111 111),Z1919,Z1919⟩,⟨Z3322,(R (R Z7448 u28 28) u80 80),Z3322,Z3322⟩,Z4939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29215 ok29215)
