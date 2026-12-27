import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20704 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119854284357696) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 6125039689778361270292) (lf 16040452267) (lf 16040452267)) (lf 202317723713584) (lf 83569997725720)) (node (node (lf 3422724115) (lf 8053981290) (lf 3422724115) (lf 3422724115)) (lf 434205) (lf 3293453) (lf 85768752594972)) (node (node (lf 10404369013426501156891) (lf 1130494776270176282) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 5302214727) (lf 3293521) (lf 819754095073476660)) (node (node (lf 2886000675) (lf 138001460543550) (lf 2886000675) (lf 2886000675)) (lf 53332690034719) (lf 1008906381149601846) (lf 100062672486454))) (node (node (node (lf 1089541) (lf 7896161338824648720460) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 720658408449245206) (lf 3959873587) (lf 3959873587)) (lf 9224480056518695862450) (lf 1008889886260592664)) (node (node (lf 46732801187861) (lf 16844980232) (lf 46732801187861) (lf 46732801187861)) (lf 12819218590) (lf 3522841) (lf 85770363519004)) (node (node (lf 88521223348365) (lf 1130507970812559392) (lf 88521223348365) (lf 88521223348365)) (lf 1513271053890756684) (lf 3391845) (lf 98962757910580)) (node (node (lf 99517413499013) (lf 138004682096720) (lf 99517413499013) (lf 99517413499013)) (lf 1008928926708973726) (lf 9060679744) (lf 8053588026))) (node (node (node (lf 145137145552900) (lf 963886876006727764) (lf 145137145552900) (lf 145137145552900)) (node (lf 65424633159703) (lf 1071939182068793366) (lf 65424633159703) (lf 65424633159703)) (lf 25233924214) (lf 7527082315773431414812)) (node (node (lf 10256777044239291965458) (lf 1130525561656688652) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1468220762757849154) (lf 3227943) (lf 94564711350316)) (node (node (lf 10805829787) (lf 1130496976098770982) (lf 10805829787) (lf 10805829787)) (lf 1531270608053633044) (lf 3408249) (lf 981884780365168694)) (node (node (lf 101166882275492) (lf 87965628104712) (lf 101166882275492) (lf 101166882275492)) (lf 55531981545509) (lf 123154362843232) (lf 119855223881786))) (node (node (node (lf 1302673) (lf 119853881802842) (lf 1302673) (lf 1302673)) (node (lf 101717107974297) (lf 855785095008075808) (lf 101717107974297) (lf 101717107974297)) (lf 3260675) (lf 85766202408988)) (node (node (lf 101715094462613) (lf 1130488178931875862) (lf 101715094462613) (lf 101715094462613)) (lf 119860459299010) (lf 3277119) (lf 963864884968865836)) (node (node (lf 53328528777241) (lf 1130525563669954602) (lf 53328528777241) (lf 53328528777241)) (lf 123159665344664) (lf 83571944439832) (lf 100063074844726)) (node (node (lf 3288703013) (lf 130854232637448) (lf 3288703013) (lf 3288703013)) (lf 69826572574823) (lf 774702702684110872) (lf 112157031759936)))) (node (node (node (node (lf 548883) (lf 123152416636992) (lf 548883) (lf 548883)) (node (lf 8781505959783715651750) (lf 720657309608706068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 811091) (lf 83569595121688)) (node (node (lf 10403094675) (lf 137998641561608) (lf 10403094675) (lf 10403094675)) (lf 35738356244511) (lf 3260687) (lf 918820093407363100)) (node (node (lf 119857371906203) (lf 1130507970409906202) (lf 119857371906203) (lf 119857371906203)) (lf 7449731143) (lf 3490133) (lf 918833285130829876)) (node (node (lf 11208532131) (lf 1130534361105285182) (lf 11208532131) (lf 11208532131)) (lf 69825364451415) (lf 9060220986) (lf 100064014680118))) (node (node (node (lf 4630585349) (lf 1008918473428697164) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 738672806958759958) (lf 12282405043) (lf 12282405043)) (lf 8523817079) (lf 83569998086168)) (node (node (lf 99516339658901) (lf 1130485979237498892) (lf 99516339658901) (lf 99516339658901)) (lf 4362592289) (lf 3277083) (lf 6715425585324827770924)) (node (node (lf 990879889489035404) (lf 137999447359520) (lf 990879889489035404) (lf 990879889489035404)) (lf 5704933443) (lf 3391851) (lf 98964100087860)) (node (node (lf 161635054829607) (lf 999880487445102600) (lf 161635054829607) (lf 161635054829607)) (lf 1843297) (lf 1008922873824018516) (lf 112157300195386))) (node (node (node (lf 1206988891270258692) (lf 116555749605460) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11437512780695877238806) (lf 8191264178321450680342) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2056429) (lf 810733701544968220)) (node (node (lf 7896026205551489900678) (lf 1130491477332590612) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1663051) (lf 3195179) (lf 94566053527596)) (node (node (lf 10671579287) (lf 137999849930790) (lf 10671579287) (lf 10671579287)) (lf 52232641372183) (lf 3506553) (lf 100062672142390)) (node (node (lf 1342130966025822242) (lf 90164651393032) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 56631493189671) (lf 9060679782) (lf 7114358842))) (node (node (node (lf 1433735) (lf 119855224012890) (lf 1433735) (lf 1433735)) (node (lf 4228341803) (lf 87966299488288) (lf 4228341803) (lf 4228341803)) (lf 3482023) (lf 981870486714007580)) (node (node (lf 12416393367) (lf 1130496975025029142) (lf 12416393367) (lf 12416393367)) (lf 44535388921869) (lf 3227973) (lf 981879285223211052)) (node (node (lf 10625756950164884652056) (lf 138000521019440) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9224371956933029675162) (lf 963856091224653852) (lf 918834386655871030)) (node (node (lf 95119232770189) (lf 828744804203675660) (lf 95119232770189) (lf 95119232770189)) (lf 61030076833871) (lf 6715425574329711493144) (lf 116554944118848)))) (node (node (node (node (lf 1597573) (lf 8456536128) (lf 1597573) (lf 1597573)) (node (lf 167133284016172) (lf 855785094202769428) (lf 167133284016172) (lf 167133284016172)) (lf 2056439) (lf 7822338305145354944536)) (node (node (lf 29138736029715) (lf 137999715434504) (lf 29138736029715) (lf 29138736029715)) (lf 69823216705591) (lf 3227925) (lf 963856089681149980)) (node (node (lf 18143888236565) (lf 137999044706330) (lf 18143888236565) (lf 18143888236565)) (lf 16040845519) (lf 3211615) (lf 98963160514612)) (node (node (lf 55528894275619) (lf 138002265882694) (lf 55528894275619) (lf 55528894275619)) (lf 69825364418591) (lf 9060679738) (lf 116553870213178))) (node (node (node (lf 4630683653) (lf 112157703061580) (lf 4630683653) (lf 4630683653)) (node (lf 1387137825643986964) (lf 8191102048734865047574) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 8523800679) (lf 774704901707366428)) (node (node (lf 7822230218758660702340) (lf 1130494775330652172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4765294659) (lf 3211553) (lf 819749694074175532)) (node (node (lf 4228128799) (lf 1130496975964553252) (lf 4228128799) (lf 4228128799)) (lf 14698586323) (lf 3309935) (lf 954862083760619572)) (node (node (lf 11879637157) (lf 82467935666184) (lf 11879637157) (lf 11879637157)) (lf 193520556703776) (lf 116557293273172) (lf 116555346772026))) (node (node (node (lf 112711552966797) (lf 1008923971389489238) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 6125057710773940551712) (lf 105015642742935) (lf 105015642742935)) (lf 1720444884563640382) (lf 7527091322972686172188)) (node (node (lf 13745439023113) (lf 1130500273425743892) (lf 13745439023113) (lf 13745439023113)) (lf 58829979607107) (lf 3211569) (lf 94564711399468)) (node (node (lf 14966579351) (lf 1130534359494672422) (lf 14966579351) (lf 14966579351)) (lf 14967038103) (lf 3359103) (lf 918834384642506806)) (node (node (lf 11544125602) (lf 91264163037192) (lf 11544125602) (lf 11544125602)) (lf 61030076604459) (lf 6641530511643681980440) (lf 7517028410))) (node (node (node (lf 1695919) (lf 7517028452) (lf 1695919) (lf 1695919)) (node (lf 532539) (lf 91264834388006) (lf 532539) (lf 532539)) (lf 3211529) (lf 85769423634460)) (node (node (lf 828750302635278484) (lf 137998776172566) (lf 828750302635278484) (lf 828750302635278484)) (lf 1062970472097464460) (lf 3260743) (lf 94566456623148)) (node (node (lf 8264866511433774596240) (lf 1130534360165761072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14832853149) (lf 954862086109429812) (lf 954863183674900534)) (node (node (lf 1062944631225090188) (lf 675616915288408076) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1958094) (lf 7822230218754297856024) (lf 1008923970718318656)))) (node (node (node (node (lf 1335443) (lf 7517061184) (lf 1335443) (lf 1335443)) (node (lf 11879686289) (lf 7453178242589612261398) (lf 11879686289) (lf 11879686289)) (lf 2056403) (lf 954846691000483864)) (node (node (lf 29138736029701) (lf 16845832200) (lf 29138736029701) (lf 29138736029701)) (lf 11732696719620923899934) (lf 3277079) (lf 1008892085283848220)) (node (node (lf 2214830101) (lf 1130494776672829472) (lf 2214830101) (lf 2214830101)) (lf 1513262256791076940) (lf 3375457) (lf 954862082686713908)) (node (node (lf 12148056227) (lf 138002265931850) (lf 12148056227) (lf 12148056227)) (lf 122610245099727) (lf 119855827861568) (lf 6711410746))) (node (node (node (lf 11074183301) (lf 112158642667596) (lf 11074183301) (lf 11074183301)) (node (lf 1098977826827436180) (lf 999900282413105174) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7986667575) (lf 774704904660156444)) (node (node (lf 47832447000599) (lf 137998105083916) (lf 47832447000599) (lf 47832447000599)) (lf 55531042021381) (lf 3195173) (lf 94562295431212)) (node (node (lf 6375596059) (lf 1130514568150859812) (lf 6375596059) (lf 6375596059)) (lf 1744981) (lf 3359091) (lf 100059853570102)) (node (node (lf 1515687) (lf 738678302235164680) (lf 1515687) (lf 1515687)) (lf 6913040483) (lf 117656804851798) (lf 117656200593466))) (node (node (node (lf 918828892453732493) (lf 117654858547286) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9076626847213796245654) (lf 747685503637438496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 3195139) (lf 819740900933943324)) (node (node (lf 1261021641035644936) (lf 1130514567077117972) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 120410416455883) (lf 3195187) (lf 94566053576748)) (node (node (lf 18144022470681) (lf 138000118349866) (lf 18144022470681) (lf 18144022470681)) (lf 1761433) (lf 819738704125280280) (lf 1008906378532094006)) (node (node (lf 3288703019) (lf 1071947978161569800) (lf 3288703019) (lf 3288703019)) (lf 15906480301) (lf 702645111464624152) (lf 8456634426))) (node (node (node (lf 11879587985) (lf 8053932134) (lf 11879587985) (lf 11879587985)) (node (lf 532533) (lf 1071961177267748926) (lf 532533) (lf 532533)) (lf 3178765) (lf 963856087936139292)) (node (node (lf 50031738740763) (lf 1130525562327777302) (lf 50031738740763) (lf 50031738740763)) (lf 5436465227) (lf 3342667) (lf 7527091336166825705524)) (node (node (lf 1008894837687255184) (lf 16845832272) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14832738461) (lf 100064618299446) (lf 963870384271835190)) (node (node (lf 12819243183) (lf 6124994653782087483412) (lf 12819243183) (lf 12819243183)) (lf 16040706222) (lf 819738699360550936) (lf 117655261069376))))) (node (node (node (node (node (lf 286725) (lf 119855223881792) (lf 286725) (lf 286725)) (node (lf 12819226791) (lf 828750302298767380) (lf 12819226791) (lf 12819226791)) (lf 202317723467824) (lf 83570400378904)) (node (node (lf 1812127763) (lf 8456700010) (lf 1812127763) (lf 1812127763)) (lf 368669) (lf 3162383) (lf 85769021030428)) (node (node (lf 10404369013426501148690) (lf 1130496975293464602) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6375989323) (lf 3342673) (lf 819754095341912116)) (node (node (lf 3422871587) (lf 1130514569895690302) (lf 3422871587) (lf 3422871587)) (lf 53332690001999) (lf 100064618659894) (lf 100063075139638))) (node (node (node (lf 872488965) (lf 954875278034370636) (lf 872488965) (lf 872488965)) (node (lf 3691405347) (lf 8191075027137100775446) (lf 3691405347) (lf 3691405347)) (lf 2007253) (lf 1008889886529028120)) (node (node (lf 83417800140907063963435012) (lf 138003608223752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015575691422) (lf 3162395) (lf 85769424027676)) (node (node (lf 990879889489084564) (lf 137999447261216) (lf 990879889489084564) (lf 990879889489084564)) (lf 1728595) (lf 3424613) (lf 98962892128308)) (node (node (lf 56628540137507) (lf 1130534363252768862) (lf 56628540137507) (lf 56628540137507)) (lf 1008928926708908190) (lf 9060728896) (lf 8456241210))) (node (node (node (lf 17716813828) (lf 1008922871609426004) (lf 17716813828) (lf 17716813828)) (node (lf 11437260579116744491030) (lf 82468741365782) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 3080313) (lf 7822230220953321111580)) (node (node (lf 6715326495144419672198) (lf 1130534357749841932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1468229558850871362) (lf 3260711) (lf 94564845568044)) (node (node (lf 10805829783) (lf 1130500274633703462) (lf 10805829783) (lf 10805829783)) (lf 1098999269653364884) (lf 3424633) (lf 1008906378532044854)) (node (node (lf 1400875) (lf 87966299193352) (lf 1400875) (lf 1400875)) (lf 195719848542276) (lf 123154362925152) (lf 123152013983802))) (node (node (node (lf 1433745) (lf 119854284456026) (lf 1433745) (lf 1433745)) (node (lf 12416639129) (lf 101165807747104) (lf 12416639129) (lf 12416639129)) (lf 3293443) (lf 918820090991296540)) (node (node (lf 10268893333) (lf 1130491477466808342) (lf 10268893333) (lf 10268893333)) (lf 119860593516738) (lf 3309887) (lf 963864885371519020)) (node (node (lf 53330676293661) (lf 1130534359763107882) (lf 53330676293661) (lf 53330676293661)) (lf 1794139) (lf 819740903148535836) (lf 100063611715638)) (node (node (lf 26941055082509) (lf 1071961172301299720) (lf 26941055082509) (lf 26941055082509)) (lf 62129856897103) (lf 774702703086764056) (lf 112157300195392)))) (node (node (node (node (lf 548899) (lf 6845923392) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 8191075026037589147668) (lf 1450033) (lf 1450033)) (lf 679987) (lf 83569729339416)) (node (node (lf 10403111059) (lf 137998775795720) (lf 10403111059) (lf 10403111059)) (lf 69823350956091) (lf 3293455) (lf 963856088875843612)) (node (node (lf 119857237680274) (lf 137999044608026) (lf 119857237680274) (lf 119857237680274)) (lf 7449862223) (lf 3539285) (lf 963869282075623476)) (node (node (lf 11476967587) (lf 16844898372) (lf 11476967587) (lf 11476967587)) (lf 52232909938719) (lf 116557292929082) (lf 100064014712886))) (node (node (node (lf 1409392645) (lf 112157031956556) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 828753600967917590) (lf 12148170899) (lf 12148170899)) (lf 8121147495) (lf 83570400739352)) (node (node (lf 117110136316053) (lf 1130488178260787212) (lf 117110136316053) (lf 117110136316053)) (lf 35738356162593) (lf 3293467) (lf 810742494819418156)) (node (node (lf 1302559) (lf 1130525562998865952) (lf 1302559) (lf 1302559)) (lf 6107619411) (lf 3441003) (lf 7822338320538517733428)) (node (node (lf 1324114369164140578) (lf 738672804676943880) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 53332689952801) (lf 116557293060180) (lf 112158642372666))) (node (node (node (lf 1207006483456303108) (lf 116556689129556) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 11437512784544503480342) (lf 999881586957221910) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2056413) (lf 810733701679185948)) (node (node (lf 7896026205551422750854) (lf 1130493676355878932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 50032947060803) (lf 3244331) (lf 94566456180780)) (node (node (lf 12819095707) (lf 1130514568285077542) (lf 12819095707) (lf 12819095707)) (lf 12618104422856248672278) (lf 3187075) (lf 100063074795574)) (node (node (lf 1342130966965354539) (lf 792724797103849480) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 61029808136231) (lf 9060728934) (lf 7517012026))) (node (node (node (lf 1695879) (lf 119855224062042) (lf 1695879) (lf 1695879)) (node (lf 4228341787) (lf 8781505953182282924068) (lf 4228341787) (lf 4228341787)) (lf 3514795) (lf 1008892084880883740)) (node (node (lf 101715631349909) (lf 1130500273559961622) (lf 101715631349909) (lf 101715631349909)) (lf 42336231399437) (lf 3162439) (lf 94565517017132)) (node (node (lf 10625756967207516225560) (lf 1130514568956166192) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 9224371956933029609626) (lf 1008892087498440732) (lf 918834387998048310)) (node (node (lf 97318390243469) (lf 675616914483101708) (lf 97318390243469) (lf 97318390243469)) (lf 69826438324303) (lf 810731499703140376) (lf 116555078336576)))) (node (node (node (node (lf 1204359) (lf 7114375232) (lf 1204359) (lf 1204359)) (node (lf 1369155863667154988) (lf 6125012669280108625942) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 2023651) (lf 918817893578801176)) (node (node (lf 46730922074131) (lf 137999849668616) (lf 46730922074131) (lf 46730922074131)) (lf 69823216705567) (lf 3277077) (lf 981870487519576092)) (node (node (lf 18143888236557) (lf 1130525562596212762) (lf 18143888236557) (lf 18143888236557)) (lf 130856783569098) (lf 3244383) (lf 98963563167796)) (node (node (lf 55528894341157) (lf 16844980294) (lf 55528894341157) (lf 55528894341157)) (lf 105784551419033653416149022) (lf 9060728890) (lf 117653516058682))) (node (node (node (lf 4630814725) (lf 112158642585676) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 792716002487304214) (lf 101716973625493) (lf 101716973625493)) (lf 8523800663) (lf 774704902110019612)) (node (node (lf 1237015) (lf 1130496974353940492) (lf 1237015) (lf 1237015)) (lf 5033746499) (lf 3244321) (lf 819749694476828716)) (node (node (lf 6375612447) (lf 1130500274499485732) (lf 6375612447) (lf 6375612447)) (lf 14295916739) (lf 3408241) (lf 954862083894837300)) (node (node (lf 12416508069) (lf 82468069883912) (lf 12416508069) (lf 12416508069)) (lf 15101321377) (lf 981902375571374166) (lf 116555749425210))) (node (node (node (lf 774704907479523460) (lf 117654590095446) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7010591510958326464662) (lf 738678304382681120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1720444884563509310) (lf 7822239228152575868956)) (node (node (lf 18143619768329) (lf 1130507970007253012) (lf 18143619768329) (lf 18143619768329)) (lf 12175256455500821782594) (lf 3244337) (lf 94564845617196)) (node (node (lf 14966841503) (lf 1130500274902138922) (lf 14966841503) (lf 14966841503)) (lf 1108007568553951382) (lf 3383707) (lf 954863182198341686)) (node (node (lf 11678343330) (lf 909818389160312840) (lf 11678343330) (lf 11678343330)) (lf 1630363545429098570) (lf 6715317487938654404632) (lf 8456552506))) (node (node (node (lf 927837191354318982) (lf 7517061220) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 483381) (lf 999890383050162214) (lf 483381) (lf 483381)) (lf 3227913) (lf 85770363158556)) (node (node (lf 1269787) (lf 137998776188950) (lf 1269787) (lf 1269787)) (lf 1062970472097464460) (lf 3293511) (lf 94566456688684)) (node (node (lf 1008894837821505688) (lf 138001461477438) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 15101305045) (lf 963869285364187188) (lf 954863184077553718)) (node (node (lf 1062946280693858444) (lf 747674508655378444) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1958062) (lf 810731502521712664) (lf 117654455763008)))) (node (node (node (node (lf 1597587) (lf 8456585280) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 6051252714582900473878) (lf 1466419) (lf 1466419)) (lf 2056371) (lf 954846691403137048)) (node (node (lf 46730922074117) (lf 138001460477960) (lf 46730922074117) (lf 46730922074117)) (lf 105015575691422) (lf 3293463) (lf 1008892085552283676)) (node (node (lf 88521223397525) (lf 1130496975696117792) (lf 88521223397525) (lf 88521223397525)) (lf 1513271052884099148) (lf 3440993) (lf 963869282075672628)) (node (node (lf 99517413499043) (lf 1130525565817438282) (lf 99517413499043) (lf 99517413499043)) (lf 122610245099679) (lf 123154362794048) (lf 6845628474))) (node (node (node (lf 1237127) (lf 963886875201421396) (lf 1237127) (lf 1237127)) (node (lf 1098979476296204436) (lf 1071957876451164182) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16577650871) (lf 6715425576528734748700)) (node (node (lf 47832447049751) (lf 137998105100300) (lf 47832447049751) (lf 47832447049751)) (lf 11953940561512599404548) (lf 3309861) (lf 954857684640153644)) (node (node (lf 4228112407) (lf 137999715794980) (lf 4228112407) (lf 4228112407)) (lf 46734814781461) (lf 3391859) (lf 918834384642457654)) (node (node (lf 12416589989) (lf 747685501624123400) (lf 12416589989) (lf 12416589989)) (lf 7181475939) (lf 117656804900950) (lf 1008926169741606970))) (node (node (node (lf 647199) (lf 117656200724566) (lf 647199) (lf 647199)) (node (lf 9076653869361651826838) (lf 747685503771656224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 3219847) (lf 819740901202378780)) (node (node (lf 1261025489527685128) (lf 137998642053140) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 981897982156300482) (lf 3391797) (lf 7896161321232462676012)) (node (node (lf 35736342749209) (lf 138000118366250) (lf 35736342749209) (lf 35736342749209)) (lf 1843413) (lf 83571943882776) (lf 100062269538358)) (node (node (lf 26941055131661) (lf 104465953177608) (lf 26941055131661) (lf 26941055131661)) (lf 62129856929895) (lf 702645111598841880) (lf 8456699962))) (node (node (node (lf 1204243) (lf 8053981286) (lf 1204243) (lf 1204243)) (node (lf 532525) (lf 130849266253892) (lf 532525) (lf 532525)) (lf 3195149) (lf 981870486714056732)) (node (node (lf 50031738707987) (lf 1130534358420930582) (lf 50031738707987) (lf 50031738707987)) (lf 5436465223) (lf 3178833) (lf 7822239241346715402292)) (node (node (lf 1335331) (lf 138003608961118) (lf 1335331) (lf 1335331)) (lf 1826911) (lf 100064618348598) (lf 981884782781349942)) (node (node (lf 16040468655) (lf 828744804740546580) (lf 16040468655) (lf 16040468655)) (lf 16040706222) (lf 83567179153432) (lf 117656200593472))))) (node (node (node (node (node (lf 548869) (lf 123152013983808) (lf 548869) (lf 548869)) (node (lf 16040452263) (lf 720657308803399700) (lf 16040452263) (lf 16040452263)) (lf 974931) (lf 83571339903000)) (node (node (lf 5570224147) (lf 8456700016) (lf 5570224147) (lf 5570224147)) (lf 1564735) (lf 3211535) (lf 85769423683612)) (node (node (lf 120407194837147) (lf 1130500273828397082) (lf 120407194837147) (lf 120407194837147)) (lf 7449731147) (lf 3375445) (lf 819754095744565300)) (node (node (lf 6644097059) (lf 138001460625470) (lf 6644097059) (lf 6644097059)) (lf 69825498701911) (lf 100064618807350) (lf 100064014663734))) (node (node (node (lf 1409359877) (lf 963882477289128012) (lf 1409359877) (lf 1409359877)) (node (lf 3691405331) (lf 8781370837496880168982) (lf 3691405331) (lf 3691405331)) (lf 2007221) (lf 83569729634328)) (node (node (lf 83418980840616371454885892) (lf 138004682096648) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015575691422) (lf 3195163) (lf 85770363551772)) (node (node (lf 990879889489084556) (lf 137999447277600) (lf 990879889489084556) (lf 990879889489084556)) (lf 5839167571) (lf 3457381) (lf 98963160563764)) (node (node (lf 161631833481250) (lf 747678904554258440) (lf 161631833481250) (lf 161631833481250)) (lf 1008928926440472734) (lf 963886877550231636) (lf 954875276826345530))) (node (node (node (lf 17716936713) (lf 116555346919508) (lf 17716936713) (lf 17716936713)) (node (lf 11437512784544503578662) (lf 999881586957139990) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2056411) (lf 7896017197248293535772)) (node (node (lf 7895918115861830975622) (lf 1130485979774369812) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1468229559387799623) (lf 3309863) (lf 94565114003500)) (node (node (lf 12819112095) (lf 138001058676774) (lf 12819112095) (lf 12819112095)) (lf 1761367) (lf 3449251) (lf 100062269489206)) (node (node (lf 58827831877675) (lf 999887084514967560) (lf 58827831877675) (lf 58827831877675)) (lf 195719848542244) (lf 123154362990688) (lf 123153758814266))) (node (node (node (lf 1695889) (lf 119855223980122) (lf 1695889) (lf 1695889)) (node (lf 12416622745) (lf 999900283084193824) (lf 12416622745) (lf 12416622745)) (lf 3318163) (lf 954848888547131420)) (node (node (lf 101715631349911) (lf 1130493676490096662) (lf 101715631349911) (lf 101715631349911)) (lf 1679437) (lf 3350935) (lf 963864886713696300)) (node (node (lf 53330676293657) (lf 138001058758704) (lf 53330676293657) (lf 53330676293657)) (lf 52232909840411) (lf 85770967138332) (lf 100064014368822)) (node (node (lf 97318390292645) (lf 130849266253832) (lf 97318390292645) (lf 97318390292645)) (lf 69826572574799) (lf 7822194189957278826520) (lf 112157702848576)))) (node (node (node (node (lf 1161964990027153412) (lf 7114358848) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 62126769446957) (lf 747678906701889556) (lf 62126769446957) (lf 62126769446957)) (lf 1666396739890462770) (lf 83569997774872)) (node (node (lf 1220629) (lf 137999044263944) (lf 1220629) (lf 1220629)) (lf 69823350956087) (lf 3326223) (lf 963856089010061340)) (node (node (lf 119857371898002) (lf 137999044624410) (lf 119857371898002) (lf 119857371898002)) (lf 14966972619) (lf 3359063) (lf 98962757861428)) (node (node (lf 11476983971) (lf 16844980292) (lf 11476983971) (lf 11476983971)) (lf 69825364451407) (lf 117656804573242) (lf 100064014827574))) (node (node (node (lf 2483134469) (lf 112157703045196) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 747680006213517334) (lf 1482805) (lf 1482805)) (lf 8121147479) (lf 83571340345368)) (node (node (lf 117110136348821) (lf 1130491476795719692) (lf 117110136348821) (lf 117110136348821)) (lf 4362477601) (lf 3326235) (lf 810742495222071340)) (node (node (lf 2214846491) (lf 1130534359092019232) (lf 2214846491) (lf 2214846491)) (lf 5839151171) (lf 3457387) (lf 8265060178308352278580)) (node (node (lf 12282355879) (lf 747680004065902600) (lf 12282355879) (lf 12282355879)) (lf 193520556818512) (lf 116557293076564) (lf 116554944118842))) (node (node (node (lf 1207006484530044932) (lf 981902373356781654) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015777091751) (lf 747682205236772890) (lf 105015777091751) (lf 105015777091751)) (lf 69826438225983) (lf 819740897981153308)) (node (node (lf 1253401) (lf 1130494775867523092) (lf 1253401) (lf 1253401)) (lf 58829979623499) (lf 3309867) (lf 954857684640202796)) (node (node (lf 14966579355) (lf 137999850012710) (lf 14966579355) (lf 14966579355)) (lf 12618104419007622332438) (lf 3219847) (lf 100063611666486)) (node (node (lf 1342130966965346338) (lf 101166210138120) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 13208400242012121219142) (lf 9060679792) (lf 8456536122))) (node (node (node (lf 1433759) (lf 123152148234336) (lf 1433759) (lf 1433759)) (node (lf 3959775259) (lf 8781505954281794551846) (lf 3959775259) (lf 3959775259)) (lf 3383707) (lf 85768618328092)) (node (node (lf 12416393365) (lf 138001058545686) (lf 12416393365) (lf 12416393365)) (lf 44535388872717) (lf 3211591) (lf 94565517049900)) (node (node (lf 123705863954589) (lf 138000521101360) (lf 123705863954589) (lf 123705863954589)) (lf 14832853205) (lf 98965106671668) (lf 954863183272247350)) (node (node (lf 1062946280693907620) (lf 675616914617319436) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 69826438291535) (lf 810731500105793560) (lf 116555346772032)))) (node (node (node (node (lf 1335431) (lf 7517028416) (lf 1335431) (lf 1335431)) (node (lf 167133284139057) (lf 828747003898052630) (lf 167133284139057) (lf 167133284139057)) (lf 2023635) (lf 954846690597830680)) (node (node (lf 46731190509587) (lf 138000118136840) (lf 46731190509587) (lf 46731190509587)) (lf 11732417495893935570974) (lf 3162391) (lf 981870489130188828)) (node (node (lf 2214830107) (lf 1130534358689366042) (lf 2214830107) (lf 2214830107)) (lf 62128917192783) (lf 3277151) (lf 98964100038708)) (node (node (lf 10773132750418740527108) (lf 138003608223814) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 105785658228184424664121374) (lf 116557292929088) (lf 119852807749690))) (node (node (node (lf 10000375941) (lf 112157703094348) (lf 10000375941) (lf 10000375941)) (node (lf 1098979476296319140) (lf 855785094336987158) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8523800631) (lf 7895981168451274506268)) (node (node (lf 47830433718291) (lf 1130500272888872972) (lf 47830433718291) (lf 47830433718291)) (lf 55531042021443) (lf 3277089) (lf 7822239236948668891180)) (node (node (lf 2080595991) (lf 1130507971080994852) (lf 2080595991) (lf 2080595991)) (lf 14295916691) (lf 3457393) (lf 954862084565925940)) (node (node (lf 12416589991) (lf 999881586956746760) (lf 12416589991) (lf 12416589991)) (lf 15101304993) (lf 1008923973335646294) (lf 981902372551442490))) (node (node (node (lf 918820095555379332) (lf 117655261184086) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653869361651925158) (lf 738678304516898848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 3162371) (lf 7896026204447548293148)) (node (node (lf 18143619751945) (lf 137998641954836) (lf 18143619751945) (lf 18143619751945)) (lf 12175328513094859710530) (lf 3260721) (lf 94565114052652)) (node (node (lf 8191210140627843104918) (lf 138001058709546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1761493) (lf 3506559) (lf 963870381587300406)) (node (node (lf 1417261) (lf 91264834125832) (lf 1417261) (lf 1417261)) (lf 1630363545429098538) (lf 702645108646051864) (lf 7517061178))) (node (node (node (lf 10805715085) (lf 8456585316) (lf 10805715085) (lf 10805715085)) (node (lf 483373) (lf 8191264187117543702566) (lf 483373) (lf 483373)) (lf 3293449) (lf 918820090991345692)) (node (node (lf 50029725442067) (lf 1130514567211335702) (lf 50029725442067) (lf 50029725442067)) (lf 129757137707148) (lf 3342663) (lf 819754092120686644)) (node (node (lf 1008894837821505680) (lf 16845832262) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 15101305037) (lf 1008905281637974068) (lf 8043744286519220420662)) (node (node (lf 11879702699) (lf 8191102043237306908684) (lf 11879702699) (lf 11879702699)) (lf 16040706222) (lf 810731502655930392) (lf 117654589980736)))) (node (node (node (node (lf 1597603) (lf 8456634432) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 6125039690877872898070) (lf 3691421747) (lf 3691421747)) (lf 1859763) (lf 981868290106933272)) (node (node (lf 46732801155093) (lf 16844898312) (lf 46732801155093) (lf 46732801155093)) (lf 12819284142) (lf 3408153) (lf 85769021341724)) (node (node (lf 88521223397517) (lf 1130500274231050272) (lf 88521223397517) (lf 88521223397517)) (lf 12396716473473078771788) (lf 3490145) (lf 981883680853590068)) (node (node (lf 12148121765) (lf 1130534361910591562) (lf 12148121765) (lf 12148121765)) (lf 1008928926708973774) (lf 9060532288) (lf 7114063930))) (node (node (node (lf 1368199) (lf 963886875335639124) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 909809593067536406) (lf 1499191) (lf 1499191)) (lf 25233924214) (lf 810733698726395932)) (node (node (lf 10256632915856673923090) (lf 1130514566540247052) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 56630687883331) (lf 3162407) (lf 963864884029112364)) (node (node (lf 6375596055) (lf 1130525563267301412) (lf 6375596055) (lf 6375596055)) (lf 186922681647172) (lf 3252619) (lf 954863182198292534)) (node (node (lf 1515685) (lf 101165807435784) (lf 1515685) (lf 1515685)) (lf 7181492323) (lf 1008926172358901850) (lf 119853613269050))) (node (node (node (lf 18120032286) (lf 117656200806486) (lf 18120032286) (lf 18120032286)) (node (lf 9076653868811560468630) (lf 7453232291282698944544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 3227907) (lf 819740901605031964)) (node (node (lf 1261025489527668744) (lf 1130525562193559572) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 113263389532354) (lf 3359031) (lf 8043744281021662281772)) (node (node (lf 53328528793625) (lf 1130514568553513002) (lf 53328528793625) (lf 53328528793625)) (lf 1745049) (lf 963853892201398296) (lf 100062403756086)) (node (node (lf 3020251173) (lf 12348604424) (lf 3020251173) (lf 3020251173)) (lf 69826572574827) (lf 702645111867277336) (lf 954875276826345536))) (node (node (node (lf 1543675923) (lf 8456634470) (lf 1543675923) (lf 1543675923)) (lf 532509) (lf 3244301) (lf 1008892084880932892)) (node (node (lf 10404224882845128286226) (lf 1130491477735243802) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 6376005711) (lf 3211601) (lf 7896026217641687826484)) (node (node (lf 2617548835) (lf 138004682702958) (lf 2617548835) (lf 2617548835)) (lf 53332690034775) (lf 954863185621057590) (lf 1008906380545622070)) (node (node (lf 11745452199) (lf 675621312663830548) (lf 11745452199) (lf 11745452199)) (lf 62129856716849) (lf 83569595072536) (lf 119853613269056))))) (node (node (node (node (node (lf 286739) (lf 123152148201536) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 720657308937617428) (lf 16040583343) (lf 16040583343)) (lf 974899) (lf 954846689523925016)) (node (node (lf 10134659219) (lf 137998104625160) (lf 10134659219) (lf 10134659219)) (lf 35738356244535) (lf 3244303) (lf 918820092736274460)) (node (node (lf 86871888846994) (lf 138001058578458) (lf 86871888846994) (lf 86871888846994)) (lf 6375989319) (lf 3391829) (lf 98960341942324)) (node (node (lf 3422904355) (lf 1130525565012131902) (lf 3422904355) (lf 3422904355)) (lf 53332690001951) (lf 100064618856502) (lf 100062672502838))) (node (node (node (lf 2483101701) (lf 963882477960216652) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 6125057705276382412822) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 2023543) (lf 83569998069784)) (node (node (lf 117110136283283) (lf 1130484879725854732) (lf 117110136283283) (lf 117110136283283)) (lf 4362592305) (lf 3244315) (lf 85770363600924)) (node (node (lf 990878240020267148) (lf 1130514567882424352) (lf 990878240020267148) (lf 990878240020267148)) (lf 6107603027) (lf 3457383) (lf 98963563216948)) (node (node (lf 161635054706722) (lf 101165002031112) (lf 161635054706722) (lf 161635054706722)) (lf 1004422578034032798) (lf 981901276059746388) (lf 112157031759930))) (node (node (node (lf 1155085) (lf 116555749572692) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 909809593470238742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2105595) (lf 8264952078723155656732)) (node (node (lf 7896026202252887867526) (lf 1130488178797658132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12027736550504854511682) (lf 3162411) (lf 94565516656684)) (node (node (lf 14966595743) (lf 1130507971215212582) (lf 14966595743) (lf 14966595743)) (lf 52232641470535) (lf 3473785) (lf 100062403706934)) (node (node (lf 1342104577746755618) (lf 747687700647411720) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1603336999258325028) (lf 123154363039840) (lf 6845923386))) (node (node (node (lf 1302663) (lf 119854284488794) (lf 1302663) (lf 1302663)) (node (lf 101717040857240) (lf 1071957877122252832) (lf 101717040857240) (lf 101717040857240)) (lf 3350935) (lf 963856087936090140)) (node (node (lf 10805780631) (lf 1130494776001740822) (lf 10805780631) (lf 10805780631)) (lf 44535388921925) (lf 3547567) (lf 981879284820557868)) (node (node (lf 10625612834976808796184) (lf 1130507971886301232) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9224371956933029675210) (lf 85770967187484) (lf 7822338321638029361206)) (node (node (lf 97318390292621) (lf 6124994649384040972300) (lf 97318390292621) (lf 97318390292621)) (lf 69826438324327) (lf 774702705905336344) (lf 1008922871206674496)))) (node (node (node (node (lf 1106053) (lf 7517012032) (lf 1106053) (lf 1106053)) (node (lf 167130062790700) (lf 8191102047635353419796) (lf 167130062790700) (lf 167130062790700)) (lf 2056437) (lf 83570400428056)) (node (node (lf 15944596496403) (lf 137999446966280) (lf 15944596496403) (lf 15944596496403)) (lf 34638576148511) (lf 3195157) (lf 963856089278496796)) (node (node (lf 1286173) (lf 1130514567479771162) (lf 1286173) (lf 1286173)) (lf 16040714443) (lf 3162463) (lf 98962892079156)) (node (node (lf 1351717) (lf 138004682096708) (lf 1351717) (lf 1351717)) (lf 69825364418639) (lf 9060532282) (lf 112155286831162))) (node (node (node (lf 2483200005) (lf 112157300408396) (lf 2483200005) (lf 2483200005)) (node (lf 3557072917) (lf 747680006884605974) (lf 3557072917) (lf 3557072917)) (lf 8121147447) (lf 6715389547731715719196)) (node (node (lf 6641530511650192507012) (lf 1130493675819008012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1597507) (lf 3178785) (lf 810742499382820908)) (node (node (lf 2214846487) (lf 1130494776941264932) (lf 2214846487) (lf 2214846487)) (lf 5839151123) (lf 3285391) (lf 8265096207105371308084)) (node (node (lf 819750800901554310) (lf 101165136265224) (lf 819750800901554310) (lf 819750800901554310)) (lf 193520556818464) (lf 116557293224020) (lf 116555078336570))) (node (node (node (lf 1207006484530167821) (lf 981902374967394390) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015777091735) (lf 8191102050933888303130) (lf 105015777091735) (lf 105015777091735)) (lf 1720444884563640414) (lf 819740898383806492)) (node (node (lf 18143619768341) (lf 1130496974890811412) (lf 18143619768341) (lf 18143619768341)) (lf 58829979639883) (lf 3178801) (lf 963864884029161516)) (node (node (lf 12819095703) (lf 1130525563401519142) (lf 12819095703) (lf 12819095703)) (lf 16577716439) (lf 3416479) (lf 100064014319670)) (node (node (lf 11678351531) (lf 91264028819464) (lf 11678351531) (lf 11678351531)) (lf 13208400242012121219110) (lf 9060728952) (lf 7114375226))) (node (node (node (lf 1695903) (lf 7114375268) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 909818389160575014) (lf 34638576050203) (lf 34638576050203)) (lf 3178761) (lf 85769020981276)) (node (node (lf 12416458905) (lf 1130507970141470742) (lf 12416458905) (lf 12416458905)) (lf 129757137707210) (lf 3227975) (lf 94566456573996)) (node (node (lf 725166411895472272) (lf 1130525564072607792) (lf 725166411895472272) (lf 725166411895472272)) (lf 14832853197) (lf 98965106720820) (lf 954863183406465078)) (node (node (lf 1062946280693907596) (lf 7453160222693544607756) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 13503584177088541573198) (lf 7527082313574408159256) (lf 116555749425216)))) (node (node (node (node (lf 1597575) (lf 8456552512) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 693636810684973078) (lf 11879702701) (lf 11879702701)) (lf 2023603) (lf 954846690732048408)) (node (node (lf 46731190542357) (lf 138000520839176) (lf 46731190542357) (lf 46731190542357)) (lf 11732696719620923932702) (lf 3227927) (lf 1008892085149630492)) (node (node (lf 15944730714125) (lf 1130493677161185312) (lf 15944730714125) (lf 15944730714125)) (lf 62128917192781) (lf 3318163) (lf 918833285130879028)) (node (node (lf 11611185315) (lf 138004682096710) (lf 11611185315) (lf 11611185315)) (lf 105785658223678075989245982) (lf 117656804573248) (lf 123151745286202))) (node (node (node (lf 11074117765) (lf 112158642618444) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296319124) (lf 101165136658454) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7986798647) (lf 774704904525938716)) (node (node (lf 47830836387863) (lf 1130507969470382092) (lf 47830836387863) (lf 47830836387863)) (lf 55531042086981) (lf 3178789) (lf 819749697295401004)) (node (node (lf 4228112411) (lf 137999715713060) (lf 4228112411) (lf 4228112411)) (lf 14698602707) (lf 3482023) (lf 954862085505450036)) (node (node (lf 1450151) (lf 1071939182068416520) (lf 1450151) (lf 1450151)) (lf 1153045214564941984) (lf 117656804704342) (lf 117654858416186))) (node (node (node (lf 918828891648401540) (lf 117656200708182) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651925142) (lf 828753601639006240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 3187075) (lf 819740900799725596)) (node (node (lf 1261025489527685140) (lf 137998641971220) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12175328519692063694914) (lf 3309873) (lf 94565516705836)) (node (node (lf 1318945) (lf 1130507971483648042) (lf 1318945) (lf 1318945)) (lf 1843415) (lf 810731504870522904) (lf 981884780365217846)) (node (node (lf 26941055131685) (lf 999890383049900040) (lf 26941055131685) (lf 26941055131685)) (lf 1630361895557480490) (lf 702645109048705048) (lf 8456585274))) (node (node (node (lf 11879456909) (lf 7517061222) (lf 11879456909) (lf 11879456909)) (node (lf 483357) (lf 999890383050244134) (lf 483357) (lf 483357)) (lf 3326217) (lf 954848888547180572)) (node (node (lf 50031738724379) (lf 137998776270870) (lf 50031738724379) (lf 50031738724379)) (lf 1695823) (lf 3195211) (lf 819754092523339828)) (node (node (lf 1008894837821472912) (lf 138002266783818) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14832803997) (lf 98965107032116) (lf 963870382527004726)) (node (node (lf 11879702695) (lf 5903633724897170210836) (lf 11879702695) (lf 11879702695)) (lf 16040706222) (lf 810731503327019032) (lf 117654858416192)))) (node (node (node (node (lf 873787397950718084) (lf 8456699968) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3959857203) (lf 828750302432985110) (lf 3959857203) (lf 3959857203)) (lf 1728691) (lf 1008889886126374936)) (node (node (lf 46731190509573) (lf 138002265882632) (lf 46731190509573) (lf 46731190509573)) (lf 12819284126) (lf 3490073) (lf 85769423994908)) (node (node (lf 86322065875085) (lf 138001058627616) (lf 86322065875085) (lf 86322065875085)) (lf 1513271053890756686) (lf 3514795) (lf 1008905279020466228)) (node (node (lf 12148056197) (lf 138003608223824) (lf 12148056197) (lf 12148056197)) (lf 8265145767599913156766) (lf 9060614208) (lf 7516717114))) (node (node (node (lf 145137145552900) (lf 963886875604074580) (lf 145137145552900) (lf 145137145552900)) (node (lf 34638307581975) (lf 82468741349398) (lf 34638307581975) (lf 34638307581975)) (lf 25233924214) (lf 810733699129049116)) (node (node (lf 10256777031044749778962) (lf 137998105182220) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 56630687948871) (lf 3211559) (lf 981879282807029804)) (node (node (lf 6375858207) (lf 1130534359360454692) (lf 6375858207) (lf 6375858207)) (lf 186922681647124) (lf 3375481) (lf 963870381587251254)) (node (node (lf 1515697) (lf 87965493886984) (lf 1515697) (lf 1515697)) (lf 7181459523) (lf 123154362826848) (lf 119853881704506))) (node (node (node (lf 1187975) (lf 1008926170144309338) (lf 1187975) (lf 1187975)) (node (lf 12416639157) (lf 747685504442744864) (lf 12416639157) (lf 12416639157)) (lf 3252619) (lf 819740902544556060)) (node (node (lf 88520954929301) (lf 1130534358286712852) (lf 88520954929301) (lf 88520954929301)) (lf 119860593524939) (lf 3244351) (lf 8265105209906579554348)) (node (node (lf 35736342732825) (lf 138000118448170) (lf 35736342732825) (lf 35736342732825)) (lf 1843353) (lf 1008889888475185176) (lf 100062672191542)) (node (node (lf 24741897609229) (lf 122058139484168) (lf 24741897609229) (lf 24741897609229)) (lf 62129856929871) (lf 6641602569237720039448) (lf 963882476215304256))) (node (node (node (lf 1812111379) (lf 8456700006) (lf 1812111379) (lf 1812111379)) (lf 434221) (lf 3260685) (lf 85768618377244)) (node (node (lf 10404368998033204142098) (lf 1130493676758532122) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7449747535) (lf 3244369) (lf 819754094939258932)) (node (node (lf 2885984291) (lf 138001460527166) (lf 2885984291) (lf 2885984291)) (lf 69825498701915) (lf 963870384875814966) (lf 100062404050998)) (node (node (lf 12819226795) (lf 8191029990041315360788) (lf 12819226795) (lf 12819226795)) (lf 202317723713616) (lf 83569729290264) (lf 119853881704512))))))
set_option maxRecDepth 524288 in
private def p20704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc4186896b12d20f4417482b305a91bc617f8445074e0d144b483cb05891bb6095841b082209644758263025e04f4150891d12de018c1d981768407080c56d812b05411bae37586f10dd92b6e12682030a6a2b6a378c3e70de12b6e101821f053a0a8411e825102a6052c56d4b09923a24cc44b8ae111d52c1e24b80bc960b01ec04186e712052c0e01f800101792bce17f8af28427084c02e4b018a9a134256dcadb11d92bfe57d805c95ef2bdc02e4afd8a7a125a40ac81d10320f9c40a4afb892e2be629e848695b7226448f890715b6034c0418af789122bd654980bc95e701741fe82138916084c26bc46509ad2bc609a813911f12bbe00282c295db0f4447a4ae795ce2ba40eb8aeb920a04d44754ae9920604d44744ae791ca04d447f4ae582422ac2571c10f0222014c01a88ca95c3009c0698adf807e017455bcab708dd2b761a480c095b725ec185805c95b3087c4aa44a98a5e12a255fc4c908b62aa6242805c8dd306340e9424d955203aa10fc24d053903ae075821f08921ba40958abf125a2a140f68acd83fe0a8254aca95041d1ba64a88acd12e207e4150821f0dd2079c4b1815313462abc56bc05d090e117c2608ac2959b03ac49f895102fa087c224820b03da2b540ff81d3002a2b3417b8aaf00e6054c4d14ad580ba121c22f829d098208f40d240eb8dd2087c0f4896301d604ac0a989a3155e0174243845f09822aa44a88ac3958a2ad611e829c95532aa414e4aad84060a8236fcab5134103ae56a80cd0dd21b7c4968ad3122a0a7411e821f03d2258c0758457092a12f4562895104a223ec5568135017903ae56a80cd053a229436f892d08361044237803f1586009446f82a101d6080c12c4ad5853a08f4374821f114a1b7c49681e912c62b34150816f040604844a888df158a009425e845708de00fc4be80d1049e23ea569c11d0d5d2b0e06680df007e009446f46df914a0a841018951053a1ba410f81e912c6060411e86df15851ba6461821f15a22a144968ad302a6053c0a589a311f6245408986e901a62292374caaf157e1ba2569c21f0de62b4622481ef03e607fc5604acd80c2018c1504ac18316074a548c2e5088a265c4c789a105f60ac454489a3061a0e8c1d383a9068a2a42553c54b09d52a2617d813900ba120c243845708be13ec277831906fa0b02542c1450de707e4150421f843e25f2365c16700ba2adc25746af888a042210fcac912c61abc29a892d043e25c414e823d049e093447d8951030206ec0d2893f114a12f401380d308ae11bc01f4535828a0a8210fcac912c6087c0eb893f03b6230c01b86af088a24b455f88a50de6043c02980610a6a042411e824f049a245447d89510106060436546f3957e0a840a9814f0296268c47d8915155e034c374c08300ba120c242848708ae116c22f84af094a125c0b480ff06fa02fa373c14b15551abe14e80631592258c10f81f912e2075c49f81db118600dc029820312a2060411e824f11f6229436f892d023a048435746df834a12f422b846f157e1b2c06986dd800200fa365c0d3017a069424c852f09851abe48a8083026a237c45280d1004a123e05e803f092a152c237429f8a9a123a10fc29d053e111410f86e90d5e2b045648963050a23ec56884330dce11445428a808d5f111420c841102a6053c4d188fb132e0d4c1a486dc843f0a7414f8ac912c61b7c55382a104060a7437786cb15821b0420d841111f60964568825f06561bcc357842d1502087c544853f0aa614e2553c4190822054c0a789a311f6265c1a983490dc91b7e55386df1582111447d8acd13460a8403881ff074e258c1a28ad195a22ab603d808315592b3647d86df158211141c48acd06ca24540868ac900f6258c568c29d054208f410180c112a22b3e24d8181034a11942624acd87120dec36f8445083210444ce8ac906a6258c35e826d122a043400d82e300e20a8236fc44b088e10642088153029e05144d1838906fe0d4c1db86de8a53153c2944acb898a0174232848a957b111455e4ac983fe073a563c24f05392b060958ac105412afe0958445025a04bc55f4ac583020692560c12b088a01c456089a307460a745628915021a022c47d812f076624b2562c13515870a7c47d4ac1888a04f409c8abf91f6245455ec08b02192aee1078ab980ba133c55bc54b09052ad610784cf08ae120c02e82fb132d2ace08781110226237c4618ab1806a014a557c307132d14d60308063054911a62348534955b2454555c44502192a1e2148a86955309344be4aa7853a0a7e127897c853b0a7c036829c954b081c1fd806f05412a8e19f8aa18a121104235c46b0a9111b62368550953f05841d74a9d8852114a26dc54f09b508de212823688db11b429f8440846f08a411b46c18d8209c43684a9b82ca0eba21ac43508a513762a984dc848f02e4123449f88d6127a286c5530a192a6621c80b90695146e2a185450a352a5e192833c952b12f42a584ce952714bc24c450f8a96143a1bac37505e905e602f806702e905ce0bc806102e52a46160831909d62a3e2a584fa8743227c1b288a2873b0e84037839c951b10fc1e28a8b8a8214862a7852095130eec2064a87887e1144542c53f1507154c2a84a81885a110253fc42f088119c653f827104fa19c253fc68504ee1e7a53ec3df00b9) (ReplayFast.packedGroup 6 0x11ca22bc3d112950b5602e8afb0181090603d808315ad065e22282d480c7080c126844509ea065c031894b11ce252418486ed053a08f41208919028a14d403882e300361b9c480813501060174243845f092e030416ac34506920e9c4a7424186122cc2031c4f504061bb40de84f5049a0b545618063126e224418483cb12760ff423281a7035221c443d818504822a32031c24d032e080c0be8063113e2cec24688591321018e12682d509ea2b0c5a5845b00c60f2c1ed83e7113a112431680d3124a14d40ff81ed12b6075c375406382fa2d2c2258449088a069c25e845708de21dc44e8027007e034c068892511ae051429a806300e205bc16f812105e921de1268309097a115c2678465049a0b5445083fd042221dc0ea8ac911292b0e472888b11e605f418483cb10b311940d3445b84060b5427a819710b2104420d829d04b208f42228ad508b62b0c29a807105c6006c59a8ad78dce240222dc2030822093416a8197053a08f420d84f504b221640e18181158a12fc22d84c90392075c0ed8ac3037a0514457893715a60c245738ad695ab252c0c08ac5097e116c26481c903ae06f449c4859849a2d1442c895d129607fc0e982a102f604ac0a9899b06162b5242cc29d047a0934222885900e207fc171894112b6006c18483cb0dce06a45748aca90b3111420c8411054201bc0a982e306a600740e9885912812d1622288f511d207fc0e982a1003a01bc171485992b625841e5834910b12b0e27a824d04062b0c473891916622cae184894895870b540de84f5049a2b0c0eb88e5169a04bc49b830915ad065e1268b4907a22cac5a28197060a0b5456b812b025e04d456181d703b62d340de88ff15a622ba40ac813102a0f8440d4b4d837a245a561c18115852d2e131829c96932cac5a2824d060a2d245648b4b123622540978ae116992d2e12682d509ea0c140cb8b4516562d245a58ac9160a051429a806300e20a7411e826302de043c5a78ad31166078c5a64b4f888a2ba4481805d090a121c22d845f094a125c07f80c106ca0d141d3896096972b245a7812f15d22d2c48d4b4f95aa05f45a6c1bd12612d2e564814b1556022446786af021e2b4c14e88b3047a00ac024847908f6115c22d84bd09a206a410883db07c21bba5a4cb4508922d240de81ec96932cac0cb824d060a07fc0e98535003205ec3738ad5168f04bc09a88fc96572d140cb824d060a13d416a8b2b11d207fc0e98535003205ec47186e711c204b456a4b2b8892070c1e88181037a23940f681d71656072437783e109922c041084b45840613d43764b4383ae22ba0cbc203032e251259fc025007d065e126820305aa13d40cb894107a211240de81ed125e075c36282710da92cc609781bd11262b84497419791ce0c140ff81cf03a600640cb86e7125e240409a853512322b8444944f5840609340a784f5166207fc152824f12ea0f2c4a24b3b92960f2c4c84b3189ea053c55e824d05aa080c5988b37167625241848b3507b60f9c59f4b418a9a11ea59fc44510d61f640e280f915732ae41084b3584060b541268b3f049a080c222894906120b545a08211099e115c59a88669683075c49781bd12892cfe1fe894c96770934101814f157a13d459b8b3b16612cf60de89769677060459d8ac3049a0fa41ed83e7088a21ac3ec80f915a92cee12683cb05aa264c17f83fd16760f9c0e287d89677111443387d501f22b5a59cc23d15892cde48083cb12192cd624184c7039603e402e4ac38392132422d84bf15852cce13687be966313d4126820312820f2c4ad4b2f87c20f6c4344b2d806e014a595c18116122ca60e484bf0a9a132257ccaf909812c6e1ee88649633120c2a58478962b1f4c1ee87ce958f111443187d101ee1a7a27ac4f516322b1c58d4aef8046119402181a708de002c22b84eb058513d60a78abd0406093458a82d4891b0c14184899088cf13d402e84670919119625e84c508ae119423784f315dd2c9e22f8b25890e0172591c4451206256c4af889506120ff443187d101f22c8602e8483090e115c22f846f09de2bbe5778042963f01741618487163b14f42774b1b83fe255258cc14f05412c5e0f481ce962b2c5458b8b09097a130422b845f099e121c43b83fd132624444cf83090272017243bc8770fa207141084b17929a24044a782ff07fa04e443b87d100ba071424584d704212c562228b1505fe0ff443b88630fa2071410884cf08ae120c25e805d161203e44804b15888a25344c98b090612131423284f305860b14159834513320c341d34b13834e2c460bd81d296172b1c4bd4b098302069a56dc3cb0de30acc16146ed8836104412c829c85ab093437682d50256053c0a28b0912c90b5616a8203128609345668953054201c43788adb16151bc60c086f1034e0f2c4b446f1957a241437684c1098a117c232848709e6017409c896f0de225b2587c3cb05852c3600c81d296171bb402e848708be130455a8aea961306f45844aeb834a2b140bd895303fe074a56dcadb15d62b4c48e42d585aa0a7256dc12d025e241455e88ea85ab080c16a824c95a304ac02e42d585aa25b2376c30912d10b564a18ad11592254c0c0823d034a130422f8487116a0bfc02e812b0dda2af4482813912de0bfc260845f090e017409584c508ca13cc25f845b09ee)) (q (ReplayFast.packedGroup 6 0xabc1614b5b80de111449c82e316b624da5b2c18d12aa06cc4984b6396b60b8a5b0c06f00da019c2228b5713052d7e5ac8b45028204ac037844515c2249c171892516b70abc1a482c096b306345a280f3012205040958b5907a2246c4aa81b315c224c25acc23d16b22d6a5aec93f036625f25adc06f00da019c0d783fb031224fa5accb45028204ac037806d07f62b844964b5785c600740d74b5580de01b41fd490787560c7a47fc14d157a04ac47f890711f22d0c02e84870a7a13045a9c06d158a069458888e8920f23fc0a0814d0256123c069892b1606131428b8906960701b456281a51622246a247cb030a2e13140d280070006123a581c47509362c0a5a8c30b155d2be657c81a8969f11143bd828b0e812d3602e8299091214bc2704b499236079448b4b358256111406980bd02ce01ec59a48ff91fe2d1655e814d11f22d0c0a0812b00de111402e84830a9611e45a288a900462d2437788c50112042c087804b05ca0b7c47a82e911ed2d2655e8b451152008c0a688f916862d1e0958ade968b2af40a688f916860504471812b00ba120c2a5846f023e231401280d5007d2d0e18388f291ff05040a5823f15ce2484069803f08de152c24188fe966b043c0854b318692260247fc14b029a261c09588fe9583259c11f88ea899b145c266493392662b044a94b2d965a24520f2c18b03c92cb6137896289d314f427441e783ce073a58ccb1900b9232e4a9826f12cd07960f281d08ddf034437748a78046009446588a703d62342594c04900822bf622d847c95e7020c05e4ab784f21c461388710954b09cc49ac2790f39241e24588ff80ba0bf41838992918f04bc0b380bd15fa12ca084c4450212112c55580890252011c55e8a9d118a1bbe06a88e283fb145c24041eb80ee07ac596418d831a07f40e946e991f2113447d4543956e0102283c327154511ae2358508875f146c1d744d1885210fa229c5450a8507264848abd11dd05be2a78506812311145a18453154a024455e816f11de1344490812f0dde01b4037814d130e07244ab81d3003a062c171893513060c0c37441c983920fdc4c44851860e26020e4c30b03911bbe55e816f11de1344490812f0896111408681090032006c04481290dde255c46388511312072417b830505c6260a0e4c05d090a25cc2a684c9037207240c0894690a32484477844b0822111c20c83f7062226144c383b713020d4c1d5834910a1231e03883f104121e2e0dc89728ddf2af4477812f088a2bd40e981e900a201c4100893505be26244c183050dd32b8444d44d182de259c2228141021a042456980190112043c45b88d30056012423d84790a9a152c26884c70dd2074c100821113120ff44c246e992ae07240c0817f128e0a2649a81b312e506b60e9895682df2af40b7809908361044224825d04ae06b437481b303da0a220b7c41b0822112414483ed04ba095c0d686e911fd02465528909012205bc1f6c78b168a1f5a0b7caa512120264048c09108a62a944848b43047a06b4480816f0402245448283ed054e206c1498af312210fb648a890512220e361fe87d482df240c0c08b291589024655284531686024448486e902de0a2637786c482df11240f681b3120d02663c5879c812324042298aa512122d0c2228449071a0fb447e82890fae1efc362879d051a1d245618907098a130412f82630a2e14f4388860108c6132c0e5890303a600740bd818b03e601d40b7812100a2231c17087a90132024448782cb00190a26552890108a624144848b430f1608f459882891586131428b848b00ba0bdc1fb891505fe2442598c20f09a614f42608ac3958a0694588890287db2a944808453120a24245a1813105561e7440d820f15760a4426982f70a7a13040d483fb07da24521c6caa515860e340a188fc95872404484841b0822238412e823f0f161d221c6c12b08a6241455289091686111420d841105561e743ff881b0f162aec12e838d02a2244a552c453158523fe0d981ec88a72d0c5988ae508a62d0c598829d16862cc4572841b08220a840a788ff037e096247fcae50542054c489814f11c204ac54288fd03622a9447f888d049a0c2c5704b319662106c2088b3512121e2c0df81b704a91bbe377828b0da91e2e3c582870522206a3c5c78b05161d7a59ac1bf157a106c208825716622cd43af881b052225ca59ac41b0822095c598897305160a1c3c54b31883610443eb86c5042e1e745988b47157a06fc12b8b34968f06fc4834b318542052c4838a8511fa2b945a5824f166218025a1c27516852d161468748968709ec3ce4b358e920a344b94b3191c2034c446445382960a82219c433070a114a582c973036606d449a81d712cd2bd60e881cf003201b45554ae98052010a55ec1491579047e222811e95cf11140118025116e234c08fc089023e042a572c20703f307e40314add840e0a8256bc07515c92a7606980d111922b4c45345518aa6154454e4ad592060f4448743a187422232564c00300852b0e5528062956325844ad8b0510ef04f456e4871860e2522127c14f049e0a9242cc06115611bae5a388e1025a238a373c12b123604b40978903157a23a2261caf50912130c02e83ed0355078e0f18b43116518b629e84c089eb23a4467889508bf034405e41e383c6076c498445b8a7a) (q (ReplayFast.packedGroup 6 0x54c477814711c6026447682ab037e23aa0b6c2ff0612264a04cc0b302a2239c060806f00da02640d383fb11f603b61e588f2818301b40bd818103a623a204cc0b302a2054c477810b11c2239c060841b08220974095806f00da131425e85170a96122c26780ed1582085404c8a7d02d903b60a880b302162384473815311de04ac262851709160174260853d09be132c240806f00da03b4474818104de0a5c0e683eb02db0fec47d40ed82160544470814711c601b40e781e703aa150c45440c1825601bc036844516a6131426085170a7a122c26f805d052a09bc47481d3003a0b8c47a82f911ed02ce20d8411016603b412081bb01820a1412e83ed047e0a6414280b3021619cc0aa816d03f9129e184892483fb25bc23981fd0e710fb607682410376030411f80b308361044142825d05322d541f686731346129c4b0826f0e9e1d0c3a444a7825601bc036844503a6073c00e81d505c62aec182899a87db08fc5aa810b025601b41f684a7089a0c2c5a644a78dbe2cb40ea81ce8533042c095806f00da187456184c10a7a137c14c844d07ee24520b6c3ed08e61d9407b837f0c9e05b43ac43ed888a129c3a040c1821612ac48480ed048201b432f83ed037603043ab8b5513111d5e4b981ad016604ac18584d5037e2b0229acacb034d135602e8483090e152c29e84cf098208540d383db102912ae03680ed0cbe0fb4085853509aa23f20ddc0ed021601b40dd865f0956242429a88fc8cbf051c0a98920895701b407681bb07da090426a84aa8a9f001402144ab835a020c2a781a7098a145c279865f13060d94255465f80de11141718981055e0d2418382c68a9f01bc03683fb13120f2c4c044ab825612ac29dc27d01fd126e2a7853b081903060d6808302560694262851709362cc406044d5848203b40368535053a08f4041812b1606131428b849b01820d2449243ed930e14d449541bb848203b4059810b025601b420d841108920a1411f825d169e0fb426a861d0ce605540dd848f01a223743a1874f04de03dc4b0865f03a6073c090818b03e51d0e095806f00da1d5c0d484c50a2e122c02e83eb0e851d5e037806d0ead06ee11f806f00da07f43a781bb0a2e13140d4875787ce1d0e1fd89a2837711d44bd81bb127a1bbe013804283fb01b413780f712c2074c0e781e702f6075446081a5004601240fe84c48ce708fc33946ed83aa071a339c147124a24a40a3812b05f60174243853d09822c0a30ec913028e23f226ac23f169e02cc208841906f6187426a828b07120d4c39f44d5821613541a4890c89ab0dec05984110832135230ec2850166042c1bd8155169e104420c84a7051603dc32f816d0efa0df426ac3530ef1129e3a7837f07121d0c1ab873e848303b4059810b00de01b4222841b0822106448089190a6a051c12e8947129e090424c836512960b8c4a48353003a0d240e9894104de1cfc14687b8893311145a78287051a1f02120c0ed1232051c4a7806d016614d44a3841b08220974085890100de1114120894103a60074171894b06ca11ce222875710060a443ca424181da24640a3894f00da02cc29a8947021624042228411083209bc3d1879507120d4c3c9414b86ca200a076c49902a603b40a5894f0482034c059812b0dda011423784730a9614f424a84b3017e129c0b544d383aa2162253c44506fa0e145a5861c82972ad40a544998256129c37784a702ae02cc085815501da034c095806d1202251c0418af30932231c24b88b1021e044429e88cd09be21642698941096309bc14a44a782ae02cc0858155094e24044a381150961134e0ea81e703d2250c4978027041e00fc22d84d289631264458810b120203b4069812b00da059c0b484b504de14bc4a084d5039e079c0ea820f12851266085890101da034c095806d0226059c0b484b504de14bc4a0847f039e0754011804882d3020c0b480fc81db126411e829d01da129e11f81ad094e00a44bf44a78216242404180d300de1114020846f0a96115400682af05c6260c1598980835b01b40bd8181035905a622284a7094a14f42a68497096202fc0b48605868a0ea41ce40ed893208f414e80d302ae042c2258947050e0a344a286050ce603b4091467382162404339811101da233224cc0d3021604ac0a5890115e61264297848910e2017247fc027007d150e011854290e301bc0368b2b07f62542377c0d3091d150e08980488313258c0f2893e8297034c095848e8217053447f810b10e2253a085c06f00da052c568818d03122d140a0812b0216246c069805d090e150c29e8001160d150e5a28141031a246c069854282172d140a08abd0256111459a86ef01a6247c57088c90046022402e810b0906043c2a584790092076c48e4b3583122d140958b4700022bda570c8ad023e23220a5c189168a05040a6814b0256261c4958ae100ba120c243854b0a7a12bc24b8b35055625ec0da896e95c305344ca82fb133d06265a288ff02820534095806f00da019c222823d0312253c495897b036624f45708b6916ae266a5b4c301132906260c4887191fe2d7c4388b45028224640698b4696bf008c01288b1023e23325acc02900810626037806d03122b4618583f7155d24760da891c83130624277853d090e2b420c4c23d168a01b40338b5916be2d6c0c481ae96cf) (ReplayFast.packedGroup 6 0x2640c682a702560174242854d099203dc07d84870a7a137c07180f5021e125c22280af02a20e741a2853b081e238c464865f81a202fa207c111081e231229dc099031a04ac30e840f115a246c29d89168c3b23a445488e50a7721640bf86ec881f034c05f40e38226246c48b817f03be071a057c0fb16aa042c07b84df021e0a140aa853b0222044c05788db11be23741d5844d0f8902be07d8099081e106c04380e30a8602bc0da82348a870a9c095803507ca22e229dc2a702560f9449144df8362026226ac099054e04ac02e84850a9a1294241854b08de03ec03081b100860004011802701fa245c57188ae8043008402144c591f223744608083022e03f2255c09115aa2452253c3d105ad05a60858099031a240c095815111d2034c5798169050e059a246c12b0286051c4748961069211341b2839687d725641f2c05d05a3120c2a5846f15d10a9e5aa828986120bec4d04241843e25ea109c3d1039a072c003828301f9078e13780090016040c16881cc81f703ec04c81b912c905b61a4844d0f7103ee037806d07f603ec0858099031a04ac10181e30cbe2484484898912ae261c0a1824111de0174041848502da15341b284a504da040a0f1c2130132063407d810b02560f94120805d03c6121c47e891b0a7a09bc3d1879d09de0f4414441e3828e03ec04c818d04260f94095805d0906152c26781e3089a25844bd81b3054e24f20f1c10b01320634095805d091214bc270814304260a5c0f188e904de23820f1c099031a04ac02e84890a5e138410982970906152c267846f08920fac4aa8b650366009c0f6820f007e078c0688ad7119d0fae095826f0122071455d43e581320634095892d12c6051c4d18aaf00ba120c2a584cf16ba0a9e0eb820e8427042c04c80fb04060a9c1094289848201bc222844d07ce0a240a3892705c62d9c492428980de11144cd82e316ce2652120c4a706160c240a38994842704ac32f89211212261c0a1885111de017404184850a9a12940b683650a7505b6095885116c208f44c0834905a903ee04c806f00da0fdc10180fb05561e2a07dc09900de01b41fb820301f605b409586df02562aec1ef83e5103505b604c818d02da255c0eb828882db0834037806d07ee02640c6810b02da1e7440a8b2c82db0834037806d07ee02640c6816d0f460f744b181d716b905b604c818d038a06e44aa40fb813201bc03683f704060634085844502da084c40e88010f3e20640e289631206255c22680fb01ee0a444b0815111d2034c4634213831a0aac582895682db02640c6806f00da0fdc101810b025605b4109881d0f3e20641f58b2d131105b6155898902da04ac55c4215891a265c180899c835b120c02e409980de01b41fb80988297074c0bd85348183060429a40b384de1eea04cc0b30286053c04c812b00da03044a8892d1312268c557805d0906152c237814b12c6074c0c586ef127d052e085891502562abc02e84850a9a1324252806f00c211141378181038e075455980fd020200241b2899d05be265c1728a8913410306059814f0132042c060894f130e244c0a5896104de06b41848994835b052c4b08181025601bc222805d090a121c2a6853d099213bc0e683d113360b8c4ca82af161d052e095806f00da11140e9801d03160b8c49e899b004e0c1424040c18166050c0a7812b088a0c2c12080c109560174243853d09de08540d68919128e252c4a1844d029506b6262814f028601b4222817b02fa06b40e98933089a246c4ae814b8556052a262c30b02560174243853d0982053c0a18535034a0f2c11e8981089a131426a892706ca1262262c44d09aa0aac262849889ab0c2c222880309aa13161b2896a895702cc0a781430616042c095806d1202242447e890512060aac0e9817b09a90306059814f02860904185810b02560304480890911fa24140c082ab09a90906185810b025601bc2228241012212ac56a805d05c6121c59b890d055e14f427782c28957042c095806d03ce22ac011848180ba0fb6241854b053311bc0214241861602cc0a1814f025601b4033805d0906121c244854b0a7a14bc23784ef09821454060821504822464490892712362d24226836503a623fc1cb8019160603341a2823d018d0906185812b00ba121c29e84ef01820854244852f0a2a120c2a5846f08f202cc0a7806d04820fb4226829906ca25740e781e703aa150c45e43ed80da255c0e781e703aa150c45b42998166050c095839512b6042c036844b088a079c0f281250d2a058408988ff115d0906185812b00ba121c29e84ef01820854059814f088a09044a3894b089a0d9414ac26b0f810906185812b00ba121c29e84c100da0f2c589844512ae2574226836510c90856037806d088a0b8c00e82af03a62504587895a83770f2c58440c180de1114059814f02860c2c095805d091214bc27080c105c60abc243853d09de06ec48c8b0f124906ee04c80b30286111c22583b7088a01bc0a7830b02560174244852f09c2030416f82e50906152c27d81bb089a09bc3e987c5075607f64c983cb129906ee4c283ab063103060958445018207f40dd898283fb113413782a9052d03062228921124e09bc1e883650f7d02ce04c80b30256239c47c80c116862d5447d80ed81da14d20ddc36507a22cca04cc0b302a2)))) (q (q (ReplayFast.packedGroup 6 0x9b4207844b088e1b7c3eb845d0713111412783db0711093e222824e881f26141f6c21f12f10e2618f831b06fa0b9416082af05c107e609c826f16a2017424184870a9614f427d84ef036e07e42268389037225e21c4c7d7088a2d443ec83db07fa25a4127c2c3058a0abc1be8209881e0b820fcc1b912f906ee0f5811703fa06ec104844500e20b8c1578b5102720174243853d09de07e40f5824d13022c3c4a3420983860a14137820907da093a0ddc1fd03d60e2424686e916a204e4126805d090e14f426081bb00c6251a374c063130112360f58b51027207f41c4824d00ba121c29e84c109de120c2a584fb022e112c223848d0dbe09b43e987d707b61ba422ec981150a24941db845c8dd30f2c4838947150a246236fc01103fe1a561508980891b12344c946738022137e150894689a708f4152448d802225344c2818107960a9411e81aa871307ac0fe813904de0e241f6c44d0ce50fae03b82f487132d4402e84830a9611bc29d424f837e25f20ffc44507120dfc1608319055e0b9417041fd80220fac0fe818d155a255a0fec1eb07d609345a88139049e07f40ff8981098e251a0fec24f03d60fac1268117088a074c00e82e105ca073c0ea8b5102720174241854b08f213ec30e84d300a2137c1bf83ed158e0c740fe43ed87ba0f8458a80f70d3909361268988849f0fac0f58b510272255c1f68b27049d0fb64ad8117088a01c416f82e305ca0abc544895e849f125c00882a5047a2ac4474824f12a90fae0f58b5102720fb40c683ea87db045c22283ed00e20b8c00e848d03a207ac222811705be2d4409c805d0906152c237853b089a137e225844905ea014434a84de8a772ba44c7448d83d612344b143ed83d60fb4262c18d12be258c226826b036e13144a943ed83d6111408b8b5102720fb4226848d039e074c00e82e10a761a5607b86738fae1f4c1ed87d88c3b008c026453b85ca075402e84830a9611e402784d300a2137e35386a509ab0f6c35044d3916222ec263c3cb16411236226895b12820f2c13587d287db0044222896303a6007454882e0872f0fb44ce411783d60d9408b839712ba12345728982891b0d944cc899d04de113424681f7098d12361b2899d089a09bc1f6cb3b0fa50e5e4cc899d03fe07d44c1896b089a0ff413587d8822f0d940f5899d16a204e40088397022e257402e8485090e12242a6853d0a5e132426084e107da00f42468203130512364cc899d04de1134039848d00f2131e4b584c587fa1f62246c9990896111c1db892708bb0eac3e243ed8022252c1f6898316720a921f6c94b030204e4137844d038e09ec14b4397862607ae0f583f285df0be437842d183a6062c08a893c854f010c237854b098e07640e341eb80e20fc20efc2a112ad06c6160804102d30d1406680c482ab0a844c1414f8402074c00e8445061e0b8a0a2c95d0402045e0e9818b1272045602e802707d903ee4d1834911f5038e20c841106a611144ab88e912c2258c1a4844d109d026613781028023004407d8099036a25d2030c53d08b9004609582a70022038c02e401180c2054c008410b87ce1ef2030c2a702560174030814500210186243853d092e018404c810b0256055410f891f022a034c55a8af2822b018416888f080c3053c008c2a70256004402e803585a225fa008c2a716aa03ec0858099031a04ac02e8485090e12242a6853d0a5e129426484ef0a2a038c01a8143028e0164008806101fa0454003807f0106071c46281d503622b5c47281df115101860a3814301320634085806f088a2cb4137848d11d225845b1895c80b3111402c87c10206020c3744059965a09bc4748961089a0d241cb4011821e02640c682a702562d5402e80e3006a051c0a184870a7a13bc242854d0992129407d80f7022a05a408b81b1098a00440ea81c703d605fc472401180de018422584450892014c02c801105c60bba262c41908220d4c26288c302da22a208bc41908220d4c0238117098a237c0b688c482d304ac04c818d01f60a9c5aa805d01c600d40a18147022a0f94243853d09de12142a684c9036205a430e81eb03aa216445c41eb838e072c0bf893f127a0f445ad416980460a9c0958480822b1064208835312c623a40b6896081c7042c168890a806b02640c682a702562d5402e84890a5e1454243853d092e120c2a584af006a038c4b1895f123604540b48961089a0eac1ca40e3806a0a9c095805d090a153426484a504de038c07e4115806a02640c682a702560174243853d092e120c2a584fb095e01bc222895f123605a44b083650756257418c80af85ca0b7a01ac099031a0a9c095805d090a153425280af006a044413783e5020601fc46a4111923604444674035815e0a9c095805d090a153426484a5006a09bc08180e3800e071c0ea84d4806b043c04c818d054e04ac02e84830a9613ec23780fb00c2257c48d8113116607ac01a805512620b94013831902c20102057c10f01320634153812b00ba12142a684c901f6082c07b84df01c602bc0018027114e24c445784d3038d02be153812b00ba120c2a5846f0896111c05783b702a214ec08a88e31192150e06880408a7702bc1d48099031a0a9c095805d090a153426480f701f6137c071810f0906152c27d80610a86045449488ad00aa103e1728318815f) (ReplayFast.packedGroup 6 0x26120aac4870a7a13bc241854b09f6111415982ef05820f2c1a28943073a0ff40e540478042045c1868155008e260c10f8976808f0b1c01081170622093402383d10fae1f3c1f087d4858f09b402341558042045c023830d00e200441638155022e0c44010824d00e200441e887cf0796137a163c021022e0c441268047061a0bdc038801101f20174243853d09de1304339818107960bbc0d584d31305011e08b83110042011c0c6820312ad011e08b8311008e0084126830d05ee01c407980f5039e07540a580f903be0f2c246894283bf2c543e8414b829625ac1fe8ab881eb254c4a083cb1645011e0108047031a2b644ab40478042045c188824d061a0bdc038801103be055402380f503ce255c4a08a850efa1b9c23340f5804222dc07a8a85025a22b2023c44b0892011c17482f10f521eac1f387a683bf008408b82f700e2004407c80f7058e0a9c07a81e703bd03d601081170622093418682f701ea22ca163c021022e0c44126830d05ee03d44ae42a780460acc174804b08fa11ec29e854d09de13f40a241cd847e0f443a4403f807a07dc0394021822e00fc1378021061a1bbc3a182a713260bfc0e642a7822e0c344c58949058e1b7c4b4818100520a9a3a1c6ef022e0084186803f06120bec4d08205097b111418682e3055e006c00b8011129a26340c08029008611bc2a58455097a0034562807f010608f446d88f7018603844bc46f1888a0b8c00b82df089207dc039807706e91bbe0108445022e0c34171801107460b7c17282af074e0d1409b805d0906152c27d84870a7a13bc16083a90632264a010c0210de2264401086f10e8507361028996804300fc09b805d090a153425284c900421bbc0e689908ddf0084377475783ee0fda377c1170c0a0fc44cb46058622265a109c283038d008601f813700ba12142a684a5099200840e682130906152c237826f1592071c0db81d912d5084e010803f026e0174242854d099212940e6894b01832cec06041cd84de04dc1094021822e0734010899d081f0c44102c20507ed0736207803f026e0174242854d099209bc0e6894b12d606040e381d7167a24e2207c1170c0a07dc010899d06220fda0e5c3a9063d008601f813700ba121c29e84ef090a153426484a50906152c27d846f04de045c008844503c6103c0a282c105ca0b3417483450042072c1d381d500ca0c4402b88c28c0b045c0e686e91339073601f813700ba121c29e84ef090a153426484a50906152c27d826f022e078c2078011088a051416082cd068a07341d3818106222542207c011088a1bbc144c3111341051622282c10c0a0c6201fc137022e00fc0a2818b029e0a24163c99705fe264a0c5c95b05f6257a0a2c44500220c341d3834505c60abc00b801d028a06340a781d303ea017424184870a9614f423784ef0a760b040c58948828b111418682e3055e256c23381ba807f045c0a282150eae04dc08b805d0906121c2a5853d09f613bc01f818d12ba256c0e8c18d088a0acc0db895f12a60ff418f8605058106ee00884450ddd00fe3ab8137022e1e2c07a803f026e252402e81bb00d2062e243853d0982120c2a584cf08de00444b482c703aa074400c817b0316069449b823d047e23fc47980cd01850b1e10883fd132506ee0e781d303aa05ec0c584830a96133c25b8969126e009c0ca8279041d00fe09b805d090e14f426084ef0906152c23780110296252c59d81a7035205ec0058003047a08fc0e982c7007e23d40348345081d052e02e84870a7a13bc00884450566052c0dd80710ddf0e9c1a282c08377120c2a5846f03a6062c377892e82970acc02e84870a7a13bc008844507960b1c1a283a700e2052a07ac05d03ea07940f381cf03a607540bd80f5132212142a684590906152c23c89371176009c0dd40f580ba12142a684590906152c23c87a3004e18744a588b1056603d23d1c4850a9a1164241854b08f224e445782b3004603d607a80488f1704dc02e84870a7a13bc4ae894112b61df61e582ef12bd1d5e08b8145133a08544b1813700ba120c243854b0a7a11bc277899703130acc00884450582010c1a28023004e0e9c461893f00e22c5a00ac4870a7a1304241854b08de258c0c68951002206240fa817d11fe074c0d280cd002a006411e823f018623ea0a2c1450e9f1bc44c8874385f2264a378c30105f626620a2c311026e0174243853d09de05144ad820107f50516222801106220e9c1a281450ddb0acc16046e986221b7e0fd83fa848301e403941f9847e0b5208bc1eb022e26540fc845d130e09045858af08483268c1208309030218761e5853488bb04dc13789a3132a0c2422e896f1642267c246c3fd0fb20f9c3ea445d93462654184805d0906152c23784870a7a13bc26081b7134626541848011129e06041e581ab0b1e0b0c162823d047e00141a288f90082103e06680c883f307ac08b89a3132a0c244b0818d129e0f2c0fc8987026e2c844ca42cb87961f3a0f3c1f503cd0906120894e83fb07ac03180110de507e60088acc8377187402482cb01eb03d4006411783fa07ac08b81bb03f209345a8813900ba120c243848b0a9614f428b84fb09de14c4207820312ce26044c281ff83fe0ff41c483ee881f07ac5a8813903fa045c0dd81f9049a0174243853d09de120c2a584fb03ee)) (q (ReplayFast.packedGroup 6 0xbec17c829507461bc44c84009808e07dc0088009006a04dc0e5811681331114137844d0f8100d6004804707da0024023818d00422614109895e8013011c0fb803d0022037c00481370482045a004c1e301be011c0048035040a26040c68021002211144ca83a3132e1bc44ad826f0f7e00561e889908013037c023818d00420044222803501660174242854d09ee00244ab824d130e07441d186f113050026243853d09de12142a684a5008e06340108011088a0b141d383a3068a1bc4160801500120262162c45d12c102ce3ab8046806b0b1402e803501be011c0fb803d00220904244852f0a2a0dec023818d00421114059844d0f820e5413783ab12350b1602381f707f6037e06f81e3808e00440fb82a083a30acc2534111888a1f043dd83850f69037e0e88981008e063406f81d1004211144cb811112b609bc3df83d1132a0c344c84111888a04420e8c04703a204dc16b41d181be008402e82c5090a153427b81d1130e093418689830566078a0e8c04701be0174242854d094a120c2a5846f058a00840e8826f091b040c000804283a306344b0830d002b121c29e84ef0906152c27d818d002a07444ae42c581be011c16282d7836a25ca162c021088a0b1413787c107ca11344c742c5898a011a109c26f00ba12142a684a50992040408180070425039609b8139130d037e02381f707e5011e00886f3008d016657c805c808f01644c28059008e0bdc36f80cb93260c244d040478196016406f81370dbe0174243853d09de0394023899281cb111400883a7068a03844cb40df804211141448993129a0f2c3de886505161ff2065c059129a04dc07286df00ba008422280df019606ae1e5886110ca0f7443140cb890a153426484a5026e032a072c059073a03944a6813700ba121c29e84c100e2008422282c507961ef4432826f052211344b08b1103550b1609b805d090a153426484a50197008400a826f03020316109810080b3032c062894700b200840088445058a0e9c1d186df068a0ea41268981088a03841e584eb10ca21842a583dd09f60c7a162c02106220c344c0824d13060f2c15982ef03c605a627681458a9a13da062c0c501970bdc17d82ff0dbe265a062c059018a111400883a7068a1b7c09b805d090e14f427780e1090a153427b84830a9613ec23783a30752265c18c82e501960b7c4c840cb8042153c17484a71176079c4ad40c5826e01640108311061a01742418485090e152c2a6853d09f613dc27780c51292252c4a882b305ae0512062c13700ba12142a684f70906152c2378311061a01ac01080cb132203142a782d2819704dc02e84870a7a13bc242854d094a120c2a5846f0042004422280cb04de040c3de807b0012000404183cb058201040b488fa819704dc02e84c70029016602c80cb13010a5617e89948197032c02c80210dbe037a104c05d0906152c2378043000614d2065c059019626020f1c4a705a6255c17481e7116d032e02c802101960392088c44d0529039601080df888a26544cb844d10d221941ed886a819704dc17b8071061e264402e8483090a152c2a68479094a132427b80c505a600140f1895b03ce073c45d81d500990316173898a80b3008422282fb01be1b7c02c8987128e093409c83cb00ba21944308483090e0f742a5853d09f613bc18f838501c1016606f86df05f600840798011088a106c208813700ba121424384890a9a14f429784a509de14540708345022201e410482e3002e006c03981f500b2032c06280e504a90826243853d09de12142a684f705f6008410482c3058a2cec1e582d305af129c17482d19282079c45842c585f6008410484850a9a13dc4ce82d305ce263a104c44505660af44cd899d02e31134432411185f61b7c243853d09de0384242854d09ee1294241854b09f611bc09b8021088a02cc08882df05c60b94157831b165e0b0a088c44708960edc17d802102220b0c59d83cb05ae253c48c83db120d02ce223844b076e008422289a3125a00541d580b282230084222800500120acc15e804101fe249c0b0885e81c30b0416282af056606ec59d899c81bf0bec010844501be261c4a38139073a09341e5805d10ca2184241848707ba152c29e84fb09de0c7c1c282c481bf0bec1058011026e0e74189805d09061214243854b0a9a14f423784fb094a13bc0b8834505a2038408880cd01be010400280250586237c1e588cc822301ac22280c5091a006c1d4820881c301ac01080f30022112c20d84110222032c0628255019a03840208123004e229a168c13700ba12242978515090a15342528071004203cc02c80fb05a2074c1a4817b0c3a239a0b8c4870a7a13bc242854d094a120c2a584fb08de04dc03282fb0042004422282c1058a0abc002800905c2010408180ff05ca0334137810f063200541d48161079605c448c448d80ca05da1cec07107e503a6035841b0822044406580c501d20952088c13700e2006403d808703a6040c07f826f02210b1e02e8afb017d09460088adc825b017424184870a9614f423784ef0a9e0b0208bc0f3025a1bac4908251054900860108117088a004410fc3a706ae0e8a0e5ca851309011e184844500220e9c1a28047055e0acc0dd8b3b058906ee22282e2808f0c240dd4021802201c40108695002201c401080470542) (q (ReplayFast.packedGroup 6 0x44222803500420b8c00d82af1556245459b8309163d0086208814b0196000404880110836106410a802104262af403b825d06a607d406f80e107a22cec4cd88f5089a06aa070c4450022043403d8abd000200d447d80fb036d00860a58215000200d406580910022111420d841100422af4086807704ba01ec04481f501be078c02e84870a7a13bc24b80e104060d245764021842a000448a8901121e0f2c01040778896111403b4189800212aa065c0cb03f201c40358213157a111400881888427000448841f98196081c0fc8992840f01c4000809100221114144830d1222266408683d10032074c4af41f98822052c065800108322684488894d133e0f2c55e844d11ee0d4c0d5c34910b5062e0e981f881bf25840d781aa819701c40358011088a032c06f818b0395037e00080cb01be00d410340df80e200040488605061a005406f420785ee004422281cb157a043403d8089129223cc46b823f01a22bda0fcc2f7000202440fc805d090e14f424b820307a2252c47a80e311b1080e47d88df01c625420fcc2f703a32504474823f00ba2bec27a41cb800224320b8c8f511b2053e01280d115bd032e0a58171157a013c03584450022043400c8071029d013e03884450022043400c81d3011201ec55e80010122106c208825d009e0c340658111827623ec47a80eb87a223a2065c2f70002024406581af00ba121c29e849701d60f2c47d88df01c708fc22f40cb85ee01c4010899d1296032c47a81d111b1013e55e841b0822097403884450022043400c81d3011201ec00d86af021e0bdc0008091083200d4189835305c20b940f181cb01c60174241854b08f213ec18d831907520eac08881c5009e07e41ed8201925a2b4c46141f9888a21941c2884c83c7000401a89a312c2253c47c88dd079607460c0823f01a2130c3c441cb8002024402e8483090e152c29e84fb09de0c641c4837d11f606de0fc8950835f258c1e589408357258c4a088e9089a08fc3c44171836e000448a82f70122111448083cb035e2b541868913035605c20d7c00103ce2bbc45541ab8002245448083cb05ee00d4189891300ba120c243854b0a7a13ec277824e83172af40c4c10d0032053a0aac3490cbd053e20d8411035e06d412b40778d5e0434009808900ee01ca0a5c1fb07e504fe1a4865f11b504a6012854280ef01dc03c812882170b04080caa708dd01960008011088a2424032895681bf00040088445121a01944ad40cb80020044222890f12ba0196586810c806b04ec09f88f9157a244a010c46705dd00264a3824d088a26041e58860800300d401080011326002417b820500020c041838999097a267a010c0210069018e1558472806b002400080ca804300240c5814f0e9d0026004802100c60944010c001130a019401a8001004209bc22287c10f7e042c4d040b3893211ca032c0b3031a00044af40358002037c01a80b300ba12142a684c9094a052c4c28001004209bc0818101000e01fc08781c703aa076c0eb88db117e24ec102803900ca014a0a5c18d12bd02ce0598001132503ae22b8950816700040598021088a25340d589a081bf04dc4c240b381be00d40008021088a106c208894d130a060409b826f0166075c49d81bd04aa12643ca40df806a00044a6895f130a08040e981cf026e05ec0ea80b2806b00244b68001806a000204cc26f047e1d0201ac2fb05fe265c17b83f0800300d40f5800100420262059c05d090e14f426080211576069411e8498815f11141fe844d10d502660c48996806b00244b480018012008422280df0002080c0758189006a250c1e58b1b10c1000600480df0042052c0c68099000204dc0c4824c8003037c0a5818d0042002404c8001088a017424184850a96153427d84f7016609344ab83fd03a20c6c05789828167037c0a5818d00ba12142a684a50906152c27d846f0042002404c80010022055413780b282ab11144b183fd10d60c7c22683a9074625820a5c00901be0004010814b00ba04dc126818912cd052e00884450906121c2a5853d08de13bc26080e1068a0e9c0a5818901f600ec0aa418987fa00d20aac3450022254407d8043008a000c06681a5047a03220a5c44512ce250c4b8896f022f11341e5886481eb081c1fb40df80020fc2023c20107e500060048021088a00040c6839d04060264023813701ca09344ab830d07fa260c1e88866808f00840048001031a0e74101805d09061214243854b0a9a14f423784a509de011c13680b38042123204cc445119625c43df810b0f81011e222895712a6258c1fe886b10ce11341f3896105de0c344ae401d92de0d244754001801200841ce8001026e093401a83fd003a259a01ac44510d6219c1f38862803b250c01a83cb08c90006004839d00c600241ce801d038601740238001129e251c4a8830d04de055459d81de808f070c0108001128e02644a8400180ba12142a684a50906152c237802101e6082402183cb000209345968102803b002403880f3073a02cc0e781d303aa007402e8483090e152c29e846f09f613bc02380df0626052c0c4899c81bf111417082e506360ff429d40b381ea258a023c943126625c40be861c806b004403882a5047a2bac4a140098022011c0048035132600d417b8301060e11144cf89990de20e8a01ac2f7088a) (ReplayFast.packedGroup 6 0xd4c4b0834906ca1dd2003c01d000e12ac00088931136227c452826f07a20b2c44e4007807607ec00a807900e600044468311000200fc00388a2807f000444f402186ae05da003c015003a001c2a684ed097e14441b282f70076000422288931136227413782b30f8200841c9834501ce2ce40644021870a0b02003c311099212941b28001000e226a00ac0150dbd001e1378007018900760008894802b0c4417b805d002a00741888001113608f400083a10165007617b805d090e14f426081fb003a2b0c480401d85ee0174243853d098212142a684a50622000400d826f000e06944494007800e0604081894b06ca253a00dc00111350056244852f0a2a12142a684a505ee255c4ae890312be258448d836507560e4c1a280e8802314bc249400183fa00040088445002a0074484896703922af4086801b00f60224010898305c60b844c082f7061e0c34172824d130e04f40654021800200740e48909088a0044086808911a60344357810f15ce2cfc238854d08f600840978921130a2b4c45b82e90095008600e8001039224242228011021a022446980d1167e11bc2a58495090601ec02e80bf05ee0c0c1a283a7130d007600a800100221114010803f007a0634027801d00b600d418683a703760b7c0328345055e0b9455e8905121a2454160891109d62a3c060401d888a00040088411083200744cb8969121a2af4086801b05c60b8417b830d05ca01744c9899506a6120c1fe80af089a152c42e84fb06fa0c7200ec4450022104420c807100b21abc086801b00f6022417182e105ee0c341728353003a01dc065c05d0906121c2a5853d09f6125c06088f7027e267a060c3fd063501de47d814f11bd00760878001012225bc475801d11a2254c4b8844d02da009406881c516521b9402888b480b30004008844511c22454184805d0906121c245854b0a7a145c27d84ef0a6201640dd82af05820d141a483a7122501c60008011157a2454184805d0906121c245854b0a7a145c23784fb09de14c402c81bb00360abc4858029036101660008915061224141868911122607fc057404f861e081201fc44500420004008803f00b600d418683a7037601941a282af157a242c48680290216010a01fc4450002004401f890d12922af40868089019500fe010803f088a004420d84110832016455e810d04ba006c171804f061a23dc4a689a1133e0d4c11f844d06921de202cc03f000224544808b370612082201fc00100220c3c0dd801b1556242c4868029008611bc2a5848300ba0bec4884021800202440f5803f031a062455e8111004226440f5803f031a06242228011021a022455e8059042a017202cc0010122063403b84830a9611bc02c83d10252233a02cc4830a9611bc09488de807f00840e58abd007e04ec479403f8042072c2228011021a022455e819703d6005401081cb157a106c208825d007e016418282f91341016657a844500220434044807b157a017424184870a9614f42378497040601640388b5f11ce150c466407180ba121c29e84c10906152c267847903aa0004048821115760f6c24c853503520b34001817d047e013447281e91151016647588d101c6250a01fc44500220434044807b157a07440f1402183d600540008091007e06340c48abd00b204440c48445002204340448abd042a01c40b884450022043403d8abd0002024403b805d090e14f424b8021074e0e8c1a283b3021202fa010c05d0906152c257846f0002024455e8077088a004408680890d5e043c1038021054e0f4454e82010556059a038c189088a0044086808900f62af410a8001012201c402e84870a7a125c03b80c107a203ec32f88de8183233c0aa896080ef03ac47d407191ea23644cd80d106920b1a02cc96b12a60f444b8403f83d6005400081df157a00fc01a8065009e081a01fc01503d6077c2228011021a022403d8019157a01c410f81eb002a077c55e84450022043400c807b011201c410a805d090e14f424b807703d600540ef8abd088a0044086807b0836104412e8215007e030457a81d501c22aec55c83cb162a0a1c02c40c1958223ac00e82d4807f077c55e84450022043400c807b011201c410a803f01be03040db407180e2062a0efc2150002245448289010796131c48881df07fa0a4c43e40cb91e6032c46b4197929623d446c80cb847e0344247406580020044222813b026200d447183b3074500fe1598301088a0044086808900f62af402e8483090a121c2a5854d0a7a11bc22c8497098200fc032807791ce23340cb865e80cb1114008810d011201ec55e8181001a0094462823f158900fe2228011021a022455e8021919e04a447440158002024400884450296005448481c9049a0434573801b0112234c068802107a2260c17182f7061a261c09e8ade8043005403281f512ad00560a580110896111422480cb002a06340fb807703120b7c1f5803e802b032c0008011088a008400a82e3121a006c08640158042052c06580010122004422281cb157a043403b807b011207d40f18015157a2574474813b03a1078e47d896312a204ec11f8acf040507462228011021a022403d8abd0002024418283d103a106de0008035088a0044086808900f62af44d1820316a22bfa0d5c21900e5008606584450022087c0a580cb0002))))) (q (q (q (ReplayFast.packedGroup 6 0xe7a077c0ef02ed03e615982d28017002c00180f883bf00ec0ef81e3134e00ec06789ae83c700ec4de81df83be034c06a89fa83bf280c0688a1e83b7034c53241d3807626d44e280cf135107460348067007a00ec0e7c2a101c9073605c8582839700ec51b89dd01a6298a0e4c03d007608a412c40e38632038c27f4167895e059a032c36f05b201920e2c5410a420f0a0dbc3bb077a20aa0dac42b087906ce21d842083630eec1e141af84c208da053c22b014e01c20d6c3db077a0f4a0d4c3d900a207ba0cbc19d00b1063604b811e8317062c4f882e713d5062e17482eb147d06261488a8682f70eec1e24171864e0cfa0b6c439048d05ae0be807682ab05f40ca4151886211420a7c5510a7d0536545843e829710040a3c4690a8d04fe38182790ebd04ee1dc83bd0f0104e61218407049500e601c80b0826f01e4238402b841e00ac0e341298cca09f43c8412587720f1208fc325067d045e13c879a81c30384295411382de14841e1840906790446198805a821b10ec1a941098a821102081c16507610406056807081fb114c29540fb87760f5a039c07500e503e61618101008501961cc833700c903de1ec82f281eb02bc00640f38452014a020c02305da010457e804a81db0ac4160407b862203d2008c01100f503ae11e82d481d30ac416140e78272032a072c253082e096a071c45b0085000600083a081c3151429140df8a7a1242065c54b035901de2a580768193139c25040c78a3e1472062c51f0a11030e29b852c818314dc29340bf8a6e1492048c553012102f627285028167145c29840af8a2e12ea044c54d011101e62a680788133153425c40918a721032044c4d9044d0036231800c80f71184006407988b2003203bc455001901c6212823880df11141b4406d888a0daa032c44506cd018e01d80c280c300ec064405d8076031a02dc42306850166212823a80a7109411a404f8002228a026c0011139011e000888a806b12cc0b3402d87b207b2015cb010991007628b84e28037139427c40198a96128a004cac5038a2a52003c009000e000444f80f301222af4000841b0822226c44b888b003604ec447801905562bd40c681d504ba2aec167806280370504357811b021e2b4c55e8001112e222c4438889027600ac00d804908f61534242804d1141006e00081d503b62bd444a4019957a000444b888b111e04ec1558019111201f4067801b029a228c181805d0906121c2a5853d095e125c0b580bd017e08f41be80b28037000455e888b088a1abc0878167096612d429e852f092e122405f805d068a0bdc18183a7114500660008895112e112408f888703de076c13486b88013000400d8007157a000420d841104ba002444d814115a603cc0488abd0166000422584491126227c445823f059a0bc400c40098002226c0038abd0836104412e8008803300d43a8400981e6024455e8001088a224c44f888f111604c411f814b114a0c141e8889515ea07940f381f503a607544488887003200b40048aab059a05343bd844d1145001e000888d0002226c00e826f00a6001c0c68001009e016402381b31131011e0008897088a112444881ed008d0166000840f0741013e0008897113e013c452401d800e063400e4053800e000400dc1b51131001e00a801b0002227c0008893026e001c030830500ba121c29e84ef00020c1456d889c806b00d4145876a809f000444a88a104de0f441c6404783ae1afa01bc2750cc1001e0238b550002227c0038036809b0be402e4037826e000444988a1112a225c17c826f0302017424284890a9a14bc25284c909c2071c0ea81db03ae221c4488037009a2b5c03a888900a601fc08780fc809b09bc09b8001088a223c02682ab06220e9c258823f06a2222a003c00700290136223844b076e000422283a11146228444783ab0f7500d622287490e820b3439d400780361044003806f0dbe106c01a894b133a2cec02c806f0dbe267459d844b088a050c0a8899b089a0e5c432826f01ee257435081e7024900d6003806f0dbe104410a812b00da112c20d805b04ba013c0a38061006a070c0f281e7039e074c09281d502f60194038894911ce2464168892f0566020c089802d001a01340244071847e03b2032c0011126000444e8887111e0f2c089865880c30004452404f800e01bc36f804e80b7001c03786df02a2013a02cc25d11ea08fc3a3878905161d7201ac00100b22252003c007002b000444640078036001c0fa81e503ce073c0ea8015026e085401a404f8002111444988a5113a0e8408b88a2802b005400381f5039e07540f381e50e9e00d2026c06108f900d6000889f000222844488887005a0ba4004cb190099001e0038015095604dc4c1894712ae09341e8898100120f2c07c87ce802b005448486e90069005637480e4800f000444d8411002a013c255841b000e0974137805b129623d44ce8b3b047e1d1a02dc04f002a12ac20d8411000e097402cc26f0002224c44581cd1149013e00a84ab08361044003825d12ae2504474823f12b606bc1358746802b106c208800704ba005448489031202238411f841108321ba4486835312260d24134873e802b001c00a86e90836104412e8001088a224c445889b0742026200ac41b082209744ab895d128223a411f88e9088a104420c86e912b6) (ReplayFast.packedGroup 6 0xdae18b83fe86d30adc1e143658886035c24f854885a7101419f40f3833a03ca0f9c3d903e5054e13e82710cd1012e1dd81e8808b054c1d2401b85fa0ba41b280ff095a12a400d847f05a60014025400381962c94240812d08de18b4001804501720692108c0af08e903a617d80e883af075c108436785ca0b721a9c6d904e21b221a8c31d04ea09ec383434d8f0a204414387cc86870d0c3ad82910f310d0e146828b0e890bbe2f682810bad06ce17781b2863f09c435d406f86e201ba18ec27904fe09cc35c4205840a17ec13c85ea86371ee43bc82870ff50c4e18b83b0862329840698a34861f03445084113833a0162061c3db018606b205fc20b017d04260898108861b09ec024430b87ba0f52182c37700b503ce12f80f2828f051c20142c385660c04161421382fe075c015414383ae2aea093c6990bb605943404123824e050c09141ed86160bfc1d64087810e01720c4c213152d05061468a86820f0f840c440c385ce0ffa05fc3bb017e030c0f683c480e704740a08107002601ca17cc3010dd90bd617a856e83a700ec0e982f91416034c4ff42f981a2035451142f784e2164212cc2f704b215ba17bc27905eb09c42b642d180fa0cbc1a542998b2e0a342bf41db9472076c4ef426384f209661398588810b021403e833e839f15240da41c580d601a41fa41c1879607fa023c2f5008e16d407785810b8a17042e1842b087e166c29f8a8303f2171a077c43b01dd051e0a3843e808f011c2e040ef84be0722045c03d007610742098258808f011c2c082f500d2019c01e803b04be073a023c0470172157c17b808b008e02e42af85c5085a00f40e0820b0b8a00f421f85410a8e148423485c30b7e049420081c508060f8c019835d0b520adc07189cd07962772045c5c5085a063c21f85410a4204942df404781de1714216843d0a82151c29f852108d21434045835d0b520c94023834b060e098c2e185c10b7e0f241e5812507860ffc01382f884c7171401d89af04c609940de85810aea26ac4d885bf078207a2045c5c5085a10f42a4849f0a821484077803b0abe022c2e081a3060a0f2415e830d043608741128575053226bc06c81bd05a10c362e08305057a03bc1e4808b03460d141b0855f0b8a10b421e8549093e1504290849b06460cbc19585bd06da0c3414cc16b026e00a41e385be82d7009c0b58298861b0364046805a8117022c2e0430984360242182c5c5085a10f429f850d0a8e030401d8a37069a06fc2048a331486170c1fe83cc811716042e280ef0b8e022c12f82f4811700f401d8a3701ca0f2c0454303860e0e52077c03d007603bc51542f9856e038a077c0ef05ef099417ac59b04f215d2077c03b007a26b41a2855f06c228ac17a80d501de287217ac03d0076157c033805f13f20bd42ba80ad0b3605dc2b5815f143904de09b804285eb09e42cd424584420a1c12241ed85ae063c0e181ec81ef014407b42f38ebe09c43a442f184fa196a0d9c1b3103d052613886aa81170a1454340638292022c03141b38fb60a1c3c64105845206ca037c10500dd0bbe17787a105221d8a02cc0a900b10bbe146828b0e9903de1bc80f685d70f6c40b42e38ebe183405c87f6833f070c16483d681c30f6c07041998332067c00f41dd84f21bfa070c0e10a661484294817b03ba0b5a0f4c42f03d10b8621e8a8b02f50786290816f02f6078419f42df84f61ada16cc16f023d0786046818f00e103861dd840103b2078407082d787760f52081c31702050b460468070858b0f7416242cf86560df454c420d841a1002008c2250446004405142cd877a0f6c1ea42cb84f61aa2163c42f085a1d52093c123024e01d40bb42c582961342157c28d08650a9e1d78440854b0a0433f414d829a06c20f4c21d03d10a8615b8112852b0ee42158a8c8527087421b8090851309e4340426f8c8209f438b426d856e2a5a135caa5047909a60b1815f0c3d086610c867e84c3058c2ee424184e6090212ec2710e1d096e13c87ee84af0874118425584f21fa2129c09d0a0d09461de842b03d1082621582090359093e325827d0e450936205833e84971504221424788620f8422742438502193a050c325014108ae192822a848309e43d0423d8e221c9211dc51b088508e6550811e81430284115423587ba2a1a115c42d1545089e214846d0865087e1f0815081c303841e2404d809e013210cc1610c110806390827d0c9107960f2828104f219da0f2c64304fa1c62075c1650ba1013e13c828104e61982026c04d04fa09c431e404d8c7e09dc3834047885a080201fc02702a900561bc81e4800f0a3421a400180d2004c0338aab0076011c00a8083009a005c222806b05c600fc1808001009e0e9c1a28135000e03ac15241af815206ba10ac3170759084e2358a80841303f42204207883e0962102c27304e217b2094c12904e209dc33b420384e209dc33c4201864a0d320ffc42903fd071621583b9038a10fa02ac11d00a907fe236844e83fb2afc0e341fb8b2e06ee13e856880030dec03580670076005c00984190822111402381bb15560d4c1a480010b6507e61f0828d02a107de0348067054507d606582c708de1b720a7c14f09a107be0de89c8830b06140c1809083d310f4048853e81df019c02f80ee83cf034450341e587b2014417a41e38662)) (q (ReplayFast.packedGroup 6 0xbf402180e308de11c41728b4104f601244f680e700aa285a036c067008a017c045842b0882152424f80db01ae00941e583c9015205dc1d9853f0a8200ec0368a4b147e0c1c158804308de2a9c0768347030a126c040807680db019c022805f011610ac2208549093e036c06b802507960f2405180a902ee0ea41d983b50a7e143401d800f05f6010c071846f08e20b94553829f00e6062c036805501ca0be415980c50191039601d8a4901ce2862064c0250116032c220854102de14fc001810f00ee060c13c80a501220cec54b40c5804a0b4404984810716169a039c06b002e0b72036c06b00d200ec0368073031502a6035806900760fe451240a3804a023404584410a7e000c087833904b208b41828043064611c4048829f01020292045c2f70195021613d803e8007032c00182710ac901fe20f805a80f710ac1ed814a80eb01440f94045820e0002001c27d0195000600080030083011406540018002032c1ae82710b1500861a480de8003032c17b800301960114000835f008d00060658263000600ec010807b02ae058c000835901e20104046822a800300ec01e80e5050a022c10380010aae01d42ae82270ac101ee010808b007600f410383a904c60ce4001800100f6155c03a836080f700841d4835904b206bc0e48427054e05e4531803b143e0d240fd40218196008403d8359047101ee03d80210752000c033805f007605dc2ac8a1f14c626f421782a7060e04f40fa407b8042032c131800302ae058c0208359008b09c42ad4041807615742b98569015203c2010c3a9067200ec1a28a81064a15040b7833f011a00840ab80f106c100861928a810a8205bc19f8a97006202342a480c7068a0ea413183390006019c02f803b008a0ec40108b5908e20d8414f80f102ea043c02080a300fa01fc4f4811d1429011618082a6804300ec4d7834913b9000e0018258800f09e42b84003819601a4033803d0076011401083710396000c00385b100f615f4151824680f700f401d80e5050a0dfc2d64007804200ec00381db0006072c01e837101960214188814f0b960f2c03d8378810b00f401d828501ca0214145828d0af1001e0658021007607440fb8311000e02162c382870b25001e001803b0042001c0ef81d1060211042a0816f011a07dc188811f0531001e1bd8007007a00ec103810c800f0084065803b06ae011c0b28003143e04f41a281cb060e00f41b8806900ce0a8c188823f08860b542a0816f0109000e010803b039600f41b88045019a032c062804706c2059450f89bd000e0c1c09e8002800f00ec0ed8a9b069e14640e48a830b0a001c2e740c58b9a01142d7802103be02341ab85b9023e142c06485051506032c06282850b92087c2e740c583be023401d803d06e203941888585047e0aa406b4021819a019c02f8177004203141ab85b8818b011401085af0376023401e803b046e02e42c280e5050a17242e7829b018a047a14dc555043e173211bc15701ae0b6424e4021837602340ab80cb046e008421784410a92127c06b80b9047309c42c6402180ce017c0668020846f019c02f80cd02ee0d5c0dd808d008a0744180857f047215f20ddc06700be03340bb80cb046e0d5c0dd82710af106ee065806700d20a6c0dd830f01720a3418d41bb807609c451a828d0b250116066806700be01141ad8176808b032c03580670076077c0e5835506b602b40238165143e01142dc8349074a076a022c03b008e059450f81cb007a01ac1c4838f01ca01140ed834903750e3e18084410a92031c2bf856306922a7a1c4c0b903750dfe1e58a86848f0a3418840cb8196168a0ffc3db07fd041e1328258819700ec2cf81ff008e032c2cb85a1048e0dec1bf8599066e04342bd859d020e1622123c2470b3d032e2d080cb0ace09dc2c441ff83fe0d5c2cb41ff8b3e168421484410a7e2a0c0ff859f0b3a0e3c1c8806b00d200ec1f083f907120d244db83e514810e264f283e514f5091e2d08429088214fc54181ff848e16720b3c3b90785032e023810f00d6019c1a2838504b20e9411680350b2a02b45408549018e0e140ff8227021e037c0f681570262032c0e98166860310b4217857e85db0f6c1c483fe846710b4180418b831608cc4f782ed148d0b4e0b782d284df10ac1ed80fd052a084c0a5421784de09e410b430f861e276a1c4c2e707a503f60da80fd05990df61c4837c82d303e40b482f88333107c1998335033204021cbc16502be19aa1a6c80f04e21f2a10bc2810ce906ae10b81aa84c30984404869b02be188a145c28b029d0d0e1a1834c872b1e641c6c27d0cd90c0621784290ef103e618080f886a30bec07642b783aa0d42089c26502250416011804280eb1094082405580ea0152103c415040d0986130816102ca1a0a130c2610c19042615b8108847708ec54f4365850e0882097c0b906c9037e1d78a80806b0c942168441054e150429f816f0a1a047c54b834b05a200c409780cf0146037c01a4221844205b20a5c14b087d073e06281ce812f025c1154389871221ec1f3888087130f741f0887886fb21fc44283db11050c4618889da86f3299c51d80d313c101be1cd806e86e3295c51580d313990dbe110849a806f00dc31982710c6100de13d80368467062c51e4039846600e2085c04305f6042a02cc26500b1) (q (ReplayFast.packedGroup 6 0x9341184081824e057c0b1862080bf020402f40838da609d43cd408184fa09ec31b407f84ee19fa03ec2750f3101ce13e868a80df09c413d86c280db09f4346406b85061b4a034c33700dd019e13e8666806f00dc13e828304ee1ae2031c27d0c89017e33f82830da1015e13c873480ab0a04342404784b61cd2022c04504f209c438940458f3e09cc393403b807619fa020c2550e6100f613887ac807300e413c82710e1900e601c8798807709f41408720807309cc3904031872a09cc100400180020c1200fc05b00160cd419981a10336007a014c063024500060008198804700040d5401f8002007a010c18f02f5006e0e1820b035100661ec805103e1005e23480bf0801004e150824a801f0c941b7400b80fe01c2003c0ad0202107c182400586da0442001c3db0419000600080450081000600080cb00060d6c005800f017200142be825f000d0016000800b00060d5c00c80130196022c00b80050a7e150400780b90456026c04e80d1064a02d4216827b04e206140d284bf013202240ca849b079207ba00cc08b001e08ac04e82f4801f000c1ab800e802716dc12f81cc800b1104540842b0b6d000e065804702ca019c022805f02ee002c00180050032004c0f389c08027022c02380cb02ca001400780210015003e11c80ca800b003c065804702ca019c022805f02ee26fc00780cb008e0594033804500be05dc00580d104c6006c25b8099154e11c45348355068a01140008013008600140138023140e00e452a402385f60b0200dc04700ce011402f81770196059400783550016034400080130036294c01c8a048037005c04280ca801f032c023816500ce011402f8177002e002c00180010026003c00d89c101a22ba45038471003202641aa80390162295411680848037032c045800108861524063849f0a7e011c0b28067008a017c0bb80170016000c087801b13860374046807d0062008c1a884ed09e20264549802906762a6c04e8877085e06f40c2827b032a26e2014c29f019609e4052402380d6019c1a2834906c227140f1830480370ac4065804702ca019c022805f02ee002c001806b01a200a400d836100320c14504833102160e7c1a481d2803700a415880cb0116110c2a480c7008e05941a2810b0761005e0058003008a032c033805f007a005c023817702ca296c4dd80d11402297c52c80290562042c1a2801986c202b412c4017801600ec1ad83570752022c065803d0032033c0ad80d313a2005c1a485b70b4a073c02b4017807a002c00c80d3008a0004009835b019e269401c89c7001e02c44ea803b0752022c03580170036274c1b3803d038a27644e883a9063213fc2808b1d09d2135c059802301d2273a011c03d13a2032c0458001085611042a081bf0a52273c4e582b100660aec15583fd03ae03ec0a783ee803700f44e8801b063213fc27e8b1d028a0b0c17c80f9085602e4283825f0af9006e01e82e7139d0066005803b00060d6c1d48045000200f4009801b00d201b4068801914be280401c8a51004e038c02182e508de2a9c0398a5d05f202dc24040198752043c035803d002e0ecc53b8a0f0236048452789f5026a020c011810501c611bc17282e90032015453a406d807a26ec1d989d680d3002c01d835b06ae0ea4065808b000204f41a485b70b4a10ac22085410a7e05bc26e8057013a15cc12f857f048a163202bc1710726144c58e80ed05820ca41a0401b8752043c035803d002e29c44e88a5b01a20ecc5068a730236048409e8a4d13e6020c01181050036038c2378a6f05ca006402ac2db06c603fa01dc03d00760bec17e89d114e6034c1d98a5a807700f44ea8a7101a60c1c52f83b314ed002e01e803b00ae28b400582fb145d002e01e803b00ae26b400080cb001601140098165008e0d6c06a89f90072289c013804982b61202005c08b0196002c21584410a92127c01e803b00ae26b45168003021e0114033805f001e287406b8177076600941d48a2f1462010c17d846f08e2038c5a082e504f601244f380e700aa284a005c03d0076015c4d68a2d008a019c02f806d00d228742a0854902ee0ecc0b7849f06ae0d6c5178a3101ae16dc2d682fb068e0094049800b026e0ac419e406d807a00ec02b89ad145a032c04580450002004c007816502b6035402389f906ae0d6c01c80b10b6e16b4513825f150210b419280270b0614fc283804309ba143423781390696143c146830280d3022c022806700be00ec009800f150229fc2db858306aa0d5c07785ad02ee02c42bb809d13ed015e02b80cb04e2163a02bc06b00d200ec02b89b307960fe44db4057819601b40b2804706b6056c000808b008a00ec00980d50102015c01380a313fa00e451440a386ae02a202bc04706b60d5c04580cb0006043c021847108ee2d0404c80bd061a028c02b80a9008a000401d8013001e27f401c80b1145208b40aa4057808e0d5c04580cb085611042a3846900be00ec00781d500ae0b940548a4305fe083419040a9860e0afc0e085ba814700ec4f682fb13e10206023835b011610ac220854102de148404083c90902009c01483c7025a16ac192834081030114000803b002627f401c8115145101b604580cb085611042a4849f0006043c022806700be00ec00780d701b600940368a2102ee0ecc1d48a43148a) (ReplayFast.packedGroup 6 0x12653f854708d2150429483bd000606b40f482c90bbe17cc2e880f7054217ba018c62b0bee0874128402b801229fc13c853f09ba0d94389800b0e1d00960048005004a09e42f8402580ae02c4005c0b914fe14fc26e83650a92127c2a38469018210bc1de8081000603f41ed83cf034607f40e3815b099604bc06d845b004a010a004c00b0eaa00143a98325058e10f42a380c10eba0ef4128876101fa0f6c03d8187079e0024015400f8a7e03942a0400b858e10f42a380c10a8214a400587f50ff20ef407e83db035a01ec1e682f909e6135c0ec820e80170b1c002800a801b0bb454b400b887a150400587eb10160c941dd836f0f35002e21e8547018215041de800b001a03f41ed807b079e068c00787e9064a0dbc015c1d90055003e21e8547018201ec07e80810a7e1374170826f02860a3c110400d887a15043f7832506de1e7a005c3bd0c0e183c3048325011d0016002800b001a0bc4006800b00022ada006c00d001e002a014c27d04e2193200fc27d04f618ba006c001001a002c002801d84f209f431d400d80160014044809b000a08cc21e85410a5214840bd83bb031e03c400682790e010036119843d0a8214840d883bb04f20014119843d0a8e11a42a085290df20bb4382400b800a08cc2fc875d0ebe1d5409d800b001a0d6c3ac400d8002193c11d83850ec9002e21e85410a421d6c0bd818f0362151c23485290dee024c121875d01e21d441768760800b0014000800b0052001404d8233003e00c401c81d5087a14fc26e854708d21504294852102f60eec0d8818f006603c4024805b043a0a4c0c88273045e0cbc196826f001a133400e81c705ae0f9c307816d025e04c414b405b8e2e0bb439340498e46034430540318fea1fcc38d827304de1fe2014c00b06b60014119843d0a7e203440980e307721fdc171837709ba007c0148267047a0874149829504920cbc196816b135d002e002800b0002026a005c00b06b600141bb82330052007c133802f087a152424f8547018215042908031010200e41bb817b036200cc10280b90092023402d8a37135e0c8c15e804304a211bc112822300ed00c613882790e1d00be13c808280170374002801f156d0016119800b005e01ac00780e700be10f42a380c10102152424f853f0a1a1504290817b0362063c019835b006203b421e8547018202042a4849f0a7e14340388004806303142eb402f801608cc21e8549093e14fc286854701821504290806b005e00c40bd81b100ba00cc030808106b60bbc002c0c50502032438f808d059e001438e40618e360a0433c4031801601ac017803080bb002c035802f04ce08cc21e854701821504290817b036200cc13c805d01020d6c0b98067137a120409580bb00c2287a02ec27900c500be119843d0a8e03042a4849f033a029c02e800f006e020405b867f0c1202e41ad8173010e201450d812f01b608ec0178387090102de0ce8233087a1504290817b036200cc1ad80b700e310f42a380c10102152424f853f0a1a0314064808d00e2001410d825104ee0cac3ca40c9817204bc06c81590901031605c867d059e19ec002808d025e03640ae8480811f0dbc137400f846610f429f850d06b6003a024c0b9025e012406c4081877a0fa415f83cc80d708cc21e853f0a1a01ac069860d06b60984404812f059e023400287fe80d71a3c13e87f6801702b40358233087a1504290853f02020674036800b0d02182c405817b036200cc040808d011e01c410d80c4810304bc0b0835b100d002e119843d0a7e01b4286800b06da0dcc13e80ea80170674005808d06b6020409780c882031a7413e881281ff1b840018854803703f400d807a81f7189442983650f8d03ae34c868d0bb60b3c349408781d609a410c88048053021c01440f984fe1aca078c019033e03da077c5e70d6e1b8c1b286c481d719fc2ec81650d2d034610e80d103d1019e033863f0bda058438f406784fa03ac32340378406019c01b4099813209ec18f40b7816e09f413885d481db0a0c2f140e98c9e0a0c35940e78d9e0a0c33c40e587760392067c73904ee193a05bc5d704ee17ea01bc2030f25003e13e82710cd6193433385d5059e0e5c0a980b7025d001e119843d0a7e13742a080a3006e0b841dd818f000e039c00782750f2203943c9400f819e1b3c00786b881cf00dc11982e1031e001c1dd843d0a7e13742a080a304f609c406786bd01cb0c9418481e081c7037436a82750f39037613d82710d89016602c81090251016602c878f04ee19d206bc0d301ab1e7413b868281a709f4138866e80b309f413886628043008402c40d1865e0312067c6cd0d761b6c1b285e4819710bc21e85410a520b841dd8235058a0c2c1488212819309f42ed407f872a09c403f40c589ba02e4124817d034e12fc03c83bf065a024205fc3dd028102f61f38140816f023400240ad849e0a04144406d80da1fd200fc377015a007a05ac25d0e4502ce1398116816309e439940a98e36020e138870a80df01bc041406b80d618e413d868080d709f403540a58eba09f432c4001815a0002051c0a304f609c435840a38e7209d4359409b863a0adc0a486ac81331b3413a879081271acc0c9875a8117022c138827b0d8d022e36b82750f3d01f6360827b00f902260ee875a810b11042a0816f09b6)))) (q (q (ReplayFast.packedGroup 6 0x1400180070019000e0028009000e000c11681d5068a002c3ad875d0ec20eec21581b507b605342a08547002e14a423483d905da1d42006c01f01d1002e22185410a8e1484060846904fa029432b865d08560ef40b3800f024900260028007003a090c37b4007800a028c0048005000e067400582710e8a1cf43a3874b0026006c39d400b8ec21d7421580fd0016070c00c400b8ea61d6c0848750800f0014003805701f21bda003c005000e110c2a080090a5214840ee83bb02f6063c07882790df60da437c40078006001437b85f906ae1d842218549018e151c23485410a5205bc0ea875906aa1d4c04e82d3010a0cfc006818f081203c43a84005800a008c0698023000a03740058023000a10bc21e853f1506001c0178109002a00b2017c87310de07e443a402d906a20bc0fc8836800f21240038844801700040058023800a035400280e3000a10bc011880d00021fb40848025802a1f8a011c005047a2034002860d085e10f42a084db000600243f6809d04a6042412b87ff0fc6063c0348065004601d2006c215062e0dac1898133080607b455d400b956e0016002807d000a000c1a2809b045a0eec217806f011610f4170814d01c2151c0608469001d00160058005001a09c41c6400d801600140018357001a09c43e5801b0f8d0036005800514fe1524063854708d203040ea842f00060d140068613036e20ac416882907b6082407e81ff15360c541e683cf030209c40b4838103f9003653f8549018e003415682710f960c4c3e1400d885e09c43e5814700f60c5c436400b800a29fc2a384690182000c0ea800b085e0d141dd810905c2053413e8279004a00b41ec800c805b1a1c0078688804b09e4217814d05c204241dd8a7f0a8214a40ea83450092009441980bf1061009653f854708d2030421780bd1072003e01983db01fa07fc1e6817f005a0d42002c005101610bc21e853f150620441f3834302a100160058005067210bc21e854700b20f6433880cb05d6005a002c0050006002c1a2819d077610bc21e81090a82151c29480c101e21f943f0826f07b608241e6836f064e05a2002c00b001e10bc21e8547021202b410b83d900960012007c42f087a1504290817b031e14a408483bb01e21c5c139878e8017002404c80090252002c0048025007a29fc21785410a520124001835704e210bc0a683bb14fe1524063854708d215042948521001e00bc3d982ed0f4900be42388230206210a012c19d085e1fa43f583bb087a15042a385210a5211a40d880f10fba0bb43f7400d801a02fc26a8016801b1a9c05e869e8017026c001800900160104217843d0a92031c2a0852904f217c40f2842f00920d5c395872f02ca0c4c023400b8fd21c6413987eb04de1fba004c3550005001602a87268007001400182f2800f07e44254005800a000c119843d0a7e1374004800b000e08cc21e853f09ba09ec0774007887a001c2a0400b8c32002c3f64009800a000c119843d0012003413887b6801b00140018233087a00240068541064a0094314862707720dbc3004025800a000c119843d0012003429f84dd150615040b78365031a0d84012869d0d4607e43524025804a0f640288374804b1f2415087a8801b08cc21e853f09ba1864005c83f06ca1ec2004c54104661fb4003c8130fee20341dc832506de1e72001c009000e002c00f800b00060024119843d0a8e001c00683d904fa029432e804b0cad0036119843d0a8e11a42a0852902de09f405286550cba19441de800c8017001c051800b00060024119843d0a8214a4003819d004a006402481c30f060b343bf4025846608b4017843d0a7e15041388024805f08cc21e854708d203042a0802f0eed00960728744800700240038005000609f432940038ede0ef4119843d0a8e11a42a085290ee6000c35a801b0eda1d9c176814c8017001c004800b04f21bf2005c0070012002c012805b0bd202842e9405b812e09e431d405784f20b2a012c00b0012001c01280150135012617083bb0057063c0784025888615040ee82a104f21be2005c009000e001413c86fa800f002c0048a7f0a8e11a42a085290a420014012802b000e08b453f854708d203042a0842f0092015c036827d0d22000c31a405787b209f4348868d0d16012e1ed8016809300bc0394007800a002453f85410a4214a42a3846900160094003802a806309ec13886bc800f08b453f854708d200c4003885510a6006c07f400794fe1504294842f05c20eec0c780f1000d00c653f854708d203042a0842f005e215405f8856805f14a417083bb029a0a8415c8827104a000c07e83db035a05fc1e682f9005b065405784f28057210441e83bd000603f403d86db0386082c0ce802d10420bb40d8883a804b002c01780088017002453f854708d215042948521000a0094005800f064a29fc2a0842f005618941dd836f0bfd00ae1168a7f0a8210bc1de825106de089411185fd14fe151c234842f05c2053415a82b90056180c00185e08057075407a8194801f185c30d83bd000603f403d85e50386082c0ce802d0c220bb40d88614801700ac012800b0012003c53f853f09ba03ea005c02b004a0024005834d001f10bc0078a7e8057002453f853f09ba0d9400287b300161eba012c009004a0c94015803104fa01242fa804b0c49) (q (ReplayFast.packedGroup 4 0xe0008003000a001c089842f087e14fc2a0809900fa039401840058016001c0018001019a00140078201085e0eec0a682e1006610bc21f854102de14fc13e81e500221912002c039000e10bc001843f0a820004066810f04f202a4170818f029a00cc29483bb0a7e2a0c0b7809b01e20014157873700230c9415a811f00220242007c2790007000c005c35f0001002600080ab04ca065a001c0090006000401b835d00fe10bc21f85410a7e0394094400980060004217843f0a8205bc2a3835d0012026c007863f0e3e1c6c390871900161c9c04f8189012a0eec19283d9056a126c08c8223002e037c03c83df070e2aa2007c00f054900260b7803b0776002410e8281093607941928678801f1484117817a800700041af8007000610bc21e85410fce1fc4402832507760dbc3cb4003885e001c001843d0a7e150400a809b00fa0264072879304ea1b3a004c719023e1c6a001c007021e0004001822d00121fa43f98035070a2042004c42f087a15042908020800700e4217843d0a8205bc290817b000608bc13980090f21002e0018720801310f42a0816f0212047c3ef400786ba0002002c72f02121cb2001c71b0e2e09b438c4001800a000c3af82f1000a000c3af80070f0e10ac3c080010ee204243b4801505bd001e002813f0007) (ReplayFast.packedGroup 3 0x67453581d5045a06e453689e3004e000c021400b800200261a9827504f61e82003c00103d60a740d9837d14f1000e108803e8003000400180a3002a00a406740018002000c004800700190026004827d0ca2195c009865280131d443ad80130ea5001e00480068003000c05180010226001e003800304f209c437a4007800600043a8875b00260d743a940038006038c00180d70002044c0038003156d001e000835900061fdc003800b1011001e0018819021e10bc00080cd087a152406380250626085409983830d9500161dd802b02f5000e00183590001000e0028007000601fc217843f0a7e150409480e5006d))) (q (ReplayFast.packedGroup 2 0xc1dd80f10099003e0008038801b0004006871704e21c22006c27304f21e3a005c17b0479002600482410e29002613882730e51001e05980b48007026c000c001000603cc0044001800e03cc0004007800208a40038053031e092c290807d024a01ba003c25f0001000e000800706fa0a740d981eb0016) (q (ReplayFast.packedGroup 1 0x151c23480030a42000413581b101860112001c00d0886150429480030022002c1398521000a24d2008c04f0017000422185410a42002c0c78529047a) (ReplayFast.packedGroup 0 0x4004800f0002001c22185410a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20704 : (runProg 6 (evenMask 217) (s20704,get4 s20704 0) p20704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h23 h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s20704 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5629 u96 96) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1171 71),Z7069,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u62 (R u30 Z1519 30) 62),Z3378,(R (R Z4986 u96 96) u115 115)⟩,⟨⟨(R Z623 u5 5),Z6244,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u7 Z1990 7),Z3694,(R Z5322 u115 115)⟩,⟨⟨(R u1 Z823 1),(R Z6576 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2405,Z4342,(R (R Z5495 u114 114) u117 117)⟩⟩,⟨⟨⟨Z35,Z5708,Z35,Z35⟩,⟨(R u57 Z1248 57),(R Z7195 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2964 121),(R Z4884 u115 115)⟩,⟨⟨Z459,(R (R Z6012 u68 68) u104 104),Z459,Z459⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),Z3439,(R (R Z5050 u115 115) u127 127)⟩,⟨⟨Z689,Z6316,Z689,Z689⟩,(R (R Z2056 u8 8) u36 36),Z3776,(R (R Z5346 u96 96) u114 114)⟩,⟨⟨Z907,(R Z6688 u104 104),Z907,Z907⟩,(R Z2450 u127 127),(R (R Z4462 u96 96) u124 124),(R (R (R Z5519 u93 93) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R Z5758 u120 120),(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨Z1361,(R Z7271 u98 98),Z1361,Z1361⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4941⟩,⟨⟨(R Z519 u3 3),Z6092,(R Z519 u3 3),(R Z519 u3 3)⟩,(R (R Z1787 u3 3) u36 36),Z3501,(R (R Z5229 u93 93) u114 114)⟩,⟨⟨(R u71 Z733 71),Z6404,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z2160 u44 44) u58 58),Z3859,(R Z5423 u93 93)⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R (R Z6786 u68 68) u99 99),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,Z2570,(R Z4654 u115 115),(R (R Z5565 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5828 u115 115) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1423,(R Z7444 u28 28),Z1423,Z1423⟩,Z3323,(R (R Z4966 u93 93) u96 96)⟩,⟨⟨Z575,Z6172,Z575,Z575⟩,(R (R Z1922 u69 69) u117 117),Z3610,(R Z5279 u114 114)⟩,⟨⟨Z771,Z6484,Z771,Z771⟩,(R (R u108 Z2291 108) u124 124),(R Z4046 u127 127),(R (R Z5440 u96 96) u120 120)⟩,⟨⟨(R u30 Z1087 30),(R (R Z6847 u28 28) u68 68),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2830,(R Z4770 u93 93),(R (R Z5603 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5634 u96 96) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1177,(R Z7077 u104 104),Z1177,Z1177⟩,(R u57 Z2945 57),(R (R Z4832 u96 96) u114 114)⟩,⟨⟨(R u65 Z418 65),(R Z5960 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1556,Z3386,(R Z5009 u120 120)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6260,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u7 Z1996 7),Z3713,(R Z5329 u93 93)⟩,⟨⟨(R u65 Z840 65),Z6600,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2413,(R (R Z4370 u93 93) u96 96),(R (R Z5502 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5732 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1265 121),(R Z7208 u99 99),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z3019 57),(R (R Z4894 u115 115) u117 117)⟩,⟨⟨Z478,Z6036,Z478,Z478⟩,(R u30 Z1609 30),Z3446,Z5193⟩,⟨⟨(R Z704 u94 94),(R Z6332 u104 104),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u57 Z2091 57),Z3803,(R (R Z5350 u96 96) u124 124)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z6745 u68 68),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,Z2454,Z4562,(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5783 u117 117) u120 120),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1365 u28 28),Z7280,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z3197 126),(R Z4946 u114 114)⟩,⟨⟨Z544,Z6112,Z544,Z544⟩,Z1871,Z3519,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z6424 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2207,Z3863,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z6799 u68 68) u99 99),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,Z2629,(R (R Z4702 u115 115) u124 124),(R (R (R Z5573 u93 93) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5834 u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1449 30),(R (R Z7463 u98 98) u104 104),(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z3335,(R Z4971 u93 93)⟩,⟨⟨(R u108 Z582 108),Z6188,(R u108 Z582 108),(R u108 Z582 108)⟩,Z1928,Z3635,(R Z5291 u127 127)⟩,⟨⟨(R Z780 u8 8),(R Z6508 u99 99),(R Z780 u8 8),(R Z780 u8 8)⟩,Z2344,Z4086,(R Z5460 u117 117)⟩,⟨⟨Z1108,(R Z6907 u28 28),Z1108,Z1108⟩,Z2837,Z4784,(R (R Z5611 u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5642 u96 96) u114 114) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z7128 u28 28),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,(R u121 Z2954 121),Z4849⟩,⟨⟨Z443,(R Z5976 u68 68),Z443,Z443⟩,Z1566,Z3415,(R Z5026 u120 120)⟩,⟨⟨Z653,(R Z6276 u104 104),Z653,Z653⟩,(R u71 Z2023 71),Z3752,(R (R Z5336 u93 93) u117 117)⟩,⟨⟨Z873,(R Z6632 u99 99),Z873,Z873⟩,Z2420,(R (R Z4414 u93 93) u124 124),(R (R Z5511 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5744 u115 115) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7224,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z3029 57),(R Z4923 u93 93)⟩,⟨⟨Z490,Z6052,Z490,Z490⟩,(R u1 Z1663 1),Z3470,(R Z5208 u93 93)⟩,⟨⟨(R u7 Z713 7),Z6356,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2115 121),Z3824,(R Z5376 u114 114)⟩,⟨⟨(R u84 Z997 84),(R (R Z6756 u68 68) u98 98),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4586 u127 127),(R (R Z5547 u93 93) u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5798 u117 117),Z293,Z293⟩,⟨Z1384,Z7398,Z1384,Z1384⟩,(R (R Z3233 u61 61) u64 64),Z4955⟩,⟨⟨Z548,Z6128,Z548,Z548⟩,Z1888,Z3546,(R (R Z5241 u96 96) u114 114)⟩,⟨⟨(R u71 Z749 71),Z6448,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u108 Z2222 108),Z3880,(R Z5432 u96 96)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z6811 u68 68) u99 99),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2735,Z4735,(R (R (R Z5578 u93 93) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z7613 u99 99) u104 104),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z3352,(R (R Z4976 u93 93) u120 120)⟩,⟨⟨(R Z593 u68 68),(R Z6204 u98 98),(R Z593 u68 68),(R Z593 u68 68)⟩,(R Z1974 u104 104),Z3647,(R (R Z5311 u120 120) u127 127)⟩,⟨⟨Z806,Z6532,Z806,Z806⟩,(R u126 Z2384 126),Z4274,(R Z5469 u117 117)⟩,⟨⟨(R Z1127 u94 94),(R Z6912 u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z4789,(R Z5618 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5647 u96 96) u117 117) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1220 84),Z7182,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2959 121),(R Z4864 u117 117)⟩,⟨⟨Z454,(R (R Z5992 u28 28) u68 68),Z454,Z454⟩,(R Z1578 u23 23),Z3427,(R Z5037 u115 115)⟩,⟨⟨(R u30 Z664 30),Z6300,(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z2052 u8 8) u36 36),Z3758,(R Z5342 u96 96)⟩,⟨⟨(R u84 Z892 84),(R Z6656 u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2438,(R Z4438 u96 96),(R (R (R Z5515 u93 93) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5751 u120 120) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1339 u94 94),(R Z7254 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 Z3034 57),(R Z4932 u115 115)⟩,⟨⟨Z503,(R Z6072 u98 98),Z503,Z503⟩,Z1732,Z3489,(R (R Z5222 u93 93) u96 96)⟩,⟨⟨(R u7 Z720 7),Z6380,(R u7 Z720 7),(R u7 Z720 7)⟩,Z2136,Z3833,(R (R Z5418 u93 93) u96 96)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6779 u68 68),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u57 Z2509 57),(R Z4614 u124 124),(R (R Z5558 u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5807 u115 115) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1391,(R Z7415 u98 98),Z1391,Z1391⟩,Z3319,(R Z4961 u115 115)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z6148,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1899,Z3555,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨Z759,(R Z6464 u98 98),Z759,Z759⟩,(R u108 (R u100 Z2277 100) 108),Z3990,(R Z5436 u96 96)⟩,⟨⟨(R u30 Z1078 30),(R Z6817 u68 68),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u126 Z2818 126),(R Z4745 u114 114),(R (R (R Z5585 u93 93) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z7740 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z3372,(R Z4982 u96 96)⟩,⟨⟨Z615,Z6224,Z615,Z615⟩,(R u7 Z1981 7),Z3670,Z5316⟩,⟨⟨(R Z810 u96 96),(R (R Z6552 u28 28) u104 104),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u126 Z2394 126),(R Z4314 u93 93),(R Z5480 u127 127)⟩,⟨⟨(R u71 Z1163 71),Z7040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4800 u96 96),(R (R Z5622 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5631 u96 96) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1172 71),(R Z7072 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4823 u93 93) u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u62 (R u30 Z1520 30) 62),Z3382,(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R Z625 u5 5),Z6248,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u7 Z1992 7),Z3696,(R Z5323 u117 117)⟩,⟨⟨(R u1 Z825 1),Z6580,(R u1 Z825 1),(R u1 Z825 1)⟩,Z2406,(R Z4350 u115 115),(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5712 u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1250 57),Z7199,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4885 u117 117)⟩,⟨⟨Z461,(R Z6020 u68 68),Z461,Z461⟩,(R (R Z1604 u96 96) u127 127),Z3441,(R (R Z5051 u117 117) u120 120)⟩,⟨⟨(R Z701 u94 94),(R Z6320 u98 98),(R Z701 u94 94),(R Z701 u94 94)⟩,Z2083,Z3778,(R (R Z5347 u96 96) u115 115)⟩,⟨⟨Z932,Z6708,Z932,Z932⟩,(R Z2451 u127 127),(R (R Z4466 u96 96) u127 127),(R (R (R Z5520 u93 93) u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R Z5769 u115 115),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R Z1362 u28 28),(R (R Z7273 u99 99) u104 104),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4942⟩,⟨⟨Z540,Z6100,Z540,Z540⟩,(R (R Z1788 u3 3) u36 36),Z3503,(R (R Z5230 u93 93) u115 115)⟩,⟨⟨(R u71 Z736 71),Z6408,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z2187 u98 98),Z3860,(R Z5424 u93 93)⟩,⟨⟨Z1023,(R (R Z6788 u68 68) u104 104),Z1023,Z1023⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4662 u120 120),(R (R Z5566 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5829 u115 115) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1428 84),(R (R Z7446 u28 28) u99 99),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z3325,(R Z4968 u93 93)⟩,⟨⟨(R u108 Z576 108),Z6176,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R Z1923 u69 69) u117 117),Z3611,(R Z5281 u117 117)⟩,⟨⟨Z774,Z6492,Z774,Z774⟩,Z2295,Z4062,(R (R Z5441 u96 96) u124 124)⟩,⟨⟨Z1088,(R Z6855 u68 68),Z1088,Z1088⟩,Z2831,(R Z4771 u96 96),(R (R Z5604 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,Z7079,Z1182,Z1182⟩,(R u57 Z2947 57),(R (R Z4833 u96 96) u115 115)⟩,⟨⟨(R u65 Z424 65),(R Z5964 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1557,Z3388,(R Z5023 u114 114)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6264 u98 98),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u7 Z1997 7),Z3715,(R Z5331 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z6604 u98 98) u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2414,(R Z4382 u93 93),(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5738 u114 114) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1271 121),(R Z7217 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z3020 57),(R (R Z4895 u115 115) u120 120)⟩,⟨⟨Z482,Z6040,Z482,Z482⟩,Z1614,Z3447,(R Z5194 u93 93)⟩,⟨⟨Z705,Z6340,Z705,Z705⟩,(R u57 Z2095 57),Z3805,Z5363⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z6750 u68 68),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z2463,(R Z4566 u114 114),(R (R Z5541 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5785 u117 117) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1366 u28 28),(R Z7284 u104 104),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u126 Z3198 126),(R Z4947 u115 115)⟩,⟨⟨Z545,Z6116,Z545,Z545⟩,Z1876,Z3521,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u71 Z745 71),Z6428,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2212 u44 44),Z3866,(R (R Z5428 u93 93) u120 120)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z6807 u68 68),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,Z2632,(R (R Z4706 u115 115) u127 127),(R (R (R Z5574 u93 93) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5836 u120 120) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1450 30),Z7538,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z3337,(R Z4972 u93 93)⟩,⟨⟨Z584,Z6192,Z584,Z584⟩,Z1931,Z3642,(R (R Z5304 u115 115) u120 120)⟩,⟨⟨(R Z783 u8 8),Z6512,(R Z783 u8 8),(R Z783 u8 8)⟩,Z2345,Z4094,(R Z5463 u127 127)⟩,⟨⟨Z1114,(R Z6909 u98 98),Z1114,Z1114⟩,Z2839,(R Z4785 u93 93),(R (R Z5612 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5643 u96 96) u115 115) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1206 u8 8) u23 23),Z7175,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,(R u121 Z2955 121),(R Z4853 u114 114)⟩,⟨⟨Z444,(R Z5980 u68 68),Z444,Z444⟩,Z1569,Z3417,(R Z5031 u115 115)⟩,⟨⟨Z654,Z6284,Z654,Z654⟩,(R (R Z2024 u99 99) u104 104),Z3753,(R (R Z5337 u93 93) u120 120)⟩,⟨⟨Z882,(R (R Z6636 u99 99) u104 104),Z882,Z882⟩,Z2423,(R (R Z4418 u93 93) u127 127),(R (R Z5512 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5746 u115 115) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1328,(R Z7241 u99 99),Z1328,Z1328⟩,(R u57 Z3030 57),(R Z4924 u96 96)⟩,⟨⟨Z493,Z6056,Z493,Z493⟩,(R u1 Z1672 1),Z3471,(R Z5209 u96 96)⟩,⟨⟨(R u7 Z714 7),Z6360,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2117 121),Z3827,(R Z5377 u115 115)⟩,⟨⟨(R u84 Z998 84),(R (R Z6757 u68 68) u99 99),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u108 Z2487 108),Z4590,(R (R Z5548 u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5802 u114 114) u115 115),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1388,(R Z7403 u98 98),Z1388,Z1388⟩,(R (R Z3234 u61 61) u64 64),Z4956⟩,⟨⟨Z551,Z6136,Z551,Z551⟩,(R Z1893 u5 5),Z3547,(R (R Z5242 u96 96) u115 115)⟩,⟨⟨(R u71 Z751 71),Z6452,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2241 u99 99),Z3881,(R Z5433 u96 96)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z6812 u68 68),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R (R Z2740 u54 54) u61 61),Z4736,(R (R (R Z5580 u93 93) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7615 u99 99),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z3353,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z599,(R Z6208 u99 99),Z599,Z599⟩,(R Z1975 u98 98),Z3649,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R Z807 u96 96),(R Z6536 u28 28),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u126 Z2386 126),Z4278,(R Z5470 u120 120)⟩,⟨⟨(R Z1128 u94 94),(R Z6964 u99 99),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R Z4793 u114 114),(R (R Z5619 u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z7188,Z1235,Z1235⟩,(R u121 Z2960 121),(R Z4865 u120 120)⟩,⟨⟨Z455,(R Z5996 u68 68),Z455,Z455⟩,(R (R Z1600 u93 93) u96 96),Z3428,(R Z5038 u117 117)⟩,⟨⟨Z679,Z6304,Z679,Z679⟩,(R (R Z2053 u8 8) u36 36),Z3760,(R Z5343 u96 96)⟩,⟨⟨Z895,Z6664,Z895,Z895⟩,Z2440,(R Z4442 u96 96),(R (R (R Z5516 u93 93) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5755 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1340 u94 94),(R Z7256 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z3060 121),Z4937⟩,⟨⟨Z512,(R Z6076 u99 99),Z512,Z512⟩,(R Z1735 u36 36),Z3495,(R Z5225 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z6384 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2145,Z3835,(R Z5420 u93 93)⟩,⟨⟨(R u84 Z1007 84),(R Z6780 u68 68),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u57 Z2512 57),(R Z4618 u127 127),(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5810 u115 115) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1392,(R Z7416 u99 99),Z1392,Z1392⟩,Z3320,(R Z4962 u117 117)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z6152 u104 104),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1919 u69 69),Z3564,Z5268⟩,⟨⟨Z764,(R Z6468 u99 99),Z764,Z764⟩,(R u108 (R u100 Z2279 100) 108),(R Z3994 u93 93),(R (R Z5437 u96 96) u114 114)⟩,⟨⟨Z1079,(R (R Z6839 u28 28) u68 68),Z1079,Z1079⟩,Z2826,(R Z4746 u115 115),(R (R (R Z5586 u93 93) u124 124) u127 127)⟩⟩,⟨⟨⟨Z387,(R (R (R Z5866 u115 115) u120 120) u124 124),Z387,Z387⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z7802 u98 98) u99 99),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z3373,(R Z4983 u96 96)⟩,⟨⟨Z618,Z6232,Z618,Z618⟩,(R u7 Z1984 7),Z3689,Z5317⟩,⟨⟨Z811,(R Z6560 u28 28),Z811,Z811⟩,Z2401,(R Z4318 u96 96),(R Z5487 u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z7043 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R Z4813 u93 93) u96 96),(R (R Z5624 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5632 u96 96) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1174 71),(R Z7074 u98 98),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2940 57),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1553,Z3384,(R (R Z4988 u96 96) u120 120)⟩,⟨⟨Z629,Z6252,Z629,Z629⟩,(R u7 Z1993 7),Z3707,(R Z5324 u120 120)⟩,⟨⟨(R u1 Z827 1),(R Z6584 u104 104),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2407,(R Z4362 u124 124),(R (R Z5498 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5720 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1251 57),Z7201,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4889 u114 114) u115 115)⟩,⟨⟨Z465,(R Z6028 u68 68),Z465,Z465⟩,(R (R Z1605 u93 93) u127 127),Z3443,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R Z702 u94 94),(R Z6324 u99 99),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u57 Z2086 57),Z3780,(R (R Z5348 u96 96) u117 117)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z6735 u68 68),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,(R Z2452 u127 127),Z4554,(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R Z5779 u115 115) u117 117),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R Z1363 u28 28),(R Z7275 u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 (R u121 Z3156 121) 126),Z4943⟩,⟨⟨Z541,Z6104,Z541,Z541⟩,(R (R Z1790 u3 3) u36 36),Z3505,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z6412 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2189,Z3861,(R (R Z5425 u93 93) u114 114)⟩,⟨⟨Z1032,(R Z6790 u68 68),Z1032,Z1032⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4666 u124 124),(R (R Z5571 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5831 u115 115) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1434 84),(R Z7450 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z3326,(R Z4969 u93 93)⟩,⟨⟨Z578,Z6180,Z578,Z578⟩,Z1924,Z3613,(R Z5284 u127 127)⟩,⟨⟨Z777,(R Z6496 u28 28),Z777,Z777⟩,Z2310,(R Z4066 u93 93),(R (R Z5442 u96 96) u127 127)⟩,⟨⟨Z1103,(R (R Z6868 u68 68) u99 99),Z1103,Z1103⟩,Z2833,Z4774,(R (R Z5605 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z5639 u96 96) u114 114) u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1197,(R Z7100 u99 99),Z1197,Z1197⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4834 u96 96) u117 117)⟩,⟨⟨Z440,(R Z5968 u68 68),Z440,Z440⟩,Z1560,Z3390,(R Z5024 u115 115)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6268 u99 99),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u71 Z2018 71),Z3716,(R (R Z5334 u93 93) u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z6612 u98 98) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2415,(R Z4386 u93 93),(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5740 u114 114) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z7220 u99 99),Z1288,Z1288⟩,(R u57 Z3021 57),(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z485,Z6044,Z485,Z485⟩,(R u30 Z1620 30),Z3449,(R Z5195 u96 96)⟩,⟨⟨(R u7 Z707 7),Z6348,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2097 57),Z3806,Z5366⟩,⟨⟨(R u84 Z948 84),(R Z6751 u68 68),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4570 u115 115),(R (R Z5545 u93 93) u114 114)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5791 u115 115),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1372,(R Z7325 u99 99),Z1372,Z1372⟩,Z3231,(R Z4952 u93 93)⟩,⟨⟨Z546,Z6120,Z546,Z546⟩,Z1879,Z3524,(R Z5237 u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z6432 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2213 u44 44),Z3868,(R (R Z5429 u93 93) u124 124)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z6808 u28 28) u68 68),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,(R Z2634 u52 52),(R (R Z4722 u120 120) u124 124),(R (R (R Z5576 u93 93) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5838 u114 114) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1455 30),Z7604,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z3341,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R u108 Z588 108),(R Z6196 u28 28),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1937,Z3644,(R (R Z5307 u117 117) u120 120)⟩,⟨⟨Z788,(R Z6516 u104 104),Z788,Z788⟩,(R u126 Z2380 126),(R Z4258 u93 93),(R Z5467 u114 114)⟩,⟨⟨(R Z1124 u94 94),(R Z6910 u99 99),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2842,(R Z4786 u96 96),(R (R Z5613 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5644 u96 96) u115 115) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z7178 u28 28),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,(R u121 Z2956 121),(R Z4862 u114 114)⟩,⟨⟨Z447,(R Z5984 u68 68),Z447,Z447⟩,(R Z1574 u23 23),Z3422,(R Z5035 u127 127)⟩,⟨⟨(R u30 Z655 30),Z6292,(R u30 Z655 30),(R u30 Z655 30)⟩,Z2038,Z3754,(R (R Z5338 u93 93) u124 124)⟩,⟨⟨(R Z885 u20 20),(R Z6644 u99 99),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2425,(R Z4430 u96 96),(R (R Z5513 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5747 u117 117) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1336 u94 94),(R Z7248 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u57 Z3031 57),Z4928⟩,⟨⟨Z497,Z6060,Z497,Z497⟩,Z1720,Z3472,Z5212⟩,⟨⟨(R u7 Z716 7),Z6368,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2119 121),Z3829,(R Z5379 u120 120)⟩,⟨⟨(R u84 Z1001 84),(R Z6761 u68 68),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 Z2493 108),Z4594,(R Z5551 u93 93)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5804 u114 114) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1389,(R Z7404 u99 99),Z1389,Z1389⟩,Z3317,Z4957⟩,⟨⟨Z557,(R Z6140 u98 98),Z557,Z557⟩,(R Z1894 u5 5),Z3548,(R (R Z5243 u96 96) u117 117)⟩,⟨⟨Z754,(R Z6456 u28 28),Z754,Z754⟩,(R u108 (R u100 Z2270 100) 108),Z3885,(R Z5434 u96 96)⟩,⟨⟨Z1076,(R (R Z6813 u68 68) u104 104),Z1076,Z1076⟩,(R (R Z2741 u54 54) u61 61),(R Z4737 u93 93),(R (R (R Z5581 u93 93) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7620,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z3357,(R Z4980 u96 96)⟩,⟨⟨Z606,Z6212,Z606,Z606⟩,(R (R Z1976 u98 98) u104 104),Z3651,(R Z5313 u93 93)⟩,⟨⟨(R Z808 u96 96),(R (R Z6544 u28 28) u99 99),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u126 Z2388 126),Z4286,Z5473⟩,⟨⟨(R u71 Z1158 71),Z6968,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2874 u115 115) u117 117) u120 120),(R Z4794 u115 115),(R (R Z5620 u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5651 u96 96) u120 120) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z7189,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2962 121),(R Z4882 u127 127)⟩,⟨⟨Z456,(R (R Z6004 u68 68) u99 99),Z456,Z456⟩,(R (R (R Z1601 u93 93) u96 96) u127 127),Z3433,(R (R Z5047 u115 115) u117 117)⟩,⟨⟨Z680,Z6308,Z680,Z680⟩,(R Z2054 u8 8),Z3762,(R Z5344 u96 96)⟩,⟨⟨(R u84 Z901 84),Z6672,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2448 u127 127),(R (R Z4450 u96 96) u115 115),(R (R (R Z5517 u93 93) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5756 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R Z7266 u98 98),Z1341,Z1341⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4938 u93 93)⟩,⟨⟨(R Z514 u3 3),Z6080,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1779,Z3498,(R Z5226 u93 93)⟩,⟨⟨(R u7 Z723 7),Z6392,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3854,(R Z5421 u93 93)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z6783 u28 28) u68 68),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u57 Z2518 57),Z4622,(R (R Z5561 u93 93) u115 115)⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R (R Z5815 u120 120) u127 127),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23)⟩,⟨Z1393,Z7417,Z1393,Z1393⟩,Z3321,(R Z4963 u120 120)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6160,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1920 u69 69) u117 117),Z3572,Z5277⟩,⟨⟨Z765,Z6472,Z765,Z765⟩,(R u108 (R u100 Z2283 100) 108),Z4014,(R (R Z5438 u96 96) u115 115)⟩,⟨⟨(R u30 Z1081 30),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2827,(R Z4747 u117 117),(R Z5598 u96 96)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5867 u115 115) u120 120) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u62 (R u30 Z1516 30) 62),Z3375,(R Z4984 u96 96)⟩,⟨⟨(R Z620 u5 5),Z6236,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u7 Z1986 7),Z3690,Z5318⟩,⟨⟨(R u1 Z814 1),(R Z6568 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2402,Z4330,(R Z5493 u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z7046 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2888,(R (R Z4820 u93 93) u114 114),(R (R Z5627 u96 96) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5633 u96 96) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),(R Z7075 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2941 57),(R Z4828 u96 96)⟩,⟨⟨(R u65 Z415 65),(R Z5956 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1554,Z3385,(R Z5007 u115 115)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6256 u28 28),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u7 Z1995 7),Z3708,(R (R Z5327 u93 93) u96 96)⟩,⟨⟨(R u1 Z828 1),Z6592,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2408,(R Z4366 u127 127),(R (R Z5499 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5722 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1256,Z7202,Z1256,Z1256⟩,Z3018,(R (R Z4890 u114 114) u117 117)⟩,⟨⟨Z476,Z6032,Z476,Z476⟩,(R u30 Z1608 30),Z3445,(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R Z703 u94 94),Z6328,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u57 Z2089 57),Z3789,(R (R Z5349 u96 96) u120 120)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z6738 u28 28) u68 68),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,(R Z2453 u127 127),Z4558,(R (R Z5537 u93 93) u115 115)⟩⟩,⟨⟨⟨Z247,(R (R Z5780 u115 115) u120 120),Z247,Z247⟩,⟨(R Z1364 u28 28),(R Z7278 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z3195 126),Z4945⟩,⟨⟨Z543,Z6108,Z543,Z543⟩,(R Z1791 u3 3),Z3517,(R (R Z5232 u93 93) u120 120)⟩,⟨⟨(R u71 Z740 71),Z6416,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2200,Z3862,(R (R Z5426 u93 93) u115 115)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z6793 u68 68),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R (R Z2584 u52 52) u58 58),(R Z4670 u127 127),(R (R (R Z5572 u93 93) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5832 u117 117) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7452 u28 28),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z3328,(R Z4970 u93 93)⟩,⟨⟨(R u108 Z579 108),Z6184,(R u108 Z579 108),(R u108 Z579 108)⟩,Z1925,Z3620,(R Z5290 u124 124)⟩,⟨⟨(R Z779 u8 8),Z6500,(R Z779 u8 8),(R Z779 u8 8)⟩,Z2342,(R Z4070 u96 96),Z5454⟩,⟨⟨Z1105,Z6904,Z1105,Z1105⟩,Z2836,(R Z4780 u117 117),(R Z5610 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5640 u96 96) u114 114) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z7104,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,(R u121 Z2950 121),(R (R Z4835 u96 96) u120 120)⟩,⟨⟨Z441,(R Z5972 u68 68),Z441,Z441⟩,Z1565,Z3413,(R Z5025 u117 117)⟩,⟨⟨Z652,Z6272,Z652,Z652⟩,(R u71 Z2019 71),Z3750,(R (R Z5335 u93 93) u115 115)⟩,⟨⟨Z864,(R Z6628 u98 98),Z864,Z864⟩,Z2418,(R (R Z4402 u93 93) u115 115),(R (R Z5510 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5743 u115 115) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1305 30),(R Z7222 u104 104),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u57 Z3022 57),Z4922⟩,⟨⟨Z487,Z6048,Z487,Z487⟩,Z1659,Z3469,(R Z5207 u127 127)⟩,⟨⟨(R u7 Z710 7),Z6352,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2099 57),Z3823,Z5375⟩,⟨⟨(R Z969 u115 115),(R (R Z6754 u28 28) u68 68),(R Z969 u115 115),(R Z969 u115 115)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4582 u124 124),(R (R Z5546 u93 93) u115 115)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z5795 u127 127),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨Z1373,Z7329,Z1373,Z1373⟩,(R (R Z3232 u61 61) u64 64),(R Z4953 u96 96)⟩,⟨⟨Z547,Z6124,Z547,Z547⟩,Z1885,Z3545,(R Z5238 u96 96)⟩,⟨⟨(R u71 Z748 71),Z6440,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u108 Z2221 108),Z3875,(R (R Z5430 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z6810 u68 68) u98 98),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R Z2635 u52 52),(R (R Z4730 u124 124) u127 127),(R (R (R Z5577 u93 93) u115 115) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,(R Z7612 u99 99),Z1461,Z1461⟩,Z3351,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u108 Z591 108),Z6200,(R u108 Z591 108),(R u108 Z591 108)⟩,(R (R Z1971 u98 98) u104 104),Z3645,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R Z805 u96 96),Z6524,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u126 Z2382 126),(R Z4262 u96 96),(R Z5468 u115 115)⟩,⟨⟨(R Z1126 u94 94),Z6911,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2849 u23 23),Z4788,(R (R Z5614 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5646 u96 96) u115 115) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1209 84),(R Z7181 u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2957 121),(R Z4863 u115 115)⟩,⟨⟨Z453,(R Z5988 u68 68),Z453,Z453⟩,(R Z1577 u23 23),Z3425,(R Z5036 u114 114)⟩,⟨⟨Z657,Z6296,Z657,Z657⟩,Z2044,Z3756,(R Z5341 u96 96)⟩,⟨⟨(R u84 Z891 84),(R Z6652 u99 99),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2427,(R Z4434 u96 96),(R (R Z5514 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5749 u117 117) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1337 u94 94),(R (R Z7250 u28 28) u99 99),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u57 Z3033 57),(R Z4931 u114 114)⟩,⟨⟨Z500,Z6068,Z500,Z500⟩,Z1729,Z3488,(R Z5218 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z6376 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2121 121),Z3830,(R Z5381 u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z6763 u68 68),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R Z2504 u104 104),(R Z4602 u115 115),(R (R Z5555 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5806 u114 114) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1390,(R Z7413 u28 28),Z1390,Z1390⟩,Z3318,(R Z4960 u114 114)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z6144 u99 99),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1897 u5 5),Z3550,(R (R Z5244 u96 96) u120 120)⟩,⟨⟨Z758,Z6460,Z758,Z758⟩,(R u108 (R u100 Z2273 100) 108),Z3986,(R Z5435 u96 96)⟩,⟨⟨Z1077,(R Z6815 u68 68),Z1077,Z1077⟩,(R (R Z2744 u54 54) u61 61),(R Z4738 u96 96),(R (R (R Z5583 u93 93) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R (R Z5863 u115 115) u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7624 u104 104),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z3359,(R Z4981 u96 96)⟩,⟨⟨Z609,(R Z6216 u104 104),Z609,Z609⟩,Z1977,Z3663,(R Z5314 u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z6548 u28 28),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u126 Z2393 126),(R Z4294 u115 115),(R Z5475 u114 114)⟩,⟨⟨(R u71 Z1161 71),Z7038,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4796 u120 120),(R (R Z5621 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5652 u96 96) u124 124) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 Z1242 57),(R Z7192 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2963 121),(R Z4883 u114 114)⟩,⟨⟨Z458,(R Z6008 u68 68),Z458,Z458⟩,(R (R (R Z1602 u93 93) u96 96) u127 127),Z3437,(R (R Z5048 u115 115) u120 120)⟩,⟨⟨Z683,(R Z6312 u28 28),Z683,Z683⟩,(R (R Z2055 u8 8) u36 36),Z3763,(R Z5345 u96 96)⟩,⟨⟨(R u84 Z904 84),(R Z6680 u104 104),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2449,(R (R Z4458 u96 96) u120 120),(R (R (R Z5518 u93 93) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5757 u117 117),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1358,(R (R Z7267 u98 98) u104 104),Z1358,Z1358⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4939 u96 96)⟩,⟨⟨(R Z515 u3 3),(R Z6084 u104 104),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1782,Z3500,(R Z5227 u93 93)⟩,⟨⟨(R u7 Z725 7),Z6400,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3858,(R Z5422 u93 93)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z6785 u68 68) u98 98),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u57 Z2524 57),(R Z4650 u114 114),(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5818 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1422 84),(R Z7418 u104 104),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z3322,(R Z4965 u127 127)⟩,⟨⟨Z573,Z6168,Z573,Z573⟩,(R (R Z1921 u69 69) u117 117),Z3609,Z5278⟩,⟨⟨Z770,(R Z6476 u104 104),Z770,Z770⟩,(R u108 (R u100 Z2286 100) 108),Z4022,(R (R Z5439 u96 96) u117 117)⟩,⟨⟨Z1082,(R (R Z6845 u28 28) u68 68),Z1082,Z1082⟩,Z2828,Z4768,(R Z5599 u96 96)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u62 (R u30 Z1518 30) 62),Z3376,(R (R Z4985 u96 96) u114 114)⟩,⟨⟨(R Z621 u5 5),Z6240,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u7 Z1987 7),Z3691,(R Z5321 u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z6572 u98 98),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2404,Z4334,(R (R Z5494 u114 114) u115 115)⟩,⟨⟨(R u71 Z1169 71),Z7050,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4821 u93 93) u115 115),(R (R Z5628 u96 96) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20704 ok20704)
