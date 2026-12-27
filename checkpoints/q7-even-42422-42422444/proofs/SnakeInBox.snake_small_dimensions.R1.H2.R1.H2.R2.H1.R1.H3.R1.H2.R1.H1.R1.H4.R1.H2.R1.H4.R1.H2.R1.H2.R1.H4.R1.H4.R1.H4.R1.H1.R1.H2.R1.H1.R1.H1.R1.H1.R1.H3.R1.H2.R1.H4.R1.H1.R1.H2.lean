import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s24492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264952087519248678956) (lf 57349) (lf 57349)) (node (lf 58827831877675) (lf 128649974808666) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 7674755338759085572108) (lf 14295916739) (lf 14295916739)) (lf 3277077)) (node (node (lf 918828892453707908) (lf 7896161325630509187124) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 855760903269236748) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101304989) (lf 8781559994178788212768) (lf 15101304989) (lf 15101304989)) (lf 3342667)) (node (node (lf 87970997764232) (lf 9150639002936354357302) (lf 87970997764232) (lf 87970997764232)) (node (lf 11732412989545260630046) (lf 1103492970520854566) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 991333) (lf 1080958476085461003)) (node (node (lf 1335331) (lf 9150666030031676768320) (lf 1335331) (lf 1335331)) (node (lf 565257) (lf 7453232278088559411208) (lf 565257) (lf 565257)) (lf 958549) (lf 8486421093999130017820))) (node (node (node (lf 106663500726404) (lf 9150449846254446313516) (lf 106663500726404) (lf 106663500726404)) (node (lf 33538124898341) (lf 126458870415456) (lf 33538124898341) (lf 33538124898341)) (node (lf 9002984002601856041108) (lf 8191210134026410508308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211553)) (node (node (lf 1812111379) (lf 9150620987438333214772) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 1130534358286712852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018337) (lf 7969849215037097885734) (lf 53332690018337) (lf 53332690018337)) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 963872581550260282) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1130525563669954602) (lf 5033746499) (lf 5033746499)) (lf 9224435015574619766954) (lf 112156897542155)) (node (node (lf 55528894308389) (lf 13691027532) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 7969885227341442498568) (lf 44535388921925) (lf 44535388921925)) (lf 991351) (lf 9150666010240467468316))) (node (node (node (lf 13221601413) (lf 9150593961442522431532) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 9150666050922397696102) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 7453367393773962166294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244331)) (node (node (lf 12147925139) (lf 8633941017687197483062) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058732671016) (lf 1130496975293464602) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6913040483) (lf 7674755355251759988778) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 86322065875085) (lf 9150639005135377612858) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778626117) (lf 1130517869235929162) (lf 6778626117) (lf 6778626117)) (lf 16175194343) (lf 1080992560946429963)) (node (node (lf 810742502000967812) (lf 1008922871475208276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8117504253868195217548) (lf 7969660049559096819724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941725) (lf 837761895707918376))) (node (node (node (lf 352267) (lf 819754094939258932) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1130496974085505032) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509781) (lf 7969903251635556663322) (lf 123709622509781) (lf 123709622509781)) (lf 3211583)) (node (node (lf 10256777031044682629126) (lf 1008906378532306998) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126002723126591642) (lf 1130514567882424352) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 127008828350631) (lf 7969930293024530235454) (lf 127008828350631) (lf 127008828350631)) (lf 3473789)) (node (node (lf 6375596059) (lf 8634040102376557953088) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 7453115184498247565320) (lf 15503777987) (lf 15503777987)) (lf 2056437) (lf 8633886960198017777692)) (node (node (lf 2751782949) (lf 1117010363385856086) (lf 2751782949) (lf 2751782949)) (node (lf 6510223437) (lf 6272631652368769122316) (lf 6510223437) (lf 6510223437)) (lf 3260681) (lf 1116985074618417192)))) (node (node (node (node (lf 155659) (lf 7084369473998944649260) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622602) (lf 1080990361923141722) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 963886882651390098) (lf 7453160227091591118868) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227927)) (node (node (lf 253963) (lf 9150548929844295155764) (lf 253963) (lf 253963)) (node (lf 134152566636692) (lf 1130514566540247052) (lf 134152566636692) (lf 134152566636692)) (node (lf 1008927826794610844) (lf 7231979450987862016036) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539277)) (node (node (lf 118757994430600) (lf 864793389076840506) (lf 118757994430600) (lf 118757994430600)) (node (lf 12886466746) (lf 1130522264866586662) (lf 12886466746) (lf 12886466746)) (lf 925737) (lf 954862082686615563)) (node (node (lf 11208532131) (lf 9150539935839179931724) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 7969759126551875895304) (lf 1663051) (lf 1663051)) (lf 2007221) (lf 9150539909450900865052))) (node (node (node (lf 2483101701) (lf 9150503889449974857772) (lf 2483101701) (lf 2483101701)) (node (lf 1351112876580225060) (lf 131956428636256) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 52232775721031) (lf 8781559987581718446100) (lf 52232775721031) (lf 52232775721031)) (lf 3178789)) (node (node (lf 10403094675) (lf 9150666023434607001652) (lf 10403094675) (lf 10403094675)) (node (lf 4362526773) (lf 1130496975025029142) (lf 4362526773) (lf 4362526773)) (node (lf 1585320401457315872) (lf 7453376409769309945894) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408225)) (node (node (lf 12483526811) (lf 102261293006906) (lf 12483526811) (lf 12483526811)) (node (lf 15235326147) (lf 1103492972131467326) (lf 15235326147) (lf 15235326147)) (lf 15906726061) (lf 116554273030155)) (node (node (lf 88255274414891845003001860) (lf 9150639015030982262860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1495239061920104516) (lf 8781559980984648679432) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712106200) (lf 6715425583125804515368))) (node (node (node (lf 7231862348606289805445) (lf 11543543852) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 131957099724906) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 7231844337501482516506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457325)) (node (node (lf 10537312389) (lf 918834385582129206) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 1103492969715548186) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772475619) (lf 7969930282029413957674) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 121506572181645) (lf 136351925076026) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289221) (lf 1130522267685158992) (lf 117111747289221) (lf 117111747289221)) (lf 7584211025) (lf 7084306414808068325404)) (node (node (lf 88859811120682653817520134) (lf 1080980466318475348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712331) (lf 7453160222693544607756) (lf 1712331) (lf 1712331)) (lf 3195139) (lf 102265856147496))) (node (node (node (lf 42334217805837) (lf 9150422829054728552500) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 1103492968507588616) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 7453232291282698944544) (lf 15101272279) (lf 15101272279)) (lf 3350935)) (node (node (lf 14429905047) (lf 12214550582) (lf 14429905047) (lf 14429905047)) (node (lf 4094124061) (lf 1130494776941264932) (lf 4094124061) (lf 4094124061)) (node (lf 1071983720075411622) (lf 7969885260326791331908) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 774704900767711243)) (node (node (lf 1318945) (lf 1116998268757950528) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 5903633718300100444168) (lf 5436399685) (lf 5436399685)) (lf 2023651) (lf 9150404801462079504412)) (node (node (lf 335911) (lf 1053959967663226966) (lf 335911) (lf 335911)) (node (lf 15101206733) (lf 7305676342096147333132) (lf 15101206733) (lf 15101206733)) (lf 3244301) (lf 1080956277062664232)))) (node (node (node (node (lf 548899) (lf 7084387488397454164012) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 15704342618) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308436063486623812) (lf 7010483405318030360596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162395)) (node (node (lf 1140957193) (lf 1116991671688183860) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 1130488178797658132) (lf 3691307031) (lf 3691307031)) (node (lf 53332690001951) (lf 8191246171619522560036) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 50029725442067) (lf 105565599039546) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592289) (lf 1130507971483648042) (lf 4362592289) (lf 4362592289)) (lf 61030076604459) (lf 864791188308672523)) (node (node (lf 11476983971) (lf 117661435084876) (lf 11476983971) (lf 11476983971)) (node (lf 12175256454401242972170) (lf 7674701293364533772296) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16712130791) (lf 10469720092))) (node (node (node (lf 2483200005) (lf 116559775957036) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 15435874404) (lf 11611234445) (lf 11611234445)) (node (lf 52232641372183) (lf 7453223278585886048278) (lf 52232641372183) (lf 52232641372183)) (lf 3162407)) (node (node (lf 12013756563) (lf 7896044233139708969014) (lf 12013756563) (lf 12013756563)) (node (lf 8120705079) (lf 1103492969447112726) (lf 8120705079) (lf 8120705079)) (node (lf 123709890961569) (lf 8781559997477323096102) (lf 123709890961569) (lf 123709890961569)) (lf 3457381)) (node (node (lf 18143888236565) (lf 1008908577824047162) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1130525565012131902) (lf 14161633475) (lf 14161633475)) (lf 1080994218401956012) (lf 737291)) (node (node (lf 99517413531813) (lf 963886874530332756) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 6051198665889813790732) (lf 114912724082829) (lf 114912724082829)) (lf 1007675) (lf 98967321215016))) (node (node (node (lf 581639) (lf 128654404042796) (lf 581639) (lf 581639)) (node (lf 16174817449) (lf 138000118751274) (lf 16174817449) (lf 16174817449)) (node (lf 66526426882133) (lf 7453250302382673575962) (lf 66526426882133) (lf 66526426882133)) (lf 3473717)) (node (node (lf 14295408773) (lf 7896161326730020814902) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665770) (lf 1130525562596212762) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15772442787) (lf 7674728344649111994430) (lf 15772442787) (lf 15772442787)) (lf 3252619)) (node (node (lf 990878240020267148) (lf 112163071557696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561454579844) (lf 1130534362850115672) (lf 116561454579844) (lf 116561454579844)) (lf 16175177937) (lf 9150341751067296202780)) (node (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663175) (lf 7231817308207136849932) (lf 1663175) (lf 1663175)) (lf 3293443) (lf 7822338313941447966760))) (node (node (node (lf 81000834017453136196747268) (lf 8265006135112823734324) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1130534357481406472) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 7969849211738563002400) (lf 16711950553) (lf 16711950553)) (lf 3522881)) (node (node (lf 14563860629) (lf 1035927976699265078) (lf 14563860629) (lf 14563860629)) (node (lf 4094074925) (lf 1130514568150859812) (lf 4094074925) (lf 4094074925)) (node (lf 7584145509) (lf 7969930297422576746566) (lf 7584145509) (lf 7584145509)) (lf 864783491727163403)) (node (node (lf 10625756950164884652048) (lf 123158187999296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 663623) (lf 7969669054559328321544) (lf 663623) (lf 663623)) (lf 2056403) (lf 837755299309240348)) (node (node (lf 2751766537) (lf 126458199326806) (lf 2751766537) (lf 2751766537)) (node (lf 131956429430988) (lf 7231979437793722482700) (lf 131956429430988) (lf 131956429430988)) (lf 3211535) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 7527136367765052981292) (lf 1597573) (lf 1597573)) (node (lf 128655344107691) (lf 1080987063388242016) (lf 128655344107691) (lf 128655344107691)) (node (lf 121510599237843) (lf 7453232284685629177876) (lf 121510599237843) (lf 121510599237843)) (lf 3293467)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1130507970007253012) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321431) (lf 8191291207615796346916) (lf 15101321431) (lf 15101321431)) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 954865382295502906) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567392) (lf 909820591472197674) (lf 12953567392) (lf 12953567392)) (lf 130307900137643) (lf 1008908577555300359)) (node (node (lf 15235113123) (lf 1008918473428697164) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 7674728314962298044424) (lf 129206375243971) (lf 129206375243971)) (lf 16577781943) (lf 8634112140179386712092))) (node (node (node (lf 11074084997) (lf 1008900880974168108) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 16107044964) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748167) (lf 7969741119849947774998) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 46732801187861) (lf 8633913996089433210934) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120606761) (lf 1130534358420930582) (lf 8120606761) (lf 8120606761)) (node (lf 1013431976714764448) (lf 7453340383171314171946) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457387)) (node (node (lf 10478020865789331144716) (lf 12483067962) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6778560579) (lf 1130517868967493702) (lf 6778560579) (lf 6778560579)) (lf 1648379043718676526) (lf 128649974808587)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (lf 958525) (lf 819747497869492264))) (node (node (node (lf 11342520453) (lf 6863008549512073887796) (lf 11342520453) (lf 11342520453)) (node (lf 16107700392) (lf 1130488177992351752) (lf 16107700392) (lf 16107700392)) (node (lf 6510288981) (lf 8191210137324945391642) (lf 6510288981) (lf 6510288981)) (lf 3277113)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 1130496975696117792) (lf 105015911211163) (lf 105015911211163)) (node (lf 7449927751) (lf 7674737351848366751806) (lf 7449927751) (lf 7449927751)) (lf 3375485)) (node (node (lf 4228128799) (lf 9150539929242110165056) (lf 4228128799) (lf 4228128799)) (node (lf 6912794691) (lf 5682227753418909384712) (lf 6912794691) (lf 6912794691)) (lf 811091) (lf 7084324429206577840156)) (node (node (lf 126455112851618) (lf 131955623329876) (lf 126455112851618) (lf 126455112851618)) (node (lf 1958087) (lf 7231844329804901122060) (lf 1958087) (lf 1958087)) (lf 3383707) (lf 116559507521576))) (node (node (node (lf 94568470126724) (lf 9150449850652492824628) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187605) (lf 1130491476795719692) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844703002650) (lf 7453376406470775062560) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260743)) (node (node (lf 10805747849) (lf 12214632502) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244535) (lf 1130496976098770982) (lf 35738356244535) (lf 35738356244535)) (lf 991335) (lf 94564040146955)) (node (node (lf 15100813469) (lf 12885721152) (lf 15100813469) (lf 15100813469)) (node (lf 581641) (lf 6125039683181291503624) (lf 581641) (lf 581641)) (lf 1728691) (lf 8633941003393546321948)) (node (node (lf 11342749833) (lf 131955757547606) (lf 11342749833) (lf 11342749833)) (node (lf 5704933443) (lf 7674728317161321299980) (lf 5704933443) (lf 5704933443)) (lf 3326223) (lf 136350717116456))))) (node (node (node (node (node (lf 90117) (lf 810742497637990444) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 131948912345178) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 8781559983183671934988) (lf 14295916691) (lf 14295916691)) (lf 3293461)) (node (node (lf 139275) (lf 9150539922645040398388) (lf 139275) (lf 139275)) (node (lf 134152566751396) (lf 1130507969470382092) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 7453232293481722200100) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 118757994446996) (lf 128655075131446) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115691405495) (lf 909818392448942118) (lf 106115691405495) (lf 106115691405495)) (lf 8120999977) (lf 11543085067)) (node (node (lf 2617548835) (lf 131954281152576) (lf 2617548835) (lf 2617548835)) (node (lf 729169) (lf 7674593206973476683784) (lf 729169) (lf 729169)) (lf 958517) (lf 8633995046589074866204))) (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 9150639026026098540640) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 7453367392674450538516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244321)) (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 1130488178931875862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332689952801) (lf 8191210143922015158310) (lf 53332689952801) (lf 53332689952801)) (lf 3318163)) (node (node (lf 102814874558611) (lf 9150548933142830039098) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1130534359763107882) (lf 13356277955) (lf 13356277955)) (lf 9224444022773874507946) (lf 1053954470104891403)) (node (node (lf 55528894341157) (lf 8855473095452583051340) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 7674755336560062316552) (lf 44535388921869) (lf 44535388921869)) (lf 991321) (lf 131951865233436))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 131956831289446) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 7674728322658879438870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260715)) (node (node (lf 14295408787) (lf 9150449851752004452406) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732654632) (lf 1130507970409906202) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 7181475939) (lf 7969903260431649685546) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 88521223348365) (lf 128655343566906) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778691653) (lf 1103503968053215306) (lf 6778691653) (lf 6778691653)) (lf 16040943847) (lf 15704342539)) (node (node (lf 810742502202318980) (lf 9150593983432754987092) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8707800064226900869260) (lf 8191020978444014092300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 137455329968348) (lf 8264979106917989695528))) (node (node (node (lf 614411) (lf 9150404814656219037748) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 1130507969201946632) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 8191264180520473935898) (lf 136903762043093) (lf 136903762043093)) (lf 3244351)) (node (node (lf 10256777044239291965446) (lf 1035927976699183158) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575931) (lf 1130517866417356832) (lf 4362575931) (lf 4362575931)) (node (lf 135805189808295) (lf 8191291221909447508030) (lf 135805189808295) (lf 135805189808295)) (lf 3506557)) (node (node (lf 4228112407) (lf 9150548936441364922432) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 7674476113383164837896) (lf 127008023044291) (lf 127008023044291)) (lf 2007251) (lf 9150395794262824747036)) (node (node (lf 22542605918217) (lf 14362034262) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965261) (lf 7453223273088327909388) (lf 7583965261) (lf 7583965261)) (lf 3293449) (lf 11275026472)))) (node (node (node (node (lf 548875) (lf 8264961094718503436332) (lf 548875) (lf 548875)) (node (lf 90068884532266470469812234) (lf 1117019159478976602) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 7010456383720266088468) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 385035) (lf 117659824472116) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1130517865075179532) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7453340379872779288612) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 1269787) (lf 864793389747929146) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 1130525563401519142) (lf 12886466742) (lf 12886466742)) (lf 991273) (lf 963869282075574283)) (node (node (lf 11476967587) (lf 116561923440716) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 7231979435594699227144) (lf 50032947060803) (lf 50032947060803)) (lf 8121147479) (lf 117658213859356))) (node (node (node (lf 4630585349) (lf 112161729380396) (lf 4630585349) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 136354475212896) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232775720983) (lf 7453178242589612261398) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (node (lf 3691421737) (lf 855766400827375638) (lf 3691421737) (lf 3691421737)) (node (lf 1585320401054597152) (lf 7674755353052736733222) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490145)) (node (node (lf 102265051635858) (lf 1053944574500356154) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624729795) (lf 909831586588475454) (lf 13624729795) (lf 13624729795)) (lf 16175177933) (lf 14227767307)) (node (node (lf 95119098552483) (lf 128656551526476) (lf 95119098552483) (lf 95119098552483)) (node (lf 1495239061920104460) (lf 7969930263337716285448) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2056315) (lf 7084360464600666636328))) (node (node (node (lf 73735) (lf 9150620983040286703660) (lf 73735) (lf 73735)) (node (lf 12953428137) (lf 136355146301546) (lf 12953428137) (lf 12953428137)) (node (lf 1777753) (lf 7453205266386399789082) (lf 1777753) (lf 1777753)) (lf 3506477)) (node (node (lf 12147990677) (lf 8486421108292781178934) (lf 12147990677) (lf 12147990677)) (node (lf 34638576115739) (lf 909811795379175450) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 8191291210914331230250) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 720662262378037388) (lf 7896125303430559924288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561924366530) (lf 1130525566220091472) (lf 116561924366530) (lf 116561924366530)) (lf 202317723713616) (lf 756690505345335324)) (node (node (lf 88859811120685952419553286) (lf 1117009263874310228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712327) (lf 7674521151578461880332) (lf 1712327) (lf 1712327)) (lf 3219847) (lf 864783494143279144))) (node (node (node (lf 80999653353768227677749252) (lf 102266661453876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 1130514566271811592) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 7453250305681208459296) (lf 16711885015) (lf 16711885015)) (lf 3375425)) (node (node (lf 117659959222418) (lf 8634085132875273601078) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575925) (lf 1130496975964553252) (lf 4362575925) (lf 4362575925)) (node (lf 1108012517094375590) (lf 7969930296323065118788) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 963856087935844363)) (node (node (lf 35736342732817) (lf 12885639232) (lf 35736342732817) (lf 35736342732817)) (node (lf 581701) (lf 6272568599774962565128) (lf 581701) (lf 581701)) (lf 2023635) (lf 100066027552796)) (node (node (lf 2751782921) (lf 14362116182) (lf 2751782921) (lf 2751782921)) (node (lf 16174948557) (lf 7453250294686092181516) (lf 16174948557) (lf 16174948557)) (lf 3260685) (lf 1116985074618499112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764095402262572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167022243) (lf 1117024657037197402) (lf 129205167022243) (lf 129205167022243)) (node (lf 12544308436063486623764) (lf 7231844334202947633172) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195163)) (node (node (lf 2214731789) (lf 12080332852) (lf 2214731789) (lf 2214731789)) (node (lf 7986405415) (lf 1130491477332590612) (lf 7986405415) (lf 7986405415)) (node (lf 12913153249393756520478) (lf 7674755351953225105444) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3359063)) (node (node (lf 50031738724379) (lf 918836585276473402) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575905) (lf 1130512369530224682) (lf 4362575905) (lf 4362575905)) (lf 13355992209000575549514) (lf 100062269456395)) (node (node (lf 12013854883) (lf 1053954470105006156) (lf 12013854883) (lf 12013854883)) (node (lf 12175328511995280900106) (lf 7969849198544423469064) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16712130775) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 963864884297777196) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 1117021358502264932) (lf 15906218155) (lf 15906218155)) (node (lf 65427317907479) (lf 8191093041535610290198) (lf 65427317907479) (lf 65427317907479)) (lf 3211559)) (node (node (lf 14161240211) (lf 837769592289312822) (lf 14161240211) (lf 14161240211)) (node (lf 8120623145) (lf 1130514567211335702) (lf 8120623145) (lf 8120623145)) (node (lf 123709890896033) (lf 7969930279830390702118) (lf 123709890896033) (lf 123709890896033)) (lf 3506533)) (node (node (lf 18143888236557) (lf 9150593969139103825978) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1130534361105285182) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 123152013983755)) (node (node (lf 95119098552453) (lf 8265105231896812109908) (lf 95119098552453) (lf 95119098552453)) (node (lf 121509793849485) (lf 6124985642184786214924) (lf 121509793849485) (lf 121509793849485)) (lf 2056427) (lf 6863008542915004121128))) (node (node (node (lf 1122313) (lf 9150666019036560490540) (lf 1122313) (lf 1122313)) (node (lf 12886311080) (lf 138002266234954) (lf 12886311080) (lf 12886311080)) (node (lf 6510288983) (lf 7231979445490303877146) (lf 6510288983) (lf 6510288983)) (lf 3178809)) (node (node (lf 14295670933) (lf 8265096208204882935862) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558541550665754) (lf 1130534358689366042) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 7969876249829001691198) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 990879889489035404) (lf 7896161332227578953792) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 954875284410613892) (lf 1130534363252768862) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507124990160) (lf 92369446043676)) (node (node (lf 127005875314855) (lf 9150639019429028773972) (lf 127005875314855) (lf 127005875314855)) (node (lf 1827019) (lf 7453178237092054122508) (lf 1827019) (lf 1827019)) (lf 3318163) (lf 7896125290236420390952))) (node (node (node (lf 112710479093893) (lf 864790091213045812) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 1130484879725854732) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570708) (lf 7453367399271520305184) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3547567)) (node (node (lf 10805764233) (lf 1053942375477182518) (lf 10805764233) (lf 10805764233)) (node (lf 4094074909) (lf 1130517866685792292) (lf 4094074909) (lf 4094074909)) (lf 8121016421) (lf 11274616843)) (node (node (lf 87046201075363972919820304) (lf 1035933474257403968) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436399625) (lf 5903651732698609958920) (lf 5436399625) (lf 5436399625)) (lf 2056371) (lf 9150422815860589019164)) (node (node (lf 335881) (lf 9150639020528540401750) (lf 335881) (lf 335881)) (node (lf 1728595) (lf 7453340366678639755276) (lf 1728595) (lf 1728595)) (lf 3244303) (lf 9150638995239772962856)))) (node (node (node (node (lf 1335443) (lf 8265006130714777223212) (lf 1335443) (lf 1335443)) (node (lf 1053944578930204834) (lf 15033204832) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311307415701) (lf 7453250299084138692628) (lf 119311307415701) (lf 119311307415701)) (lf 3391773)) (node (node (lf 5436088337) (lf 1080962874132430900) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1130512368053829652) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212566) (lf 7453250308979743342630) (lf 15034212566) (lf 15034212566)) (lf 3473755)) (node (node (lf 85232590831888008332066826) (lf 9150539925943575281722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1130514568553513002) (lf 1597507) (lf 1597507)) (lf 9224444023324234498250) (lf 102261292744715)) (node (node (lf 8338730055520019054755) (lf 9150593979034708475980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772246211) (lf 7969876220142187741192) (lf 15772246211) (lf 15772246211)) (lf 16577650871) (lf 9150620974244193681436))) (node (node (node (lf 13221568645) (lf 1053936877918961708) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 16643981412) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415303) (lf 7453250300183650320406) (lf 135804250415303) (lf 135804250415303)) (lf 3326247)) (node (node (lf 10182836931262867980292) (lf 102266795671606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705065) (lf 1130491477735243802) (lf 8120705065) (lf 8120705065)) (node (lf 1013431976714698912) (lf 7969849217236121141290) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506539)) (node (node (lf 10478020867438799912972) (lf 8634112156672061128762) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 46734412128323) (lf 1130525565549002822) (lf 46734412128323) (lf 46734412128323)) (lf 1648378493627318318) (lf 131948912345099)) (node (node (lf 810742502202319010) (lf 1053958868151517268) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 121509793800333) (lf 7305577262904345001996) (lf 121509793800333) (lf 121509793800333)) (lf 208915397509180) (lf 8633895973994342301736))) (node (node (node (lf 11275411588) (lf 7084369478396991160372) (lf 11275411588) (lf 11275411588)) (node (lf 131954281644200) (lf 1130491476527284232) (lf 131954281644200) (lf 131954281644200)) (node (lf 66526963769429) (lf 7453367395972985421850) (lf 66526963769429) (lf 66526963769429)) (lf 3309881)) (node (node (lf 117110136283269) (lf 963870381855916086) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078634) (lf 1130507970812559392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449927719) (lf 7969885257028256448574) (lf 7449927719) (lf 7449927719)) (lf 3391869)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (node (lf 6912925767) (lf 6124949611188743929864) (lf 6912925767) (lf 6912925767)) (lf 679987) (lf 8633850931400998748188)) (node (node (lf 126456052383911) (lf 136353669906516) (lf 126456052383911) (lf 126456052383911)) (node (lf 1958111) (lf 7305631306099873546252) (lf 1958111) (lf 1958111)) (lf 3178761) (lf 8265105207707556298792))) (node (node (node (lf 112160656171140) (lf 105565196386356) (lf 112160656171140) (lf 112160656171140)) (node (lf 4094074901) (lf 1130493675819008012) (lf 4094074901) (lf 4094074901)) (node (lf 12765696388194831515674) (lf 7674755349754201849888) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342663)) (node (node (lf 14563942549) (lf 8634112154473037873206) (lf 14563942549) (lf 14563942549)) (node (lf 34638576148511) (lf 1130507971215212582) (lf 34638576148511) (lf 34638576148511)) (lf 843817) (lf 1008900880973791243)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (node (lf 663621) (lf 7453205256490795139080) (lf 663621) (lf 663621)) (lf 9224480056518695862450) (lf 9150449837458353291292)) (node (node (lf 92919873962120) (lf 136353804124246) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107619411) (lf 8191237151226128269324) (lf 6107619411) (lf 6107619411)) (lf 3178773) (lf 6715425585324827770924))))) (node (node (node (node (node (lf 155653) (lf 9150395803058917769260) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 819290) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 7969930265536739541004) (lf 14430134467) (lf 14430134467)) (lf 3162391)) (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (node (lf 134152566751380) (lf 1130512367516958732) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832803997) (lf 8191102056431446442020) (lf 14832803997) (lf 14832803997)) (lf 3457357)) (node (node (lf 118757323341960) (lf 131953610063926) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935583414) (lf 1130514568285077542) (lf 105565935583414) (lf 105565935583414)) (lf 827433) (lf 819754091852234763)) (node (node (lf 2885984291) (lf 136352327729216) (lf 2885984291) (lf 2885984291)) (node (lf 663561) (lf 7969741112153366380552) (lf 663561) (lf 663561)) (lf 2040053) (lf 9150503880653881835548))) (node (node (node (lf 872488965) (lf 918828888695078956) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 128657893703776) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002018649834291348) (lf 7453376399873705295892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277089)) (node (node (lf 5570256915) (lf 9150639001836842729524) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220062870) (lf 1130491477466808342) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287299617) (lf 7453367402570055188518) (lf 53332287299617) (lf 53332287299617)) (lf 3342687)) (node (node (lf 102265051635858) (lf 117660227125306) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624713411) (lf 1130512370872401982) (lf 13624713411) (lf 13624713411)) (lf 16175177963) (lf 1080976068271767563)) (node (node (lf 88253503491431971867082756) (lf 9150621000632472748108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 7969903241739952013320) (lf 42336231399437) (lf 42336231399437)) (lf 16712122612) (lf 136349911810076))) (node (node (node (lf 13221666949) (lf 1080958476085919788) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (node (lf 9076770979996205891734) (lf 7674755344256643710998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309867)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1130512368456482842) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 8191264189316566958122) (lf 7181492323) (lf 7181492323)) (lf 3342703)) (node (node (lf 121506840682645) (lf 9150666026733141884986) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 1130525565817438282) (lf 55531042086981) (lf 55531042086981)) (lf 131957436268774) (lf 16643981323)) (node (node (lf 88858040197222780681601030) (lf 123159530176596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132620) (lf 8781316788803793485836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162371) (lf 837761896379007016))) (node (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1130511267736879112) (lf 12282405043) (lf 12282405043)) (node (lf 14564384981) (lf 8781559990880253329434) (lf 14564384981) (lf 14564384981)) (lf 3277119)) (node (node (lf 84023517546408279781031942) (lf 1053942375477100598) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124085) (lf 1130525562998865952) (lf 4094124085) (lf 4094124085)) (node (lf 1108016365720846534) (lf 8191327250706466537534) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539325)) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (node (lf 15503909063) (lf 7453151213295266594824) (lf 15503909063) (lf 15503909063)) (lf 2007219) (lf 6863008536317934354460)) (node (node (lf 2751782949) (lf 9150593984532266614870) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 7453232280287582666764) (lf 62128917192781) (lf 62128917192781)) (lf 3178765) (lf 123156577386536)))) (node (node (node (node (lf 286739) (lf 9150404810258172526636) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 15435874394) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 7231817312605183361044) (lf 46734814781461) (lf 46734814781461)) (lf 3293463)) (node (node (lf 385055) (lf 1008905279020679220) (lf 385055) (lf 385055)) (node (lf 4228309031) (lf 1130525561656688652) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 7969849213937586257956) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 32437673631771) (lf 8633941019886220738618) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819316918) (lf 1130534359494672422) (lf 12819316918) (lf 12819316918)) (lf 1925227) (lf 98962757812235)) (node (node (lf 12013838499) (lf 963882476483821644) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 7305766411889671651336) (lf 58829979623499) (lf 58829979623499)) (lf 7986798647) (lf 1035913683048022044))) (node (node (node (lf 1409392645) (lf 954857685714108460) (lf 1409392645) (lf 1409392645)) (node (lf 1351112876580175884) (lf 1080990361923141732) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 48934106488855) (lf 7010483406417541988374) (lf 48934106488855) (lf 48934106488855)) (lf 3227941)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (node (lf 8120623157) (lf 1130507970141470742) (lf 8120623157) (lf 8120623157)) (node (lf 123710025179297) (lf 7969903258232626429990) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 12483518610) (lf 1116994970223067194) (lf 12483518610) (lf 12483518610)) (node (lf 14161600707) (lf 1130514569895690302) (lf 14161600707) (lf 14161600707)) (lf 16175177901) (lf 6711623691)) (node (node (lf 99517145063587) (lf 9150666036628746534988) (lf 99517145063587) (lf 99517145063587)) (node (lf 1495237412451287052) (lf 5534689831825006821388) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1007723) (lf 8264952085320225423400))) (node (node (node (lf 188423) (lf 126455380754476) (lf 188423) (lf 188423)) (node (lf 16174653609) (lf 136355548954736) (lf 16174653609) (lf 16174653609)) (node (lf 53332287348821) (lf 7453223280784909303834) (lf 53332287348821) (lf 53332287348821)) (lf 3522861)) (node (node (lf 14295474325) (lf 9150503894947532996662) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 1130514567479771162) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 7305793463174249873470) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 990879889489084564) (lf 918839883811356736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 954875284410613892) (lf 1130534362313244752) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175194349) (lf 8264898035527627112476)) (node (node (lf 88859811120685952352403462) (lf 14227898452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827025) (lf 6272586616372495335436) (lf 1827025) (lf 1827025)) (lf 3227907) (lf 9150449844055423057960))) (node (node (node (lf 81000833945388945089052676) (lf 7527136372163099492404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 1130517864806744072) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 7231979448788838760480) (lf 15101272277) (lf 15101272277)) (lf 3408193)) (node (node (lf 10805764245) (lf 9150593966940080570422) (lf 10805764245) (lf 10805764245)) (node (lf 4362575917) (lf 1130507971080994852) (lf 4362575917) (lf 4362575917)) (node (lf 1108016365720617126) (lf 8191291225207982391364) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85768618082315)) (node (node (lf 53330676293661) (lf 8634085138372831739968) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294601) (lf 7010438362724686807048) (lf 4765294601) (lf 4765294601)) (lf 2023603) (lf 7084387479601361141788)) (node (node (lf 2751766537) (lf 8634112172065223917654) (lf 2751766537) (lf 2751766537)) (node (lf 16175079633) (lf 7674611223571009454092) (lf 16175079633) (lf 16175079633)) (lf 3293453) (lf 11275108392)))) (node (node (node (node (lf 1204357) (lf 9150422824656682041388) (lf 1204357) (lf 1204357)) (node (lf 102266125508770) (lf 16107044954) (lf 102266125508770) (lf 102266125508770)) (node (lf 12544308434414017740820) (lf 7453205263087864905748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244315)) (node (node (lf 5435957261) (lf 8634085131775761973300) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1130494775867523092) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312652513886238) (lf 8191264186018032074788) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3359067)) (node (node (lf 32437673615379) (lf 9150503897146556252218) (lf 32437673615379) (lf 32437673615379)) (node (lf 1441187619047702560) (lf 909820591069544490) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 13355992207350703931434) (lf 12214255627)) (node (node (lf 15235080355) (lf 1117004865827717196) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519691862294538) (lf 7305793433487435923464) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130743) (lf 1080949679992897564))) (node (node (node (lf 9463472261) (lf 9150548925446248644652) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 15704342628) (lf 11611185293) (lf 11611185293)) (node (lf 103367511432038939215151126) (lf 7010510428015306260502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 1220629) (lf 837769592960401462) (lf 1220629) (lf 1220629)) (node (lf 4362510377) (lf 1130517865746268182) (lf 4362510377) (lf 4362510377)) (node (lf 123709622460577) (lf 8191291208715307974694) (lf 123709622460577) (lf 123709622460577)) (lf 3359083)) (node (node (lf 15944730714125) (lf 123157785346106) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1130534361507938372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856929895) (lf 1053965465221333003)) (node (node (lf 99517145063557) (lf 8634040113371674230868) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 6272559594774731063308) (lf 114912724033677) (lf 114912724033677)) (lf 2056379) (lf 7084369471799921393704))) (node (node (node (lf 2751602697) (lf 131952938975276) (lf 2751602697) (lf 2751602697)) (node (lf 16107536552) (lf 1130480481410842632) (lf 16107536552) (lf 16107536552)) (node (lf 66526963769431) (lf 7453340374375221149722) (lf 66526963769431) (lf 66526963769431)) (lf 3211577)) (node (node (lf 99516339626117) (lf 954863183272247350) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 1130493677161185312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13134604253569890156580) (lf 8191237178713918963774) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075)) (node (node (lf 2214846491) (lf 8265096213702441074752) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366468) (lf 5460866824533992112136) (lf 116561924366468) (lf 116561924366468)) (lf 1007715) (lf 6641602571436743295004)) (node (node (lf 127005875298467) (lf 128657088397396) (lf 127005875298467) (lf 127005875298467)) (node (lf 1958091) (lf 6272613637970259607564) (lf 1958091) (lf 1958091)) (lf 3416479) (lf 9150503887250951602216))) (node (node (node (lf 112711552835717) (lf 8486367063997741006900) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 1130485979237498892) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 7969876233336327274528) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 14563942551) (lf 1080963973644058678) (lf 14563942551) (lf 14563942551)) (node (lf 4094009373) (lf 1130525563267301412) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 918828887084204043)) (node (node (lf 10625756967207516225552) (lf 1053947873035321408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 729159) (lf 6272586614173472079880) (lf 729159) (lf 729159)) (lf 1859795) (lf 102265050841116)) (node (node (lf 11342766245) (lf 128657222615126) (lf 11342766245) (lf 11342766245)) (node (lf 5839167571) (lf 7969849200743446724620) (lf 5839167571) (lf 5839167571)) (lf 3260687) (lf 128654135607336)))) (node (node (node (node (lf 1597587) (lf 864785693166534700) (lf 1597587) (lf 1597587)) (node (lf 128655344099490) (lf 8855473106447699329120) (lf 128655344099490) (lf 128655344099490)) (node (lf 9003002018649834406084) (lf 7231979442191768993812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522845)) (node (node (lf 1204243) (lf 12080414772) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 1130514567077117972) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843297) (lf 7231979452087373643814) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 85232590957989897477251082) (lf 116560715481146) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 1130517867088445482) (lf 4765294659) (lf 4765294659)) (lf 9224444023324234498218) (lf 12885426187)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 128656552321218) (lf 7453376393276635529224) (lf 128656552321218) (lf 128656552321218)) (lf 1117028512710705334) (lf 9150638988642703196188))) (node (node (node (lf 10000375941) (lf 1116987273641672748) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 9150639029324633423974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 7453340372176197894166) (lf 119311441649815) (lf 119311441649815)) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 7822284278442500816950) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271735988264) (lf 1130493676758532122) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1013431976446263456) (lf 7453367404769078444074) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539307)) (node (node (lf 88521223397525) (lf 9150620990736868098106) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 1130534361642156102) (lf 55531042021443) (lf 55531042021443)) (lf 132507192090855) (lf 819211)) (node (node (lf 774711505958748292) (lf 1117009263874228308) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886822541) (lf 7453151215494289850380) (lf 130305886822541) (lf 130305886822541)) (lf 2056429) (lf 9150404808059149271080))) (node (node (node (lf 106507) (lf 7822239241346715402292) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1130493675550572552) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 7453376403172240179226) (lf 8120901717) (lf 8120901717)) (lf 3359035)) (node (node (lf 7822230220957683957892) (lf 963870382527004726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078618) (lf 1130512368859136032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 7674755366246876266558) (lf 6912794663) (lf 6912794663)) (lf 3416479)) (node (node (lf 2080595991) (lf 963875879414054976) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 6272523563778688778248) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 111830139851395718072385586) (lf 9150359765465805717532)) (node (node (lf 126456052375714) (lf 117654455795798) (lf 126456052375714) (lf 126456052375714)) (node (lf 1071978771065159878) (lf 7453205258689818394636) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3211529) (lf 117659019165736))) (node (node (node (lf 112161729912964) (lf 9150503893848021368884) (lf 112161729912964) (lf 112161729912964)) (node (lf 3557072917) (lf 1130494775330652172) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 7969903254934091546656) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 14563844233) (lf 126456051843126) (lf 14563844233) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 1130512369261789222) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8121098341) (lf 94564711235595)) (node (node (lf 15101075617) (lf 9150639008433912496192) (lf 15101075617) (lf 15101075617)) (node (lf 5436383241) (lf 7453223270889304653832) (lf 5436383241) (lf 5436383241)) (lf 991349) (lf 105563585773596)) (node (node (lf 1400875) (lf 1053965465221333082) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 7453376395475658784780) (lf 6107586627) (lf 6107586627)) (lf 3195157) (lf 7084360466799689891884))))) (node (node (node (node (node (lf 286725) (lf 98967589650476) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1053968763756265562) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 7010438369321756573716) (lf 14430134419) (lf 14430134419)) (lf 3211543)) (node (node (lf 385041) (lf 963869282344288308) (lf 385041) (lf 385041)) (node (lf 1098977826827436180) (lf 909804098395127820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 7453250307880231714852) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 118757994446984) (lf 136351656640566) (lf 118757994446984) (lf 118757994446984)) (node (lf 105565935583414) (lf 1130517866820010022) (lf 105565935583414) (lf 105565935583414)) (lf 991345) (lf 864790088797028363)) (node (node (lf 2886000675) (lf 8855392030659290234956) (lf 2886000675) (lf 2886000675)) (node (lf 729097) (lf 7453250292487068925960) (lf 729097) (lf 729097)) (lf 2007253) (lf 112160655638556))) (node (node (node (lf 1409359877) (lf 8486421102795223040044) (lf 1409359877) (lf 1409359877)) (node (lf 33538124849165) (lf 9150666047623862812768) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 7674755343157132083220) (lf 1761367) (lf 1761367)) (lf 3293473)) (node (node (lf 10134659219) (lf 128654940913716) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1130494776001740822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 7969876236634862157862) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457)) (node (node (lf 10470252690) (lf 1008908577555562554) (lf 10470252690) (lf 10470252690)) (node (lf 14161584323) (lf 909831586185822270) (lf 14161584323) (lf 14161584323)) (lf 15906726093) (lf 963886874261880843)) (node (node (lf 88255274378863047984037892) (lf 126457528238156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 8191264170624869285896) (lf 44535388872717) (lf 44535388872717)) (lf 136905708437720) (lf 9150359772062875484200))) (node (node (node (lf 13221798021) (lf 1116987273641754668) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 9150666053121420951658) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 7010483408616565243930) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375405)) (node (node (lf 117110136283283) (lf 7896125297933001785398) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399003) (lf 909811794976522266) (lf 34638710399003) (lf 34638710399003)) (node (lf 6913024067) (lf 8781559999676346351658) (lf 6913024067) (lf 6913024067)) (lf 3457393)) (node (node (lf 121506840682637) (lf 131953878499386) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 1130534361910591562) (lf 117111747289283) (lf 117111747289283)) (lf 1974385) (lf 6715371533333206204444)) (node (node (lf 88859811084653856798556166) (lf 1053958868151599188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 7231799293808627335180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3187075) (lf 9150422822457658785832))) (node (node (node (lf 42333143932933) (lf 837768492777685044) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550840499) (lf 1130512367248523272) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 7453223284083444187168) (lf 136904298930391) (lf 136904298930391)) (lf 3309887)) (node (node (lf 12282159251) (lf 1116992771199811638) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 1130534359092019232) (lf 4094124077) (lf 4094124077)) (node (lf 1108016365720846502) (lf 7674737355146901635140) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 6375858207) (lf 1053947873035239488) (lf 6375858207) (lf 6375858207)) (node (lf 126458200121538) (lf 5682272789415183171592) (lf 126458200121538) (lf 126458200121538)) (lf 2056439) (lf 7084369465202851627036)) (node (node (lf 2751782921) (lf 123159664394326) (lf 2751782921) (lf 2751782921)) (node (lf 7584096337) (lf 7231889365801174908940) (lf 7584096337) (lf 7584096337)) (lf 3195149) (lf 1035920280117870632)))) (node (node (node (node (lf 548883) (lf 100067101294636) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 1117021358502264922) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933972254741) (lf 7453178241490100633620) (lf 48933972254741) (lf 48933972254741)) (lf 3326231)) (node (node (lf 9961448981879765155846) (lf 1053941275965472820) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 4228309015) (lf 1130534357749841932) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034719) (lf 8191210142822503530532) (lf 53332690034719) (lf 53332690034719)) (lf 3473749)) (node (node (lf 32437539397651) (lf 9150449853951027707962) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 855777395541000234) (lf 1581121) (lf 1581121)) (lf 61030076801099) (lf 12080021515)) (node (node (lf 15235063971) (lf 9150548943038434689100) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 7453340364479616499720) (lf 58829979607107) (lf 58829979607107)) (lf 7986667575) (lf 1053928081825939484))) (node (node (node (lf 2483134469) (lf 9150539918246993887276) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 1117019159478976612) (lf 11611234469) (lf 11611234469)) (node (lf 52232641470487) (lf 7453205264187376533526) (lf 52232641470487) (lf 52232641470487)) (lf 3309861)) (node (node (lf 12013723795) (lf 7084387493895012302902) (lf 12013723795) (lf 12013723795)) (node (lf 4362526761) (lf 1130512368188047382) (lf 4362526761) (lf 4362526761)) (node (lf 123709890961617) (lf 8191264187117543702566) (lf 123709890961617) (lf 123709890961617)) (lf 3424613)) (node (node (lf 1286173) (lf 12482986042) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 1130517868430622782) (lf 15235342531) (lf 15235342531)) (lf 15906480301) (lf 128649974726663)) (node (node (lf 99517413499043) (lf 136353133035596) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920055308) (lf 5903624713299868942348) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1007707) (lf 9150395800859894513704))) (node (node (node (lf 319495) (lf 9150638997438796218412) (lf 319495) (lf 319495)) (node (lf 16174817453) (lf 137999045009434) (lf 16174817453) (lf 16174817453)) (node (lf 5973401685) (lf 7453232287984164061210) (lf 5973401685) (lf 5973401685)) (lf 3424565)) (node (node (lf 12147925125) (lf 112162400469046) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 1130517866014703642) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442819) (lf 7453367415764194721854) (lf 15772442819) (lf 15772442819)) (lf 3539315)) (node (node (lf 990879889489084556) (lf 9150503900445091135552) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112163408068740) (lf 1130525566756962392) (lf 112163408068740) (lf 112163408068740)) (lf 16175194321) (lf 8633832917002489233436)) (node (node (lf 100616656707747) (lf 9150621005030519259220) (lf 100616656707747) (lf 100616656707747)) (node (lf 1958097) (lf 7010456379322219577356) (lf 1958097) (lf 1958097)) (lf 3285391) (lf 105564391079976))) (node (node (node (lf 81000834017446539126980612) (lf 7822284277342989189172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1130525561388253192) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 7453340377673756033056) (lf 16711885013) (lf 16711885013)) (lf 3506497)) (node (node (lf 10134659209) (lf 123157516910646) (lf 10134659209) (lf 10134659209)) (node (lf 4362575901) (lf 1130512369127571492) (lf 4362575901) (lf 4362575901)) (node (lf 9076870067985174806694) (lf 8191327254005001420868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 819747494782369803)) (node (node (lf 10625612834976808796176) (lf 9150593972437638709312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973352519) (lf 7453160220494521352200) (lf 5973352519) (lf 5973352519)) (lf 2056419) (lf 837755298638151708)) (node (node (lf 335909) (lf 9150621006130030886998) (lf 335909) (lf 335909)) (node (lf 132506252353741) (lf 8191120057635816423436) (lf 132506252353741) (lf 132506252353741)) (lf 3162383) (lf 9150620980841263448104)))) (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (node (lf 128654404575394) (lf 16643981402) (lf 128654404575394) (lf 128654404575394)) (node (lf 12544308436063486509076) (lf 7453223277486374420500) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3277083)) (node (node (lf 2214731785) (lf 9150593965840568942644) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 1130496974890811412) (lf 105015642841239) (lf 105015642841239)) (node (lf 1576312102422495262) (lf 7969930278730879074340) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3391835)) (node (node (lf 50031738740763) (lf 112162668904506) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575585) (lf 1103492970789290026) (lf 12953575585) (lf 12953575585)) (lf 131407546245291) (lf 954865381221548043)) (node (node (lf 12013887651) (lf 13690945612) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 7453367386077380771848) (lf 13758980291) (lf 13758980291)) (lf 16577781975) (lf 10469802012))) (node (node (node (lf 10000343173) (lf 117659287601196) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 1117024657037197412) (lf 15906218149) (lf 15906218149)) (node (lf 103367511405016791359471638) (lf 7453232285785140805654) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260711)) (node (node (lf 46732801122323) (lf 8486340043499488362550) (lf 46732801122323) (lf 46732801122323)) (node (lf 8120705077) (lf 1130525562327777302) (lf 8120705077) (lf 8120705077)) (node (lf 1013431976714764496) (lf 7231979454286396899370) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3441003)) (node (node (lf 18143888187405) (lf 1116994970223149114) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1130514570432561222) (lf 1613893) (lf 1613893)) (lf 13503521126143666995246) (lf 15033171979)) (node (node (lf 99517413499013) (lf 9150548947436481200212) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301325) (lf 7010429357724455305228) (lf 121510062301325) (lf 121510062301325)) (lf 1007677) (lf 7527091329569755938856))) (node (node (node (lf 9740061023700435124228) (lf 136350985551916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107700396) (lf 1130485978969063432) (lf 16107700396) (lf 16107700396)) (node (lf 8120901719) (lf 7969849208440028119066) (lf 8120901719) (lf 8120901719)) (lf 3227961)) (node (node (lf 117108525670533) (lf 9150539923744552026166) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178115550791936065562) (lf 1130494776672829472) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 7453376422963449479230) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 2214846487) (lf 954868680830386240) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 5534653800828964536328) (lf 1630279) (lf 1630279)) (lf 1007699) (lf 6862963500321660567580)) (node (node (lf 100066833784994) (lf 9150666041026793046100) (lf 100066833784994) (lf 100066833784994)) (node (lf 1827015) (lf 7010483400919983849484) (lf 1827015) (lf 1827015)) (lf 3482023) (lf 954855486019764264))) (node (node (node (lf 112711552966797) (lf 8633941016587685855284) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1130488178260787212) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002698) (lf 8191237162221244547104) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227975)) (node (node (lf 14563860617) (lf 1116992771199893558) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 1130534359360454692) (lf 1564735) (lf 1564735)) (lf 925799) (lf 954857684640038923)) (node (node (lf 12953329821) (lf 1116998268758032448) (lf 12953329821) (lf 12953329821)) (node (lf 5973270537) (lf 7453178234893030866952) (lf 5973270537) (lf 5973270537)) (lf 1859763) (lf 864776897073512476)) (node (node (lf 11342766217) (lf 9150666042126304673878) (lf 11342766217) (lf 11342766217)) (node (lf 6107603027) (lf 8191210129628363997196) (lf 6107603027) (lf 6107603027)) (lf 3293455) (lf 9150666016837537234984)))) (node (node (node (node (lf 1597603) (lf 8633941012189639344172) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 9150621011627589025888) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 7453340371076686266388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178785)) (node (node (lf 1543675923) (lf 8855473082258443518004) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 1130517865612050452) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018385) (lf 7453340380972290916390) (lf 53332690018385) (lf 53332690018385)) (lf 3539291)) (node (node (lf 85232590957988797898440714) (lf 8265105217603160948794) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5033730115) (lf 1130522265135022122) (lf 5033730115) (lf 5033730115)) (lf 9224444023324234301610) (lf 963882476215304203)) (node (node (lf 29140078370853) (lf 1080976068271964236) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 7674737322161552801800) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 128653330300956))) (node (node (node (lf 11074117765) (lf 11543461932) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 128658296356966) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 7969849206241004863510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195179)) (node (node (lf 10182981059645083369476) (lf 864791190724673590) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405189058061565992) (lf 1130494776270176282) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1013430876934635680) (lf 7453376411968333201450) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211631)) (node (node (lf 88521223397517) (lf 126456320278586) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704884293) (lf 1103496271471706186) (lf 5704884293) (lf 5704884293)) (lf 16175194347) (lf 15435874315)) (node (node (lf 810740302977712260) (lf 14227816532) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854109071898132676) (lf 7674512144379207122956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056413) (lf 100066832859176))) (node (node (node (lf 221195) (lf 819754094268170292) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1130494775062216712) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 7674755346455666966554) (lf 8120967257) (lf 8120967257)) (lf 3522875)) (node (node (lf 10256632915856606773254) (lf 117659958689846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126004372998013082) (lf 1103492970118201376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 61029808136231) (lf 7969903271426765963326) (lf 61029808136231) (lf 61029808136231)) (lf 3441021)) (node (node (lf 4228112411) (lf 963875880085143616) (lf 4228112411) (lf 4228112411)) (node (lf 14430036163) (lf 7231754255613330292744) (lf 14430036163) (lf 14430036163)) (lf 2023669) (lf 7084360458003596869660)) (node (node (lf 1384489) (lf 1053959967663145046) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 7674566187574735667212) (lf 1712209) (lf 1712209)) (lf 3227913) (lf 1008898681950912552))) (node (node (node (lf 112161730035853) (lf 112162266251316) (lf 112161730035853) (lf 112161730035853)) (node (lf 93091568025196665124454420) (lf 1130496974353940492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305037) (lf 8191264183819008819232) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 14563942537) (lf 8855491097756464660534) (lf 14563942537) (lf 14563942537)) (node (lf 11732417495893667069982) (lf 909818392046288934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 925797) (lf 1053936877918584843)) (node (node (lf 123158188531868) (lf 128655746220096) (lf 123158188531868) (lf 123158188531868)) (node (lf 729157) (lf 7305658325498614562824) (lf 729157) (lf 729157)) (lf 958565) (lf 8265060165114212745244)) (node (node (lf 32438747504683) (lf 15033172058) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430150867) (lf 7674737324360576057356) (lf 14430150867) (lf 14430150867)) (lf 3227925) (lf 7527082324569524437036))))))
set_option maxRecDepth 524288 in
private def p24492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38360e182a08cb716d456181f914b2196c1844e0b83ea0a8a704c22303f22bb2703c5b501520504095465b80960c3c18b8abb012e0af432d86590d461b042f1863700ae35ac0148abf03ea2af2702c17702a5380e16985d98bb21972700c5ab0b7537fe56085111599344e6898a589bfb16cc428883f106e20ac218838d166d37ee13e81a49bf30dcc58e4df78152356a539cdf71bf229cc0988a769bf304dc0998a909bef2a4c55d813514f137d657081571565376e6ed8aa302aa2a926f9cad902aa055c56081c3155137c606f80a3013e2a426f7c2071b23023c6c8863e8c7b1b5431e4ded96360f445894deb830e137c0e64de9809e35ac0e584df1625379e0478d5d1ad5379636886349bc7037c5544de18c46177e36885de81cb01340478d6701c9377e373865c9bbb0a4447d4ddb82ae057455d4dd98b66240a6ebcb0509be2cda2f3c6d70bcd37561b98b069a1315742dd8d090d95374e59c83d716951b7e36f85ba9ba300fc03c4dcf9b26370a6e6c061009e061c6dd82070c66372e36b863e9b9303cc5354d5d9aba18d26e3c04f1b7537162f786d50bc9370e01a80789b2716fc0798d929b8316fc01a803702a136fe58e836f01ee2c7a6dec04f00a22bf26ddc187038d36e6190843106b936de00d821c9b67015c00280de9b57028c5a84da582ee36226c5cd67011d2d465a8808e9adb1b443044d678c12357636885f296a317d469480de8cf319e45688165154519e60ae8161156d173e02f80611581172e0a18d628b8f013413e82bd01be194c20dc6d50c090ec602b831f811e359c2ed40338d82185a000c5b5061a36ac6b98d7115ce35b46d28af705160a6455c804d1aba037c30285c70bb600040fb8a710052025c02b40019b16087c0008da515ee08c459181851ae636ac1458299157201346b88ae71ada357406f86050b8e18a41d886070b961724030841b169a00cc18f802900b629c218fc5b300260c6c1ce8b47063e0d3c59a43b1804600f40d2827d154100ce0c28061076a0ec459a8b4700660c7c009441b8b6a106c1878308883735cc6b88ae71ada0a6455c828b009a357406f86050b8e187c04d8db715a600046d28db3166a010430585cf0cf215cc2b0828302ea05bc24e84a5094604bc0988b5116a62a8420d849b07ae0f4c06e8427167a2d1c00d832103b2135c1ae4db78b6a3624184812f1b6b0c3c0b74db39b1a0df45384dab9b4a2bdc00081df03da36345384d739b4a2bdc58681e11ae6369457b8b0d0306013c0008d8b0b6a08c45918061047e36ac186828b1b6335a40e24daf8da236b62f9808e9b57362c0008d7115ce025c5388da9806a16d41848da78496016a6d2c001046a362a6bec1df03ae0a2c06f46319afa18c26d1c0ef154136860ae80de9b3f04fc6c44d9d8daa18c2000cd8b1ae22b9c547821f0b6a0c34184828b061e000409781331b122b4a000c0931ada01740b7861f0c42171c2e586050bce01ac0008005005a009406f8aa114e203bc55c4d9b8dae184a6cac62102dd362e6b88d8a9b231b5c2f84d8b95ce362c6bc8b231b0e364414c8b0d047e013c5738d6d00c236546ccc5b50612365e187816f011e359c30f4d959b222b9c2df8093012e2a3c5388035038601e46c9c0ef029936466c3828b15ce35b42da85730ace2ae402682a306120c3c6ae80df0c0a171c30f8d8b02de024c04b8a8f14e2363e0fb8d8d806a016a6c5c12f1b1235945694d898b6a04a26c3c5b5061936162e385db00ad360e30586c10c6d360606f80571aff18146bec6d50bb517f636b85fc9af716d41844d798b6a16cc10c4d7781362d326aec09d014635726bac04d01bd174e2e986389ad318e404785d30bed070e2da8d68837706ec00b81c29ae735b45738d718b6a35be18b83089adb16d40aa815715a635a455c4d6b830e07126b4c0ad0259359e36a85ee9acb04bc098813315422a3c6b1c03d00f1358659e83d1168d1b1e0c481d68baf175c3634d5f8076016a6aecad31ab716d40964d598b0e118c2d34195832606542bd4d5788de35026aac0e90545354e0658d4d8b1235322ecc5d91aa31b642dd4d4f8db6129a6a6c2650509352e2ca8d409a9312a436dc6a90bab175436d85ba831b0634010466b8bb219aa6a3c0cb0b0a099c1424d238b0e0ffc2328485019a107a327c5bb1a46193a6a2c58704ce034c1424d438b2611ac6a0c5850b4d1b36366855c8d1b1b4c3464d3f8b0a16442d24d3d8d161a5637386949a77157434c86d30d9934e634586938dce1a4a69bc5b505ba0b7c13982169a6b1b4c3274d338b02113c1fa84109a630b84697c18b042d34b62c482829a5734ac5d58371174134ae1c18375173d0b862da82e09a531b043054d2784ce0a0a692c5bb0d5e348e36986de831b06340c7857a9a430f6c2a94d1f8156102268ec47f0789346e2b485750885346629785c28b5316142d44d178b6616d44a14d1583f2016a223c0c1035e0082220c4470ad61102259c4b30b85344e535847514dd344624385c29a1f16bc1c68d0d88ee342e2dd86951a131b9c36c4d0783220852682c5af1a0708a42dd86490d921b82680c47f0b8533fe2bc856b03a60a8a67ec5af071a11ea2b1c56b0ac611c42d34cfb8166049a67cc4010806008267bc5b104c60be417182d099eb16bc24683fb08ed33ce1f183e71335) (q (ReplayFast.packedGroup 6 0xf4473f816100be012c5918af91622091c73b8daf0c6a091c2da830d0516079c6f44df987ba39dc7428d171cd60f246fc4e778122026473b83c91c762a2a742ce7f05ee395c2d983dd07a2058402f804b0b6a023c2f786d50bca3a1410c821d043e007c1ce83c9073e3a2e71d8e8b1d2b00940374e8b95160dcc5424e859cd60dcc73b4d85851a0c02361c0971d090f7673f8475168e361458d824307ba058402f804b0ade159c2d985b507961b0c047809715c235c459682cd12863a541e58b370b6a38a426c893e8d8739fc23a8b471b0a2c6c12183dd02c2012c2da85f30da2182431a86c31d162cb2361c5f70d461b0c5a38243059a0f2c59b8b471d2e151c26c85389d2f16cc2da89430ade159c74ac9470a6a3a4e272893e9d232d1c2b785670b6a3a426c2c4751b0a024471d8a889d2313bc6eb893e9d1f2d042df85b5097624d457043dd88ea2d0404c8e7f168e058402f804b0b6a0f741ab8d851636090c04785f30da2182431a8e8f1cda3a2e186828b1d223a2c5824e918096079c6b54e8f88ea2d1c5a085bd059a154c2da8549128d3a361468b049b0b39fc23a8b4702c2017c02585b30b6a345c10e8b050316091c578808f03c600a46c24e7f879e39fc5a583d906e62cea745c2991c6239c2744c373165d3a1e6b88ae49d0b35c45704e83879e2d2a740c18703ce36c273fc4751cfe0f541ec8b369cff0f3c23a83d51cfb0dcc5a04e7b96a610c455c4e678ae2159c1ab84491ccd39e61e48b4c9cb32cc459784751cb139de5908b1d08ea0f2458d45d1809600a40c285d1041939467288b2c9ceb16d4739c2cd125d10be16685b30b6a10ba738cab708ea2aca737cb5308ea3582734c6d10b9910ce2198e689cdb2c9459883d108ea2cb2735cded08ea2c82734cb1104862cca733caa91642399621889e29cc710c40704e6181f62d2272fcad902622a5a6fccd171bf124d625189349c87386c287cdff15a50e56288839488670904721442f8a22250a008c241059a003c0088121071e0832165c0a308ea143c0908497059610cc2178d089cbb10c40724e5b8bde023a72cc3c9165936166c285ee83e307c409984a30e99395e72b824704922bea72bcb0d048a2cca72acb1b08ea2832729c373164935a66b481c69ca314445084e4f8c6a1b4433182fe9c9b1b443048e309c9716d447482f9125d392602581e30052015a723c2cd05f92bde5918e3715ed247e2518431123d391671d8a7c9c8709245914db3851e2c426c0c04b1b661a8c31c81c5001a001c6c04db38096178c3068db2839735740e54e418d82199256acad91c6e2b5271fc30f043e094a71ec0a302ba01841668295023238c46b686148c8b1a8c3224e37831638da30cc15f00be186233dc6690cf538ee2d985b50462086230cc2fd0232199c35186189b8b37140474e398142027c55f81c3154d37c62da8df101be02740954e378b6616d4117821a9bc337840b74e358ade159c16a4e338bbe17a2718c0a301bd38be16682049c5b0fec24684789c5701841024e298a8215bc2b385bd09ca0f2c2a94e278b7a16cc2da8e25843a08f268bc5b30b6a345a711c1c31bee040270fc04b012e055c0b780df152335b4311465b8d82190a2d3c5a71522196c0ef8e1f1c4300dc02d4e1f9c36296270ec42709362b4270dc1f30cb538661b98ac49c03191435185ec8f3b08d412945a78b7e02d432d88ff1c020ad415c85a70f3a053413e8abd0b66385470bca730f3d385611a8dd08f3b15cc2b380f51ae20a822d3c0b50b7e15842b385b30ae2107c2d389d312fa02e43ce8e1182ee0532700c0b50ae615841428e009c1f05f425f4e018b66229a68bc1910439174632280130d461742527c5670ae2112407a843e91ff23fc6ec46978dba1a5a47fc65b0b6623fc1598a4a91ff16cc508865b0ac215cc2b385b50556169c453846b08e20a144fa849b144a0304065848d02562b423facd6d0c811b662fb808e8cd72b0c0e18aac8cb716cc3fa82d385a6196c2d985b510a2092c184465b9a2e15cc2b385b30cb62b0c36c824d049619ac524829f03a628fc2788a3491e7074c14f46d98b662142335c5b31bb20be44bf465d8cd6197232dc1c30b6a196c2d986d9049a214236cc5b312fe15cc2b382a11a2e16cc36c82f912051b662b98567054215842d98aad0db21694479890109fa23fa36cc5610ae6159c2d9829105520ac457d81f50506385a16ac4e707b213aa169cd170ac215cc169865d0dce191c16a86d91bee0a142da81291bee0b9c2df8d7102a601942d988a7146a068c11646d985a6197437386d905ce293c70042d59c22383c16a8ac29c23383c1458e110386361c5568e1b1c2a386270dc28b1b0e070c1488aac9c330a2c6c38afb1c3207d45764e199ab615cc2b0819d05060a2c6c385670b6602a454c827d10ee0ac470bc5a5114938561458d87043e16cc2da829106322bec0fa8d9f04322bb45418223162138461458e0f0b6a0c3456142d39c1e0b4a16ac1c305a9383e7078e150b66240c70882f70ae6159c0fa829e9c2b383c70881f51c270a3455f4e118ae616cc55e8d2d114e068c51a4e0f85ee16cc70782f912fe16d432d4e0f83860bdc16a465b863205dc09442d58ae6159c2d982a112050b4e17385610ae616ac2d982d305aa098c13081ff114e0a141418df70cb5) (ReplayFast.packedGroup 6 0x8640a7824b0e95072e0e5808e8fbf0d6c6b883db079e16fc25d83d90b6a0c2408885b306e62cec57e8add0946079c49389fd0fbe092c10c883904022c4a6dac16102aa2b925a4c23f1ad52cd656c8a7b894605d21adc38506b62cbc57d81110ade159c1e583cf1d2a2c921adc38506b604442b78567079a0f5c1ed8a7b1cfa3a4c583435b82be0e14088805f009616d459a8e57011e17bc36a85db06b62bbc1e58b07125e0b3458e8e371c922bca1adc15f00be012c04785f50d821a84088856f0ace0d5c2778b491616125c1ad8a0c9693044472f815f00be012c04781110b6a39cc6da4b3582be0e14088805f00960f541e783d916822d2c5838b390642091404785f10be61b5c36886130cee13746dc835d156a0ddc2138b351691358636b867c966b03d40b940118be21b5c31f861302be017c6b08db5002217c436b867d0c26057c088805f1ac236d41c882cd073e0e841d1811d166a2a3c097804100f52bbe088856f0ace16cc2da8afd167a13bc4978a11141a0b3429a8b13142a38dc10c824d15de078c3f14e459c8a2be274acb331d2713bc72fc4df141907c65418e3b162105ce2b9856702e60a7c075417382be017c2d985b500360274053821d0242046c1668e5e822305cc0f88111012e02647438d711d170f345714e87879a2cba742c10b0b6a05546ed8adb05320c32740c469097d37a61e68d71165d04462da81f102e60f5c7408b25061a0a2c1ed8b3300be012c6b88add02aa044468b829916263a14557411182e60f5c74081f1164a35c456e81550b6a0c3414583db16660f4c02f804b15fa091c0f38111011e35746f44e818b6a07c40b983cd06e62cbc186828b07b62ccc02f804b1ae22b8c0aa8e811a2e0a6458e8ab51d0b090c6d54e8186e605cc1e681f1165e35c4571815507b62ccc1e9805f00962c1c12384df03ce04446b48187163907c60b981f1013239fe1bc8e7d879a0f5c59c467996822d3428886789cef0f34719ca8b1c762c726eacb231c762a3a33cc3570ade159c2d985b50cf22c1a0f8c17307a607c245dc295117507c60f881731baa38cc21783d7166d38ce6ea8df902e536160af805f1b0937e61eb83db167937560f88dd5085e05cc1e68e7c9bab05cc1b98a7b879a0f6c5a641f182e60f4c0f842499c6601ba0f8c17303e2345c72c8d171bf107c66ea824902be05cc73b811180be012c04781730b6616d471b8e3b0432087410f818102220f5c59b85f10dae17242f786d50bca017c0258aef150a00a40f8411180be012c04785f10dae17242f786d50bca29ec0148e79160a29f419081109cf3012c26f81e31ad129ee2f886d70b9217bc36a85e500be012c5788a7b06420094088c11100d539de6fc8e5987ae2c4a6fcc373079a2c726eac17307b637541eb8b3c9bab0dcc1e68b4c9b6b17bc36a85db1646345c5868e4915ed3616051829501c90f767188ab68603087c0de417382e60c041e88b3b06e60f245a543019cfe05cc5a98b450602025c0488ae5151a35c45988e3b07b924d65858b530ade159c2d985b5167619e6277866589be24ea180ce7f02e62d4c5a2805f0216012c2da8301166219945908243126a2c2c186828b053219e46d58e70926b39fc0b98b530cca2c84121805f009616d46b8830d15ca0a2c0aa8e808ccb017c02585b30b6a345c585821d061a091c0c0818b05162bd40f181c50c721a8c2fb808f02aa3a1a180ce7f02e62d4c1808d1707bb10bc590438b841a003408c43019cfe05cc5a9805f02be012c124808f0be21b5c31f8b0b06022c8428882cd030e0832180c1731cfe2d4c02f815f0096092404785f10dae17242f786d50bca05cc02f804b0b6616d471d8219043a2a3410f8181004a07c674a806b07160446088801282e739fc1ee81f10cca361473f805f02c207c41ee83010cca2ccc121804b011e17cc36886090b6a0f240b98935165e0c3414582991b5f38c455a493587920f442df85b5126905ce1e4805f02c2090c025808f0bde1b5430f85b5022605cc59783091b6a24920b9c04b011e17bc36a861f07a205ca332c2cd0b660f442de85b5079219944a18daf0a6a154c4a34daf8ade159c2da8e928ccb0f241e88b3d06e62d32180c3dd060219946c2c09701323964492c3c91ae22b8a332ce7f00be05840f883011666090c025808f0be61b4431a83dd07a216fc2da83c90cca249449ac373164a35c456e84bb1269249602f81610486012c0478113124919963328b38924b17bc36a861f02e70dcc59281731ae2128c56e46658486012c2da8b07165e061c26f830d051607320b9c5b5164a0c246b8830f02e62b72180ce7f0ace0f741e8856f09de07c40b0805f0b6a0b341208925127e0f2418080991d090c06025808f0bea1b0433283010b6a159c1e8856f09de24fc1e48d8509be37526c2c28d15f9249649280991cf1249658682410096023c2fa86c10cca36120f8c3dd07a2159c2da85711bf207c468b8e6b16220c34184828b05320c3c6b88aa908922b6405184311c3e044c49241f19b5e39fc6fc8b3307ba042c2df85b30b6a39dc10c821d03160f247458e57048e0c245748b07049638ec6b88a7d0976053c0f88ad69d1716cc2da821d003e0e741cf83c90432087c1e8816100be012c04785ef0daa17947454e85960e137c59c4b3380022cca6d7cdf907ba))) (q (ReplayFast.packedGroup 6 0x17cc36a86d10bb6182456a48df8862237a256cdb715710e3e256844482cf386456741118022386c1c78167166604442888b2d07a22c941e48e888223059c08845ab8022390a0b3c0111c360e140b38d17151e16ac52885111b5e2cdc1e58b40951f0e3c68b8a8f038616d4096801b1afa15bc2b3835709c9378e5548e1f15b12a3e0088e1b159e2b4c1e48dfe82cf00441c28e7f00aa0e3c70d85b30b6a395c54785ab1ace070c096801b013a0874528851102ce36be1e883c91671059e0b3867707962cda6b3cacf07962b12547c567071e15bc1ab84ef070a00442b88a8f07922d345678b071696137c0e18ab5089210c44f84a8f802201541c78e571c3615cc2b385b30b6a359c0e1812d054e006c04e821d02ce025c0488867151e14445708d9f1511219e2b3856f06ae13bc54d88669acf004470d85b30b6a2b4c55f8acd1bfe018c71b8e3b043a2af453b8181012239e20b3c0111c36012c0b38061011e17cc36886091ace14445828daf1565359e0258ab91b5e2c320b3c04b02ce2be45548063052a023c6b38de29b6f14445544daf852a037a547cae71b3e2a3a54dcb2309be2be2433caf9155219fe14a88fc871f0f3c33f838f079e00442b3857107b60f644338373159e0f740e18daf1569219e00883db00aa0f641e78677009616d44338ac500c209040e1812d011e2abc04e85ef0be61b5436885db0c12037c54d829515f936be2248e649afb15cc2b382a103b92bbe1228af8871f0f3c1c7867f965e0f64729438f879e0e3c33bc011012e024404c8ae31516367c567438f80220f6c02a83d90cfe090403083cf009616d404785ef0be61b5436885db0c120e3c54d8373159e0f740e1812d0cee2ad254dc011009616d456281c3025a2abc00d809d01522a6c0138ad59afa015a33bc09d1cc50e3e33f8061048200441ed80550096023c2f886d70b920f641ea83cf071e0dcc583867716810e3e03080111c36012c2da8ac515fa2cdc0968187071e02740548013004e2a6a527c2951cb919fe1e7867f1a2e2c741ec837310cd044600885b30b6a2b0c0888b108cff293c00883d507b60f6433f886702ce01541228676949f024404c8e328cef018c008804b011e17cc368867706e62b3c1ee84dd038636e455a4867802216cc2da8ac502222c4a33fc0110b6616d455f811115f1059e00885b30b6a2b3458d81119b6e04b202ac16302ce2adc0e18ad08023015400880990122025c04280870222017c02585b51ae224941868ae315c229e41458e3b15b20f2c1e78add00020e5433f86d10c1218d456a8ad7053238c45524055949e044400880910132015443385b315de2ccc1e48e50963f2bec599856f0ace16cc2778b2515e7137c5034aef822239d4527c1110022024404c8867012e39dc0f88aef1a2e2b641e58b351cce2c8452780f513c610a458f4aef8022024472280551baa0444008809101320154433856f0ace0f2c2778e5f15dd219e2da8b2f1ce638ca02ac3cf002202640488097022215842b985670b6a2cbc5718e33059a36bc02a87c103ea2bcc14185a510ce24b413e85a31cc22a7a02ac055002136be59785730ace16d4583829f051a22ca53dce4b12d50d6e1668295116500461ad801114f6057c7428d711bd239f253dc01106b6345c2da83791bda0c34145829900be012c52885ab0486023c2f986d10c1236bc1e58a7a9b5f012c6d74ded86f200441ad8d1702222cd65288e7514fb2cbc1e58b248b5716ac5a683cb1679294658e83cb162516ae1e783d916710f761ed8e8280230d6c68b805f009616d400882f71ae20c241868e85061e0a2c14c837314a200042d584950486023c2f986d10c120f741eb8a7b9c622aba1eec04b07b916ae02f804b14f6090c04785ef0be61b54368861f0c1238c42d54a7b80962cd45548e4d0c45294602583db07b22cec5578add094638c45488174872b0c841ca45ab94f62a92165c5b5125d00461b9801102be39f41eb8b2480230dcc1ad8d171d1604442d9801116222c9459983d11ca100461ad8d171d1610cc02f804b011e17d436086a10be21b5c3098373022216d400882cb1ce6125672c8b208597345c02f85ab0b6616d44978a11092a0b3416384a3093e37b452882cb15b229f458f4e8b86b6345c08885b507b20dcc5928e73162539f60af8161166129f607a8aa890730f7c2df8169094612ec4ff47df95b6090456c435b86b635c473e87df02aa3a2c6da47df9cfa0d6c3ef800100be20e453e8b0707962bf253ec5b5061a0a2c74b48399cfa0d6c3ef80010b6a0c246b88111021616fc2d98839160e2b5c1e48b0506423a4c1218af91c6e38ec10c8ae914fa053c12581ed02661d2a41cc7df06b620e40004e7d86b635c41b98e7d02aa36d41eb8adc9cfb0dcc1ef835b0fbe00046b881110b7e3a6457e8ad707ae39f274cc5b5061a0a2c02f8e978096091c74ac08f0bde17cc36a86d10bb618d40f38057000e071256ac5b5061a0a2c6b8804b03ce07146b5818315a93a4e1ad8d7115ae1f7c000811100be012c0478d990be204cc36b8a7d0cfa38ec1ca8af89cfb12ec58584a313fd20e61ad85b5061a0a2c02f804b048e137c0f381ca8fbf0d6c2da830d05160c246b8811100be042c02585bf0b660f6c1e783d91b6a1f7c5838ae31672079c26e81cb047e38cc58e80650266) (q (ReplayFast.packedGroup 6 0x39f2045c5730ace022c1538111040a0b2c1ad842d165a2bec5998aad0a220a4433246798022298c1ab85b31cda016c01b80351b8229cc3c7466586ae16cc47283d71cd910b62b98567054e16d4166842d160a22ec559442d8ae6159c1538357085a1806146850e8b4f11d47388295161510b616685b30b6a22cc45c84750a2237e45a9435b859604442b9856701160a9c2b785b309de0d6c5968afb164a2ccc55684df0a2237721adc567022215bc27782cb040a15cc04582a70b6a0b341ad8b0515662d1c6eb8295116d0d6e1658111040a15cc2b3808b054e0b341ad85670ade13bc216850f851e2a9a216c5b30b6a0a545578ab9095a19921adc5670ade13bc2d985b5117222dc2888b0d09ba2cf2165c111040a15cc2b3808b054e2c4457c8aa9052a0b2c1ab83d706b50f76575818303890d6e73588e8859715bc2b38b1309de2a6c47e41118ae6159c04582a702222b0c1ec8abf15460a542b3857107b62b1422488df15a10446045811107b215cc2b382a702e6173c2b883db08920d6c1658b2d15f62c945988aad086211d414888da859715c42b383db08920f3c2da82cd07ba0b2c738842d160a2cdc5a28295086222c2216c5710ace11242da8e7108ea2c2c59d8295116210b407f8b4e87bb36f41658e7107ba028c5828b37168a19dc52743dd88ea39c45858ae507ba028c14a809b16a10d6e2b98567054e00442da8a5f14ae298c689835a822315cc2b382a716222c6c57c8aa9052a0f6455485670ae20f6c5898449164210c423a88da8117044404582048493128c4fe42058a1e169a045c11101160924079808b022205cc2e7860107ae0f346de8205165a2c1459b8677168e023c2f986d10c6a3a346f542058ace04442b785cf0116092430083d709de0f3424581730b6616d41028afb164a2ccc26f8511163e24ec0898d930f31081616682050cf2374a102c2cd1b7a10bc5868ae7030e026c04785f10dae184c31f8205043e359408c80a11b451806300835707961a845968b45059a3a3a350c5bf09761a84598842f16a51a862d98475166a39d456d8b33094614444fe46018c022cb41668e908c0318045988b53059a144449a460188ea39d458f851116650926008856f0ace16cc2da8a5f14c629ac53882cd0a2224ac68983d709de199453341118222004412480f314b109261ed81110022180412480f314dd18060088dc88493044404580f308ea00442da8e7314c504461e7817302222b3c1248aba82230f3c045817307b6044424b86770c022b9404d83dc8cef2d0404d8ae08c030b3423a82ca8bdf03dc21f4497965e026c56d44958022296c04d8a6c8117004453080f30bde2b042e78ad916362be402781730ade159c045808f01362c7452883cd07962a6c59084ef1ca9022e0088a6101162c8424a83cd1b7d022e2fa86c10d4217c436b8613162211d404584968bdf004453080f3079e2c740b98ad90493026c088417382e6090411f8afa82e72bbc588411187b236f41ed83cf0b9e023c0888319049205cc7098ac282e70f646de808f0be61b4431a83db02e6077c2d58afb164a13746dd45ab851629ec7468475051a2c2a0b9c3d91b7a023c2f886d70c7e184c1ed83cf04a6087c0b982cd165e0dc4592424987b236f404785f30da218d42d58abf04922b122d5c3d91b7a023c2f986d10c6a17c436b863f0c260f6c2b98567053e16ac0ef8d6b15f62c14585847514f516ae1ec8dbd07b6094c10f8173059a2bec5928249830e13740e64173840a00340c38121160a11d458541679c6a1512088c5f50d821a842f886d70c262c4458d8ac1163a2c8456c84750946124c045c42702e500462da81110116059c184830d061e0a2c14c80111ae2376c1e98248802316ac08881670b6a0c3414c828b06120c3c68b8d71002209241ed80008b5704440b385b5061a0a640458d711bb5127636086008023022c0088e1b1be614446fa42498b6a04b404e8d89025e070c04582491c3e05945724249954a056c55b41678116044400885730ace16d46b8830d0546070c55d815b15a20f5c56283731cfd022e088808b093a09242da830d05320a2c184830f1a2e35c40b38d89025a17bc097809d07aa378c121800082cf022c1e483d10022059a24ec111012e0264492424981160f4408880110ae6159c2da830d07920a8c0e18166811704440088e1b0b6a022c68b8309061a0c3c1458299093a19dc36182491b1204b4097809d1ae20f3c6f1851100011276088808b0b6a0c3414c8d17093a16ac08880531ae2388a2d5c1110022386c2d58ac1040635c41e78acf15762a8c2df85670b6a15c41ed83d915a2112425d891f15891276045849d0bdf16d4096809d0036362409781111bee0c3414c828b06120c3c68b804b1ae2378c0308d99011e2a945498027151d1276088808b0b6a0c3414c8d17002216ac2e78aa3022216d4186828b06120c3c008804b1ae20f3c55d8acf011e17bc2f986d50da2187c304817501c612742518e1c811704442b985670116092455ec1c30546361a124c097022200446b88aba811704442b985670b6a2b54186808b03860a8a045c08b00222b3455f823f048e2b045698e371c7635e41e78abd14ee087c56780291c920e8c1244ad58222004402585730ace16d4186828b0546070c5668abf00c63a52547c04b0bde) (ReplayFast.packedGroup 6 0x7340c08187043a2982045c01107b21374533406f811601bc68b820507b22b141e78371159d022e037808b085e004429a8a62885f01bc04585a71a2e057c2e7842f03ee10cc2de85ab0bdf363411e45ab83ee16ac12a442f802229ac2178a708b9f022c0378d17002215842b985670b6a29842198aeb01e62aa407c804d014636cc718828305422a5c302803104fa1b5442c885f0bf6044c05d45ab83ee15cc2b380f3054238a40ed45a780de022c21685359b1e07dc68b85bd086608f412a8535002e38a40ec453583ee016a1a9c01f06a510ce0fb85730ace1b1c07982a0885b0f640088a67079e0dc4536439581de1112165c1890379022e04583cd085a2cb40378d1716220e5459985110022298c0fb8adb1b1a0b2a216c08b079a10b40088a6b00de0e54219450f9aee2b9a216c08b079a01bc1ca842d086716f42a981f706320962216cd17002229c42178a60872b0f6c045412182422b8c04a8a788243026c0498a8a811701bc68b85cf002216cc73e808b14c62cb45888adb166207dc23a8121166610cc288872f0cf22c941ca867d0dae17c404780931b1a2a0a090cb3115b60f3c41c8b2e811701bc68b85b501162b8458d82cd06320c44488408b80de345c045831902422b9459082cd062210b2090c4751cea2b64188896a811739f40378d170b9e15842b385b5079e022c1ec850f0a6a07dc18c8253043e16942d3812101362b6457282cd08ea24b448482bb0f81169e2da8ae316962c7423a82cd06222422090c08f0be21b5c31f861302420dc459d412188ea04841b88b1282430b34717800d024114d612087df16422c7423a88388a1f16fc25d85b500a22c4c59d8b3915ba0b3425187188117004453082cd0115136629a8a0c885b16cc2da8909121a11d42888b5286b717d404742cb965e2cb42df85bd0b662a0c1e2814f074604cc3c141f1802e016a088c04f1c79022e2df84bb002216d46898a6f14da296c251892680df16fc2de808b1c7604440378acd157e2b4c53b81f106ae0f2c2878d67078a0e8c26d89a683e301bc0888ad3157e2b0c2b9856f0ace13bc56284df03e20a9c33f8aa283e3159c088856f09de01bc5698abf159a2b0c0458e3b0b7e15cc2de86c3079a0a7c1e2828d0d4101be08885bd00de2ccc0f8835707ae0f2c7368a7d0aa6152450a41f1811607f403781f11c6e2bb40178afb009e04445998b2d00be395c2da85b3043a0604592832109be0b2c55680a302ba004c2e486d70be219d40478db9012a3a1c59842cb95f604445998b2509be159c2b784ef0022298c04581fd03e22cb42da85b3043a38ec2df85bd06b60f341e28b2f01de03cc1d1815114e61e02037c05f022216d404585b30432087c71d8e3703fa15cc2b385bd02be01bc1ab83d707960b2c21682a70a1e154c26c8b05168e2d042a484db148513662de85530b7e0f142f784d90b56169c14a8a150a922c1a2d5c6651bb214d448244d9961a0a5426c450f8ade159c27344d9969a375473783a311910b2e00882cb14d510b6045806f07ae38ec2df85730ace0a7c07780f302a20c6453985ab0ed50b2e0088a5f009e0b2a037c15f00be044472b85b5011616cc71d85bf0ae615bc2b385bd09de10b415384d909160f341e2806f14a62c145598b471bae2d04544829511c623ec45b88cb012a0b1c6c283fb1a1d01be2de85bf1c760f142d985b50432087c10e85670ade13bc6de818103fa01bc350850f0b7a16fc1e28295156a29d455783a309be269a350ce3b03fa19943c78e450d422c1a332c5b30cca238a3c7c4df16722a14350c3a3119d199647d838d119501be02f8ab9169a375457b8b3d014601ba26cc5730ace017c0af842d054e04442b784ef09b22c145598b471bae19fa26cc5b5011616cc10e8e371c76086410f811100be057c3328567085a15cc153801709b2169c35044d98ace15bc277878f161a2bf4585847509b2238a3c7c5710ace11243c788e311b6136c73d8b3c8f1f11d45a984db11f919966de801114d60b2c1e68664885b159c6de85b5011616cc10e801b0432087c71d8e3703fa16fc2b985bd0d860f341e2842d053e03ac07780f701e612640a88a730ed60a347228b09160e2b5c252877f07463a32361c1110b6a022c2d9821d06b619962b3856f09de004452f8a7114ce344c72f41118b6a022c2d9821d1c7600442df85730ace16f42b883cf078a0f6c1ec811115a22b145618acd14b22afc5678a7706b60e8c1538aa308920a5421888c68223022c1ec83db0b7a16fc71d83cf078a16d42d9821d03fa00442b385710222298c5968b2f03e22cc4592835b074611d4556844908622632088c05f02220f3c2d9808b0b6a086410f821d1c7638dc6de83db085a0d6c3328b0515662cdc5a08a89168a091414a80a301cb10c404a80e48ccb0f6c2b38573054e36f402f8e3b079e16d42d9821d0302005c10c821f1c6e17bc051866508ea1a866d38a7a8ccb2d2c59d8af5151a01be190802f0746025403780131cd217a22f7c5bd0b7e0f147388ab514ea0e8c4cb442d80220b2c535435b803615cc2b38571053e17bc07542cb8022297c5368a5d14aa091401783a3012a045e6e2806e811715bc2b385b30b6a022c088820502be39f45968afb16222ccc1eb851109de2c9458f84df022e24ea088c11115860f6c02a411187b6)))) (q (q (ReplayFast.packedGroup 6 0x12b62d9851e892f16cc29144958b66146a142c58905090a262c48288886716142d242df8b6a0b7a16dc5b505b500061c48000885f16446a0442d8b12349a213c01114dd0f760088a6a878f00445334391802229921c5c3b90b850c86243814c85a7378402b42a796ca04d45b0428380be028409881188493133c01042058d921922101c0ef029507c60f8813302622ef20f8cbdd026a3052047c28d011d045e030815f059a045c08c41cb839605ba0f2c4a3195d072e03086250c421b0436b86430c260e2a0e1c15f02ce2a440b7417381f230620b3c15f009e0a54718412180c208341048185043e37446414117841a039632d861681bf1a8c333408f848a013c0af8e47011e35aa04ac15d05223602047c6350da2198a045c28d051e30da000c0550ae6159c55e80550b6a0c3402a85b50612022c0008d790506092c0f84001811601542b38573054635c404780010b7e053c2d980ef1c2d023e2b385730546373c6d48054800301542b38d710b7e15bc2de814f011e0f5c1ed84ef000208142888af915b229fc589813309be1e341e6838d078a1e02047c5bf00aa35c40a7808b0ace15cc15185bd011e2aec568820514ee0f3c1e28acf0976128c1d1877f01de29ca047c0551ae236d4031809515ae2b9456c8a79009e08fc23a85111ae60f3c1ec812115c62b7404783a3064217e41c886690d01025602a8d711b6a16d42b383090ade025406f825102ce139c00084d91429037e02a85670ae60a8c04585bf1ae2053c03185b501be14446b983cf07b204846de80ef14e61dbc1018d9881bf2be453f813303d21d2a04acd711b6a018c23a8b0b16422a34027823f0266024c6cc408b8b6a01541848d71002216fc52c8a5b14be022c71b8e3b1af229740a78a550496078409987528117004452f804f14b201546b88a5b02aa0a2c0318a61047e0254045800101be0f341eb849514ce023c6ae8dea81bf0154000801114be35c42b785670b66344c06f83cb14ce13bc57940df802229bc52d85bf0b6629b425d8248812b004452c8a5b02aa025204ec6d50c2102560088a5f14c208fc288808b14e101be04f80de80ab01bc0858055013a077c16981f70129027602a806f0386042c2b98567054223fc0eb81f1012b015468b801114d62984216851114e1015603781c3021600442b085730ace16d415381171b3e3624096813d00360a0c0b980e500aa19ac5318afb15062a6458881f91c120a145768e2705220f7202ac5b5025a006c141809d1b1204f46cf810b11fe070c2df85610ace16f42b881cb0c0207e47138da500aa02541e680ff0796110c20f850f084e0f1c0f28ab315122bc45a282231bf9109e00e801506a10256300809487bb09f43fd42838b6616d410e40e580de045c6cf810b038615cc2b382a711fe16fc2de80e50cd62cb457d8a831622144459983cf05222cbc1e283a303d21eda072c5b5025a00546c48d9f021623fc0e1805b0395025621985bf0b7a0f140f28b1b15662d04544806102c6037c04a8d8a80ab16d4096809d021623fc0e185bf0b7a0f3c1e283db07b201541418b1b15662d045448b45166e018407242838b5629ea0e5c17714f600442df85bd14be29ac52b8a61052a0e3428888cf14e20f3c1e2411780de045c59685b30b6a173c0318adb021619ac0ab8afb038610cc2b98567054e23fc0b98b110a222ccc1e78497011e17cc3688609052210bc06f411780de16cc2da85cf0ac201bc0e185730ace0a9c08b85a70b4a15bc2f884e703f20a0c18c81df1cae072c2e38df702060f745828ae1168e2bc454e831104fa136c43a43dd838610cc08588ff0b7e15842b884ad03ca058c147860507de17bc0a983b5084611cc21380e30c161b0431b8d6b07b9171e2b78567022e139c2b9856103f20a0c0ef85c70bea2c145a38af1153a09f426d88a28beb171c0e1810b11fe16fc25681e5051e18142f7815300ee095a2f7c163038610cc6f8860b07961b0428786371ad5171e2de8e07047a095a0e5ce5700de042c0e185730ace0a9c47f85bd0bde08f470381cb1bea2b845788ab31d1a2a74188809f0b8d143e4338b1283cb29ec256838d0bea233a0e5c43300c612b40b181cb0a222a84287809f0bed072e0b18af915b22c8c58e8aeb052a026c26d81e5039517de2198063095a023c2f986d10c12037c2fac29515f2144458645f180de070c2b98567054e045c1e785a703be07e40b3824d1af217be18c806f0216070c2b98567054e23fc2da81730bde2b8458d8e8d062217c22f7ca7b038610cc08588ff0b7e16f4031838d0bde17d40b1828f119e0f1470386051ad618e435185f68c0b0a3c0b18ad7152a2ba471c83110b8d17de2fb860d011e037c04f8a9301362a7a2fac5b5154e2a94188828d0be322bc100880882cf16cc0b345ef8ac2159c2d2843315f22b646f98aa9163a2bac14a809b0622060c6b488c309e622fa2d3c06f0b6616d42d385cf843a006c6ad45a780de070c2b98567054e045c2de85a7063217bc12945ab871a233a2d3c06f038615cc2b382a7022e14d601c8d14886701340278aa6885f02746ad4117821623fc0e1801114be29ac52d8a57009e09140318159052a022c538851114c235e471b8e3b043e297452a8093005e045c1c688e88117018c02780110b6616d41e78495011e17cc36886350116) (q (ReplayFast.packedGroup 6 0x5cc634804d17ca21d4049813302aa061401782230cea01ac30785e90bd630646b686250b8e03bc0d2866b02dd01366278c9b02e631a42a48c9f02aa2c1458080350bde320c0c2804d010e026c65583cd195e128407780fd0e5e30dc65680a3085603843038dcb040e087c1c5807c89432c0458285ef190600d460c8493806219cc32b404d96022c142f78c8302aa013424982431962183c60c80ef01fa30dc65680a30dc61282307c185014200c413e88090bf6180c04e85cd050607fc0d245ef806a07e470a85cf846a095403e852b1a21124e02681850926306407785ef186d124e0c2803502aa2c0c57f80a1006209f440480e50cae17ec30185fd0592087c20d809d0b9a188403e811b035205c46a8869519ea134c0708ca5186e0ed407b8cab094a32b2026c15500be04bc0988dc31c2a306410f8c8301de03f40c28c37195a01341218cb1092612861ed8cae8927028c0aa842b09420384303860f1b96173c1058113092501360268dee8bdf055402f804d014618741ad80e50c3e34a4162816f0d0e147a2a4c241059a0c442a48be50266024c0e5454986220b3412086630a9230640778c370116028c30c4549806a0b3405082830bde045c30a8c830302001c2ff81f90a91198e18882cd048204bc09881211832190c0778e410116148a0e5c155039505ce64d8c4f02e60c5c3318be501fe03cc07c8c3718321edc0438875107300b441c47b7826a028c65688b3048632c43db8c8303f209642d485a30a7e1fca3dbc02d04461eda459c67510eb14d46414663862e2c1458080f91832198c0438875190622c60fc879c90eb00d418b803110cf195c10f8dc30f6701f412b81470ce314ac2e1466381fe32b4331824319620f3c1ec8cab06de32a2331cc4f01e630dc051815d009a017c1ad86630db200cc1828645058a19c409041739936313c64f82cd10ce2f940b98c8303f203cc14e808b05be1eca0b9c1850c9205ca433cc4f193e057c64d82cd01e603e461b808b1832028c6ba85ef0c0e320c6cd8e150ce304bc08c45ef830a09040508031022e19c432b4549817608d413b81b88a6f15246e385370bde18ea42fc0a701d514ee26f8dc70c7617bc29d4859808e0d3241cc2230cad202601887fb84fa02ea3efc02502660b4a2ecc5d905a11f0602f804f004600f401f804100ae306c6438cbd0bba02840c1827d0bfa17142d280bf067a06a23dbc27d00d602ec2ff85e88f3303cc61d478f81e630aa3c6c0ef03e11e0e2ed8d9d0c7a1484106828b058a0c32365c6cb0a411e066b6877f8522147a33ac2230ce91dbe241841e8e9712940b8472f82920edc03d4679843e19e238cc32306991b9e00f834e8dcb16142e146e3894210ac0b88a9101c11576309855c8d0f0a2c34346e1830e367431e86dd838a083436bc28b058a0c12072c11901ca083236ac3b5184d18e631c86408da703cc36446d181da2ef21dcc3b900f91ac635186b08d9f0edc35186aa8d9b1a8c62246178c2e16ea365c6370b920af2364c6a317911b16016813500d51b0e016806a8d8303bc35a46b981da1a8c5b746b58d4630ba358cab11566170a357cd2507251ab600d80af050a0702355cab315620e2c62246a598121a8e14886a18a42360c28f469d81e63022348c41b0a3d1a1e18783048d0b0554098802705a51a06191834e8cff0ed403e467d86460d4233cc645040d196e0c280290cb519d6017818500d638041034673843e0c866e1832100f919c610f812f1b8519ae61b82a90a3d19a6012865f8cbe199e145830a865308ec2e1432786520c9c2bd423b807e08ec1de807c8ccb08ec2e14663851603cc61b804d02ba36aa32fc0571afe147a32dc2070c82177c02b46598062195e0c2827d040e19360d286250c81192609a82a48c7f17e42de46399bca1482152c0a1022d0a7614e856d05490bf63218e4105f9174603085d0888f033c22341178482045a037c15700dd145611f8dcc80af012c02b45138b5a145226ac5ad0a2511de2d78476872715fc26a411980be04620e2c04f038901c602e807084170184105420780c2081a08dc05f023501ae02e806a86bb018c1c9405180a20d7208ec05f0239072602781c8839b013c0e641c7809e071a070c04d01c1038e02680e280db0174036427f8b0609fa20bc581082d10562c0841488271604209420d80c20832168c5b105a111ee2d7847a88f316bc23c42d78b620b5a208c581082108260308208823f017c08f463585da08a2317c6d30d9918b636986ae8c371b7430d40138da2004a315c6d10cad1896368862c8bff1b442ff461d8daa396a2b0c6d50ac1185e33986708c2719cc32f46118ce61932305c6730c39182635686aa8c0b1ab434e46018d5a1a422fcc6ad0d0d17de36486b88beb1b2434245f38d921ac22d3c6e70b4d17c637386b48bdf19a436245cf8cd21a922e6c6a30c5d172636086588b8f1b0431245a58dae16922e2c6d70c5516ee37285ba8b7b1b8c2dd45ab8dc216ea2aec6cf0ab9169e365855c8027173400945a58b92004a2b0c5c500250b4e04b804b05a5148e166815f04820bf2290c04f1691147e051804d1b410a0e0aa82828a3b16bc716451b8b263562143c589050d143e2d9851c85bb16d416e441f8b0e107a26cc5b30a4110962c384248843161c210441d8b0e1072211c5870845) (ReplayFast.packedGroup 6 0x312c0ac823f034e04bc06fc311051a05bc31380df05fd17463c7828d0286303c0b1809f1aea18342e981e90a4108263c7829502c6082417ec0f9181d082611f8061009e027c5a841a7847e061c70a8dc3189a087c0f08207051a18e208ec04d047e061c030804f023a069c0878549041208fc33a82fd0a6a322a17ec1870c92044417e454980ca08fc0c3813303e22dec63782cd041a19046b6816701de30ba0d3c1870cbe15245c786490222069a2a4c23f0cea152464580390ba115260c386490222152232fc065047e061c09a8625171e0a9c166820d0c8235b40b380ed16dd189631280f9183d189611f8187059a08343208d6d02ce152607980f9181105160458520823b013411f818700c2013c08e8145021e08243128bf30a922f72312c04d0cbe03bc087862518de00d411f8187183e02843308673040d198632086430bfe171c404816f19160c3c458465f8c4a00d42508c3c8c4b061c08b811101420bf617e80ef0a92305217ec549185d051608e804d030e05145c78117022202840d3cb6f01da2d920a2c11d009a05145f98111034d051608e804d028a050c0f282fd096a08fc030804f02ba36b22e8c4a1096b03cc61e44a18d460cf60ef805a85fb35b4079812083cb061c08b811101421a7208ec04d047e061c030804f03ca043c08e8209971e072e16681ca823b08fc0c3811d025e08fc0c38dc3043e081c3208d6d041231bc0988c1f044b03bc0904209825e370c10f803500b6061c11f82070c8237940ef81ff851a14820f2c12f009a08fc0c38061009e05145c782cd02be072e6c8820c828b013411f8187028a2fcc166820d0c8235b40b381a781e62f220a2c23f030e38546e1821f040e19046b68de501e604840b3808b1862078429041218efe30f208ecbf303e20b3410686411ada059c0778bc8821f057c0aa8c6e814b04bc6e1807916f600f40988b64811b0b340af828d05fa0832026cc4f193601345c0810f17ca04840e5808d18d205140d3824319620554048802516062bfc19e85db0bba178404e85e70b8e01ac0b8821f044a07fc12b8119023a35442a780a50d2a32ac2518476834f313c0268b81021e2f940908091011a31a40aa804b00be0c7c0a2815503960244012804b00be015c0ef8253043e3714035414582aa072c012830f03e60b4a046cc4f193601345c0810f17ca04840e58091004a0c5c0d38145011a090c658833d0bb6177404e85e700d607fc08c80a30941051664d804d021e2f9409081a7062e313c5c081cb0122009433a81e51906051410485dd0bce01ac10f825303be12d22e7c5510b8512d60488c4f0cd212860768c3684132c14580805703be094c11b85c2834f0c5c6278b81039602440128c190142069c04682431962082419ec05703be09642a783851955069e6278b810122069c2ed838519560cf40b083cd195d0cf65c0804b00be1872180c09d0941069e0488025034d08262ed85dd013a179c08c81ff00d5079618b817f070a18920e5c091004a04cc09a8c6918320c5c0768c37034e176c20d86670a3d069e0f98056824301345c0810f17ca02440128c9b189e327c12082cd03ca069c00285e503be01ac10f812118d2072c1878252824301345c08c9b193e09040878be50122079433a8c83004a313c0d3800503be1794036806b043e082460c815f0096017c129835b1c820482104c1a70bf6028432480bb017a060413b833f0372011c65241e5989e327c0af8c9b059a09040268b81021e2f9404880250096017c0f2805703be07b4641830104a6087c6c882088603313c5f281351832010c0ef813318d2326c64f82cd048204843308dcb041a08240c0830083cb327c0af82410122012c02f831e82430c3c29180ed0115043e0268b81160a2c0408781df03da320c70a803f0b9d043e0268b81189e2c1464d8b01024231a408781e5005200ac0138c83194a306470a823b847605242e141e5812e0554025805f00ae17842ef85c702e236b41218cb1079e0f6c0f28caa8417120c2e14005834e176c02b8005000e045a0d3c2cd0482027431e8663001a0832087c0970096017c09781311c2a3064641803d030a00a403c807b00ae087c2ed85dd0cb618f42e282410416069c64f82c50226043c2b0830904722c14580824b0b86120c1dd87d7067a3292090c04d17022c1464d8c4f1602197c0908c9f062e19ac64180290ba2021c04c8cab079632a425a81431832195c10f862183f6094a25ac17f096a1882335c3171c2a00fc11a87b28c2b19c412b45d180ae17742fe85d10286306405087fa82432e0409081431832028401381170cc6061430a8c830bbe00fc11a805700fa026465583b507023292331c2cd02be046232fc04d1702326c627812f1c2a320c0908c9f062e05fc2e880990c4b32ac1e584b5195218861bb8cac8ba300a40c2804b00ae174460c80ed0cbe30da2e8c5dd0b8a17f42ed805f014209f42b081a5035202fc10f833d0c4104865c08e15190600a45828b0104820b3409086410bbe015c04c8cab0ba230642e5803d0e5e08e42e145d1824219043128029030a028413e86570ba206a410f83390c4301e40208ca48c330c240f7c30b04da0b82026c04d03de21d2307cd9b1b29152612082cd0622072a250c11908570b141844173846e13642bb818f050a06fa026cc4f1936))) (q (q (ReplayFast.packedGroup 6 0x23c64383bd0631023e14682450306071431b8d290b92059c15e8c3b04fa01be0778c1a80471d2c6604005809a01bc002808f00462f4c0f3802515962b1c17b823f030e015c2ed8d9d0c7a1484106820705ce098c701402383ce023c56480110046038c2ed8e4900ae313401580271c2a316c11d8c0e81c708fc6ce86e11b8e0c5c625815b18c60f6c1eb8c6509be3172011c0e30bb6392402b8c4d004600ac11a807d18b60ed41c28c5e81c708fc08a408f83ce023c0aa823f030e043c0718bdd004a1e0c02b40e381c6043e04781610022043c0a381eb079a0e140ac41eb992a2d0c33541cb8cc62ac4335415999262cfc335414782c2055463f83cd07ae31ec1b98c78821f08fc0c387831c91023e0f3808f047e043c2ed8115809e018430e410f80ae0094086c379070a2ff41e58c0081c708fc18b86e10bb6015c01280270da21b22047c08f047e013c030831f03ce39240088057004600ac01380e3021a385411a807d04aa121c29585c30b1206ea086c23f030e01840278c670cb204bc36c867900f1038e0718e15046a04bc03e8487021a0e1c1c2810f0cb203c463e410f847e0254355410d98460e1436a40e398ce196409782ff049601e2047c31703d60bfa002c06f000a01340478c5503ce2f4c01280570bb636740ff408f98aa023c0f381591896038c2ed8e4900ae31340138e150286303a071c23f030e367431e852105f60832047cc55011e312c0f3823f030e0c4414685210c6618dc2e98dcb0b8e178c103816f00ae087c097802300f1023e62a823f030e079c14685210c66174c6e585e3040e015c10f80270b96303a002c06f009a079c037804d047e061c030804f000a023c0af810f01c62fcc01280570bb6177431e85e70bfa0834103810d022a088c076806d0ac2322c60f839f063602f4205833b10b2333a071c15f16562c9c087823f030e0184027806501c6172c60f80a1004e015c2ed85dd1b3a18f42b085fd0a42371c1068207098e163416782c9021a02f41fc85a70c8e202411640df828e170a047c04d00de08fc0c38061009e023c06f820d059a082206fc23f00c2013c6c8408f809a01bc002808f002208fc0e58b2901c6037c6378537183e00f403c807d0292185229bc0a10d0a009c09880570bb617746ce85fd0a420aa405d442b8a4e136206fc23f00c2013c2e58c1f017f009c1d8408f861e02fc06f808f17e61f7c63740df861e08fc0e58c6f0d0a307c07180de839708fc0c38061009e072a05fc30f047e018402780bf011e08265f98025076102fe187823f030e013c10483bd011e02fc64585cb043e196a1dec1771c2902fe1878289011e307c64580a1004e09f472485dd0bc203d40be85fd0b92337c3d680bf08b60b0a104c0610496172c36c8dad0c8a177c1068057059a009c60f4005847e061c1de8c3d059a0014106812f0c82177c72480571862009410443bd847e0252104ce151791038e10f82350cb6322a06fcb29002200f403c807d025e052416985c300560ef4667406f809a01bc06f8b770bca10ac61580e30a6e08fc0c382090cce148229bc3171896056c631823f07b60f346328c5f09b614da071c2ff047e061c0278317189603bc6078659025e04dc0718bd2885710ac2f2c1e10a6a3132215c23f030e17940ab8c4b062e10ac104c2090c65179611f8061009e0a446f3442b85221482104cdcb0856083206fc1e9041212845bd815501be2d84099865881bf055411f818700c2013c32c80df0149128618b8618881f0c5c11f812f01da03d45b282a7174a028470a8b7d03c200c413e86e10cae17ec10f80bf00f2103c0208b96841308fc10480650bca1284338867503d212b463381550ce512b60fc803901de052c3a7817304aa149429f84ac8ce71964633467180ca1e32250c5e5047e128433a81e90a6a198e3518c308943019409981f1185e00dc25045e581e60c5c11f81870bca077c07c8253043e081c32086451ada17b436286498efe30222f2c317047e1b842f2835b0cea047461881f901f2094c604821f0d850d6e09a80f90d490826104864906b6198c104835b17ba05543c6865886b708fc0c38061009e19cc0ef867102aa038c36c835b025e19142e3816f1c7e081a339c23f0ce605540b08c7f07b60f341eb8c8118f631e426f85368ce700d411f818700c2013c07186d9025e191432c8207043e01f424386c10299192632486c90cc7078429a8be28c93189c324866315622acc2f786608ce32b7c57085ef0cd307846334663847e018402787811b5919860f08c308c93189c32486a3185e196611f8061009e365c17f46498c4e08fc0c3804f025e038a313c15502ba30ba104c0f304110bfe11f818700c2013c6d686d91bca191436e4209862e35c411f8209025e04745e48ab1028619ac6048c310142078440486e10bf5047618b823f030e057405180e5058a0c1414586a1023a147a104c317047e03e41048bc9181238546e18c31043e078432c4209847e061c027815d01c61b243bf811d83be181c1298dcb043e081a071c0611b86037e10f8dee80df013411f811d18aa2ddc1048c4b02b20bfc5e9806f1856037c09b80ef181d01be1048c4b02b208fc030804f052a038c6078d8b00dd038e14a82091896056407e8c61062207a429086371a52171c2e480e302ea115416042ff8412) (ReplayFast.packedGroup 6 0x43c2fd809d1b3a158408d85211b8e0ff42c684c71a1101b65ee883918cd01ae36480930d6900ce0798317030e020c043804f0066077c129821f040e190432285ff1ada17b432480a100d604d4016811d017a004c038833b1abe3102035c77f179100ce04386c906b6047460488390a6a30c2011c08700462d940198b7b01362e8c0f483cf07962ea429d8b9c806729a41ee83170cd62df40f086e10d4617ec5b7840f021d008e01a833d010e008c0c3806b013601bc1e783cb0116087c10385150c82190c6f280330a420a2c0468305058a0a0c036408d806a369a045c035064101be01a80870cee309c59f85ef0926324a036cc2909be3092035c03515c22b7c60a85ef0926319a011c317001a04bc08e802303be03cc3ce866080470034097811d062e1b842fd80f31ae2072c0878c08801b0c5c01a80f302fe370c03d80ff08fe08e41f486b103be096469084b6800f00140268007001a008c03680bf00d62d840498b7a80db008c0068007009a061c002808700da2e3c5bd82cd041a047c321406d807a01ac19e86a301de30f2035c187010e0b34088820d0c8639040778c2f01160c442914023800e0134002808701f203b4011400d800e02d40268187000a021c0368549001a2f745f9816b011900360268005010e001c0978e15001a2df40f0806a801b061c04380b500da029410f82070c8235b41128187040e19046f280b500da152409780ef001a0512036c12f0cbe18945b0802300da01aa003c04d030e00140418087000e01bc04780e3022e307c63780a10136337429a8c8b03c200d40c3804f0062195c404821f0bf601f42b083b5199e0f2c18e8cd6822f061c1668117041a02843218c15023f3904188828d0a45038e05180a1022e02fe5f9809318dd028e60a80931779023e0268187000a021c003808f00dd02560c3803a811f07940f486a3096901be5c782a516c9001e097800700de07c470a808f026219a2047c1e1182d01be003812f0cbe003403680f316c101b670a80f303c22df2006c187004600340c38e151b86087c10386411ada04840b38660801b2fcc0068bc88047061c5c78b6f001b0b340b387f50419001e097806b001a197c0038e150da500360c3803b0045001e035812f0cbe001c079800c80d7061c5c7803b859a0a3431c820c801b198c00686c90062370c015c21f0cad008e60f813118dd00365c78b6f052a1a82003c62516c90016026800516322c546288023000e079c0068c1b00da00ac5f5802500ae176c2ee841b0bce1dfc0358c3b007606740768c6b02aa1f7c1898d02807700140268023000e003460d8c5103ce00ac5f5802500ae176c20d877f187601b42ee85e700d6087c02980ed18d605543ef830f0c4100ae036800d1836079c6288b1b162e00ec0a1814918d601bc7248057190e00ac1948cbc80df055402f804f0bc2177c2e381711b5a091c66383cf07b633042518cc480db003460d81e718a204bc01d8beb004a04cc02b8c6b0bb6106c07681588077003460d81e718a22c6c58b87c11c2a01e403d8c87043e08e40c180291c92176c2ee841b0b8a1dfc0d28c3b04ee029c10580dc801b079c17b8c510142009c02b85db0bba02742f385fd001a043c05d80bd04f609e401d8beb00d608a43238ddf0d2a0b4408c811f02c20fdc23b403b98a2079c01380570bba17f4006810f190e2c6c58b866b18d61a141878618801b079c01380570bba1714097813517d61f0470a8079190e087c0c18dfa800f008c0028c51009a32e412281e7051a00ec04a8c3b02be2c540368c1b000e2fac01280570bb6177404e8d9d0bce0714006806f00d6046408d82c71a0901be09980ed18d5001e12281e7051a00ec64382351c2a172c0978c6b06220b4c0b780070c4637940e2406d848a079c0af805f009e02fa01dc1831c9218c40e24023800a01345c3808f01c62e1c628814717d600ec036825304b214b4037823d029603e407780fd18d6189c61d8cc301461dfc371841b198a187c1e68022829700e46288beb00de087c60d8173005a1d3c035814b0bd203cc6b681598efe30ea037c1350266306c07c8c6a80db31445f5830f062e31ac0aa813302de188c2ff8d6d0efe30ec07784ad1836043c643403b83f2321c0ac8c3b00de00bc0c1805f009e028413e8135021e17ec301849d0ac217342f5831b035201b4269839f197a00ec1a7415983f2321c0c18158828f051c6c68b86828f2e1c628814703d605540ae879918d507ae5c38b1b162e17bc64381eb040601bc0508809060217ea101c0f318d604c403741ff84ca34b20f5cb8716362c5c2f78c87030630ec0acc2910efe18342e981c50392091c26e8cc707b232fa0a3cb87006a31441878317049631ac0528dc300fa05540b784870c4605346b6877f01de30ea047c005170e013404780e383c20452047c00519722e1c628804d051a038c5f5808f190e07e40a3825302b2070e01c81f901e603e414e81730f75051e002804d18a232e40478c8703f22fac146830f028e31ac09981c3095a30ea047c28d048a060c0e286371a52059c61d808f062203cc635415998d604cc18881c30e92080c61d414782ee03cc07c829d183604d43a340e3970e32e462880e3028e22c46434147851a057c122805f009e060c6d841158a6a321a087c0a11011038e65c8c51061e)) (q (ReplayFast.packedGroup 6 0x127e2418422893b0fdc20844938db612aa233c4af0b85059602e806317c903860b2843101c111561c0838519cd0ede1db8b9506f62e7a1dbc371076d103e1008cf6881b0dd41bf8b9488170e041c38ce887fb08fc6e3420d8b3608321fcc52d0b850f9600083dc877b2e8c1d28b6287730e141c38cf0876f0dac5cc43b58b1234421c5c4ed0ad213a21adc5950865094e117825286b3093c0de43558d261a9a1a6c01703ad0d2e2ba857903350cf60c181c7848e071a0cac19503ad06460c882168677162468c4339829e00cc054812c865316ac2fb84d4864316d42e1431f87fe166c2bd431d8ab210341c9430585ea0c12189c14f029a00f403e43118bf21aca182c0690b5617d41d743018b1a131468442ff85fe2f2c1d08bc685ff0e8c1d28c4285fb11c46a042fb88ce044216bc17d06310b4e300841085a30e3467a42cf819a0542166c5f30ca10b2623e846101bd0b1e1c68476854f0fdc20942a59a72104a14ac02500ad081e2d882e7040d0a3e2d585d70a9509162d88206848309141208c11026a2f5a122c245188d09ee29a828884f3315c638813317e9096e0bb831884b3116c1fb80a5814a1b7a124c115082109166058137179d09060988133176d08ee0c881d8846b07d41654225808201f2106c0e907fe082622183d70889081e10085d8832f065c0cc857a840733d422a848d0d2e1aa425441e383c6060c0d241f1819e0a220f5c1eb093e129463b41eb99de128c63a41e5846201f20f0c22f031608520e6c4c30725072e0238020838b06141118e2a8387132c2cc857a830f09040c382951c9e07320dcc0ad01d506a616c8214834f0c0c13682da82d721ac178881682cf11c42d4416182fa057e23e811a82b30a3c61c414b87ea1134209414988e2120425c414781960a1204ac485012905162b6814381a60a1209cc56d0509048623e85c2823f11f420e411d8a4a170a08dc4bf079a12e208bc34b00320d5208ac6010b7904462c98d40821f17d41d5410d84ce0a12079c265017d03961ff842081c716ac2fb851281bf0ffc20f40d78be2191a05fc59b01d20a8205ec5890b8502ee35484a6814b1a3420940a3836207fa050c0d70845027e2f88d50813b157c2e14095819a107a047c0b902710236344808b8c2208aa043c5f50d35021613382da80e3098416b406d80c60174036406f80c60184035406d87ca0eaa035c4c30a2501361fb847a8077132424a40338902054a018c03500f500b60568124805702a409e8124802306ec0de8269050900362688248800f0cbc196857a800b0014003800d170e026466083cb06f232fa006c007000a020c0428087009a00346358011013633040498beb162e00d40198b1b005500466358c51162a2c640278c1b0a6a02840988c87030600c4087827d0bf6180c04e8d9d0ac21734141811b07fa07840c181c5038e131c0d2826305ce0a34149855d05a1003607c804d000a001c0068beb03d231440428087183604d40088317022a02840c1810f0bf602746ce81190dae0712008c00718a200345f58c1b026a00b40028087009a1e6465c80a1052a059c303860d0bfa174c05d81c504ee06040c18c8703f200e40e181b8801b03e4026800703d2314458d8b17183617bc643803104fa0034097810f0bf6106c3bf8798801b060c0798dc31876087c3bf81a50b9a1832003c005000e0264006801118bd00ae39785c280230f2c1bc8c5c801b00140038091021a00140038099012e0044026800d007a079c0158adf00de31ea015c03d028603b403d86cf0d9900360028007009a00340f38099012e061c0418087009e128460a8c7b0142009c1e783cb190231e426f8dc70a2a18cc10f85a5063a31cc011c0410cfd004e193834c801b00140038099012e01340c38083010a021c027800d18de305463d82cd0142009c10680e50c8204bc6f280131c2a319c0f18dc706b20f2c63c400d800e01340f38005000e02640088083010e013400680230142009c04a8b29007600ac01f8c8b0cae087c03680df0aa205dc12d402b9652021c01980df1c2a01e40158c8a8077009c0c3804f007600fc0208c8b199e09f432b821f00da04bc035880880db2ca4008807f076e0e2a035c5fb0c0615842e68339035100ee0198b290022014c0fd80df1c29008e0c3803b183d00360c3803b19b9001e0028085009a001c5bb800d17a6024c62581e905fa01ac148878e801b2b245668035001a03e4625809b00de317a006c00d18aa00d40438c0f00460cf45668ac90bde31346078031010e195c10f808a80472b3456485ef189a00c401a831703c2219a006c023001a2f4c04980f918950036011800d1896026c62f81a702922b24566803700d9008e0428c0f00462f4c0498c4b051a07a4035c5210c6e34a40798c2b013e35d2011cc0f001a312c29a8c4d051a0c4413e81e10d9500362e881a6800f0014026800703d2008c006806b16c2024c35c8b7a80d707a407c80ef00d50036011800d03d229a41ee803d0d462dbc0768b7b01362e8c037c72f00db00cc2e1400d807a0cf4077800d007a1ad404d86cd0e5e1ac4019c239077100360a1800c8047061c0428087004600cc5b282a716c2028404980e516f60b146b74033830e020c0428087009e00cc0f880a3014203942d882cf059207a403584ad00da024c5438be30062) (ReplayFast.packedGroup 6 0xb7a331c0690b561986102822c8cbf16b42ad465b83fa01aa32cc4f5109917e613681a7060616540c8829e844f0d1435b86bb0c5a17e429182270759195e2d6887f0ab62272328c26d0c9b166415142498b020922325c5ab0be6067a324c2ad0ed5191e1f784b686230eb418883928c8b0ab446c4643807e020230ec56d0865156e1a285810b7a1b7c09f85f90c5a0eb411185228a07068c13f855b0c39019e44e887f0a061604033813e8a070bd440341c585ea0bbc3fe4067868a16b42c085bd0dbe0ca42fc862d04860eb4291806900ce06140e285030c99190631685228c7f214448181a304be09fa31ec26d06060b722a5c5990a95187622e84128bdf220c30e89588bcb17bc2f242cd859a09fa31cc2b70ef918ce4a782a9119918c615987aa8c4f0ab44814115822a105a312c3f5014918862cb84e48c3f16d413681c28c3b0aa446b46178f5e0abc43141ef824e07ba30ac3f513b918364ad82b713b50ca62d684c30651181e28584f90fcd180e31681cc8343259c67a896082e306840b8420393d6080c50245fd864a17f2050c483069202822ffc2ad11e917f6237841c8bf7290c27a8a38813f05ec04f40bb8d2e02ea2f8c2b705721f3a2f7c2b7055a22f20b2c2b702c917b61fa862e89fb292427e8a348bd7101401045e9856e25e20f1c5831476078c4c245e7821601322f2c86f0562217218fc31f10e5177e1f785528b27164c21f45d9868610522e8c3d50792154a2e3c6010d6516962cc829e8b1b0adc4b3458b8542158605681268abf0bcc175877a8abb1d8c1778878898b131407145198b221392274c2b505521efa0ddc58303761df2256c3f7009a34f420841bb85e606ea228c451020d124e12f830088170bac30b831487c70d0c699413d856e04f21d5c97d06730aa4480431f85622182152c2b712d908ae51182ad11d5038e2d680e2841b05b424941e385d604fa0ddc13f12f1068617982eb0ef1067e1a181cc830f15fc09f41718ec20bbc43b4165855a22fa0b1c16d130105261a18392828313fc3d0413f8b5a130c071413d855a2302087c2b110c9035e2d688a6813f120419c408d814e1ab2045c58b054902260b1818681071194106407186f2102a036c587063d01860bc814880af00a40f1403d85ca01c2001c0030a4a01b439d870f01ae017403180610a521694380400380da1c3c046800300ba018c1d580d68007000c02e8063007a01845f5870f0a5a085c0c58be30e7a068c381403d8e1e01b4045809f0006035c1cf85c100ba018401e808307920f445f68be901122f8402b837316b9022602e806117da017c5e68bef04fa2ed409e8bd50976128c37d81a30e65020e10b801f073900f6387806d013e1764387806d011a16b406b858300c6017401e808307be043a041c00300ba01845f6870f00da027c02f8bcd07a22fa41b98b5d00ae2f8413e8bb500df02a4093405783f206ea01ec70f00da027c046819107aa0f442d6806300c20e2c39f855d098a144a001c70f00da022c0a0808d07c6035c1cf807d007a08942e0805f00c6000c17886fd00de1be435d860508f601341f984230ded000e1cf807d007e00d403f812f0b5a160c04180030112017c031805d00c2157c6628c51190e2e1c09f816518d6015c2f085c702e2128c08741418e1e01b406b839f013e050403e41658342067c37e409f87c6023606b806300ba018404682f1013d01c602f806100e1050600c839c811701b438780d700c6017403084ad0116023404fc58d0e71022e387806d095a160c02e80610b5a0f4c0b2809f033a16ec045822a813f01840318c8700ba2fac2c180d7013e0e7c0a08081007a13a20a0c06300c2017c628805d17d60504274c27d18350596387858300da12b404f83d30a32158402e8063032205942a68c03042e136c0cc873f07ae13a22b0c0d70abf0e7c03e8017042d14662c180d7095a027c1cf8530813f16b4296873b013e01ba256c2f1011a08ae06b806300ba0f8c11586fc87c7035c031805d0a5a0eae39d822b80de158435d408d8e8214b437f406d8e1e177c38780d700c60174030852907c60eac2d786f90e5a01b40d18345045612b41d6406d87c614a402e80610df21cb439481a3011a01b2256c6110d110f8e29482f10e050eae38785830c7e1c3c06b805d00c60f8a036c06300ba035c1d583df075a0cdc2af806d0ba214a42e0805f00c211b425f8425023e172c2568bd30a322f322efc55f0e85176e23684b68bb30bcc17886e88baf068c11545d181ae018c02e80610e6a14a437d87330b4b0bc42c6c1a30456192c2b0c5f906820eb22afc55f01ae018c02e86bb0bf20f8e1f183aa8abf01bc39e455d8b06027a087c10f0b55035e39e805d00c213fc2ae80d70a56149c3a0870100de068c178808b0d79035e2ae805d00c21c9437a852503460bc4391822b01ae01ba2aec52d0a5e1c922a5c26d053d15262bb84ea8a7715e4151453783ea1b1a228c85f021110de02180dc854b0fd421b84510549148e1a281cc886f11441fa84368a2b11f420f44ed89fe13dc2838a2e87730ee469544dd85c208bc69843b986f20ee226ac5090a0e1faa059c0b3025913460c581bc898f133401044b585c20c32256c13d19f5025e04b8056894b149c267839909290fe624083f880f3010403c41c789be071a250c48702a5))))) (q (q (q (ReplayFast.packedGroup 6 0x10262da81bb05c2006c00f8409032d1ace2d68581068a148c35985f30c0216ac20883f50d85193e35c886c895316b4327435586aa12a2364c267028d0a3e176828e8d8b1a5423c46c392ba0bb441946b7910a116435b46ad8a3a264435689b88d830aa447446bf86160b721d6c22307591af617688788d770cfc69946b787ee1adc1c688a68d730fdc1c684590d6f0cfc1f08411075217d434746b587ee11e2358c07d02a11ab61fb8cfc86a7005c1a942df8b5a0b7a355c64910f20bb440246318d560ac431846ab8f520aec42d46a788be2712352c45911d91a8622f89548d3b117446946718ce20aa415587cc85730adc15c82ad0f691a5e1fa824888a71a5c22c845f08a51a5e34e845d0d2d1a764d9845713851a5e22789e488a7114c4db406d890a0334237806d083d1a4e3ff82ed10d91a26449848d1115185e30b88788d0f21ec17688068bcf179c43d427584ea0b72091c12303751a1641e851d106909d61398275004119e62d785ad141d19de1c680ba8ce31ef415a88c28c7f0bac31f466988de16a21cec485073902ee24680bb19e9198617582f1104519660668e048c43166447945fd855223822c6c5951aad123e181825a873b11bc338433985ee05a418a42df8b5e2842152c2f110a109661a18a34840711640f1c5af091d0686181831882e303ec18c413d948e13fc519411988de292a036c56b1aad019e033820300da0464453406d8cb20e74199833107aa0f4408c80670b6a0e242c182590a5a093c09e8a2500da078c28c86e5090a05c433c85fd0b5e342c67a406d849e160c1ce83330712283c4be85af05d6354434a82df00da0ce209ec65904b2093c08c82a50232093c2c6824f073a0c9419983310232019c1c4813d098a05c209ec24f0b5e160c6a882b70d2a0684036813c8bfb27a427a89ec84b3196408c839d003e085c192833107aa0f240338621034e19843348259016a17f421142598b060962310c6590c4119d617582f1103d19c606684248cd714ac372466985e60bc43ad46578a5a0c82036c5b500d904661e483d5023217f62e085528233019c08c8657073a0cc42fe463f85e2206a2c9c2f108b7068c22d41e388c6164a08cc119115a019c31f81e30a5a161c242832083c7196431f824f073a007408c838903de07f40f1463f8cb2019c31f8661873a0cc419284c48c7f196408c8a3b0b0626bc42b863f0f49192617582f1104118e62cc84cd0af5046608c86668c430e741928331003a007c0338217098a07ba2a3c80105da21c20ddc21705c1043e087887a8233019c0dd8657073a0c9419884c50cae0f54127839d003e085c199801d07a2049c31e82e10ada13941278657071209442a381190c91151e15682b90f7106ee32c839d064a0cc40dd80670c72131624280cd084501b6136806c837715f41c4812f05e606ec2618659073a00740f781fd01c506ee1e880670cb20e740dd820388fa151a0ddc12f003a07bc0fe833307aa0e24179857d098a188409781bb143605b4101465980ce195e2c3852b09060c82322c38306fe0dd4673445b8dbe34d4316827f08b60e4a279c5010f2d0466179857d098a07f40d384f3023218fe17985ad0b5601a40d1866089e713cc4d3416188da0582306c1a30dbe176e31685d1868207322a5c2a91019151e1e485da88b70cdc05a842280cf116c0338d3f139a13d44e844938b0a16d413685950af5116e22d83d5079214ac2a9445b88b6019c1ce801f049e085c4ed81a70c8a221222dc0670c1a019c44242df944627cc67a8a0e85a70b4c35941c587ea278205cc1c50eaa0bb43af40b785d60bcc178875880cf1744296852b073a007c10b83c90b82019c25d817d003a05e40f740678ba214ac1ce833307aa0f4403385190cee1744033852b073a0ccc1ea83d10a3214b42a585ad073a0ccc1ea83d10a3216041c480b70cae0fdc05c85f90cb20bc432f88cf0926269a05cc66b05d60b7a05bc5811092286c50289a105e20fdc687848d1a8627aa033c5d10a5614b433a85d10a5a14ac2a3838901720e7400e801f042e019c162863f034e116c32b8669016e215c17886708cd316b44218669133902de05b82f10231195e2d6883f0cd2265a22dca3b044f0ab447c40b9915a21fc44e8899100e224c1a2845b0cae0fdc20882270d1e01ac2f982210a45019e162812f03de019c17980b90ce1019e03388ac8cff0f846764679940213d45034677946a13d451f4675942228d44538851149628944d585af07ee0bc422d8673868a0922325c4590686104230cc5b51a21152e44e84f511450b7e2d68581098a16f40fe8605009a042c30c82de8a73042c0fe82e0891f0fdc1244329855a202a121c30303a6152a0c3c2f10346192a08cc2ad101d02de22d83f70b5a160419481870dbe3544121868d0d2a13cc2098477009a02dc24785390232366c35f464f85da16f231fc39d003e085c2d68581071218fc327866b05d6354434a804d0216186469b46719476215c32f89ae8cd716b4411897912a219a6178855a8c9f25ac4cb8a05107e0bac32f463f900e21ec17686568bcf0aec3d84259942228d431f85af0c9d02e617980b90b5a160412c86df1aa234d43468695055a140c47c8a050bce18f212cc5ad0b0220fc12c8842898b061c2628a308c8f11fc32346678a0222720f7c12703de) (q (ReplayFast.packedGroup 6 0x48c6a983018bd22272115c12301ae061e4bc82b111f105960b2831e80cb01940a940d78246035c51d412381ae048c133826d0602061c1158894830f14e42818187090a0c04091826d04ba15e422d83288a07035c180812304ce225c2bc8187090a210412e845a830f061c180812304da097429c8329098616b42bf81a305e20ab42de85ab1aa21b7c46985a10c0217cc2d38d35063a140a29cc3010246099c44c430182460c0429c854b0602035c525454b84da189a29cc1230602099c45342cd83460bc416681cc86031404180445b898616b42bf85928603061c6918187090a130c2d6812304da09742bf80d7060214e44068835107a163c1fd862f0d32116c342453981ae15fc091825d04ce09b42d684c3030e0c042bc8539090a164a29cc48510c622242c7889107f618bc34c851d08b7042c0668e108603035c180812304da14e406b83010c92061c24284c30b5a048c12e85790afe116a180c12304ce035c180889082471404091454789fe289a289c57505a9131e2cb857b059f132c26341238246035c5154283868e108a0c8c01f0379048e28081871a46144c06b8147059e048c31e810b0b5e15fc4fd88ad0da6215a091c51301ae051c0918191115a042c4fd83fb0505064669882e1093627ec4568857120e064424681a301d632141488c32859f035c2898147115a16bc0c382cf0216035c45686490b5e15fc6a886950a3a27ea167c649090a15fc170885703fa16ec30885d700ca0b3a29cc54b10410c060c3858701ae15fc452880511120c0424683fb1a1e21f4110852389fe22a2289c0d7142d12864b482ed107911d60d681b50041105e3d882ad0f7d043e08782ad056e2312152c2b112b5061e06b8a3b01ae215c15286c901ae15fc33c88ad030e292a208c8ad130a0aa4483439d8b363552180c6490d790b1620281c2854b035c4ed428f868a097c31a8416850719e42bf82830986213c3698a0e85070a3c178868505062032147c6df0b7a0b44302851d11cd0a0e168869884bf15fc2d68640844314ac30c42058822080e2e381cc810f021c1d4413f85a6148a06bc0d71436035c09f8a24829716b42ad413f9a86035c09f85f91a8e16b4261857f13fe210c44c820505e21b7a09fc0d71a8e097c0a5820304da16b42bf89ff13ce26741fd8d51071a1a5409f420381ae351c11089708297035c6a3814a8247006c091414b890e052c13685b50cd6097c4b889ff0afe16b46a886951086279c10183fb027f11ec29c813e84bf18fc2a3422191de0aa444c414b92e2210c26185ad0afe0bb40a586df040b23bc4f3839d1131080e2d688991452068c116414b8bfa2232097c0730941035e6a182030bf2088406b8d47058a04bc16f830f13d6281451a889d11f20fec246858304be35441808695146214742c8814b1aae273206bc0d70442080c03682df0afe17e4187812f0b6a0b1410285d11aa21a54141857f0dbe354434a84c3051e144c35683f7054a052c6878990854b123423a88370cbe2642102c2df0afe0c3c0978d510d2a0814141ca1113ea275428e848d029508162bf85ab040a354434a86df061e04bc26182a5051e05dc28983f70d6a343c085814b106e26440d184870d99052e36f868d0baa1aa4226814b1a92129c14181550136183a289c9b911b20e761fd82d184be163c31742a5898615fc36f828f091a13fc4fc428f93c623a44df825f0b1e17b206bc57f0442080c6a380d71116229c449868907f6354436f8d0f0d2a1a3443f851d090e05dc361810b029908866a182211a8e2124178889c8443080c2fc82d11a8e0a3c2dc85b7054a130c11082f1106e20ac40783fb071a097c2c78d3b19e90886261888b100e21fc1c68cf50d321a6c31685f70a2608840e68523066e0e74442428f9a8e16d4243866b09fe0a3a168cd4705a11746243866a8a37223c178883a85a320fc1788892854b0a94453428f91560bc442a42039a861b3c101828f140a351c4d08a3513d622741fd848d0b06343a147c2030cea351c43982ed1005080e6a38203051e229c154835b12050a3e3678d470c1a0a3c2bf82030cc20b7c2d585f305a2174428d86b91061174630686cf1a8e0a3c2bf82030cc20b7c2d585f305a2146c2e886b685a321fc4d5882b0346073428d83431315080e3678d470c1a0a3c28d820312b50a3e147864f0afe0b7c3308d510d2a1a1c42882d1106d1a1e2bf82df0b5617cc6a886950b76184434388a713ea068c28e82a90216240c13682e103fa08a2343c38d19ea222c2e8c1a30ba1198617586868c9f0a3c349857f05be16ac2f98d510d2a161443f8991135620ac0d1851d0552073408588cf066e09b42ca839d081118366a386cf12d615fc16f8a11107e224c4cb82ed0c19156e1c6855a8c6b02d40ce82868a23010c165428f8afe25444b2896b12fe21ec1fd848d0cc2343a116c38905da15fc2dd8611045a019431a85ab0be6073428883370c9e0a3a36bc33707251b4e17886d28dab285428e89f88da7342c28e46d1819a11bc20f46cf8b6a121c33582568d9b08b4032814e8d8702d4066814b110919d617582f11039078e1a181e28c9f0f7c1e042038c9e21dc1a186750405193e32786b910321164347c34305e2078a320c6410dbd196e1c68345093a12b4347810b0bee196c1704697868a1a5a349c2eb0d25) (ReplayFast.packedGroup 6 0x1404412455b8b12156a2afc0d305110ad626484e684eb011c25040ad84ea02b4010425984b2157c15582b51189157e43d82af10c9082e295820a8a3b044c28e44ab813212aa2aecd4d037d146e2af855c8787149428d40b9890a1b4205bc0b701710bf62ca82fc82e708bc0b943c1878617041e045d18afe17522e3c1b11a5916e6075826b0509145623685148b6f143c68384ee838b01c40e28b9a8547039c15142d58b32074c16a45a781fe054a22fc59909d50b3622f82cc8b43100c096459384e204b222dc45b1309163e136839c8ac706241ce455b84ca070a114c2010451152e2d885ad128514e62d785b1125d146e29e850e8a07341c274c3d1071512a60c5821a89430c94010449d85ce0b94403449393b6124c515431f863e26ba249ca4b135e1ae450b448b8af20a1222fc45f0d3907660ec839c875b0eb442b445b92920be4483445985760ac43df41c586d62e82091c123038a26f222bc599068a15ea204c32307510ed63df87c905f21f3a1d6ca4b040225221d5c21509b103160628020875309a41358020868b09bc1388020867326741c689fe84bf097c2f887f9056a2612194c12d02a10a3e147845d0d4d0c7e19f89da862303a414e42dd81960a22168c579053d0b3635288d685730ae44ac845912dd0ae622e86a0851f276c22c8a2a84bf179c45642598f6213a43e7422187c20962081c1030441096619f845919d50886338861682070ae4318406180c2040c06b8481089605ec19c410380c2112c06b848102060fbc110422d89fe214a081c0610b4611ec030844b1a96040a0ccc3d31a39040e030819901ae112c08141998d920664030845d0bc908ae22e845713690666364841101ae05e422d40618b6a035c24080610b0e09642e1822b0a62066406b817b090216d42e784be845708ac06b817b0459040e2408d23019a05e408181b90299096606b8257033205e406b8481027d080e10188ac845b120419c4103819a040a115c46d01ad089e42581a3114108860bc84be83c715b46a0419981ae11b4030414f86460d9a0a5c4f514810186280806081c71664273406588ea34b2030c06104ba1594133826d01c6053c110814b00ca22b40cc8901055609443f9419983c60d0c0cc82038346215a0f1c8e7055609443f0406581ae05ec240882f13a6262444181a3098626f41c68341059a0c4405a806482971594110826d04ce1aac2f7814b0756080c0f18856840720f4113899482971aac0a541e3834606641a28632829f0184071847a829721f4452880502962242071c0d70ada0bf2035c95b110a0aa446c40618afe035c24085b500c2053c03580e30cf2080c42789a9141e0d141fb849d0d1a08ac11683ed03c508b64278531017a1b7c17888a4845719e416e420381c601840a7806b0406196c4148343033206740d18d2d10f9080e071814f00c201ac06b84810b6a080c1f68531017a08aa101c061029e01ac07181e3040508ae41e899511220bc4113c1a304bd080e33c82030cb620a4204894e840b14c42e142038afe128441e89950dbe097c34681a3051e2242071c061029e01ac06b882f13a626244de838d01c60f7c1a083a90d0618b411681cc81c726244e9848101c605ec74040e3937a0e3426185ad0afe256417683410b56038c2f985f5075a07320a7c06100d61b240a789d3109e283c34788a4829f1b240a780d713b6078c1f78a17068613fc0cc81e590a6068c45441e381ae05ec2408e80829f276c0a7884f12fa1024507414f93b6053c29585b5076a285c35581e28333080c24e414f93b6285c1fb822680d70bec06b4061840a01840358a4b142e196c4d7406b840a01840cc86790afe26dc4e989890986053c08589bd02460e3467e86990d3617dc03581fd034e235c16881471105053e06b817b090206ec170814f002e07920ccc67913b606640918679135e196c16e884e83331284115406181ae12042da86e50a6201840bd848108e204fe1f684be80c3035c0cc810b027e351c18f89d507ee096424e868b0d2a11e42458060863f0b7c4c989df1376146c34b413f9a8e04fc18f83290cb6252c34981e28653254c44082a906b6234218fc3fb0332042c18f865b12a221fc154835b119d04fe09f89b11066263444381a30d6504fe4cb883f137e224c1a283f5034604fa18fc83113160ca467e85db0d31066606b81bb05c21afc0cc85630925081618f820508f6035c1f7852b090205ec69084ba891f1b146a8447b89fe2932102c205149508b60ce81a31a5a220a102c5b510ae27ec4ed83f5044e14ac1da88ad03460d0c102422790ae261417686790afe035c2408a4d142e12a42ea86010c0a19b420980b5044e042c23d822d033a068c14388ac863f035c18f817b08b71204238833987d212fa18fc31f067227544bf840910a10ce62da80d7090219ac18f84ff0672260c42a840985da078a19cc5b501ae120433589d90672164427889d08673035c2c284810812042c2d7857f1062256c4dc84a907f6181423d822d065306740d18d2d11090c7e2da80d7090219ac1948591063e13d4504431f89e20c7a194c2fd01ad0c7e69f8a0c85bb274c4be89a905da19ca115c9e10d2e2652113c2dd06720532091c3f707f626da06bc1230456035c1368267044d08ae115848f0246035c0a38227844e2272115c22b01ae))) (q (ReplayFast.packedGroup 6 0x17dc1d7850111690ebe15985010f8909d60698289008e189c0a1826b0c2209d401080d30512011c19b81430ada355c2bc8d450506244c0dc8813126e0f843b8857d060a16bc494427581a60a2402383370c4e35140a1856d1aae067413585790c22140440a827500420a0c0dc89150ee60f8403483af09ea1424341893d0c5a0e940e689408373034c6a684851a461ac40bb81530372136a313cd45028615b46ab89330a0224c2308c2690285178e24284248a1313fc4a244fd8a02141c2f1413d89fa04f20aec61102b91356284850109aa142c3f4460186d61802307c57f0b02272a303ccf90845138e1b784e28bff17fc47b87b9057622fa2ffc5ff0fd60abc4bb45ff85660ac43e5455b8ab617fc3b382b30ef517fe15782bb0ed1156e3a3875105621d221b7c3310ab50bfe17f836f17920e9c62241ed83da025a0abc5b1129105560aa8b7302ae2d9a2fbc1b105110f1622789fa877f11fc1f78079878a01e41df420d87ce08322f5c8c505661f3a14ac1ab03660082048c0910529179e1ff811e82c7289c0b187a08bc717fc44d45d38a021e52057c0af01d517362e08494816302c409545938a022862105c5870415021e24683e1010d14ce06180d1004112f625e85328233121408c41c78b2e071a141c4830505160e0c781c08ac711942fb452d8b2e158a1d2c52507490b261ff82c88817160c20542f38a5a3892047c2f3011d023600a808c8abb09bc31c453b8a02181a196c323065a108a0c6c043031911de2b5853a87bf129c23b83df0712183a299c0d70a5e1862279c1d5033513b62c080a4891f11b404a41138226123a190c52f0641104650a81130f45043e087841089c7091c2eb44e185ea198a26fc483083909fe109819a84c30984172827e83c7078c69644db806a040225ec5270c3102fe181826d017d118e6a681ff019e0b2a218c343022910a61a18341130d0eae2a683aa880b15342e143a387461d64171875687470bb4173876c871b0bd41748814822b160408a437597320e8c5cb436f85fe310219ec3a11a9d00fe021803f02a102ae05585ea85bf126425e83cb0881046616f811908de11944fd411985be120c08c846f135d0ce600383668233046416f847d08960ce423783e10cee285a19cc46f1455046608c82df85be140451a42df867a0dbc24182df06ea11f424183390afa112c1c683e1041a25ac28587e30a0e094450a436f86de120c1bac50113410dbe1ba836f0a0228121bac47d0a02286a1b7c44b07c202ec280846513d50cf63cf84830f0e11f43c983e10f220e3422584f30f4a118c05d878a8413165c0e98d5501d215e410442f985f233dc32e8314864f13b40a5850109f228b20a5c4ed146e13b40a542c7803e085214fc01b002a06f2143c52b1a0104762d9811c848f179c0ff41f984ca033c143403981d211a40ad81d303aa07fc01c840506c6111201cc0390305071e265836309c900e602180390209060e01080c10ab9056e132839c81c312344fc40df84da164a043c38d010e0b1a04dc46501bd02660108cf9068e1752027c5770ad20a7a007c5270075002e2e685e2801300245aa837901362eea004c00b177600246af8626801700241e58bbf1abe0dec5dc4009801602645df83cb03be07e45d881f7001602645df83cf00122f12005c1f71766003c0058247177e2f141ec80e0801f003c5e283cf07b203845df400f83ee2ecc02781f91762077c1938baf09b60cf46f281831b5a056c5e183cd08620f5c5df800f1781060e5d984db0a66018c39f84e9177903861b88bba81370f2c04d405189c2138c2bd400b848e0f3c5e240099766060c5dd81c70c6e18ec2e98d290cf6002c2148bb31776060c0e386371a523794123804f064e2ebc1e68bbf0132003c5e080f708622eb46d682910011003e1b78bba8017091c26f804f064e2ebc028800b001e03845e183cd177e02641b786d908622f02070c0e1175a03dc1ba409b870a2efa04cc099013618ba318c18b045e085a317cbaf064e2d52004c0091ae90c9e1938bbb01fe0dd61ba8bc0864f0f2c5df83830c5d072e19381ca8863055c07b8bac88532f0c2188429175a03dc5e0462f81fe2f02313c36b17710d360fb834d00b50e3e1c78448848b0b9c13182448c3b25ec49f82f911f9185e47c897905f224e221dc43b087215ea221c59b0885183e24383be8c1b0c941a8420d85de083215ac53d0569181646c891d05f2256a300c37b19e117f62978d108bf315b42bb84e488ab0de422a45498ada152209cc139086513be1f985590dae1752150c1b105b9075e216810d0086075a118c4ef07a21252114c2311b8503d607a82a0842313fc4eb41d78422084c0de41938d8e075c0c98d2c82bb0b9c1144017802e1b9a0aac15d02aa2da22fbc3ff0b3603a422245f58902049a01ac03500f917c601f807c85930b2423e84610bdf011420e42c787f60b1a1e1c4c9078517562428422874b14f401d42d18ad60b42111c223074a175209bc483084904c609b813502622f6209bcbd1026e31222f6cc0d0266304a284c5090fd613fc3fb45098a12141451b4197832e08522f4c015003a0d3a2f3c26500860a122f2c0e9020d070602381c08bab175441488250866164427a88268bb7187469645d78752008406082848ac7132c1b184ea83b309942b181d88bab) (q (ReplayFast.packedGroup 6 0x1f4a1bccb85194e0df465942bd83ce1b2c15e85c90bc202445f3837d17d90a366c485f5017905660ac8291051a30fa0acc15919410d4629a8378820b16e4082422b8456292a0c8c19106a102265c48b8516e202245c9463b857a1b2c3298b6b0d222dd204bc0a5012e162e2c58a4c8c1f07d41b0838b079e0ee21bcce21051107ce0038020812f10cc2b68d2d050a0d6c2d4860f02e100961bc81f3004a025a307c30d09bb01bc26e41758a6a18ea057c285015e040204bc2c30b92178404b80910c1d011e0aa82c30ca6106c2ff8639012605d2022c045008e0a2231fc091070a0e045fc463b83c603f4144463996ae2d6c3bf8b5886f30e141bc8bfe8c6f13dc319c4ff1461183e5ef837317b517fe5b48b790efe2dca070c0e1145117ae2bb83348bbf2464100882c8b470804417445985fa11c40f1853508b1162e27f8a3a81c3038450a453b861a0c621d8c1c3059e115a179c07b05e50d2e1a5858a875f11f4069848b083d0b8603782e086b3255c4af86bb12990d2e17782e30ec9083e67c820f06950cf613383ae852f14ec19e41ed8b660d62071c4cd01c500a601481ec850715f430740af852e02ba0dfc4010505044e2d881128073165c01c4183830606fa025c04b07610be617182f88b1722bc17487668a170cd42b584ea893b01cc024447581a6122c28a40db81b611d414441d1875212720cdc1d10335137e0668485029912762eb801b00c90ebe1d7810c88b305f422841f1836a07c20cdc20f0335103e2078cf888ab05f4084440f841e11520cac565032905ae48c88d5138e20b4207895681ab12740b540c581aa06d40d680c488ab07441a540d59a5a0a2406a83a8818b0ea40628284876f11642f540a58b3e02941db8326882300742eb43b789f2140405281f90a7623c415882510c4d0b762088946859b11541db42b9940a12344f540a5814a07e4122c501030d029605280110c6e1404285416585720b32052c4c70b4617fc28085df02ca137c319850b048a1b24152810d016a0ac42be858b103a1ddc1fa82f50149091628085df0a1607e430b857d056220744ba8245121500ce2c4814701960b742b980328bbf09442ef450b83f223e20b2c50103f20594128850a8c6f0ab433345ff8a0207e42cf824f049a17fa31ac33f133d18ce31981f90a02141c47c8a3904a20ac44bc46338c66167c26a81f90a6e18d2319c6330512142a31ac54106ca0e2a319c1f90a16033c6968589032a0d8c1d4450b83f2105e28584168c5f12ec07d84b6816714cc28a402388fa161c066817908da02cc2f184bf0cae008c0a9462789f225ca2f7c34b0c0d0e8e1d185ef05d20bd440841bd803e00640de4625802a01f20fcc1f90a0213e4518441d99f215ea151c3c3056a093c68340418082054a06dc0db054507e60fc85de868f120c308841f083a0d1c29946118906100467c8533069210922f8c4cd0aea132c299841e8bdf0bbc1d145df8a1614043f644af8b8212bc2a945d38a56177a164c2c90ba5179e2f7841e8ba70d3c2f345b787ae0e2a2c5c50112bd028606680a0860301640fd41f9898e0944280830103a6166413881f909b502a6054812a898f140426344e184da0c0c2c5863c8547031c010427184e20a8a26fc5ad1469136e16782d4898f141c51c41f9836a07e2223c2651a9a111c69644038156030426343f988c2179a019c17900660fe414385f08743136c03b83a085730ac415c43bd822e0cd205dc47f0675004606980bb00210e9e0698d4c8743121420f840306510dd61ba83bd07420e9c5b044db890a107c21284030802136a050c0a10131136e1a780410651123e2ba82d48167121424780cd02f202cc0a644d9899216da1d7c0c100c90b662d78d0c83ab0d1c26f412985b204a2062c0d50189038e0ea80e286eb0dd45af43598a4e11fc05e430583e607a45c2427583de0c220dcc0d9091617520a1c5810c4902ee0a1828904d611d405d8289033a050c2bc85f7036a0a0c0dc825104ea141c2be85b10ba6140442284e1133d09d613a846f08da050c2bc828304a20a240da85f7037202ec1ac857f0a8e13fc4d6834108de0f8442b87a50b620c121acc27508de28ea196c2e705d21d720b9c251064d00460b981430af2034c144832d0022108a196c17304ea050c2bc856d0aee15cc3088d450b0e17041968118867b0cf427d8505145d0cf63f584f50fdd0cb60cb83d5042a143a008c047002105ce069814304d6184414481b700420cf4196832b0bee09d40b98118867b034c14481430ae615dc13a833d046e35140f0850f0b0e04642e1433d81a6353414485f7028606dc2c38195049e15141ea8172832b15dc2b685730af20654275427581a60a240a185790842011c204841f09061454308827507e20cf20cbc19709b10cf629a83b884eb011c128835882c3093c26a40bb82c2050c2b68d570af2034c1448d450c4e09d421085d5093e11941d785f7036a020405d8937122a1dcc491892d102a0d041f0848d00d22fe41e68bfa8177034c1d785f7028615e413a842108ca112c24f85d50c4e351426d862f0b5e15f428083e10ee2248440980bb060a123417a833c8c5f140448944db8a0224a21d7c1430ada355c6a284db0a02142c3e242759a8a034c0a1856d1aae09d42fb83af09b724dc28287c6875f35140698d4d04ea) (ReplayFast.packedGroup 6 0xbec046810509a9000603785731a5a001402282fb000206c40b0400180de15cc6968001002201bc1e885731a5a0a140218005008a0bec03882510322046a038c3d10ade159c1ea84e5064d01be022817d00de011400284690bc901be022817d01120014022806f049e0c64128846902120a0402183ed00e10226071831880df0114063806f036e02ec2c4822f046e04840448319012e043418640978502025a044c0bd0b1212cc2588088812f011418c800508d2041c2b084b480df0114002806f08d21152037c06f04a901c6268829f08d2025c25a406f818e01140d6814f062e04ac038811700de0c32038c0c7008a06b4021800508d2175c1af8070818f0114063800505f613520afc46107f20c8c164414f85ae0112063c0e3018d04ce116884682570014230815e818f0a2469680450ada15e4002831901da0e3c1b281a8808b00146a180c7008a0014095824f011b09442b98d2d050a010c046412b89aa031c02285731a5a04162b781f507ca0f4422f8326818f01142b98d2d050a00142b3857100020f441e9814e80030f7429b8000808b00146a1804503fe031c0d780a3000a091c0ec82650b120b140c140c7800a011412381ff011a011400281ff03ea056a046c2cb02b50146196838d0ee501160228251018e0a5a022c08d00a20f2c0828289050a385402283d1078104160288011011a031c26a83d10496358c0d481b50cfa0f2c1e040c7811a0d94002408d818e02341288296818f0c9c046c0050b2e031c046812b050a010c082818f031213aa095c195018f001406381ad036a041414285370a9104162c482810805031e0028597051234b42bc814f07b617e2046c1951a590146002812b03fe041404681d9000a04cc1f8812b03fe35341238105018e09942c4815b00a210e404440c784ca166c2c4800707fe031c0c6408d84ca00142cd8589000e091c0ff80a3035a00841eb8407011a0774221412b8256350c002412b82660fc4002812b02de041400881a9035a06d40e2808903bb162421d832f0bad0716002835f0751053e0a78448835334b40bac1fb04d207720b7c12b000a04141b1816f02e306b40da85d682df0a2469680cf0751055667989ad07c2289a0a7c0f1087d04ce0028d4304a204ae002810506ca0a5a082c011020a04a608b82cc808b011420441058b120414008848882370f1c1b58390820b173c1f840978bea12fa044c3b90e32025c1c3837f07062e62038c1c500e21032023c089008e0db41be8cd8811333445c58373199901be0f6806e800b001413d8088800b032c00240e383fe10b41864097812e0dec1c08baa815f12142438116811300140bb80cb011101be133806f0375015e29e84d8808f2e341b48b90800b0044002402587a2011a009c48b0841001602b802504a205d4193802500ae02bc696800507a2003e0fb8548800b00940718dc300ae02bc14485891a5a15dc00985b30ada03f40ba842d01f20944134826b0af214340cb85c10a4e04ac08b81f7042a046c24d800f000a114c082808b06f607ac2838592820b325c6758c0504463322071c24b00ad02be29a802481270e640e8400f87e20f3c1e4800e804b015c0f8802503fe34b41d482690026024c0fd402580ae09440124093899e07742a1836107361394252856b0779009602b81f1004a024c0e8860f064d024e02b802503ea07c4009847303da045c0e8832701260d84166409387960f3c1c5404787b2125a012c01308b2015c0f881d1015e16a4219856d050a03c40b880fb063615a469f859f03ea38540d881ad03be143418782770126045c306814f073e129421583db0252009416186550ca618ac6b0841b0c460d742ff8047174e128c5d140938a1a0b341e883d90586125c32a86530c5617240d48d610836188c2f0863f0bfe0dd431c815501260d740b7813316ed02be1f883cf0949015e1a88056811733cc4d689d70442289a02bc0af0026015c696842d0bb615b4151829680af02bc04580c1019e004c292824f0a7e015a006c2150019015e268800c8017002c02b40af815e004c086826703ae0b82057c0af09a90036006850e815f16a4219835b0ada0a1407d853a812f33ac1c28b9a8027025c02d80970026094469682690116033c0ff85d70ada10cc14b83610329004e04b808b04a2004a045c2850ada10cc044817d08e60412044c0af0631004e04b80b50086004c0be80fb01da16a4229824f0b96038c11a8631052e0c3c13b84d70a820e2c274835707960d842a985d7011214ac1a9808b06f1038e18b80138502030402180970b120c64009810708a2038c2d4829681c70a6c14c80e30a9e079a071c4e70ade038a0f3c3d90771038e1c580e303e5004e04b8e15049e34bc15e8459018203c4146854d03ce0a042dc83d90b1214442338043061e09dc166860d07ca0efc009859d0516029401282ff03d218ea146c589012e0af4127851108ce010c25784bb07ae0a32233c55108ce0f241f245b9812e093c15e85110b1216e432083d9012e093c15e80430a2216242dc828c8c830e2c25783d7097516e62a8854f08ce0e2c1e883e4857b11cc03782bc85ff2dfc1b88b82857b025c1ad8319049e34bc14084b4851b0644166405b8a6a0a2401b825100b504166a6810483cf041c146847281170f040f382bd05220bfc3ea87d10116)))) (q (q (ReplayFast.packedGroup 6 0x135c644821f03be01ec10e8bf1196e00bc0c281a50c5217146ce85dd07fa024464e834d171500ee00881f103a20c9c2948543073600ea012c011049a00442e38573004a000419d81f10a5e074413481b10abe0c1c0098043014a01bc03483bb1c4901a613485770af206c403481c7064d01be23984530936001467240698a5e151410e823d07660d8419a404383e200940e884a50a860c9a012c0110362157c2e382690bee000418381f1004a0294179845b022e0fc418f8cd1011633cc07d816318d9009600881b10abe171c2948573091202f2009c12b08b50046008816700260044000830703e21624012828703a20e5c02a4025804a00040348043147501a6000801108ea045c01281f101020c1c051850109ea05845f889a5109601a43cd40258002004423a82830026025c0378117004901be052845b0111009600080a508b607c40088475060e05840e8801f0436009465b40378dbe180c0464025814a0eb2009c0110026059c1934013802200940008013006e029400884750506116c04484750506152c1d186df0c5a029422d806f033a292c0cf84ff13b101be1418d2d04ba04f42848207026500de0f88093099200dc0d680e0802700440b38012804b11c42174013802600040c38a3a8027004c2d48025064d01160e6813c804b004400983af085e045c022819d000207c404083a3060e14e4012806f018e0a1405880c108ba0d0c5f88c1d18a613fc09340c7833a14e406385590afe1b7c34680b50bb2033a022c001002610bc00883af0afe0e8c14480b50a721b7c3468045018211741a1841507ee285a060c0c111b1033e28082108183000415289da80df116c22e8604808b045c1d1830701b6116c0b08cd280270004008847108da112c1d18013033a00942808156804b140406381610ab20924108401380020044238846d08960e8c14480b501b60584037401180020e8c1838013002200942a585a90866350c225856d0b220a1469680b5033a12a4022861701821b7c2dd868d0c2605ac27682a70c2901161d1854b0afe1b7c31680448183160458785df138d011e07e8174808b13d408d814913a10096012814b006f16cc1448d2d019e15e42b685770241009601285a900210096008802502e2176a012c1350026045c0008589003e133c08e8037004a0fc41838046806f000418381350032020406080110b12004c08e846b08960e8c14480b5006e01142c089cc808b1b7c3468359008a1e5c1068a1a806f126c0008307022e34fc01b8c8f0936134c01b8cd4826b04d4008411d8912047209ac0011a7e028a046c9d313521a5c4f94089926e23dc5198263029d0046044819d0002004c1d181650022055c1418a4b0dbe28ec316819f13b500460088089036a06b40b78093026a02320b7c1650002116c0098011011206d40d68307026a045c2d981ad0b1202341e884890b9e011e29a804682cb000400880a5012e010a060c5b115021dd448b8069102d010e28084f90c4e0ac447840118b1600040448013060e0294095814b01820fc408b816519a63384280804307ce00420a5c1b5035a024c0708135899e175a070c21508550306009847300020294095811707e2030426483268183000405285b3060e16240608285087603f402340c18112190c0008307050202c428080c101fe09043cb40c18002011c21e817f020102260448d2d04d215dc2b6825d0ae615e414480cf018202d40008013074604d4141814b08b6055c0b780e11496053c147843082df000422d80cf01820c1c046812107a2128451d8161199a334c1bb8453072a2e2a0b0c341068626220a5c001060e029404683d1094204ac0b28cdb06d6334a09ac289016a004c2c580010746059406d4089889634b413485770ada09742b985790512033c05a800100260e8c09a82830296116c0ab80890242292c0708431029f24dc103884681c3038441740899a5a09a414485790aee004c09a814b022e124c067808d07a202220a5c0cf0182029404683d10942022604481d0826b004c14480b50b16000422583a301b504ae280861681b714e406d41218b12024c293819681b715f436f868d0a02141c022401380020c1c069855f050a06b40da85790ada09ac0908d5708b6036c0df8643016204d4232809b00261704204843f079a0f6c2a9812a826b001424d8c5918422fdc09a87a482570484069828504d615b42bc855f036a06b4000830708b6036c0df812b08ca004c204843f07b617e40a5412b800a02c424d8c5918420fc43218ce317ee33cc093c1350f410486069828504d615dc2af81ad014a131c046839b01b5046e2aa8559098213b44e8410585ea0bb43bd40e386e20dac66840e193a6081c48d40c78afe13fc2d584290be60e4a051c61d09ea185a04bc3c3074a14f4281408d8a4a0eac24a4089899e0e6c19a4071824e1afa012c215004900de01b80e080df14e408a89da80b7133c24b404593920a9c5014037806e011427882b8808b283424689f0806f28842788a1a800b28ac50b848d13f5000600080050a6a07fa002c00500b60002002c0010a6a00146a18d2d00020a2401b83a9000a0d342968326800301146a98000808b00040a3800104ce0c3412d40438c6a2722008c9c1067e2662000c005008a0bec000801101460582008c00100de15cc6968045000a) (q (ReplayFast.packedGroup 6 0x9b424781fb00b20ec2030c465041101062cc81d304e2001c2c3809b006a16d42e1853103de132428b84e6806b02dc2bf80551aa21a54002849b07e2215c45681a3193233cc3d08a2713ee251428e8a12803f007c125801f006a0334242858700ee054429785c3013a04746bd8e0c806b007c02081ab036633e405c8035019a12140d981ab0c0e0d3c67c85e90b0e187c082866506510106036801f03f200d402a8d23000a126c06684850b0e001c2cc81d301be09c421380c90b8608cc11c8329018a054c13682db066e05a417b88ad081625bc4b1894f12fa021c4b44035849a0c9a00fc0cd006a06fc00f80bd00e60d14128806d0132039c05d8326806b007c24280cd02ee053405e825100da089426285a104860c9a00fc1f9003e010403e858d000e1aac691800500aa018401a407d8b1a02840464061833a03342c6857f0b5617446a885f30d521a5427782d90712018426285e3091e112c193852b07bd01860ce8007066e160c0e082d5031610ac0454041819a007c0df858d03f2001c3558d23025203041a2849b000a0154050808d008215d40308cf8808303340df8d2306ce0254225857f1a9e22b40d18371192100d62c684f50142282a00fc58d03f2001c35580cd0afe215c01a819d00aa16ac6a885f309de1a540fc858d1a4600140668485003e042c23c8a16806b16340fc80350aea15c41f98d23090a161c003857f0d56001402a804101ae095c2028525092a143c1c481fd05b203f44484041806a049c67c805903f6074c00e4035819a348c2428007012a175405c86ab000a015402084f500690106225857f1a9205a40a9804100f900d601a8a1e818307e40608856810315e40404129819a01641a4849c824f073c18482d0818311bc05c83470aea15e4030c1cf05a20c2406080608177074c32640ad82fa12e41e68e0e813303340df8177017612140a68099039e04b40d380ad01ad04860ad800708c5038e13780e280f314ac241846d07de191c1e9807880af0e941e88056814316640e9848f05aa09c426680a0806b121406681d303f600d4017411d8ae615942fe407580b201d208dc5b306de0e92089c1d30622163c18440f786ca111206fc1d3020a161c2cc827100b2037c136840f0761037e06683a101ee03fc32680df09bd04162b98d7b0c41032629480c78a860192059c46d01b2120c0e9859904e2161c2f8829501660c242da826d018e18442bd40b383a61884168826f016501d603a80d10692012204ec567013902ee064812e813f02ec04f812c81fb15fc0d18d0281e316cc10540e5802e0702071c1cf073902960fc80a481c3057c2b140a5848a07e405240cf87f6033a052c00109fa02941288416807706ac01d40c7899a031a06dc00703b102c626680b081b310040ea40cf85d2044a063c2730335031621180490bdd010606480408183073c13f401985ba006205ec4850cb1027e312809e817705ec2408312816309bc279403581fa00d2056c303042602b414e40af834e18f411d85610539029e1f7862e814b000400383b680af149402b40a388ca0392032c4c90461010e00381d6807f33ec0dd401f807e1ac2006c74d05d21f0a003c589003e028c2da8267001a16640e9864d1a9a07fc05381ad0396019427180070085028e00f8001001a0994040c1d306121692038c0810ef60ba44874069936e26f428e89c280b70bf4193401f801a007c6a58069001a007c03882650b2a03c4705401f80b6007a04bc57f0d5d024e4f789cf089a287a046c4f5143d002609885ed0011022e1c981cd098228f2044c5b10b5a2502040c2ef05c61dca03dc59903a60ad2038cd4d001901a60ff800c80b707e400640558b5e285a012c10510420414012404788fa047c2f38680807713340cd403386160b6a017c41f0ad6144a008c3eb00f10036008800d0066011a006c0110d92003200cc6d51451003600880c5005e0934008802f007601a400680a500320c8c02a801f803a28ea00cc01f043600040528307037200ec22d8a3b0032071c00ec4f514890066229847319a6006465d400d849a003200cc34300b5003600c801d003e1494006402f802200bc01d832680b7274c2d1891a805f01a401784a5014a34fc2c540558bf2051a017c055005e0c8c00881b90002016c18380710c6e28e2038c3f109fe13d44d18429143a0f84668405b8002028a02ac02f065e0c8c00881b900e201a4000830706c60fc402d80a51a7e114c239845b01163382017c01100f60004183802f00aa02042c48088810300bc0088081028d0226057811701b217dc10240818af217aa017c069066600ba03dc069099e01ec02dc4950a520b1c02d407b80d2133c017c02f0a320c941f88001060e028c0718ccd06f63362017c325066200440dc83f10252004c23981470ada00ba034c3d900d101c619580c480df16ac08a82490be60c72034c00100220f540238307028e15dc2bc80550b1201a4057840480d30cd40624047800200441508256806b00d42d340438996142a01dc0cb027100be07b83d308910096177875c8023004419e801d04ce000403840138c8a1804675837119d1004600881b10026078c00881b10bee171c0098d3f008d004e00880250b8e15cc05d8011049a00440d8855f00020c1c08b80130076029418f83270b8e09a40d881f104ee) (ReplayFast.packedGroup 6 0xc7c04b8037098608aa00cc47f1c2a0fbc053852b0331005e0098589003200746a681ff036e06bc00b80ab088e03cc06d861f0611005e009801d03fe353405a801106b6006413281f90042354c22380d3023619e426e81230afe01c46a886df0d2a1a3400b8453082500760098121000b004c6a980110032162400280210b3200740ce829f037a008c00f85b5021a347c0c6401f86b607e4012857f02ae007c42b85bb02ba2522011c3a700250086002835b052d007e2cc835b03f2015c525401d83fe004a00cc0010025005e3c480691235004e1ad800503f2004c28287ae80270d6c002825f002e05dc0d08012802f0d6c002825f00260014181801880270d6c00284d5049e00141ad84d5002e07e4002835b02ae14143d380130f8d0066057859909c1005e14b859900ad004e3f9820105e203f2007c44d0fb100262bf8016800b001c0fc800f05fa0014004824b02fa0684011400983f2001c00782fd00420016009825103f20014007801300b609442cc81d304e205f40d082fd00120fa423f84bb07b616da004c17d0496001c08b831f003204940a0807f001210dc18080dc8033092c04f40138026093400e4013802609b400782fd000a001c0fc801d003203a4071846905be12641f681790882110c68d84b707a20f642e6803e803b007402d800e8033276c1a180191159007600e800f02260bf400281f913b6007c1a180198afe0f1400c8856803f0bf400388ac8027004c00ec24d001e07e417e847a802707e4002800f0026007c17e801c803f0bf4089801f13b627ec0ab83f5089e19cc4d7401f8a82174a009c00f05fa0c9c0fc8005001e044c27f82fd13b6001c2bf801f13ee07942278016801f004c007802f1a961654018826d060603d40d040318496001c06a402f82e6001c0fc82431a7e008c12780070a120b94291402380462014173886880470bc41728814801f003c1288012801f008c6a1832709fe07e400280130046350c05f859b01d233fc07b844b13b6001c454801f001d008e011835b064d008e002801303f2001c2bf82431a7e114c4ed81570dbe1a341f183431112003e0ab800e802707e4003801300220d6c12686aa8033068c00b401389ea07e4009835b02262912009c0190686004a00cc011049a0014008801306b6001c0fc802300f6001c27a80188047114c33c800f1159004e002835b0025008645682eb1309007e1a189d680230d6c00840198afe089c049801780de15542ab82d30725004e0fc89da802313fc0fc8a4c801f15fc08a827d00dd0016002847d08da02b4002800f0046004412680788023003c1268005001e11b42c380e10022073c0e980170ad615c42bc8cf9067201640094017800a003c008846d008e07dc009c3ed0771004623680070022004c00b811f01ca07ea00bc46d08fa11dc076813e802711b423e80f9027d0046003846d08fa1454212840101ca0c041a7400f800a095c00782fd01660c9a007c00504ae016c23e846d0be2074c00780d100760204023845e801f11f423681d3005d00160078251000a00d40394005801e0944007824b03f2003c2c68011003e0014193858d0cf2120c2bf824300a216ac2f98013033a011419b806c802716640e98271037e004c02c8021043202c2009c1d303f5004600782510b1a0044193852700810046007824b000b003c2c683f103f2055419381df05160c3c16086531b3a135c0e982430106001424d8cb50a42072466581810429003e008824d00e60044126806503f2007c00980c3001e004406882cf0076055c003851b009e15fc6a88695002e006406c400f80220934032801f03f2004400980d101860b3c01d80070a36013c2bf8049011216ac2f9800f006100ee2cc85870b6a09b401d841c806301940fc857f07e2126c0028031068219fc2a340498a5201060e98599018d00c64c7899b0f0a24544ca848d019d004e008824d0022004c0df8017064e11bc09b876f068e0d240d581cf041e049a00bc4830b0e16640e98271052a0c8403a8081059e041422b401380e6004400f800703f215fc2cc81d300c20194138851b0936015400285ab0be6010400780170026108408c8422802f161c0d980590092109c11c85c3023205fc084400f80ca007c0e980110b0e0cdc00b8045033a07ec02c8031069e33e47138323001e070a020c59903a6032400840138802020414a820e8023004c00f800703f2020c020835b093601f405a8077010e019c29584830021021e02a80b70afe1b7c69a8203115a09844a4407d83f20d6c009801f0106001c03b8a2b016e15fc02a85bd0c1216ac2f980051496080c0e68337026e112c1bd84a680ef010407880128083010400940738b1a0c9a020c58d064e001c24780350082127c2c182d480cb11bc217404f81c6158c1b18532802716340fc8013006a0072009c01303f2007c00e80070b0e16640e98271091e0ad402080e500da16fc2ae821705aa09d402740418b32074c13881fb00b2136a009c013064e00d606180d109b5004e1f8801f03f2001c01a80e5064e001c05b857f00aa354434a85870b32074c02085b504da19442b0806d0b8234c426480650af60f6420c801280db123c2114041814615fc04084210033112c02a80190f4a28ac1068984806b0c9c0fc801f0b0e001c2cc81d304e201042df8061006a))) (q (q (ReplayFast.packedGroup 5 0x407d800b001e1f72011c01d000e00b43f240118896008c083400d802605a40168007003a008400080110046040405a80cb00521f6c4e2800d028500a600387cf02da1d4a00dc007003a1efc0168017003a0a4400d849b0052328a017c007032500ae000802a805b059c009402b80220c1a014c0070fba001c24687e48047001c1a84017802200040028007004500461338d2d000200140088016802700b427f801d005600a41288012803f27c427a88dc8017001c0054011800e0042009c01f002500b60528a3a803f029400f402b814a1fe2014c0a51499009644e80070fd9007e003801e804700741da40038006012a00fc7f9003b007c000801c80230044183401d803a0abc2828978803f007400f82b3004634fc4564023803e13ec4514017885a005c0424021828a355a00fc2ab003b001428288f88013068c004401b80361f8c00288e9003a0aac449401d80361f8c000801c8037281400d84ff1429006e00d825112d50076157896a8037006c00387e3055e0014474401b912600143604003800a007400d8003056e0aec38280070ddd007600182b10037006c00080050006140438982ad0e19006e001800500361c4438382b3000e1bc200dc003000a0ab438840038036007438780070de6000c157871c803b006c00182a90e39006e00287148007000c0b3874480071cdc3a280010e6216a423780031a86112c2c2805f00c6017400e869f0c16184c010803d003e008c39384ad011e006c30c86ea804716a4237872b07f6350c2d4846f003a1a7c309803d003e182c34c868d00be017404785850c961aec37684bd0e41008600e86990d1a1c2c38483fb0c961c3200fc01d0d321a3438b83f70c961c6a00ec05f00c6013467a87268037350c19f871e803323f415587f0802f07840218630802b03ac00d80150821004e002810e8017032c00c8013002e007c1da8ca100162e4c07c80ef02b230fc3a380a918ae09e435182291975002e00b801f076a02d400c8013001605a4076802b02b230fc62b87b506961d1c28f83151a5219b42f0861b012204ea005c0530032004c00b801f076a328413b8c71001600742cf855b020e00b413c401d803e005c1da801904ee004c6508c7100162fd404885e10b9200740ac82be803b00b400e811110bd002e70a8d63191a087c0058028803f38840098304803b00642ad845b04f100661838259002f10b4008c2530021004e00981930205004e21781da8023099c019400586b600140fc8a3a800b004c00b800503fe00e406d40058026354c00b826506b607e401080051a9a111c06981ff00aa0004008811b003213740ce80710afe) (ReplayFast.packedGroup 3 0x23e440783430011000e0098d3f000625e427a800312f5002e0018001000a01aa001c00b09ee000c319400b8016000c2fd400b84a20034145801d0006002c00c84f50fd9003600e80050f7d002e00580011139002e0058251000200743d8400b8026000427a84ff1a7e227a003cd430025000600280131a8600ac00040039a7e004a000c015005e005c00d8aab000200340008169002100060098023000e005c0008021003630d4005810d180e30b400e87cf0f7e1f243ee87d9052611341fa8c3f01fe2db4013800306aa10d2001c2e309220c5417c866f047e182425580028017004c011801b002e30b4003801d0042)) (q (ReplayFast.packedGroup 1 0x740008d3f114613d40124005800a000443280131a7e001c00284f711f9001e0098005001234fc003801e801300140068905049a113c00182eb000a) (ReplayFast.packedGroup 0 0x260004334800a8003004c00180050552))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24492 : (runProg 6 (evenMask 217) (s24492,get4 s24492 0) p24492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h103 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5201,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,(R (R Z5824 u109 109) u114 114),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z7022,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3417⟩,⟨⟨(R Z298 u69 69),Z5373,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1322,Z6067,Z1322,Z1322⟩,⟨(R u126 Z2390 126),Z7478,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3670⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5504,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1579 u63 63),Z6426,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u52 (R u36 Z2680 36) 52),Z4243⟩,⟨⟨Z811,Z5650,Z811,Z811⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6812,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u62 (R u57 Z2971 57) 62),Z5007⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5245,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1081,(R (R Z5846 u63 63) u127 127),Z1081,Z1081⟩,⟨Z2186,Z7142,Z2186,Z2186⟩,Z3470⟩,⟨⟨(R u1 Z392 1),Z5410,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),Z6168,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2461,Z7601,Z2461,Z2461⟩,Z3754⟩,⟨⟨Z625,(R Z5553 u114 114),Z625,Z625⟩,⟨(R u1 Z1672 1),Z6484,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2770,(R Z4531 u114 114)⟩,⟨⟨Z879,(R (R (R Z5742 u63 63) u114 114) u127 127),Z879,Z879⟩,⟨Z1925,Z6865,Z1925,Z1925⟩,(R u52 (R u28 Z3080 28) 52),Z5054⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5296,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z5866,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,Z7266,Z2237,Z2237⟩,Z3521⟩,⟨⟨(R u76 Z469 76),Z5439,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6248,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u57 Z2509 57),Z7673,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z683,Z5582,Z683,Z683⟩,⟨(R u36 Z1724 36),Z6656,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u103 Z2857 103),Z4711⟩,⟨⟨(R Z915 u114 114),(R Z5768 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1972,Z6897,Z1972,Z1972⟩,(R u126 Z3207 126),(R Z5107 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5321 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z5984,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2269,Z7384,Z2269,Z2269⟩,Z3608⟩,⟨⟨(R Z515 u12 12),(R Z5481 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1498 u94 94),Z6328,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2655,Z7787,Z2655,Z2655⟩,Z3877⟩,⟨⟨(R u7 Z720 7),Z5621,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z1803 103),Z6725,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2950 121),Z4948⟩,⟨⟨(R u28 Z972 28),(R Z5794 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z2041 36),Z6947,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3355,(R Z5170 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5209,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1047,(R Z5829 u109 109),Z1047,Z1047⟩,⟨(R Z2131 u109 109),Z7047,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3425⟩,⟨⟨(R u7 Z308 7),Z5388,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6080,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2396 u109 109),Z7531,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3679⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5513 u109 109),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6436,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R u52 (R u36 Z2685 36) 52),Z4275⟩,⟨⟨(R u65 Z840 65),Z5715,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6825,Z1871,Z1871⟩,(R u126 (R u121 Z2998 121) 126),Z5019⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5266,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z5851 u63 63) u127 127),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2194,Z7162,Z2194,Z2194⟩,Z3488⟩,⟨⟨(R u65 Z418 65),Z5415,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1395 28),Z6188,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7612,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5560 u109 109) u114 114),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1695 65),Z6578,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2807 126),(R Z4559 u109 109)⟩,⟨⟨Z888,Z5748,Z888,Z888⟩,⟨(R (R Z1945 u46 46) u54 54),Z6873,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),Z5073⟩⟩,⟨⟨⟨Z87,(R (R (R Z5302 u63 63) u114 114) u127 127),Z87,Z87⟩,⟨(R u7 Z1149 7),(R (R Z5870 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,Z7299,Z2241,Z2241⟩,Z3531⟩,⟨⟨(R u76 Z477 76),(R Z5456 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1455,Z6270,Z1455,Z1455⟩,⟨(R u121 Z2544 121),Z7678,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨Z696,(R (R Z5586 u63 63) u127 127),Z696,Z696⟩,⟨Z1756,Z6676,Z1756,Z1756⟩,(R u52 Z2884 52),Z4908⟩,⟨⟨Z941,(R Z5776 u114 114),Z941,Z941⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6911,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,Z3319,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z5338,Z267,Z267⟩,⟨(R u121 Z1270 121),Z6006,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2275 76),Z7417,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3613⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1510 62),Z6352,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2662 u116 116),Z7799,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4055⟩,⟨⟨Z758,(R Z5630 u109 109),Z758,Z758⟩,⟨(R u36 Z1819 36),Z6749,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2955 121),Z4964⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R Z5803 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u103 Z2058 103),Z6975,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3375,(R Z5180 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5222,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1058,Z1058⟩,⟨(R Z2157 u46 46),Z7073,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3441⟩,⟨⟨(R u7 Z335 7),(R Z5395 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),Z6108,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2408,Z7549,Z2408,Z2408⟩,Z3713⟩,⟨⟨Z606,(R (R Z5520 u63 63) u127 127),Z606,Z606⟩,⟨(R u28 Z1612 28),Z6460,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2735,Z4319⟩,⟨⟨(R u65 Z849 65),(R (R Z5724 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u39 39),Z6851,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u121 Z3046 121),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5276 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1105 88),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2207,Z7209,Z2207,Z2207⟩,Z3498⟩,⟨⟨(R u65 Z430 65),Z5422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1401 28),Z6210,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2493,Z7622,Z2493,Z2493⟩,Z3780⟩,⟨⟨Z653,(R Z5566 u114 114),Z653,Z653⟩,⟨(R u65 Z1703 65),Z6592,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2821 u114 114),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨Z901,(R Z5753 u109 109),Z901,Z901⟩,⟨Z1954,Z6887,Z1954,Z1954⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5309 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1226 88),Z5906,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2245,Z7337,Z2245,Z2245⟩,Z3568⟩,⟨⟨(R u76 Z481 76),Z5464,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1469,Z6284,Z1469,Z1469⟩,⟨(R u121 Z2551 121),Z7771,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩,⟨⟨(R Z703 u94 94),(R (R Z5607 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6700,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u88 Z2920 88),Z4919⟩,⟨⟨Z947,(R (R Z5782 u63 63) u127 127),Z947,Z947⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6924,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3325,Z5138⟩⟩,⟨⟨⟨Z272,Z5345,Z272,Z272⟩,⟨(R u121 Z1277 121),Z6028,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z7457,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3619⟩,⟨⟨(R u76 Z576 76),(R Z5494 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1518 62),Z6380,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u52 Z2667 52),Z7823,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4139⟩,⟨⟨(R Z780 u12 12),(R (R Z5637 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6760,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u121 Z2959 121),(R Z4973 u114 114)⟩,⟨⟨(R u52 Z986 52),(R (R Z5810 u63 63) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z2082 u72 72) u100 100),Z7001,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3384,(R (R Z5186 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5840 u114 114),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2163,Z7101,Z2163,Z2163⟩,Z3447⟩,⟨⟨(R u7 Z341 7),(R (R Z5402 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z6136,Z1384,Z1384⟩,⟨(R u103 Z2432 103),Z7558,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3737⟩,⟨⟨Z620,(R Z5545 u114 114),Z620,Z620⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6471,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2755,Z4393⟩,⟨⟨(R u65 Z856 65),(R Z5732 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,Z6858,Z1903,Z1903⟩,(R u121 Z3059 121),Z5047⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5285 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1118 88),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2217,Z7223,Z2217,Z2217⟩,Z3505⟩,⟨⟨Z459,Z5427,Z459,Z459⟩,⟨(R u28 Z1409 28),Z6232,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2503 u128 128),Z7654,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3806⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1715 36),Z6636,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R (R Z2850 u39 39) u63 63),(R Z4679 u114 114)⟩,⟨⟨Z911,(R (R Z5760 u63 63) u127 127),Z911,Z911⟩,⟨Z1966,Z6893,Z1966,Z1966⟩,(R u62 Z3190 62),(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5313,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 (R (R Z1233 u72 72) u87 87) 88),Z5968,(R u88 (R (R Z1233 u72 72) u87 87) 88),(R u88 (R (R Z1233 u72 72) u87 87) 88)⟩,⟨(R u36 Z2253 36),Z7367,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3585⟩,⟨⟨Z485,(R (R Z5472 u63 63) u127 127),Z485,Z485⟩,⟨Z1487,Z6304,Z1487,Z1487⟩,⟨(R u52 Z2619 52),Z7777,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3873⟩,⟨⟨(R u7 Z713 7),Z5615,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1768 36),Z6715,(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u57 Z2945 57),Z4924⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5787 u63 63) u127 127),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6938,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3341,(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5350,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1291 28),Z6044,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2318 u46 46),Z7468,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3647⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1554,Z6404,Z1554,Z1554⟩,(R u52 (R u36 Z2674 36) 52),(R Z4223 u109 109)⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6780,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u121 Z2963 121),Z4987⟩,⟨⟨(R u88 Z1008 88),(R (R Z5815 u63 63) u127 127),(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u57 Z2091 57),Z7011,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3390,(R (R Z5192 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5202 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R (R Z5825 u109 109) u114 114),Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z7026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3418⟩,⟨⟨(R u7 Z302 7),Z5380,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6068,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),Z7495,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3674⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5505 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1580,Z6427,Z1580,Z1580⟩,(R u52 Z2681 52),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5651 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6813,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u62 (R u57 Z2972 57) 62),Z5008⟩⟩,⟨⟨⟨Z35,(R (R Z5246 u63 63) u127 127),Z35,Z35⟩,⟨Z1082,Z5848,Z1082,Z1082⟩,⟨Z2187,Z7146,Z2187,Z2187⟩,Z3471⟩,⟨⟨(R u1 Z398 1),(R (R Z5411 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),Z6172,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2463,Z7602,Z2463,Z2463⟩,Z3756⟩,⟨⟨Z631,Z5557,Z631,Z631⟩,⟨(R u65 Z1689 65),Z6492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2771,Z4539⟩,⟨⟨Z882,Z5744,Z882,Z882⟩,⟨Z1928,Z6869,Z1928,Z1928⟩,(R u52 (R u28 Z3091 28) 52),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5297 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,Z7267,Z2238,Z2238⟩,Z3522⟩,⟨⟨(R u76 Z470 76),Z5441,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6260,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2512 57),Z7674,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨Z689,(R (R Z5583 u63 63) u127 127),Z689,Z689⟩,⟨(R u36 Z1726 36),Z6662,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u103 Z2863 103),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R Z916 u114 114),Z5772,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1973,Z6898,Z1973,Z1973⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5108⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5325,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z5996,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z7385,Z2271,Z2271⟩,Z3609⟩,⟨⟨(R Z518 u12 12),(R Z5483 u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1504 62),Z6332,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2659,Z7788,Z2659,Z2659⟩,Z3878⟩,⟨⟨(R u7 Z722 7),Z5623,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,Z6726,Z1805,Z1805⟩,(R u121 Z2952 121),Z4950⟩,⟨⟨Z973,(R (R (R Z5795 u63 63) u109 109) u127 127),Z973,Z973⟩,⟨(R u36 Z2042 36),Z6953,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3357,(R (R (R Z5171 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5215,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1048,(R Z5830 u109 109),Z1048,Z1048⟩,⟨Z2136,Z7059,Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u7 Z309 7),(R (R Z5389 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z6084,Z1341,Z1341⟩,⟨Z2401,Z7533,Z2401,Z2401⟩,Z3707⟩,⟨⟨Z599,(R Z5515 u114 114),Z599,Z599⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6440,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R u52 (R u36 Z2686 36) 52),Z4279⟩,⟨⟨(R u65 Z843 65),(R (R Z5716 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z6848,Z1876,Z1876⟩,(R u57 Z3021 57),(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5267 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u54 54),(R (R Z5852 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2196,Z7182,Z2196,Z2196⟩,Z3489⟩,⟨⟨(R u65 Z422 65),(R (R Z5416 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1396 28),Z6199,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7618,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5562 u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1698 65),Z6579,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2812 126),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z891,(R (R Z5749 u63 63) u127 127),Z891,Z891⟩,⟨(R (R Z1948 u46 46) u54 54),Z6874,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3124,Z5075⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5305,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1219 88),(R (R Z5871 u63 63) u127 127),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2242,Z7301,Z2242,Z2242⟩,Z3533⟩,⟨⟨(R u76 Z478 76),Z5459,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1459,Z6271,Z1459,Z1459⟩,⟨(R u121 Z2547 121),Z7679,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R Z699 u94 94),Z5599,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6680,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z4913 u109 109)⟩,⟨⟨Z942,(R Z5777 u114 114),Z942,Z942⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6912,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,Z3320,(R Z5121 u114 114)⟩⟩,⟨⟨⟨Z268,(R (R Z5339 u63 63) u127 127),Z268,Z268⟩,⟨(R u121 Z1271 121),Z6008,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2278 76),Z7428,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3614⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5490,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1513 62),Z6356,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2663 u116 116),Z7808,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4087⟩,⟨⟨Z772,(R (R (R Z5631 u63 63) u109 109) u127 127),Z772,Z772⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6752,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u121 Z2956 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u52 Z980 52),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u103 Z2059 103),Z6976,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3376,(R Z5181 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5229 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,(R Z5835 u109 109),Z1067,Z1067⟩,⟨(R Z2159 u46 46),Z7074,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1350 28),Z6112,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2423 u39 39),Z7552,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3716⟩,⟨⟨Z609,(R Z5536 u114 114),Z609,Z609⟩,⟨(R u28 Z1618 28),Z6468,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R Z2740 u54 54),(R Z4347 u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z5728 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u39 39),Z6852,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z3047 121),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5277 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1106 88),(R Z5858 u114 114),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2208,Z7212,Z2208,Z2208⟩,Z3500⟩,⟨⟨(R u65 Z431 65),(R Z5423 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1403 28),Z6212,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2495,Z7623,Z2495,Z2495⟩,Z3782⟩,⟨⟨Z654,Z5570,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R Z4651 u114 114)⟩,⟨⟨Z902,Z5754,Z902,Z902⟩,⟨Z1959,Z6888,Z1959,Z1959⟩,(R u126 (R u121 Z3155 121) 126),Z5088⟩⟩,⟨⟨⟨Z141,Z5310,Z141,Z141⟩,⟨(R u88 (R (R Z1229 u72 72) u87 87) 88),Z5930,(R u88 (R (R Z1229 u72 72) u87 87) 88),(R u88 (R (R Z1229 u72 72) u87 87) 88)⟩,⟨(R u36 Z2247 36),Z7362,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3581⟩,⟨⟨(R u76 Z482 76),Z5466,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1470,Z6292,Z1470,Z1470⟩,⟨(R u52 Z2576 52),Z7772,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3861⟩,⟨⟨(R Z704 u94 94),Z5608,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1763 u114 114),Z6708,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z2925 u116 116) u128 128),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨Z952,Z5784,Z952,Z952⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6926,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3326,Z5139⟩⟩,⟨⟨⟨Z291,(R Z5346 u114 114),Z291,Z291⟩,⟨(R u121 Z1279 121),Z6032,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u100 100),Z7462,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3620⟩,⟨⟨(R u76 Z577 76),(R Z5495 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u62 Z1519 62),Z6384,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u52 Z2668 52),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z782,(R Z5638 u114 114),Z782,Z782⟩,⟨(R u36 Z1825 36),Z6764,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2960 121),Z4977⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z5812,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z2083,Z7003,Z2083,Z2083⟩,Z3385,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5240,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u69 69),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2177,Z7112,Z2177,Z2177⟩,Z3452⟩,⟨⟨(R u7 Z343 7),(R Z5405 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z6144,Z1386,Z1386⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7572,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3738⟩,⟨⟨Z621,Z5549,Z621,Z621⟩,⟨Z1659,Z6472,Z1659,Z1659⟩,Z2766,(R Z4399 u114 114)⟩,⟨⟨Z859,Z5736,Z859,Z859⟩,⟨(R u103 Z1909 103),Z6859,(R u103 Z1909 103),(R u103 Z1909 103)⟩,(R u121 Z3060 121),Z5049⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5288 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1121,Z1121⟩,⟨Z2223,Z7232,Z2223,Z2223⟩,Z3506⟩,⟨⟨(R Z461 u12 12),(R (R Z5430 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1412 28),Z6236,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2504 u128 128),Z7656,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3808⟩,⟨⟨(R Z678 u46 46),Z5577,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1717,Z6644,Z1717,Z1717⟩,(R (R Z2851 u39 39) u63 63),(R Z4683 u114 114)⟩,⟨⟨(R Z912 u114 114),(R Z5764 u109 109),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1968,Z6894,Z1968,Z1968⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5098⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5314,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u88 (R Z1234 u72 72) 88),Z5972,(R u88 (R Z1234 u72 72) 88),(R u88 (R Z1234 u72 72) 88)⟩,⟨Z2254,Z7371,Z2254,Z2254⟩,Z3586⟩,⟨⟨Z486,(R Z5473 u109 109),Z486,Z486⟩,⟨(R Z1495 u94 94),Z6316,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u52 Z2620 52),Z7778,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3874⟩,⟨⟨(R u7 Z714 7),(R (R Z5616 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1773 36),Z6718,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2947 57),Z4933⟩,⟨⟨(R (R Z968 u67 67) u87 87),(R (R Z5788 u63 63) u127 127),(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6939,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3351,Z5158⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5351 u63 63) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1300 28),Z6048,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2320 u46 46),Z7474,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3651⟩,⟨⟨(R u76 Z585 76),Z5499,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1565,Z6416,Z1565,Z1565⟩,(R u52 (R u36 Z2676 36) 52),Z4227⟩,⟨⟨Z800,(R (R Z5646 u63 63) u127 127),Z800,Z800⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6787,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u121 Z2964 121),Z4989⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R (R Z5816 u63 63) u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),Z7013,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3412,Z5193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5206,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z7027,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3422⟩,⟨⟨(R u7 Z304 7),(R (R Z5381 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6076,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z7498,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3675⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5507 u63 63) u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6428,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R u52 (R u36 Z2682 36) 52),Z4255⟩,⟨⟨(R u1 Z817 1),(R (R Z5652 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6814,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u126 (R u121 Z2992 121) 126),Z5010⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5262 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1084,(R (R Z5849 u63 63) u127 127),Z1084,Z1084⟩,⟨Z2188,Z7152,Z2188,Z2188⟩,Z3472⟩,⟨⟨(R u1 Z405 1),Z5413,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u92 92),Z6176,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2472,Z7606,Z2472,Z2472⟩,Z3757⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5558 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),Z6576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2800 126),Z4543⟩,⟨⟨Z885,Z5745,Z885,Z885⟩,⟨Z1931,Z6870,Z1931,Z1931⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5300 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2239,Z7278,Z2239,Z2239⟩,Z3524⟩,⟨⟨Z472,(R (R Z5442 u63 63) u127 127),Z472,Z472⟩,⟨Z1447,Z6268,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z7675,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3825⟩,⟨⟨Z691,Z5584,Z691,Z691⟩,⟨Z1729,Z6664,Z1729,Z1729⟩,(R (R Z2873 u87 87) u127 127),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z938,(R (R Z5773 u63 63) u127 127),Z938,Z938⟩,⟨Z1974,Z6900,Z1974,Z1974⟩,Z3317,(R Z5109 u114 114)⟩⟩,⟨⟨⟨Z247,(R (R Z5326 u63 63) u127 127),Z247,Z247⟩,⟨(R u121 Z1265 121),Z6000,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2272 76),Z7387,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3610⟩,⟨⟨Z519,(R Z5484 u109 109),Z519,Z519⟩,⟨(R u62 Z1507 62),Z6340,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2660 u116 116),Z7791,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3879⟩,⟨⟨(R u7 Z723 7),(R (R Z5624 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u103 Z1808 103),Z6742,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2953 121),Z4952⟩,⟨⟨(R u52 Z974 52),Z5800,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2044,Z6965,Z2044,Z2044⟩,Z3372,(R (R Z5177 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5220,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1049,Z1049⟩,⟨Z2145,Z7060,Z2145,Z2145⟩,Z3428⟩,⟨⟨(R u7 Z314 7),(R Z5390 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1346 28),Z6092,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,Z7535,Z2402,Z2402⟩,Z3710⟩,⟨⟨Z602,Z5517,Z602,Z602⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6448,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,Z2719,(R Z4291 u114 114)⟩,⟨⟨(R u65 Z845 65),(R Z5717 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z6849,Z1879,Z1879⟩,(R u57 Z3033 57),(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5271 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5854 u114 114),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2198,Z7193,Z2198,Z2198⟩,Z3491⟩,⟨⟨(R u65 Z424 65),(R (R Z5417 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1398 28),Z6200,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2487,Z7619,Z2487,Z2487⟩,Z3763⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5564 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),Z6580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2813 126),(R (R Z4627 u109 109) u114 114)⟩,⟨⟨Z892,Z5750,Z892,Z892⟩,⟨(R (R Z1949 u46 46) u54 54),Z6884,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z3129 57) 62),Z5081⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5306 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1221 88),(R (R Z5872 u63 63) u127 127),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2243,Z7314,Z2243,Z2243⟩,Z3534⟩,⟨⟨(R u76 Z479 76),Z5462,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,Z6272,Z1461,Z1461⟩,⟨(R u121 Z2548 121),Z7769,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R Z701 u94 94),(R Z5602 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1760 u100 100),Z6688,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u88 Z2908 88),Z4914⟩,⟨⟨Z943,(R (R (R Z5778 u63 63) u114 114) u127 127),Z943,Z943⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6920,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3321,Z5125⟩⟩,⟨⟨⟨Z269,Z5341,Z269,Z269⟩,⟨(R u121 Z1274 121),Z6012,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2281 76),Z7453,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3615⟩,⟨⟨(R u76 Z573 76),Z5492,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1515 62),Z6368,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2664 u116 116),Z7809,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4099 u114 114)⟩,⟨⟨Z774,Z5634,Z774,Z774⟩,⟨(R u36 Z1822 36),Z6755,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2957 121),Z4966⟩,⟨⟨(R u28 Z984 28),Z5807,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u103 Z2064 103),Z6977,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3378,(R (R (R Z5182 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5233,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2161 u46 46),Z7076,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3445⟩,⟨⟨(R u7 Z338 7),Z5399,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,Z6120,Z1358,Z1358⟩,⟨(R (R Z2425 u39 39) u63 63),Z7554,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,Z3733⟩,⟨⟨Z611,Z5540,Z611,Z611⟩,⟨(R (R Z1630 u24 24) u64 64),Z6469,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R Z2744 u54 54),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5730 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u39 39),Z6856,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u121 Z3048 121),(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5283,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1114 88),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2212,Z7218,Z2212,Z2212⟩,Z3501⟩,⟨⟨Z440,(R Z5425 u114 114),Z440,Z440⟩,⟨(R u28 Z1405 28),Z6216,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2498,Z7624,Z2498,Z2498⟩,Z3801⟩,⟨⟨Z657,(R (R Z5571 u63 63) u127 127),Z657,Z657⟩,⟨Z1706,Z6628,Z1706,Z1706⟩,Z2826,Z4659⟩,⟨⟨Z904,Z5757,Z904,Z904⟩,⟨Z1963,Z6889,Z1963,Z1963⟩,(R u126 (R u121 Z3157 121) 126),Z5089⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5311 u63 63) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 (R (R Z1231 u72 72) u87 87) 88),Z5956,(R u88 (R (R Z1231 u72 72) u87 87) 88),(R u88 (R (R Z1231 u72 72) u87 87) 88)⟩,⟨Z2248,Z7364,Z2248,Z2248⟩,Z3582⟩,⟨⟨Z483,(R Z5467 u114 114),Z483,Z483⟩,⟨Z1471,Z6296,Z1471,Z1471⟩,⟨(R Z2585 u54 54),Z7773,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3866⟩,⟨⟨(R u7 Z707 7),Z5610,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6713,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2942 57),Z4921⟩,⟨⟨Z958,(R (R Z5785 u63 63) u127 127),Z958,Z958⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6934,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3331,Z5146⟩⟩,⟨⟨⟨Z292,Z5347,Z292,Z292⟩,⟨(R u121 Z1280 121),Z6036,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z7464,Z2310,Z2310⟩,Z3644⟩,⟨⟨(R u76 Z579 76),(R Z5496 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 Z1520 62),Z6392,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u52 (R u36 Z2669 36) 52),Z4211⟩,⟨⟨(R Z783 u12 12),(R Z5639 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6767,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u121 Z2961 121),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u88 Z997 88),(R (R Z5813 u63 63) u127 127),(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u57 Z2086 57),Z7005,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386,(R (R Z5189 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5241 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5844,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2183,Z7137,Z2183,Z2183⟩,Z3458⟩,⟨⟨Z387,(R (R (R Z5407 u63 63) u114 114) u127 127),Z387,Z387⟩,⟨(R Z1388 u92 92),Z6148,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2454,Z7597,Z2454,Z2454⟩,Z3739⟩,⟨⟨Z623,(R (R Z5550 u63 63) u127 127),Z623,Z623⟩,⟨(R u1 Z1663 1),Z6476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2767,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z5737 u63 63) u127 127),Z864,Z864⟩,⟨(R (R Z1922 u69 69) u109 109),Z6863,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R Z3069 u127 127),Z5052⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5290 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),Z5864,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z7259,Z2224,Z2224⟩,Z3517⟩,⟨⟨(R Z462 u12 12),Z5433,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6240,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2505 u128 128),Z7661,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3809⟩,⟨⟨Z679,Z5579,Z679,Z679⟩,⟨Z1720,Z6652,Z1720,Z1720⟩,Z2852,(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R Z913 u114 114),(R Z5766 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1969,Z6895,Z1969,Z1969⟩,(R u126 Z3197 126),Z5100⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5317,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5976,Z1235,Z1235⟩,⟨(R u36 Z2256 36),Z7377,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3589⟩,⟨⟨Z491,(R Z5475 u114 114),Z491,Z491⟩,⟨(R Z1496 u94 94),Z6324,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 Z2623 52),Z7782,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R Z5617 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u39 39),Z6719,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u57 Z2948 57),Z4935⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5790 u109 109) u114 114),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 Z2024 103),Z6940,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3352,(R (R Z5164 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5371,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1302 28),Z6052,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2386 126),Z7475,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨(R u76 Z587 76),(R (R Z5502 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1574,Z6424,Z1574,Z1574⟩,(R u52 Z2677 52),(R Z4231 u114 114)⟩,⟨⟨(R u76 Z803 76),Z5648,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1831 36),Z6800,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1023,(R Z5819 u109 109),Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z7016,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3413,Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5207 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R Z5828 u109 109),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z7044,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3424⟩,⟨⟨(R u7 Z305 7),(R Z5382 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1339 u94 94),Z6077,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2394 126),Z7506,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3677⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5508 u63 63) u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1601 u87 87) u127 127),Z6432,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R u52 (R u36 Z2683 36) 52),Z4263⟩,⟨⟨(R u1 Z823 1),Z5714,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6823,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5263,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,Z5850,Z1093,Z1093⟩,⟨Z2189,Z7158,Z2189,Z2189⟩,Z3473⟩,⟨⟨(R u65 Z415 65),(R (R Z5414 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z6184,Z1393,Z1393⟩,⟨(R (R Z2475 u46 46) u64 64),Z7608,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5559 u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1694 65),Z6577,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2806 126),Z4555⟩,⟨⟨Z887,(R (R Z5746 u63 63) u127 127),Z887,Z887⟩,⟨Z1937,Z6871,Z1937,Z1937⟩,(R (R Z3120 u92 92) u128 128),Z5071⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5301 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5869,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,Z7298,Z2240,Z2240⟩,Z3527⟩,⟨⟨Z476,Z5455,Z476,Z476⟩,⟨Z1450,Z6269,Z1450,Z1450⟩,⟨(R u57 Z2521 57),Z7677,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3829⟩,⟨⟨Z693,(R (R Z5585 u63 63) u127 127),Z693,Z693⟩,⟨Z1743,Z6672,Z1743,Z1743⟩,Z2878,Z4906⟩,⟨⟨Z940,(R Z5775 u114 114),Z940,Z940⟩,⟨Z1975,Z6909,Z1975,Z1975⟩,Z3318,Z5113⟩⟩,⟨⟨⟨Z265,(R Z5332 u109 109),Z265,Z265⟩,⟨(R u121 Z1268 121),Z6004,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,Z7405,Z2274,Z2274⟩,Z3611⟩,⟨⟨(R u76 Z522 76),(R Z5486 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1509 62),Z6348,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2661 u116 116),Z7798,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩,⟨⟨(R u7 Z725 7),(R Z5628 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6748,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z2954 121),Z4953⟩,⟨⟨(R u28 Z978 28),(R (R Z5801 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2047 36),Z6974,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3373,(R Z5178 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5221 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,(R Z5833 u109 109),Z1054,Z1054⟩,⟨Z2151,Z7062,Z2151,Z2151⟩,Z3430⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5393 u109 109),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u28 Z1347 28),Z6100,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2405,Z7536,Z2405,Z2405⟩,Z3712⟩,⟨⟨Z605,Z5519,Z605,Z605⟩,⟨Z1606,Z6457,Z1606,Z1606⟩,Z2731,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5723,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,Z6850,Z1888,Z1888⟩,(R u57 Z3034 57),(R Z5032 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1103 88),(R Z5855 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2202,Z7196,Z2202,Z2202⟩,Z3495⟩,⟨⟨(R u65 Z427 65),Z5418,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1399 28),Z6208,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2491,Z7620,Z2491,Z2491⟩,Z3778⟩,⟨⟨Z652,(R (R (R Z5565 u63 63) u109 109) u127 127),Z652,Z652⟩,⟨(R u65 Z1701 65),Z6584,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2818 126),(R Z4633 u109 109)⟩,⟨⟨Z895,(R (R Z5752 u63 63) u127 127),Z895,Z895⟩,⟨(R (R Z1950 u46 46) u54 54),Z6886,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z3130 57) 62),Z5086⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1223 88),Z5890,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u36 Z2244 36),Z7326,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3566⟩,⟨⟨(R u76 Z480 76),(R (R Z5463 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1464,Z6276,Z1464,Z1464⟩,⟨(R u121 Z2550 121),Z7770,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3841⟩,⟨⟨(R Z702 u94 94),Z5606,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6692,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u88 Z2914 88),Z4917⟩,⟨⟨Z945,Z5781,Z945,Z945⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6923,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3324,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5342,Z270,Z270⟩,⟨(R u121 Z1276 121),Z6020,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2284 76),Z7455,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3618⟩,⟨⟨(R u76 Z574 76),(R (R Z5493 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1516 62),Z6376,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2665,Z7812,Z2665,Z2665⟩,Z4131⟩,⟨⟨(R Z779 u12 12),Z5636,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1823 36),Z6758,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z2958 121),(R Z4971 u109 109)⟩,⟨⟨(R u52 (R u28 Z985 28) 52),Z5809,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z2070,Z6979,Z2070,Z2070⟩,Z3382,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5234 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z2162 u46 46),Z7089,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3446⟩,⟨⟨(R u7 Z339 7),Z5401,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z6124,Z1379,Z1379⟩,⟨(R (R Z2427 u39 39) u63 63),Z7557,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,Z3735⟩,⟨⟨Z615,(R (R Z5541 u63 63) u127 127),Z615,Z615⟩,⟨(R u88 Z1640 88),Z6470,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2749,Z4383⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1898 103),Z6857,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u121 Z3058 121),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5284 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1115 88),(R Z5860 u114 114),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2213,Z7221,Z2213,Z2213⟩,Z3503⟩,⟨⟨Z450,Z5426,Z450,Z450⟩,⟨(R u28 Z1407 28),Z6224,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2501 u128 128),Z7652,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3805⟩,⟨⟨Z663,(R Z5575 u114 114),Z663,Z663⟩,⟨Z1712,Z6632,Z1712,Z1712⟩,(R Z2848 u39 39),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z907,Z5759,Z907,Z907⟩,⟨Z1965,Z6892,Z1965,Z1965⟩,(R u62 Z3183 62),Z5091⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5312 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R (R Z1232 u72 72) u87 87) 88),Z5964,(R u88 (R (R Z1232 u72 72) u87 87) 88),(R u88 (R (R Z1232 u72 72) u87 87) 88)⟩,⟨(R u36 Z2250 36),Z7366,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3583⟩,⟨⟨Z484,Z5471,Z484,Z484⟩,⟨Z1472,Z6300,Z1472,Z1472⟩,⟨Z2613,Z7776,Z2613,Z2613⟩,Z3868⟩,⟨⟨(R u7 Z710 7),(R Z5611 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,(R u57 Z2943 57),Z4923⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5786,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6937,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3335,(R Z5149 u109 109)⟩⟩,⟨⟨⟨Z293,Z5348,Z293,Z293⟩,⟨Z1288,Z6040,Z1288,Z1288⟩,⟨(R Z2316 u46 46),Z7465,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3645⟩,⟨⟨(R u76 Z581 76),(R Z5497 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z6400,Z1553,Z1553⟩,(R u52 (R u36 Z2672 36) 52),Z4215⟩,⟨⟨(R u76 Z796 76),(R Z5641 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1827 36),Z6773,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z2962 121),(R Z4985 u114 114)⟩,⟨⟨(R u88 Z1002 88),Z5814,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u57 Z2089 57),Z7006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5243,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5845,Z1076,Z1076⟩,⟨Z2185,Z7139,Z2185,Z2185⟩,Z3469⟩,⟨⟨(R u1 Z389 1),Z5409,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u92 92),Z6152,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2459,Z7599,Z2459,Z2459⟩,Z3741⟩,⟨⟨Z624,Z5552,Z624,Z624⟩,⟨(R u1 Z1666 1),Z6480,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2769,Z4519⟩,⟨⟨Z875,(R Z5740 u114 114),Z875,Z875⟩,⟨Z1924,Z6864,Z1924,Z1924⟩,Z3071,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z5865 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,Z7261,Z2236,Z2236⟩,Z3519⟩,⟨⟨(R Z464 u12 12),(R Z5437 u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6244,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2506 u128 128),Z7667,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3820⟩,⟨⟨Z680,(R (R Z5580 u63 63) u127 127),Z680,Z680⟩,⟨(R u36 Z1723 36),Z6654,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u103 Z2854 103),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1971,Z6896,Z1971,Z1971⟩,(R u126 Z3198 126),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5319 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z5980,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2259 36),Z7383,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3596⟩,⟨⟨(R Z514 u12 12),(R (R Z5480 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1497 u94 94),Z6326,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2632,Z7783,Z2632,Z2632⟩,Z3876⟩,⟨⟨(R u7 Z719 7),(R Z5619 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 Z1802 103),Z6723,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u121 Z2949 121),Z4939⟩,⟨⟨Z970,(R Z5792 u109 109),Z970,Z970⟩,⟨Z2030,Z6941,Z2030,Z2030⟩,Z3353,(R Z5165 u109 109)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5372 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1313,Z6056,Z1313,Z1313⟩,⟨(R u126 Z2388 126),Z7476,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨(R u76 Z590 76),Z5503,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1578 u63 63),Z6425,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u52 (R u36 Z2678 36) 52),Z4239⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5649 u63 63) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6811,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u62 (R u57 Z2970 57) 62),Z5005⟩,⟨⟨Z1025,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1025,Z1025⟩,⟨(R u121 Z2112 121),Z7017,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3415,Z5197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24492 ok24492)
