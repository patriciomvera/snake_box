import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36155 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473749) (lf 1071939182068498454) (lf 155653)) (node (lf 999903581552459926) (lf 774704904928591900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 1116994970223067194) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892579) (lf 138002668585008) (lf 1892579) (lf 1892579))) (node (node (lf 1155211) (lf 3506559) (lf 855775192826560544) (lf 1155211)) (node (lf 860169) (lf 8855247897879028072492) (lf 860169) (lf 860169)) (node (lf 114912724082829) (lf 1080976068272013388) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355929156955920744490) (lf 693629111553441800) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10403111059) (lf 9060433984) (lf 7305793449980110340134) (lf 10403111059)) (node (lf 12550840499) (lf 8486322028001467220020) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 1130488177992351752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 991349) (lf 8781587002582412951560) (lf 991349) (lf 991349))) (node (node (lf 1677893641) (lf 8486276976612030644248) (lf 8560181067388035842110) (lf 1677893641)) (node (lf 32439015923739) (lf 963870381587300406) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043093) (lf 1130496975293464602) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 7453376395475658784780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3375457) (lf 1044917583901753366) (lf 1335431)) (node (lf 11208532131) (lf 8264961085922410414108) (lf 11208532131) (lf 11208532131)) (node (lf 7047012421) (lf 116554273030208) (lf 7047012421) (lf 7047012421)) (node (lf 61029942616103) (lf 1130512371275055172) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 1116976279800709144) (lf 891820483057057824) (lf 112711552966797)) (node (lf 783720904639398026) (lf 837764094731173932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 8560027915313891016712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626131) (lf 1008922873824018516) (lf 8781623047872106397734) (lf 99516339626131)) (node (lf 12148162708) (lf 1080962874132135988) (lf 12148162708) (lf 12148162708)) (node (lf 48934106488855) (lf 1130534357481406472) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7674512144379207122956) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 6863008534118911098904) (lf 8191327254005001420868) (lf 50031738724379)) (node (lf 4094074925) (lf 954863182601158710) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 138001863180320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 7305586274501646270484) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 8191246163922941165590) (lf 10000343173)) (node (lf 11611185285) (lf 1080949679992602652) (lf 11611185285) (lf 11611185285)) (node (lf 7047094281) (lf 136347495645248) (lf 7047094281) (lf 7047094281)) (node (lf 135805726941351) (lf 972891876573773904) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 98965106933812) (lf 7305658340891777351716) (lf 1695883)) (node (lf 95119165653132) (lf 918828889097732140) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223437) (lf 1117010363385987158) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 855758700152225800) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230218758660702340) (lf 1035951068658057312) (lf 8560262121186212380714) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 963869282344288308) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804250415255) (lf 1130525561656688652) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056413) (lf 7231817308207136849932) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236557) (lf 83568924033048) (lf 8781650087062056714310) (lf 18143888236557)) (node (lf 105015575691422) (lf 8486511180285328752694) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376087639) (lf 1130512369127571492) (lf 6376087639) (lf 6376087639)) (node (lf 3178809) (lf 936830091722489876) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3473785) (lf 8560036932408750424090) (lf 1368199)) (node (lf 2617548809) (lf 1116978477548650524) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 9150539935839179931724) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121098345) (lf 7010393326728413020168) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 7305676356389798494246) (lf 3288604689)) (node (lf 12819226791) (lf 94565114265644) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 1117019159479009382) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 7305793433487435923464) (lf 974947) (lf 974947))) (node (node (lf 7895918115861830975622) (lf 6641530511643681980440) (lf 972891874627551280) (lf 7895918115861830975622)) (node (lf 8120705077) (lf 8855473082258443518004) (lf 8120705077) (lf 8120705077)) (node (lf 48934106603545) (lf 137998775877654) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 765688905688498188) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 963853889181499416) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 102261695447098) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 1130534359494672422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 7674737328758622568468) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 7969741119849947774998) (lf 548875)) (node (lf 53330676293657) (lf 810733699129049116) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 9150620990736868098106) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 127551201411120) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 810731505138958360) (lf 93461709930528) (lf 1155085)) (node (lf 58827831877675) (lf 7527091331768779194412) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989769924) (lf 8265105231896812109908) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584194637) (lf 747672307484590088) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 126452897726528) (lf 7674737338654227218470) (lf 14161240211)) (node (lf 12282388643) (lf 837768491032854580) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1130496974085505032) (lf 117112149942421) (lf 117112149942421)) (node (lf 991351) (lf 8781695088973470040072) (lf 991351) (lf 991351))) (node (node (lf 5972893705) (lf 6715425574329711493144) (lf 8781623061066245931070) (lf 5972893705)) (node (lf 105015911211163) (lf 100062672191542) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043033) (lf 1130512368456482842) (lf 136903762043033) (lf 136903762043033)) (node (lf 3277079) (lf 7674755338759085572108) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3490145) (lf 7674701301061115166742) (lf 1597579)) (node (lf 11476983971) (lf 7822257242551085383708) (lf 11476983971) (lf 11476983971)) (node (lf 5436399625) (lf 1080980466318344256) (lf 5436399625) (lf 5436399625)) (node (lf 108203214782563847118798886) (lf 1130534361507938372) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980976582794) (lf 1116978478555529244) (lf 1071964470836232224) (lf 7527046286980976582794)) (node (lf 1417261) (lf 954857684640202796) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1080980466318524500) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 7231871349203642138632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339658901) (lf 1117009265149542484) (lf 891806189405732906) (lf 99516339658901)) (node (lf 4228309043) (lf 8265060178308352278580) (lf 4228309043) (lf 4228309043)) (node (lf 52232641372183) (lf 137998104789004) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147481) (lf 8781316788803793485836) (lf 8121147481) (lf 8121147481))) (node (node (lf 85232590957989897477251082) (lf 7896026202248525037592) (lf 7674755370644922777670) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 8855392018564662329398) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 118755108257824) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 8191291199919214952470) (lf 11074117765)) (node (lf 6912532515) (lf 9150503880653881835548) (lf 6912532515) (lf 6912532515)) (node (lf 12101532535098593296392) (lf 1117015860944044096) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9076870068535266394278) (lf 1130531063778312272) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 98965375500340) (lf 7969759141945038684196) (lf 1433759)) (node (lf 3288719399) (lf 954857685043019820) (lf 3288719399) (lf 3288719399)) (node (lf 6510223377) (lf 1117015860944044122) (lf 6510223377) (lf 6510223377)) (node (lf 13577312605488510795824) (lf 936823494652854280) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47832447000599) (lf 1117015860944044043) (lf 972881979022753840) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8855401024664405458996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1130488178797658132) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986733119) (lf 747674506507845644) (lf 7986733119) (lf 7986733119))) (node (node (lf 10478020865789331144716) (lf 1080947480969347096) (lf 8560262142076933308496) (lf 10478020865789331144716)) (node (lf 4362592289) (lf 1035927976967716918) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162911) (lf 1130534359360454692) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473723) (lf 8560036929110215540756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139273) (lf 3375485) (lf 8781415875692177211418) (lf 139273)) (node (lf 319497) (lf 1080949679992946716) (lf 319497) (lf 319497)) (node (lf 113263322349706) (lf 9150548943038434689100) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712016103) (lf 666607513789169672) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940557) (lf 1080963975187660854) (lf 891803990382477350) (lf 14026940557)) (node (lf 4362477615) (lf 9150593961442522431532) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 137998105485324) (lf 6107603027) (lf 6107603027)) (node (lf 13651122103079349665842) (lf 8191237149027105013768) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1253401) (lf 7822122132363240767512) (lf 1044953867785797680) (lf 1253401)) (node (lf 532505) (lf 9150666023434607001652) (lf 532505) (lf 532505)) (node (lf 8120901719) (lf 137998776008726) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 8191120057635816423436) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 1008889885857890328) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8486421110491804434490) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1130512369530224682) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 7969930269934786052116) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 765694403246637078) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 8264952078723155656732) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023044291) (lf 963882476215304256) (lf 127008023044291) (lf 127008023044291)) (node (lf 15637979301) (lf 1130511271360757822) (lf 15637979301) (lf 15637979301))) (node (node (lf 81000833945388945089052676) (lf 963853892201398296) (lf 118753161773088) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8264961094718503436332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989720716) (lf 1008922871206723668) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856929895) (lf 936823494652723208) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 131950455947328) (lf 8781541983078813581350) (lf 29139004497941)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 990910679573217476) (lf 1130511267736879112) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974935) (lf 6051198665889813790732) (lf 974935) (lf 974935))) (node (node (lf 119307280490633) (lf 7822230218754297856024) (lf 8191246189211708604484) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 7896125297933001785398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930329) (lf 1130525562596212762) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195163) (lf 8781587004781436207116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 8781505945485701529622) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 9150422815860589019164) (lf 15235113123) (lf 15235113123)) (node (lf 5973352517) (lf 1035945568885194816) (lf 5973352517) (lf 5973352517)) (node (lf 128108608643239) (lf 1130525565549002822) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 94567328645164) (lf 1071965570347876384) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1035922479140831276) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 117654858448982) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 1008923973604081750) (lf 8781505956480817807402) (lf 117110136316053)) (node (lf 34638307581975) (lf 9150503893848021368884) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215052822) (lf 76973666074636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708339416) (lf 7453160222693544607756) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 102814874558611) (lf 819738702179123224) (lf 7969930297422576746566) (lf 102814874558611)) (node (lf 4228341807) (lf 8486466144289054965814) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 127551201411104) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7305604288900155785236) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 738675003700281370) (lf 13221798021)) (node (lf 127005875364007) (lf 9150539909450900865052) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 131948912394304) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870067985174806694) (lf 1130534362850115672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 100059853537287) (lf 972867685371478052) (lf 1187857)) (node (lf 4228243499) (lf 8855392013067104190508) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 131948912394330) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507124957392) (lf 1071931485487235080) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 84023517546408279781031942) (lf 1080990363735162982) (lf 936856480001851440) (lf 84023517546408279781031942)) (node (lf 8120623157) (lf 98963160776756) (lf 8120623157) (lf 8120623157)) (node (lf 9076798002144061571222) (lf 1130496974890811412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 909804095509102604) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506572230797) (lf 8265060162915189489688) (lf 8781695128555888640080) (lf 121506572230797)) (node (lf 4362477601) (lf 1116992771199942710) (lf 4362477601) (lf 4362477601)) (node (lf 123160269275294) (lf 1130507971215212582) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309887) (lf 882786895388868628) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79174032212100) (lf 3473789) (lf 7674737332057157451802) (lf 79174032212100)) (node (lf 3288637449) (lf 810742495222071340) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 1080976068271882316) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084363) (lf 675614713043927048) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1812111379) (lf 102263910039610) (lf 999890383049981990) (lf 1812111379)) (node (lf 62126769446957) (lf 1116987273641803820) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 16845283376) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 7674737322161552801800) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 9150287705672744402968) (lf 1071984262045827120) (lf 18143619768329)) (node (lf 11511308769138041061400) (lf 7896044233139708969014) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 53332287332377) (lf 1130517865746268182) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 936825693676109836) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1116976278525526040) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8486457139288823463994) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095064) (lf 1130525563669954602) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391821) (lf 8560262109091584475156) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 882787994900496406) (lf 1335429)) (node (lf 2886000675) (lf 6863008536317934354460) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 112157300195392) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15168209060) (lf 1130522266477199422) (lf 15168209060) (lf 15168209060))) (node (node (lf 95118293082253) (lf 1035911486239457304) (lf 891817184522125344) (lf 95118293082253)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1117009263874228308) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 7305649318299359805448) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 83417800140907063963435012) (lf 1080976068271767563) (lf 8560226090190170095654) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 98962086821940) (lf 3557072917) (lf 3557072917)) (node (lf 990910679573102740) (lf 1130522262853320712) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986667575) (lf 7010429357724455305228) (lf 7986667575) (lf 7986667575))) (node (node (lf 972861642219094152) (lf 8486313005409049673752) (lf 7969930296323065118788) (lf 972861642219094152)) (node (lf 4094124061) (lf 918834386655871030) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570648) (lf 137999849668640) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3490077) (lf 675621310113693716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 11611185315) (lf 85767947288604) (lf 11611185315) (lf 11611185315)) (node (lf 5973254153) (lf 123151745499200) (lf 5973254153) (lf 5973254153)) (node (lf 135805324288199) (lf 1130522267282505802) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433745) (lf 819754097288069172) (lf 999917870841004064) (lf 1433745)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1008923971389489238) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 765686706665242632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 1117010364392734806) (lf 7674755355251759988778) (lf 117110136283269)) (node (lf 100617327796375) (lf 8486457135990288580660) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1130511268005314572) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712007896) (lf 6051225687487578062860) (lf 16712007896) (lf 16712007896))) (node (node (lf 837755303000948874) (lf 7822257240352062128152) (lf 8191327255104513048646) (lf 837755303000948874)) (node (lf 860289795624386718) (lf 1035927976699183158) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1130496975964553252) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 855765297221861396) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3375481) (lf 882790193923620890) (lf 319495)) (node (lf 1035927981531652230) (lf 963856089278496796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 8265096220299510841420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 5460866824533992112136) (lf 7584161895) (lf 7584161895))) (node (node (lf 5435957261) (lf 918834388602028086) (lf 7969930278730879074340) (lf 5435957261)) (node (lf 7449600047) (lf 8855401020266358947884) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 9150621011627589025888) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175136976) (lf 7674701293364533772296) (lf 16175136976) (lf 16175136976))) (node (node (lf 118209782161559) (lf 136348770959466) (lf 972886377069330480) (lf 118209782161559)) (node (lf 450585) (lf 1008905279691817012) (lf 450585) (lf 450585)) (node (lf 1777753) (lf 1130514567077117972) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 7010510422517748121612) (lf 3219847) (lf 3219847))) (node (node (lf 120956816408716) (lf 7896161310237346398232) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033730115) (lf 963872580610555962) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1130517866820010022) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 1071938082557001748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3383707) (lf 7969930273233320935450) (lf 106507)) (node (lf 7046733833) (lf 810742496966901804) (lf 7046733833) (lf 7046733833)) (node (lf 12249124496039062568972) (lf 8855446073854818779212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 58830516477995) (lf 7674521149379438624776) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 7969849215037097885734) (lf 10134659219)) (node (lf 3691421747) (lf 7822239241346715402292) (lf 3691421747) (lf 3691421747)) (node (lf 963886882651390098) (lf 138003608412254) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1859795) (lf 8781541966586139164680) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 7527046284777389129752) (lf 8781532989073698357310) (lf 48929945346057)) (node (lf 33539064422427) (lf 837769593363054646) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288921) (lf 1130534358420930582) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 7305793435686459179020) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 6862963500321660567580) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1008908577555562554) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 138001863180336) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 882787994900365334) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 747680004737122326) (lf 286725)) (node (lf 35736342732825) (lf 9150359765465805717532) (lf 35736342732825) (lf 35736342732825)) (node (lf 13758931077) (lf 9150593969139103825978) (lf 13758931077) (lf 13758931077)) (node (lf 1859779) (lf 138003205521456) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 3539327) (lf 891803990382395424) (lf 1269899)) (node (lf 1400875) (lf 9150395803058917769260) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1117004865827848268) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 7010456377123196321800) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013723795) (lf 9328869440) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 12148170915) (lf 819754095341912116) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 137997836353544) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958549) (lf 8191327221019652587528) (lf 958549) (lf 958549))) (node (node (lf 2214797321) (lf 774702705905336344) (lf 7969930293024530235454) (lf 2214797321)) (node (lf 11584834534455804051498) (lf 100061598449718) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764505) (lf 137999044444186) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227925) (lf 7674737324360576057356) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3408225) (lf 1071939182068629526) (lf 1597575)) (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 1008922871206674496) (lf 4765294601) (lf 4765294601)) (node (lf 57731273252903) (lf 1130517868833275972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 810733703893778460) (lf 936856480001851424) (lf 6346382602072256233604)) (node (lf 837765199746654346) (lf 837764095804915756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989319) (lf 1035944469642133588) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 6272640657369000624136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 8560289140584953397286) (lf 117108525670547)) (node (lf 99517749035156) (lf 1116991671687970868) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641470535) (lf 1130484879725854732) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 7969660049559096819724) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 819738699360550936) (lf 8560262135479863541828) (lf 50031738740763)) (node (lf 4094074909) (lf 8265096208204882935862) (lf 4094074909) (lf 4094074909)) (node (lf 1558297154224275530) (lf 138001997414432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 7674521155976508391444) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 8781541974282720559126) (lf 11074084997)) (node (lf 12148056197) (lf 1116978477548437532) (lf 12148056197) (lf 12148056197)) (node (lf 7047159817) (lf 1035951066443415616) (lf 7047159817) (lf 7047159817)) (node (lf 131407143297191) (lf 1130522267685158992) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 1008905281637974068) (lf 7674593222366639472676) (lf 1302663)) (node (lf 11611177100) (lf 8855355984270085161004) (lf 11611177100) (lf 11611177100)) (node (lf 7583965261) (lf 1035951066443415642) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 882780298319101960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957683957892) (lf 1080987064931844192) (lf 8781623050071129653290) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 8265105214304626065460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976631495) (lf 1044912087216488460) (lf 122609976631495) (lf 122609976631495)) (node (lf 2048220) (lf 7305604284502109274124) (lf 2048220) (lf 2048220))) (node (node (lf 15944730714125) (lf 1008889885857677336) (lf 8191291228506517274698) (lf 15944730714125)) (node (lf 860289795624386718) (lf 1008906379203444790) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909938719) (lf 1130514568150859812) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227961) (lf 972858889278324756) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1630343) (lf 3506553) (lf 765696602269892634) (lf 1630343)) (node (lf 401447) (lf 1008892085552283676) (lf 401447) (lf 401447)) (node (lf 927853687049044106) (lf 963882476483821644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 925801) (lf 7305541231908302716936) (lf 925801) (lf 925801))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 8781415882289246978086) (lf 5436088337)) (node (lf 16040452263) (lf 1080958476085837868) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898653840) (lf 9150666050922397696102) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 7453367386077380771848) (lf 974931) (lf 974931))) (node (node (lf 7896026202252887867526) (lf 6715317487938654404632) (lf 1044949469739221040) (lf 7896026202252887867526)) (node (lf 434201) (lf 9150620987438333214772) (lf 434201) (lf 434201)) (node (lf 6510288983) (lf 1130493676490096662) (lf 6510288983) (lf 6510288983)) (node (lf 3449251) (lf 7305676342096147333132) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 8265105198911463276568) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1080966172667019322) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 138000118186026) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 7969885233938512265236) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 8191102048734865047574) (lf 286739)) (node (lf 87045020344130017658339344) (lf 7822230220953321111580) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6912860231) (lf 1080966172667363386) (lf 6912860231) (lf 6912860231)) (node (lf 15638225093) (lf 138004279394352) (lf 15638225093) (lf 15638225093))) (node (node (lf 42333143932933) (lf 819738704125280280) (lf 104457765781536) (lf 42333143932933)) (node (lf 58827831894059) (lf 7822239236948668891180) (lf 58827831894059) (lf 58827831894059)) (node (lf 936861435992506508) (lf 8486466160781729382484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194605) (lf 74770012176392) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 126453166161984) (lf 7969885243834116915238) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 7822257255745224917044) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 74774642819080) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147495) (lf 5534689831825006821388) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 6862999526919656341528) (lf 7453376426261984362564) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 1080963973643763766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930389) (lf 1130514567479771162) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 8560199054298754662412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3514795) (lf 7969849206241004863510) (lf 1335443)) (node (lf 12013854883) (lf 837755298638151708) (lf 12013854883) (lf 12013854883)) (node (lf 7047159879) (lf 1117009263874179136) (lf 7047159879) (lf 7047159879)) (node (lf 108203214755541699262988326) (lf 1130514570432561222) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 936857579513495584) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 963864884029161516) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1117009263874359380) (lf 14027448519) (lf 14027448519)) (node (lf 131957436039342) (lf 7305658325498614562824) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525703317) (lf 117656804606038) (lf 936842186350526506) (lf 117108525703317)) (node (lf 4228309031) (lf 8486421107193269551156) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215151174) (lf 1130493675819008012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032793) (lf 675616913140924428) (lf 8121032793) (lf 8121032793))) (node (node (lf 85232590957989897410068490) (lf 819738701105381400) (lf 8191264204709729747014) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 9150539923744552026166) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 138003205521440) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3506545) (lf 8781587010278994346006) (lf 13221601413)) (node (lf 6912663591) (lf 7896161312436369653788) (lf 6912663591) (lf 6912663591)) (node (lf 12101532535098593280008) (lf 126450951569472) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 8781695141208057757862) (lf 1071971068376105040) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 1080962874132037643) (lf 882795691481890852) (lf 1695903)) (node (lf 4228259887) (lf 8265096202707324796972) (lf 4228259887) (lf 4228259887)) (node (lf 7583965201) (lf 126450951569498) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488242360368) (lf 972852292208689160) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84022336846697872777953286) (lf 1117015862219309152) (lf 999903577189630000) (lf 84022336846697872777953286)) (node (lf 4362526773) (lf 9150548929844295155764) (lf 4362526773) (lf 4362526773)) (node (lf 135804116066455) (lf 137998641659924) (lf 135804116066455) (lf 135804116066455)) (node (lf 7449862207) (lf 855760899175350284) (lf 7449862207) (lf 7449862207))) (node (node (lf 10478020867438799912972) (lf 1116976278525181976) (lf 8781623070961850581072) (lf 10478020867438799912972)) (node (lf 35738356162593) (lf 8855473083357955145782) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340878) (lf 1130496976098770982) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522875) (lf 7305676346494193844244) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204809) (lf 3391869) (lf 891797393312710682) (lf 204809)) (node (lf 860199) (lf 1116978477548781596) (lf 860199) (lf 860199)) (node (lf 1679437) (lf 1008918473160212556) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 666607514862911496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940553) (lf 1116992772206690358) (lf 909818389160394790) (lf 14026940553)) (node (lf 7583703087) (lf 8855473077860397006892) (lf 7583703087) (lf 7583703087)) (node (lf 5704933395) (lf 16845283360) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 8560172030501967134728) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 7895909108658213191704) (lf 1071975465952673840) (lf 18143619768341)) (node (lf 991297) (lf 837769590544482358) (lf 991297) (lf 991297)) (node (lf 5973401625) (lf 1130507970141470742) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 855760899175481356) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1116976278525394968) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 918836585679126586) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 1130514568553513002) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 7305676347593705472022) (lf 1106053)) (node (lf 87046201075363972785569808) (lf 8486313007608072929308) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 963883583311200390) (lf 112156226453568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15571108036) (lf 1130512370872401982) (lf 15571108036) (lf 15571108036))) (node (node (lf 81000834017446539126980612) (lf 1008889885857349639) (lf 122052099309600) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 8486322023603420708908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 1035944469373599828) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 972852292208558088) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 131948912050187) (lf 7969903258232626429990) (lf 46731190542357)) (node (lf 3557187621) (lf 918833285130879028) (lf 3557187621) (lf 3557187621)) (node (lf 990910679573217428) (lf 1130512367248523272) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974903) (lf 6124985642184786214924) (lf 974903) (lf 974903))) (node (node (lf 84122707067016) (lf 7896017195049270280216) (lf 8560181070686570725444) (lf 84122707067016)) (node (lf 4362575931) (lf 918834385582129206) (lf 4362575931) (lf 4362575931)) (node (lf 1117015867454570708) (lf 1130531060154433562) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 8191327223218675843084) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3457383) (lf 7305793441184017317910) (lf 872488965)) (node (lf 8338730055520019054755) (lf 918820090991345692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094341) (lf 117654858416192) (lf 7047094341) (lf 7047094341)) (node (lf 135805726957799) (lf 1130531063107223622) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187979) (lf 94567328989228) (lf 972891874627551264) (lf 1187979)) (node (lf 26941055082509) (lf 94565114052652) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1080981565830021206) (lf 14966972619) (lf 14966972619)) (node (lf 62129856946281) (lf 8191102041038283653128) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 1035945571099918422) (lf 7674737340853250474026) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 7896161325630509187124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110882003) (lf 137998104920076) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712122600) (lf 7674521151578461880332) (lf 16712122600) (lf 16712122600))) (node (node (lf 6862900449933387776138) (lf 8855256894083166552088) (lf 8191291226307494019142) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 963870382929657910) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 138004279394336) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 7674539170375017906196) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 747682203089240090) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 963856088204754972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 136347495776320) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 1130531064717836382) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 100064618348598) (lf 1044925280483147812) (lf 1140957193)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 136347495776346) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175186152) (lf 7231979435594699227144) (lf 16175186152) (lf 16175186152))) (node (node (lf 100615582834835) (lf 1117019160485757030) (lf 972885277557686320) (lf 100615582834835)) (node (lf 532535) (lf 1080962874132348980) (lf 532535) (lf 532535)) (node (lf 9076770979996205891734) (lf 137998641790996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014103650366) (lf 936825693675978764) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572181645) (lf 8486421091800106762264) (lf 8560289168072744091736) (lf 121506572181645)) (node (lf 11806208975238779502624) (lf 9150666024534118629430) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1008928926440472734) (lf 1130511269750145062) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 891794094777827348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 83572078723204) (lf 3506557) (lf 7969885237237047148570) (lf 83572078723204)) (node (lf 7046832165) (lf 7527082324569524437036) (lf 7046832165) (lf 7046832165)) (node (lf 59928551710733) (lf 1117004865827717196) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564976683) (lf 6124994647185017716744) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1812127763) (lf 102263910252602) (lf 1044926379994775590) (lf 1812127763)) (node (lf 7583834161) (lf 9150666019036560490540) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 138001460928574) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 7969885227341442498568) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 6641602569237720039448) (lf 7305793463174249873470) (lf 2214797335)) (node (lf 1531963) (lf 837769592289312822) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1130522263792844822) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 972854491231944716) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 9150539925943575281722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095056) (lf 1130531061228175402) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457357) (lf 8781623037976501747732) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 891795194289455126) (lf 1597573)) (node (lf 3422904355) (lf 819740898383806492) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489704943750) (lf 1080976068271767616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15570862244) (lf 1130525565012131902) (lf 15570862244) (lf 15570862244))) (node (node (lf 95118293049477) (lf 83572212711448) (lf 936853181466918944) (lf 95118293049477)) (node (lf 102815948431523) (lf 837764092986343468) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 8486511196778003169364) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 7674584199774221926408) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657363) (lf 1117004867103031372) (lf 8781587019075087368230) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 1008905279020466228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130525561388253192) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757524684936) (lf 810731502924365848) (lf 8191291225207982391364) (lf 118757524684936)) (node (lf 4362575925) (lf 8855355989767643299894) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454554264) (lf 138000118136864) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3522845) (lf 6124994653782087483412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 8781532967083465801750) (lf 1409392645)) (node (lf 12148056227) (lf 1008892084880932892) (lf 12148056227) (lf 12148056227)) (node (lf 7046995977) (lf 126450683035712) (lf 7046995977) (lf 7046995977)) (node (lf 128108608413863) (lf 1130525565817438282) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 98965106720820) (lf 1044953867785797664) (lf 1695889)) (node (lf 95119165653132) (lf 918828888023990316) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040845519) (lf 8855446079352376918102) (lf 16040845519) (lf 16040845519)) (node (lf 62129856913457) (lf 7010528434717234380808) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6641530511650192507012) (lf 1117010364661170262) (lf 8191264189316566958122) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 954862084163272756) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 891789699885613068) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056379) (lf 6125012663782550487052) (lf 2056379) (lf 2056379))) (node (node (lf 837756402512576650) (lf 918817891968090136) (lf 8560262136579375169606) (lf 837756402512576650)) (node (lf 105015844192430) (lf 100062672404534) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690034775) (lf 90167805607972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 882786895388737556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3408249) (lf 891797393312579610) (lf 581639)) (node (lf 8486322024707295297670) (lf 9150548916650155622428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 8486457149184428113996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 5682227753418909384712) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731785) (lf 954863185621057590) (lf 8191327236412815376420) (lf 2214731785)) (node (lf 11745452199) (lf 9150548925446248644652) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 1080987063388291168) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974965) (lf 7969849198544423469064) (lf 974965) (lf 974965))) (node (node (lf 118209782145171) (lf 1117024657037197323) (lf 999907975236206640) (lf 118209782145171)) (node (lf 991287) (lf 8855446060660679245876) (lf 991287) (lf 991287)) (node (lf 53332287348821) (lf 1130517865612050452) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 7305658327697637818380) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 8265096191712208519192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 102260621705274) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1130522264866586662) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7305793440084505690132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3408255) (lf 8191327230915257237530) (lf 221195)) (node (lf 401417) (lf 8264952087519248678956) (lf 401417) (lf 401417)) (node (lf 12249124497688531337228) (lf 9150593979034708475980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13355938164705535475786) (lf 7969669054559328321544) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10403094675) (lf 1116994971498381370) (lf 8191210143922015158310) (lf 10403094675)) (node (lf 3959857203) (lf 7896026217641687826484) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1130480481410842632) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 7969930263337716285448) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 7822194189957278826520) (lf 7674737351848366751806) (lf 5972893719)) (node (lf 34638576115755) (lf 9150422830154240180278) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769369) (lf 137999044313114) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 7674728317161321299980) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 774704902110019612) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1035930175722438714) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 138001997414448) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 891795194289324054) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3539285) (lf 7231871356900223533078) (lf 155659)) (node (lf 53328528777241) (lf 6715425576528734748700) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 1035930175990972474) (lf 14295801989) (lf 14295801989)) (node (lf 1859747) (lf 122053643190320) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 136348770959367) (lf 972868784883023904) (lf 1400971)) (node (lf 32438747504683) (lf 6863008545114027376684) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 9150666036628746534988) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 7305604282303086018568) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161207443) (lf 123151745286151) (lf 7969876236634862157862) (lf 14161207443)) (node (lf 12148170899) (lf 8855256909476329340980) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1130493675550572552) (lf 119311307530437) (lf 119311307530437)) (node (lf 958517) (lf 8560262102494514708488) (lf 958517) (lf 958517))) (node (node (lf 48930482233353) (lf 8855211858086892765208) (lf 8781587032269226901566) (lf 48930482233353)) (node (lf 11584834534455804051482) (lf 1008906378532094006) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930391) (lf 1130507970409906202) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162391) (lf 7969885229540465754124) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3440993) (lf 7231979443291280621590) (lf 1204363)) (node (lf 12013838499) (lf 837755296893321244) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 1035944469373550656) (lf 5973352519) (lf 5973352519)) (node (lf 61029808136231) (lf 1130522266879852612) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 85766202163207) (lf 972885277557686304) (lf 7526974222789667537028)) (node (lf 837764100167843978) (lf 9150422824656682041388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731143) (lf 8855473099850629562452) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235982) (lf 747672308155727880) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136283283) (lf 1080980467862077524) (lf 855777391849898026) (lf 117110136283283)) (node (lf 12148048020) (lf 7822338320538517733428) (lf 12148048020) (lf 12148048020)) (node (lf 47834326425623) (lf 1130485979237498892) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 8191020978444014092300) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 7527091320773662916632) (lf 8781623064364780814404) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 8486457137089800208438) (lf 4094009373) (lf 4094009373)) (node (lf 1558297154224275482) (lf 138002265882656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457315) (lf 8781325800401094754324) (lf 3457315) (lf 3457315)))) (node (node (node (lf 13221568645) (lf 3441009) (lf 7674755344256643710998) (lf 13221568645)) (node (lf 810742502000967812) (lf 918820093004709916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532535098593296452) (lf 123152416636992) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 135805189808295) (lf 999913474338046032) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 8191102056431446442020) (lf 1433735)) (node (lf 1433647) (lf 9150503889449974857772) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 123152416637018) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 891787497708060680) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230220957885309060) (lf 1117015860944044039) (lf 891817184522125360) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 8486466143189543338036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976631447) (lf 1130534357749841932) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986864223) (lf 7674539165976971395084) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143888187405) (lf 1035911484024553496) (lf 8781587038866296668234) (lf 18143888187405)) (node (lf 4362592317) (lf 8855446061760190873654) (lf 4362592317) (lf 4362592317)) (node (lf 105784551419033653416149022) (lf 1130517866685792292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 999880487445200916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3187075) (lf 7305676349792728727578) (lf 1122313)) (node (lf 3288653833) (lf 1035913683316555804) (lf 3288653833) (lf 3288653833)) (node (lf 113263389532298) (lf 8265105227498765598796) (lf 113263389532298) (lf 113263389532298)) (node (lf 991337) (lf 8559919828922833928200) (lf 991337) (lf 991337))) (node (node (lf 5436219409) (lf 1035927979182309430) (lf 855775192826642470) (lf 5436219409)) (node (lf 16040583343) (lf 1116987273641672748) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1117024657037197418) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 7674728314962298044424) (lf 811091) (lf 811091))) (node (node (lf 7896026205551489900678) (lf 6862891440528599253016) (lf 1071971067906097200) (lf 7896026205551489900678)) (node (lf 991285) (lf 1080962874132480052) (lf 991285) (lf 991285)) (node (lf 66526963769431) (lf 1130494776001740822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 7453250294686092181516) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 8486466127796380549144) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1116994970222854202) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 1130507971483648042) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424585) (lf 8781541973183208931348) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548883) (lf 3473751) (lf 8560036930209727168534) (lf 548883)) (node (lf 87046200935750735069642768) (lf 7896017197248293535772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6912925767) (lf 1116994970223198266) (lf 6912925767) (lf 6912925767)) (node (lf 15638225061) (lf 130849736343600) (lf 15638225061) (lf 15638225061))) (node (node (lf 42334217805837) (lf 83571943931928) (lf 107756703318048) (lf 42334217805837)) (node (lf 58827831861283) (lf 7896026213243641315372) (lf 58827831861283) (lf 58827831861283)) (node (lf 990906280989769868) (lf 963886875604074580) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7315497005) (lf 882780298318970888) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 9329000512) (lf 8191246172719034187814) (lf 1220629)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 137997836484616) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 5682263784414951669772) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507029) (lf 810731500105793560) (lf 7674737355146901635140) (lf 119307280507029)) (node (lf 1126004372998078618) (lf 1116992771199598646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709622493337) (lf 1130517866014703642) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326231) (lf 7969930265536739541004) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3359079) (lf 8191210135125922136086) (lf 1597587)) (node (lf 15235080355) (lf 8264979100320919928860) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 117653784674368) (lf 5973270537) (lf 5973270537)) (node (lf 108203214782563847118569510) (lf 1130517868967493702) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 385055) (lf 837764098019508268) (lf 972886377069330464) (lf 385055)) (node (lf 33538393350187) (lf 94564040310828) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 9150666041026793046100) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 7453232278088559411208) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190661) (lf 1008923973335646294) (lf 972870983906361386) (lf 99516071190661)) (node (lf 4228309015) (lf 918833287144243252) (lf 4228309015) (lf 4228309015)) (node (lf 103367511432038939215151126) (lf 1130494775330652172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164312) (lf 7231799293808627335180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87421711769747) (lf 8264961083723387158552) (lf 8560199086184591867974) (lf 87421711769747)) (node (lf 4362592311) (lf 963870381855916086) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 122053643190304) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 7010456383720266088468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 8191327228716233981974) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 954848888949997596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1080990361923141696) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 1130534362313244752) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 1116991672695062580) (lf 891802890870849572) (lf 1695919)) (node (lf 7449485359) (lf 8486457131592242069548) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 1080990361923141722) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312604388730732592) (lf 999873890375565320) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517438318590189256710) (lf 126453166194790) (lf 1044939574134423600) (lf 84023517438318590189256710)) (node (lf 450613) (lf 1008905279020679220) (lf 450613) (lf 450613)) (node (lf 9076798002144061571270) (lf 1130493676355878932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652382) (lf 882782497342226444) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86322065875085) (lf 7822338305145354944536) (lf 8560289163674697580624) (lf 86322065875085)) (node (lf 4362575921) (lf 9150620988537844842550) (lf 4362575921) (lf 4362575921)) (node (lf 1008928926440472734) (lf 91267317235750) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 8191120062033862934548) (lf 3244351) (lf 3244351)))) (node (node (node (lf 684626317392527492) (lf 3416479) (lf 972862187813339162) (lf 684626317392527492)) (node (lf 7046750217) (lf 9150666010240467468316) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 1035940071327088716) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 7969660047360073564168) (lf 16712081641) (lf 16712081641))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 936839987327270950) (lf 1204243)) (node (lf 4362477613) (lf 9150620983040286703660) (lf 4362477613) (lf 4362477613)) (node (lf 6107619411) (lf 137999716098084) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8781532959386884407304) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 702645110793535512) (lf 1044957166320730160) (lf 13745439023113)) (node (lf 8120705049) (lf 7527109351664846848054) (lf 8120705049) (lf 8120705049)) (node (lf 6510288981) (lf 1130512368188047382) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 882782497342357516) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 9150503897146556252218) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 1130517867088445482) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260747) (lf 8781587009179482718228) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 8781415873493153955862) (lf 1138821)) (node (lf 1335331) (lf 810733701947621404) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1008918473160097856) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15571108004) (lf 1130514569895690302) (lf 15571108004) (lf 15571108004))) (node (node (lf 81000834017453136398098442) (lf 1008889888475185176) (lf 130849266073632) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 819749697295401004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 116555346821204) (lf 5436465227) (lf 5436465227)) (node (lf 7584211047) (lf 6125057697579801018376) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801155093) (lf 136348502523968) (lf 7969930279830390702118) (lf 46732801155093)) (node (lf 3557187605) (lf 954862082686713908) (lf 3557187605) (lf 3557187605)) (node (lf 972894631594852500) (lf 1130514566271811592) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798679) (lf 6272559594774731063308) (lf 7986798679) (lf 7986798679))) (node (node (lf 972861642219094152) (lf 810731501850624024) (lf 8781541999571487998020) (lf 972861642219094152)) (node (lf 4094124085) (lf 8265060179407863906358) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905638552) (lf 1130534358689366042) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277083) (lf 8560262104693537964044) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 7453367393773962166294) (lf 1409359877)) (node (lf 1351717) (lf 954848888547180572) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 1080981565829988416) (lf 5436383241) (lf 5436383241)) (node (lf 131407277777095) (lf 1130534361642156102) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 999913472794427424) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1080958476085624876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 1117010363385856086) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946257) (lf 8560036922513145774088) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525670533) (lf 1035945568885194763) (lf 7969885246033140170794) (lf 117108525670533)) (node (lf 105015642841255) (lf 954862083089530932) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 855760902866583564) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712122584) (lf 7969669056758351577100) (lf 16712122584) (lf 16712122584))) (node (node (lf 711654513434574986) (lf 9150404799263056248856) (lf 8560226107782356140102) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 9150548930943806783542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 138004682096672) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 738671705165398036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3506547) (lf 765696601867157530) (lf 73735)) (node (lf 1035923583015338118) (lf 8265105201110486532124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1117024657037197376) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 1130534363252768862) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 100059853537291) (lf 7969849213937586257956) (lf 2214731789)) (node (lf 4228243495) (lf 963864884297777196) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1035951066711900256) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175186128) (lf 7305766411889671651336) (lf 16175186128) (lf 16175186128))) (node (node (lf 118207768879251) (lf 1117019160754192486) (lf 909835981346619440) (lf 118207768879251)) (node (lf 4362526745) (lf 1116991671688183860) (lf 4362526745) (lf 4362526745)) (node (lf 9076798002144061472918) (lf 1130507970007253012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 7969732107153134878732) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 918817893981454360) (lf 8781650096957661364312) (lf 86321998758028)) (node (lf 1597507) (lf 918836583665762362) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1130512369261789222) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522881) (lf 936830091722620948) (lf 3522881) (lf 3522881)))) (node (node (node (lf 83572548509830) (lf 3539325) (lf 8781541976481743814682) (lf 83572548509830)) (node (lf 303113) (lf 7822230229749414133804) (lf 303113) (lf 303113)) (node (lf 44535388872717) (lf 8486511192379956658252) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 675614714117668872) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3422773267) (lf 102261695397895) (lf 1071947978161651750) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 819754092523339828) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 138001863581764) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 8191246156226359771144) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233367) (lf 6862963498122637312024) (lf 7674728344649111994430) (lf 48930482233367)) (node (lf 34638710399019) (lf 8264979114614571089974) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 1130525562327777302) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 1071933684510490636) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 6641602571436743295004) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 1130534359763107882) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490125) (lf 82466593570838) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3293535) (lf 936831191234248726) (lf 1138823)) (node (lf 6644129827) (lf 7527091322972686172188) (lf 6644129827) (lf 6644129827)) (node (lf 5436399685) (lf 1117004865827602496) (lf 5436399685) (lf 5436399685)) (node (lf 1892455) (lf 1130531062570352702) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 1080947482513244184) (lf 972881979022753824) (lf 112710479093893)) (node (lf 102816082649251) (lf 7822257251347178405932) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 1008922871877861460) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 7969732104954111623176) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190675) (lf 963886877550231636) (lf 8191327237512327004198) (lf 99516071190675)) (node (lf 99517816152213) (lf 1035926877187342388) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721043) (lf 1044909888193232904) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712130775) (lf 7305577262904345001996) (lf 16712130775) (lf 16712130775))) (node (node (lf 118757524668552) (lf 8855247886883911794712) (lf 8560226106682844512324) (lf 118757524668552)) (node (lf 4362575917) (lf 9150503894947532996662) (lf 4362575917) (lf 4362575917)) (node (lf 52232909905995) (lf 16844718112) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 675621311187435540) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3506539) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 99517413499013) (lf 1035913683047809052) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159889) (lf 7114276928) (lf 7047159889) (lf 7047159889)) (node (lf 131407143526567) (lf 1130531063375659082) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 98965375156276) (lf 1071975465952673824) (lf 1302667)) (node (lf 11611226276) (lf 8265060173910305767468) (lf 11611226276) (lf 11611226276)) (node (lf 1712209) (lf 9150593984532266614870) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 7231889363602151653384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822122132367603810436) (lf 136348502523994) (lf 8781587021274110623786) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 8855392017465150701620) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130512367516958732) (lf 135804250415303) (lf 135804250415303)) (node (lf 892989) (lf 6272586616372495335436) (lf 892989) (lf 892989))) (node (node (lf 1286173) (lf 954846689523925016) (lf 8781623065464292442182) (lf 1286173)) (node (lf 105015844192414) (lf 1080963973643976758) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510338139) (lf 137999715532836) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 891794094777696276) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3424633) (lf 909811792090497050) (lf 1122439)) (node (lf 3288653861) (lf 1008892084881145884) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385855918090) (lf 954875278302806092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032807) (lf 630578716770140168) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 8781623046772594769956) (lf 3288473609)) (node (lf 12819226795) (lf 1008900880974168108) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 1117015860944126048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958563) (lf 8560145008904202862600) (lf 958563) (lf 958563))) (node (node (lf 118209782210711) (lf 1117024658312331376) (lf 1071965570347876400) (lf 118209782210711)) (node (lf 532533) (lf 9150593965840568942644) (lf 532533) (lf 532533)) (node (lf 5973401685) (lf 1130534358286712852) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 7969741114352389636108) (lf 3260675) (lf 3260675))) (node (node (lf 120956816359564) (lf 954846691000483864) (lf 120956816359564) (lf 120956816359564)) (node (lf 5570650179) (lf 1008908577555349562) (lf 5570650179) (lf 5570650179)) (node (lf 53332689952801) (lf 1130525563401519142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 8191237155624174780436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 352267) (lf 3441023) (lf 8560262112390119358490) (lf 352267)) (node (lf 860209) (lf 8486313016404165951532) (lf 860209) (lf 860209)) (node (lf 114912724082885) (lf 1035940071595622476) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535475754) (lf 8191029983444245594120) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 12013707411) (lf 112159514787904) (lf 8560145025396877279270) (lf 12013707411)) (node (lf 3959873587) (lf 819754094268170292) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1130484879457419272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 8191291192222633558024) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 7895981166252251250712) (lf 7969885257028256448574) (lf 18143619751945)) (node (lf 34638576115739) (lf 918834384642506806) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 1130493676758532122) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 7969876222341210996748) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 7822194192156302082076) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 102261695660090) (lf 14295802051) (lf 14295802051)) (node (lf 7181459523) (lf 138002265882672) (lf 7181459523) (lf 7181459523)) (node (lf 3391829) (lf 936831191234117654) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286731) (lf 3359063) (lf 7305658333195195957270) (lf 286731)) (node (lf 53330676293661) (lf 6862999529118679597084) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 8855473085556978401338) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 138003608223792) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 810731504870522904) (lf 1044926379994693664) (lf 1663115)) (node (lf 58827026571307) (lf 819749694476828716) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301325) (lf 963886874530332756) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742765) (lf 738665108095631368) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013756563) (lf 123151745286155) (lf 7453376409769309945894) (lf 12013756563)) (node (lf 12550856883) (lf 9150404814656219037748) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 1130494775062216712) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 8560289124092278980616) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 9150359763266782461976) (lf 8560262132181328658494) (lf 5972959257)) (node (lf 105015911276699) (lf 1035927976698970166) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 1130511268944838682) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227927) (lf 8781541968785162420236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3473761) (lf 7305766419586253045782) (lf 1335435)) (node (lf 15235063971) (lf 7527109337371195686940) (lf 15235063971) (lf 15235063971)) (node (lf 7047094343) (lf 116555346772032) (lf 7047094343) (lf 7047094343)) (node (lf 108203214782563847118798918) (lf 1130525565414785092) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 85771235622940) (lf 999906875724562464) (lf 7527046280383705464964)) (node (lf 837765199679471754) (lf 918828887084367916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 9150621005030519259220) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235950) (lf 7010510420318724866056) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657349) (lf 1117009264881107028) (lf 882798990016774186) (lf 86321931657349)) (node (lf 1499191) (lf 918833286070501428) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 1130488178260787212) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 8559955859918876213260) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 7822239225953552613400) (lf 8781695121958818873412) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 954863183674900534) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 138002668584992) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 693635708623208468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 7969930271034297679894) (lf 10000375941)) (node (lf 1368103) (lf 8855355975473992138780) (lf 1368103) (lf 1368103)) (node (lf 12101532535097922191368) (lf 1080987063388209216) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 9076870068535266394310) (lf 1130525566220091472) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695879) (lf 98965107064884) (lf 8560036937906308562980) (lf 1695879)) (node (lf 3288719403) (lf 7896161321232462676012) (lf 3288719403) (lf 3288719403)) (node (lf 7584096337) (lf 1080987063388209242) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992432) (lf 909801896485978120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 936853181466918960) (lf 1237015)) (node (lf 1107989974220062870) (lf 963869283418030132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118211661586583) (lf 1130485979774369812) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986864191) (lf 738667307118886924) (lf 7986864191) (lf 7986864191))) (node (node (lf 10478020867438799962132) (lf 83569997774872) (lf 8191327260602071187536) (lf 10478020867438799962132)) (node (lf 4362592305) (lf 9150593966940080570422) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162959) (lf 1130525563267301412) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391803) (lf 7010510426915794632724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73733) (lf 3219847) (lf 8191120065332397817882) (lf 73733)) (node (lf 7046832167) (lf 8855473069064303984668) (lf 7046832167) (lf 7046832167)) (node (lf 112163810721930) (lf 8855401037858544992332) (lf 112163810721930) (lf 112163810721930)) (node (lf 16175145191) (lf 5682263782215928414216) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731940489) (lf 100064618692662) (lf 882796790993518630) (lf 9731940489)) (node (lf 1071961176664260774) (lf 1008900881645305900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 137997837049864) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987))) (node (node (lf 7896026205551422750854) (lf 702645109048705048) (lf 999917870841004080) (lf 7896026205551422750854)) (node (lf 8120606745) (lf 1116991671688314932) (lf 8120606745) (lf 8120606745)) (node (lf 53332287348761) (lf 1130496975025029142) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 7969759128750899150860) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 9150548914451132366872) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 918836584605384762) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212121) (lf 1130511270018580522) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457353) (lf 8191264177221939052564) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 8781397859094644441110) (lf 548899)) (node (lf 87046201075363972919820304) (lf 810733700873879580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 954875276826345536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235326117) (lf 138004682096688) (lf 15235326117) (lf 15235326117))) (node (node (lf 80999653353768227677749252) (lf 83572212367384) (lf 108856349163552) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 819749696221659180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 9150548947436481200212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 891787497707929608) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 131948912050183) (lf 8560181054193896308774) (lf 46732801122323)) (node (lf 12550824083) (lf 837768493851426868) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1130507969201946632) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 666609712812425228) (lf 974951) (lf 974951))) (node (node (lf 119307280507017) (lf 7527082313574408159256) (lf 7969885260326791331908) (lf 119307280507017)) (node (lf 1126004372998013082) (lf 7822338321638029361206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136903762026649) (lf 1130522264061280282) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162395) (lf 8191291194421656813580) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3408231) (lf 8560145016600784257046) (lf 1597603)) (node (lf 12013887651) (lf 837755299711893532) (lf 12013887651) (lf 12013887651)) (node (lf 7047012361) (lf 1008923970718318656) (lf 7047012361) (lf 7047012361)) (node (lf 128108608643271) (lf 1130522267014070342) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 94567060209708) (lf 999907975236206624) (lf 647215)) (node (lf 26941055131661) (lf 1008900880973955116) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1035945568885227606) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 7674593206973476683784) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235077) (lf 1008923970718318603) (lf 8560145027595900534826) (lf 117108257235077)) (node (lf 3691307031) (lf 8855355988668131672116) (lf 3691307031) (lf 3691307031)) (node (lf 103367511405016791359471638) (lf 1130496974353940492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456473) (lf 7305586270103599759372) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 8486322012608304431128) (lf 8781560015069509140550) (lf 102815008792731)) (node (lf 4228341815) (lf 8265105215404137693238) (lf 4228341815) (lf 4228341815)) (node (lf 15101304989) (lf 138003608223776) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 7231817312605183361044) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 8781623039076013375510) (lf 13221666949)) (node (lf 127005875298467) (lf 8486457122796149047324) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 1117019159478976576) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 1130531064315183192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 936838887815643172) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1117019159478976602) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 1044909887320358920) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279848181766) (lf 1080990363466727526) (lf 891820483057057840) (lf 84023517546408279848181766)) (node (lf 3691421721) (lf 1035926877187555380) (lf 3691421721) (lf 3691421721)) (node (lf 8191327264458147414166) (lf 1130494775867523092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652350) (lf 891789696731185164) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572230805) (lf 7896125281440327368728) (lf 8781650092559614853200) (lf 121506572230805)) (node (lf 4362575905) (lf 1080963973644107830) (lf 4362575905) (lf 4362575905)) (node (lf 123160269340830) (lf 137999849750566) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277119) (lf 855765297221992468) (lf 3277119) (lf 3277119)))) (node (node (node (lf 684626317392527492) (lf 3441021) (lf 7453376403172240179226) (lf 684626317392527492)) (node (lf 401445) (lf 6862999537914772619308) (lf 401445) (lf 401445)) (node (lf 44535388921869) (lf 112157300310092) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549880550) (lf 8191020976244990836744) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1543675923) (lf 102258876825607) (lf 972868784883105830) (lf 1543675923)) (node (lf 7583703085) (lf 1080958476085968940) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 138000118751274) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7453376393276635529224) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 8486204919017992585240) (lf 1071978764487606320) (lf 1677910037)) (node (lf 991257) (lf 7822257256844736544822) (lf 991257) (lf 991257)) (node (lf 66526963769429) (lf 1130514567211335702) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 891789696731316236) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1080947480969691160) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 954865381624414266) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 1130522265135022122) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342667) (lf 8191327227616722354196) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 855766396733620246) (lf 1204357)) (node (lf 2885984291) (lf 9150395794262824747036) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575395639430) (lf 1035940071326974016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127558517031076) (lf 1130517868430622782) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 95117487743109) (lf 1008889885857349643) (lf 882809985133166624) (lf 95117487743109)) (node (lf 96218878664867) (lf 8855256905078282829868) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465223) (lf 1080980466318393428) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 738665108900970504) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801187861) (lf 136348770959424) (lf 8191291208715307974694) (lf 46732801187861)) (node (lf 4094074901) (lf 963869282075672628) (lf 4094074901) (lf 4094074901)) (node (lf 990909030104334484) (lf 1130517864806744072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 666609713886167052) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757524684948) (lf 8264952076524132401176) (lf 8781560013969997512772) (lf 118757524684948)) (node (lf 4094124077) (lf 8486421108292781178934) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962530456) (lf 137999715434528) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3293467) (lf 8781623033578455236620) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 3557138469) (lf 963856087936139292) (lf 3557138469) (lf 3557138469)) (node (lf 7047159877) (lf 1117010363385823296) (lf 7047159877) (lf 7047159877)) (node (lf 131407277777063) (lf 1130517869235929162) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1071971067906097184) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 1116987273641459756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 8486511197877514797142) (lf 14966972615) (lf 14966972615)) (node (lf 62129856946225) (lf 8781397851398063046664) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136348821) (lf 1080981567373705302) (lf 8781541985277836836906) (lf 117110136348821)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 1130507969470382092) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708339416) (lf 8781325796003048243212) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 837756402579759242) (lf 837753097870065688) (lf 8781587036667273412678) (lf 837756402579759242)) (node (lf 105015911309487) (lf 1008906378532306998) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008927826794610844) (lf 1130494776941264932) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391789) (lf 747678904554356756) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3252619) (lf 855768595756744730) (lf 188423)) (node (lf 1035927981061849222) (lf 8486466129995403804700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 954875277229064268) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161895) (lf 1130534363923857512) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473613) (lf 100064886784054) (lf 7969903257133114802212) (lf 3288473613)) (node (lf 7449468967) (lf 8265105209906579554348) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 8855473106447699329120) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124957392) (lf 7453340364479616499720) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 100615985504407) (lf 136347495776263) (lf 936857579513495600) (lf 100615985504407)) (node (lf 8120705079) (lf 8486511179185817124916) (lf 8120705079) (lf 8120705079)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 8560027917512914272268) (lf 3195139) (lf 3195139))) (node (node (lf 120956816408724) (lf 9150503878454858579992) (lf 8781695132953935151192) (lf 120956816408724)) (node (lf 4765294659) (lf 954865381221597242) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130514568285077542) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 972858889278455828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3359103) (lf 8191264180520473935898) (lf 1138699)) (node (lf 860197) (lf 7896017206044386557996) (lf 860197) (lf 860197)) (node (lf 12249124497688531386436) (lf 1008918473831350348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076604459) (lf 7010438362724686807048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570256915) (lf 102263910383674) (lf 7305766428382346068006) (lf 5570256915)) (node (lf 1466419) (lf 7527091336166825705524) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 138001997799494) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 8560181037701221892104) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 774702703086764056) (lf 7969876249829001691198) (lf 1677910025)) (node (lf 34638710399003) (lf 8486340043499488362550) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120967257) (lf 1130531059885998102) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 8560145011103226118156) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 6715389547731715719196) (lf 12819095707) (lf 12819095707)) (node (lf 5704884293) (lf 9150548933142830039098) (lf 5704884293) (lf 5704884293)) (node (lf 123709823844560) (lf 138001460478000) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178833) (lf 855766396733489174) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 972859988790083606) (lf 1204359)) (node (lf 87650737709102135901454371) (lf 7822239228152575868956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973270597) (lf 963886874261880896) (lf 5973270597) (lf 5973270597)) (node (lf 61029942616135) (lf 1130534361105285182) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 1116976279532273688) (lf 999903577189629984) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 7896044227642150830124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8855446078252865290324) (lf 6375989323) (lf 6375989323)) (node (lf 7449927727) (lf 8191093033839028895752) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108257235091) (lf 963886877818667092) (lf 8560262118987189125158) (lf 117108257235091)) (node (lf 12148162724) (lf 98963160563764) (lf 12148162724) (lf 12148162724)) (node (lf 52232775720983) (lf 1130531058946473992) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 9150395792063801491480) (lf 8781587035567761784900) (lf 1269787)) (node (lf 4362575901) (lf 7896161326730020814902) (lf 4362575901) (lf 4362575901)) (node (lf 52232909840411) (lf 138001460477984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7231799298206673846292) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7969885235038023893014) (lf 9463472261)) (node (lf 12148121765) (lf 85769021030428) (lf 12148121765) (lf 12148121765)) (node (lf 5973352457) (lf 131948912263232) (lf 5973352457) (lf 5973352457)) (node (lf 127008828350631) (lf 1130534361910591562) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 963869285364187188) (lf 747687701318516772) (lf 1433739)) (node (lf 11611226252) (lf 8486421102795223040044) (lf 11611226252) (lf 11611226252)) (node (lf 6510223439) (lf 9150621006130030886998) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 7305676339897124077576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 136348770959450) (lf 8191327239711350259754) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 9150539922645040398388) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 1130514566540247052) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790460) (lf 7010456379322219577356) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18143888236565) (lf 963853888912883736) (lf 8560289158177139441734) (lf 18143888236565)) (node (lf 105015844126878) (lf 1116992771199811638) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510338135) (lf 1130507971080994852) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 909808493555613716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3449251) (lf 936833390257373210) (lf 1237127)) (node (lf 319525) (lf 1080949679992815644) (lf 319525) (lf 319525)) (node (lf 99740291233317385788735498) (lf 8855392030659290234956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 860263) (lf 630578717843881992) (lf 860263) (lf 860263))) (node (node (lf 5435957257) (lf 100064618561590) (lf 765703199339659302) (lf 5435957257)) (node (lf 16040452267) (lf 1035922479141044268) (lf 16040452267) (lf 16040452267)) (node (lf 1080978823360118928) (lf 9150666047623862812768) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958547) (lf 8781505937789120135176) (lf 958547) (lf 958547))) (node (node (lf 6715326495144419672198) (lf 6346382606463792283672) (lf 972888576092618800) (lf 6715326495144419672198)) (node (lf 4362510361) (lf 1035926877456089140) (lf 4362510361) (lf 4362510361)) (node (lf 66526426882133) (lf 1130488178931875862) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 9150539907251877609496) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 1035930175722225722) (lf 6644392003) (lf 6644392003)) (node (lf 53332287299617) (lf 1130531060959739942) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 8781532965983954173972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 614411) (lf 3473791) (lf 747687700647411744) (lf 614411)) (node (lf 7046832137) (lf 810742498040643628) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301387) (lf 8855473095452583051340) (lf 121510062301387) (lf 121510062301387)) (node (lf 13355938164705535279146) (lf 8781325793804024987656) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14161191059) (lf 117656804573248) (lf 8781505954281794551846) (lf 14161191059)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 1130485978969063432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1126035161941164210) (lf 8560226073697495678984) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214797333) (lf 774702704831594520) (lf 8191246185913173721150) (lf 2214797333)) (node (lf 34638576050203) (lf 954863182198341686) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509781) (lf 1130494776270176282) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 8781532961585907662860) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 7895981168451274506268) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 1080966172667232314) (lf 14295867589) (lf 14295867589)) (node (lf 7181459491) (lf 114357061681200) (lf 7181459491) (lf 7181459491)) (node (lf 3424597) (lf 972859988789952534) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p36155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2142d2d305094bb64338790a5af378412f8dc8a5a71cec15f82c3010a0b743f652c385861fb611182a68eab1cec95143bda48a120c2408e351c521074726428790ce1dda142c3bd259a37d403e8db525864b5c05b80bd03fe07ec0fb8e551af2365495c8173257a03cc14280d501b6038c6a28d211c9a00fc053846b0902121471f8e290b3e0f640d384590f2a20fc3f6428581e6015c03e873b25a602c41428287034a2ff43c785bd0eaa4bae3ce820ca5a703cc02b92d2a5c301f416383d101c24b9a96bd2d725c20cec6f082631c1d4ba639d83bea5cf082c972c0b1257f4afc3ce52e383ae062c03752e1a5ae1cec37b86eb068a4b7e17083bea5bb348496dc03f00e14b6639d81b7810606da95ed2bd038202046a252d78e760eea958c6f70dd6017c030834525614b5607980b125a71dd43bb87790eaa1d643ad879d0f221e1c10681a70b760532968c1f725294b3e3c4883f0f551e0610581190f3e219c3c052cd8e764b1604292c4a59712042325231810e48c2964c2e106894b1e43d883790da20da960c73b25814b1616e82a2a587077c39d81e103c636546bc92a181064b021dec3bd25624a82960c10103754afe4328774a57b06f40df81c11aba351495dc04701454ae6251849f256f38d49228e3ea5631cec06180c507854a861de92b725424ac469052a1a54201c295bc73b256b02dc959c0b907854ac613a82691b923784957c061255b0b84953c22104a50ef61de8d2100ba4a9a1dec3bd0dd61ccc1de866904d209d46f08dc9116b0184170822104a9211e43f87658d8e1cae3b28846877b1cac1de88b52557348413d8e0ea55316e42f948b5916a4a9e95092a58e764a921dec653077a15641d391e6a54b01c4951c0b701720efa950c6f30086011430c529f84ca383a94dc0e700dd479e384874f0ec7479c396472b8e56199472b472b8de6185430980511cae1cac90982811a411cae72b8e4d0da22bcc3618e0e877b1bcc72883bd0c2a184c72b8051087a110c72692131a410ef639583bd0ec62bc294cc01b15db00bc12247638ca61cac728929915e6199c576870f0bf64a6c43e87631062189c2168425083e34847268e29253b0114909529b874e1d3a94cc72b15ca194c1d386f50dd61a0c94c86c510821da441a88770ea61d3c2dc85c10dc22b6c33d85510b3e07ec0ad92951b294a6645a8e51097a1094218843f0986131c71a8e291a422b145749245008a48a494bc0e700e12a7e43b887d0ed21d8c42088310d8e098c314472b8e5607ec94b8e5106de4a640a992951b2a1d0439d86f50ad215cc56a8a9f158e0684289812b13fd4a662b4897ca52f394437a86eb02b2056c94c8e350a9a4a5c71f8087096611a41f1841f1c514a5e728929706de260c2298573083e25e44bd83ff1c514a6694a8d951ca249142a48e3f1caa167c94bc57d12fd4a5639d8ad7810606ea395d2951ca21bd4375833b05c235e43958e57252e4a642a98e350b96148472a8ad70b7a2b5294cc0610c764a640178254a5331bd43758415082e12dc2a852979ca21cac72b8d7902f61bdc37a86eb252e154c71a852112fa0d942b98a7724ce2b1a94bc0610de618ec2f78255044218622f7c3e10e82485420a84b70bdd4a5637b86eb06890ef6375873487770ef406483baa5271cec17286af2523032c1df528f8b621442946c5810e694a2e115822d0dfd1d9e3b38862a51308142f1528782b20d12942c70b0cb61cb20e3c1a1038d4a0e3848750a50304a493e527f8e2a1034295527d85fe0c8293dc71f0e6949e693685e2844f089c01852778e3a162439a52758e261d42939c12924e30c04190526f8bc249b63fe886d104549ae27785830b6604ac28952698602499e098832090a3214437447ff90be1ffa932c06b0ad639ea931c66b24c31c6c399525f8ff6204643c8810a4bb19ac398525b8a5649663fd880790f2201a92bc2db054149562d883ff0911494e3a686c524a321dc43c884089c7178442e885f1049136e26d80bb09c5493e381855d09ce13ea926c017005a101a925c22504460e42924c38d0722021411182dd0541491e02e8072a48b021c25883e908d1490e9218efb084e3bca921d2411dfe10ac77843918e760e42920c43d084a3bda91fc063082a1c84209523d8fbe48ee41f87888c73105431786390dfd48e6180831ea46f03040638030844f089411386fea46b018c2588412a467021c68d9231896611a2917c71d0b9548b625d80cea45703fc27c52298b5a1232913c6ed0df21542912c71b0e6d488e24a84cca44300b41f283e702860c7437f521f81f204f290ec5ad0921155602e80708a9f1554377854ea4371d042fb52198bd21d0a90bcd150b3e346a230c08707c6118290ac4ab0b9f018c1f084148b97173c06585caa4270174908c0eb00e1483e25685d0a41b01742558414a4170174075806e88c311f42548460a41312ac2095207848608ec01852058b6a1d0a901c4530d0a48062d191ff8e7e20448fec87910d147ee16f82a2a3f308a414f51f78d0a114c33f51f58d1a47ce15a91f18e7e1ee44248870a3df1bd48f6c5ad0e8547ae37e86ef03ea07dc1a151e988a616a28f3c85923cb21e443b51e3821206d28f0cc29073a2b428efc4f109e600c28eec68b05e21b328edc5bb09da168a396c7010e59476626184c718f5) (ReplayFast.packedGroup 6 0x360a9d2c99b02fe35ea9d0c6f706414e1e39f885b10da21aa972c017007e07740dc52ada5ca083a6d5c83f0ef506166d58d61030a33fa6d5c17902ea340a473cd731b5605c468c406d816e030c036488391064e3c9c947678ece200a441c73b11064e945bc4883a70e4e9447386f711062c0c18f832126e64ab49d44883a74a0e5417d83850f961f5c441836517a24e841b189b0a7431bac39a85890b222ecc9c68bc2a70f4e949d093871b094e969d0873b0776361448686f70e760d649d289c7274e0c829d4d37f1b054e9e08e812903714e96375835b06b20d344cd8b5116ce1cd42c48591168e2d6427685c1271a16949d1c87b102721b440953a18e760eec375836b06a60da45e88bbb13621cd42c485911766172c2e08e1a90bb217c42e539f8efa02c29cecd851a9a35aa9cdc80f105622023fec86d0ff94e660948320a72f0a9c6f2538f8e764e449c753938e764e4a9cac73b15460eac559539397c24e461d783ab17114e3e1d68b78a71b1c442df8750a71738542508e1ea713020c39d82a5054600ac0649294a70f353437b86eb06862e226a6c1f51a994e0e041873b27054e16041873b006600d469b8d55270703ec0e681b8a70305c40b68d4a90d321a439f52b185ca12bc36786aa90ef21e443b9282a54b360433b8d8a9b6736cc3ac92b104c609bc13d8db71a0e010c9524db38e760b946d983bea6ff098c6bf5217a42e34026d9c2e50dd61bd406581fb03fe1abc99086430c6e155c9bf827d07a236ca9bfcaad1556170413e8e52a6fb12bc067537b858e0b246e553798082491a9a7c4a3093e4d3a9bbc2711b6d4dd60739330a6e703ec96852bb816e02f495d4d27a6e64dd469181bf1a4d4dd60e281c11a914dce6a58d7b038634a29b8c0e11a514dbe35386af0d62124c983536d85224d5605882870f5d4d1e9aa93471a5d4dae0219246a6d31294250849b092601742408d3f26cf00fc94b53659bd649146f4536388ca12042359361806602429afc2190c4a09329aec8570f514d6e6b38d511a124d660b6814aa6af09741328d04a6ab0acc1578db8a6a734549228d12a6a31284252934f9bae49146ea534d80ae02c49788150a697146c29485d51bb91f1643c87c4a5fb037406b92fd259633ea240c087248a119469e84811c594d2607080dd1a054d1e1558d2aa68b375c3128e2aa3fb219c3b6484d8dd21cfc8fe884ca6871d449a0c73f23fa21da3b4c76910ee1d4299fce2d266e391a99ecd3d266e3502437c86f0e7d4b8e9719330a6771e9c99cc8670f5d4cde25b92f4a66b07840e080b101224cce3ba88650ed54cc6040803f0145301e39d86931809299e39d8ccd180e068453352e380be1d04971932f8e8200fc02081daa59712a4965532d89421294715476181621d843bf532b8ef202c2994c05900b63752993cdfb264b18941ed840ea5970204965532382d201ba990c73b0dee1bac1a283baa62f0f6c294840ea61f00ac15352f58a921752970c4a1094a4b066fe92451bf5353604192c08eb7491471847599a9a4b4c96682850eb234bc6f180d700f20b34170873b1b360eec1df833b03be07fc0fb8d671be24b846c04759850a353496982e100c21d0439d807d05a64bd41dd83bf064e0cec05b81df03fe07dc0ec9321055e4c3c25380d7055e1d646b08d5f07a21d6a987cdaf1b224c3c3adc1c113f51d6602b82d300fa02c43bc875b0f0e4c5c0a5875901e6364298bc16902de05cc6a5806d262d1d6602b814b029e002c07985290eb236249228d8aa64334a46928d411a4e038402b8173094e4c7e0799312a63b010c909531b80861552984c0e509364c22983d30701614c2e0218070a5f34c2c24d8d16a5eb0a146a692f51a6501b6020806ca5eb0b4c03e82e10e7636741dd83bf01aa0cec0ef81ff03ee35a47038d8325c305cc25381c125a935366a682e1050a1cec97a92f903be07fc0fd81f707760c9c9705319a5e202c298bc0571af6340c07980dd02ee4c4e98980b0a62b215c3c3531198a21a5c626530f87a236ba981c06100e14bc63c388570ef14b8604092f1044201240308255261e4c4431d80710dea1bac2ab873b2606015c13d8d031a02344c6848d1b07a21294294817317b230b40d092e0a6271dec91d814aa62301c413d827d1a3d4c3e97f8d9d1b06378c6b48e0705a6015c0798173094e052c3c3875b0ef202c406d930d80e23432985c2cd25fa345c984c0b10d7a4c1e3be87bb85ea1d7e3af87baa60b09ec680530384f633fa980d3011b2207c46af530183d207b46ba52ff80f601f46c052fd81ca037468b52fb8642091297bc3fb0c2535366a692f8a5e7360c0f48d689b2f21943c24d4d85c2020497882bd00c20a1405b81df03fe07ec0fb92f300fa0b4c6a692db25ed35366de8d631afa365c6e380e1094e35340b992d49a9b02040de81bf0146011c6a652d580ae4b52979c1f703f607fc0ef873b1bc636046b38df11b360b3403d80f300ae129c07080b10ef21d6c3c392f307751e5641f87948eb30b4c03e84a10cee2b8414887af0eb21ddc05880e11af6167c6d752f985c24ba297bc26f04ea343297ac73b016e0efa978c73b04520a9a96ec61d081d0a1697892d700c23724142875504ea4b7296bd2f125ad4bce193817302954bc670792f104f63482978c2850092017495252ef80ba)) (q (ReplayFast.packedGroup 6 0x2dc2ef8e17087213742428e108f271e4c3c8885710ce1e1c3cf814d041a146c2eb85ca925f1cec174832707761f661968dd085d305c406d827903be01543b68d7f00f64f043c4883f0ef61f6405882e91b9d1f669a78ddd03fe24bc6e8476d82e2036c0ef80550eda01ec9e08789107e1dec3d5826504c2077c06580c90fda086416780b1049a4b8430e86af1c1d1db613c869984ca360a13cc1df0196032405e873b03ee07e434c8d6304f21db46e88ddd1b3236fc6e59389054e0aa4015802f037211a40de8dd700fe1f64497c3cb1b9d1f660b88dc1279a082c6af87a3279620fc6a787712706023c696476d9ac607e46a680cb019202f49e393d90fbe1f643b647df8e821bac37a807d00f201fc6cd8d2f1bd64d9492292cb0a52155c2f98ded0bba24ba3b6d3c703ee077c02a876d1bca366c06d93dd0fbe02c29eed3c7270b0b2c6f147df9ac64f1c6cd80db03ee379413c87750ef2219442b879d0f0e4f741e58de28edb358c0bb8d4b04f2358c0fb81df00aa1db4000938502960b4498c476d9a964f6413c8d6303ee077c06580c9018602f402a873b0eda06e4015802d01da11a40a58789107e1dec3ef80b105a20b4c12a8e151c3e187432193171c25352e03293de8edb01949ef81f727ee06f49ec82791ac6077c02a80b10eea1de46a5886510ae1db43ce8787055e053c9fa8d9ca7ef0b441638df69a9709e46b181df00aa1dd43bc886510ae1e743c3814b029e03bc6a593f58b7e08326a5cd292706352a3b6c0d327b209e46b181f703be032c0618055011e1dbc3b6885710ce1e1c3bb814f0162146c29482d105a6384c70f864308314f669e382791ac607e40fb81df00aa386c6d78df101b601f416893d901621dd43bc886510ae1e743c383c927b94f660fc80cb017a4f649f9ce3b248a11a471883e30846389a13ccd6303f207dc13c832d1c354f6606580c9093a12847188e55254f190c35742798d32032405e873b04f236fc6e582a7044636de6db82711b9d36fe34c934f1ac607dc6e893cd033e1fe40ef80cb0192015403e82d101621de442b87dd1b7e375c33b8de10d5e187498b8dd50c6a377c13f8dce9b8300cc01a8d2d2706353a6dfc699019602f492284691baa0f8c2118dd284f3032c06480bd04f21f6624f84a70932128c95c86af0c864fc47158e331c5a119423e843b1c4109e69e38d6303ee37043ec87dd0fbe219442b883f0ed61de43c48dbf254e37949ec82d31c3e09e49f88e1ca7df0b646fa52a7865a358a6dfcd6303ee4a9c1968dbea54f0c9c06480c3254d4b761968e149b830c9c6b181f700aa370419680cb0192030c05e8e15248a11a4709802f07aa14a496e825a9b834f1c6b1819f0ff207dc6e08677065a37926e0c3271ac60324061805504a60964110861d262e370471a8dc90c7609e472b4dc18c864fc46e082791c65358e6a681f91aea07dc6b586991aca032406193ef1ac6088412a874b1af218dc3218d77085e35b29f7cd4d03f235d40fb8d6b0d32359413c8d7727de4fc606580c90c6e1aba9f7c74b1af11a666a6869927cf09946b4469980ca1a649efc0db2692367234cd3df1a9a07dc37b86eb048e0d240cf87f903f2077c06580c900aa09941308df71c0e36743f68699107e1e243d193e727d64f729f6c4a725714fae39d83ab16e54fa66d292451b454f9e3d1878903be02f402a873b02e2052c0a780ed0b7606e40de820ca7cb1dec9f1c83f0f9d4f760ef80bd00aa1cec0b8814b041603b49ee53e184ca37da95fc0b1257e08429efc1f71a9a09949eb53dd837a06e29ecc1f71b3e05c406d81f91c36077c02a93d91aaa03bc0a685291c26491470a807f27b7127c05853d983ee367c06d81f91c36077c06580bd00aa1cec9c180fb1a6e06e403c81bd0162127c24c84a326c638529ebcdf7066235a234cc2cf043201f43bd87ab0162093430e86990d5e4ae472a4dbda71e2f82143c01101620a1c3ab47b5903e1ed23f6c73b1b7a378c04287eca7a74f4c6ca53d580be07f429d8160a7a70dfc6fa47e18fa61f82999d33301614f4602482b9044609129e7c77701614f3606d8d98a79703c40778d7f1a9a35929e4cde306fe37da9e3c08526fd239e0c288e6a78b01349e1c22104894f06079814aa77f0dfc14753bd89da16ec2d253bb80fa0a3a9dcc73b07360e4c5874dab9b5602c29d2c6a10de61bac9d253a7a52a03ec0ee53a58c8e12ac368537f8e764e92982cd4d0dee1bac0c9937306851f1e43687c69abf015406d81e30416052c6a3d3150f4105f694a80fb1a9a4e046a3817d1ac1352633487328ff3147c6a688830dee1bac39d8343068a07dc96f451f9b064c1428f87f926f2352228fcd830ff235244418d7b27724e9c680819103164dfc6af827d07a2364c28f8c32a773360c98281591b061bdc37586f503224dfc1a185530eb2190c94953b7885236329dac6f70dd60d029d9c4291b114ec63da881f0ee5147e0308d8f0a36147c2908d911b1212dc9d0c63b08311fe69d0810d0e821fe41ae83652762075c6298a3f0b1e045c61353b1821a1d0437586f50a261cd4655811703ae29aa3fcc10d0dee0c849d087f9275f2d9c9d6c36b163d1fe65a886eb0e6a16242c88b470b9617046c847618ec21fe29d2c22905b60a9a9d0c10d27424e9418c8d7d26d64eae68093a784f6) (q (ReplayFast.packedGroup 6 0x4cd4a0784bd28320b1417282df1a6e37946c38df701a600cc1579333011d5066a0784af00ce1aaca0c941b810e119423484d70046033aa0cd40f095e1aac367859f1c5338a46fe540fa66a1d04a078087096a119423483e309220224a0c82e51a6e10a49f25419a81e505e25a94158d561abca09c6670db150461558db2a81f4cd42cf80670e763854a06c2e5077d502e1348ddca8131cec1bf8df1010a4dfc16f83dd854e0f746ee4e3d9c7a09b46eb5407895e1bcc375873b05ca4ac41e186af06761932a02c0670e76385417283c306764e12a01c4d7019d4e161348dd6a66b167c39d837f266a4f7c042937f05be0a9c11193f52709500607482c2a7eb1cec04282df054e00bc25a8468a70b4fd46eb533586fe128c204859f00f601549fe84bd095e4ffc6f58d9b27de021c23280db006611ac9c29334a7ff12bc37986eb010a4dfc16f86ab0d5e1b3c32653fd8b3e1d0439d93fb010e12d42328469005e0f8c248808908524fbc16f82a6a7f71cec6f5808526fe0b7c9fcc2a71bae088c9fac2611b854fce9538dfaa7e339542948d78a57b35149658e4c9a6f386c70b8d370b3e4af29f7cdf11a5e37b42cf92cb1bd5019e0348066a7d7003422f477f8efe02c2952c37f0cee167c2d0800d05260a5422d8cf90e8e0e9495253e99aea167c6b753e7a6ca12846fa53dd88ae4f729f2ce131c3649142cf8e14a7bf4d942cf8df0a7bb37941698e1ea7b311ac23253cda78e4f2e2148deca78305b40a6417180aa05c40a652a5843a086c346884c9b2b1fe49528d9488bf19dc22f536386fa0ddc426445785a24fba13cc4231bcd019e03380cb019209ec13c8df708ae1d6213cc06704f6032c064827925c2383c22bd3f1254e382c2178dfa84f3019c9e3827b1bc60b4413c8d8306fe33c497f81df0196032402a873b01621ddc43387910f5e1fac9b18dfb248a37f400692a71c1e19dc5fe82950526116c3a385a10016087410d868d034a003e1d2884c801b0b441bf800d001e06ac22b8294a6c709e403393c725fe09ec6f182d103be01540589363272f10bc70553638ef2215c3c3827904f6360c03381df00aa4fc47078d9d0e96381c0fe8d6902e203cc196814a9c6709fc719536182e24f02996d32d1c6a127471f534f8eea02c295ed2cb1c2938a613f8e3c9aff09fc70e4d3d87960dfc54d4201a7ee0b2c6f2406784f2077c06580c9017a01543a0873b272e08040fd80670d561ac469e8e291afe36646e88ddd269e01ec06d8dcf07964c1c13f82a91bbe0a8c3678dcb0be637641bf85dd17b94ae670586351bf538a6132826d0196032403386ab0d5e382c31a86cf1bf610a47004d87893e128c70a92451c2534f610081fb1a7a0b541648df69a7b08040fd8dd10596373a033c20103f6019c69ccd3905ae0b646e84d399bc20b5470f40679a9608040fd9397019202f439d80671bc236d470f8e551a7237d4153822304c2372269cc2791b2a01ec0ef8055257202c43bb88670f5e1e4406580b7017a0dfc10c828f05524af40d4859f1c7e49142348e351a570f8c2118e2880cf352c10081fb272e09e40338ddd1c3636446958df106fe34e425084a50eb71d6c71d4d399a5637c410c82791b2201ec0ef80cb017a0154058877710ce1ebc14a867727e534ae06480bd0e760a9c1eec22304c2371a033c20103f6019c1ee80c904ca1fb613087ec80cf09e403386998d3235fa293c3e30846361a291c2611a550f763a58dd0842b149c291884c80cf129c6a581df00aa01ec058877710ce1fac3d7877510ca1dac10081fb019602f410a924508ca11a423583dd07c612f4965936100ce34f40e0936280cf01ec02a806708464cd469c53619b46108c6d043dd840207ec25381df00aa01ec058877710ce1ebc3f58215248a1d2c70b84291c25085603d84a70e761d2c6e8821519e638542cf867717fa0a4422e845f06f20e043a283dc87bf19dc5fe420184024d821eec68d07ba0f7c4265397840207f49b0d3e71ac936fe25084a527d1357e9f280b0925f0aa4151420184d208023ecc86d0f27213c3744201840236623b6c3ad27d50ba639d8b83075e2f6a100c201028e4c82100c2010fb21db2100c7d9028e09e410082e902e2077c02a8d7f1ba203cc9e087931abe1e1c69681bd037e215c6a787cd257624bc6e582d11ac70dfc1da47d9865e1f62497c2b91b6d1e4e13c8d7f00f60ba40b880db03be032405e80550e76070410587930f460dfc41f8dcb0ee20a8c1548033011d1e4e079807b0f260692174c73b05d20c9c1dd892f0662358c6df4215819202f439d821504324e5a6dfc14704f208049b08e171b7e384421184391c26386429c85eb0b954d86214843f279a384c29c8e189b7f09e46c280f300f6051c100817101b6077c06580b700aa36fc0a6878510ca1dac3ce93cb041a175c26e846b090a4d8469b53cb816e02f40df81c11aaa34dc0238485014936fe06580c30a36172c2f58e190a4236fc7094d6384f21cec19383bb066236140798147040205c406d81df0196030c02a81bd1ac608343d088570f0e053428d85cb279a385c2f58e190a4210e49e553cd8196030c21484352797384c7088dbf87c2104a6b1c74104f2076439d832707760cc40a38201019602dc2eb85cb1ac6386429c8e13084610a47088e17090a13726b1c5d70196) (ReplayFast.packedGroup 6 0x1546e985d50ba2146c207842d0c3a1abc6edce4d0bd639426e9c4ad097639321eec1eb006601ec1ee8087248a374c532937f27ea4cd4252929e9ba7019c25985d50a36021c23483e307aa49141d3805514ca4dfc9fa8d3901621de442b87dd253e4cd402a840f084618946e94a6589661134532936487bb00cc53392a507ba129425093e7010a4dfc9a882651bf90f7695282d903d600cc03d806700aa02c43bc88570f0e0f749e38ddb1bd24cdc25b8d670baa03cc28d8539029a05e46f74ddba78e376c532c0670ba210b42148a649bb712b49e543dda54a00cc7139361006607ac16c807b00aa02c43bc88570f0e0f745fac06700aa375499b84b71aca1754079851b0a7205340bc8dda87bb0b6402a80b10ef2215c3c383a700ce0f7406685d50a362fd499b853904ca38f602a93d71c0635a40bc814e87bb019c3a08bf5096e17542e88e3d07b94d8616c81eb270a01ec03393011b9e4d8406685d1085a10a49e6cddb0bd637629b0c0850e760a9c1119376a6030f6c02a80b10ef2215c3ee80670c4a10a4207851b0baa12b49fe4e2785b201ec0f5805501621de442b87dd00ce37ac6e593011bd24cdc25b8e271acd4c06033805507b6189420784290a3637b495ec4ad0ba94a960198a671bea02149bf929e9c4f175407983310a364d3270fc4ad0bd61742533c4bb14ce4f1c17192a70d5e37a431b842f1be5299e03384bb1a6e299c6db8c05283136de6c38e2b1bd212549ff8e2c9b0f102424e84971bd64ffc71b4d3785960b546e74a6780ce07ac03d805501621de442b87dd14ce4cd4603c4bb0baa146c0f5807b266e30146e580d31acd301616f86ab0d5e18d471e86d894cf019c25d85d50a36174402a93fb07b6103c30e842d08521abc16f8a659bda17ac6f743dd8a7217da069c0f306624d32019c03301a60ef69228e31084610a471384611c8d034e01980d301b636ba0d1c6510c4a3012069c1a30066395471d84a100f6067c03380550e76034c70d83bd1be20b4c1348ddd05c20f0c193833b1b5e060c980931f27d10ef639d808526fe0b741ee40d3834600cc72a84a100f601540f582d901621ddc43387910f5e1fac06993c71be219dc1bf92a5052a002c0d240d38066502a01bc675109900ce0d18d87006e0ef4532803301a6037c3ac8d36806700dc0d18d87077a299413c82d3010e4fb40f6807b00aa02c43ba88650ed61d646fb93e50852385c0198d3694cb07b403d80690e964fb4168805501621dd4432876b248a38d47078429010e4af47268033855e12a49ec8032877b361c1de8087019a11a41f19245283d0ef66c393cd006e068c9b0827905a6361c92293ed03da01ec02a80b10ef2215c3d4933508520ef4230941a877b0b4c03380550e76376470b82190c4a0f0c193824c806f019c39d8037077a4f1c96f8de4877b00dca0c83bd05ba148e9f08dd0877b50640d1803704f2361c043873b0a460a9c11183bd05ae36da1dec0870e760a9c017846708d611a4254822305460aa437592450de619449f681ed00f60154058877510ca1dac3fb8033077a028436a85bd14ca299c2668dd90c4a38b2532c6930d2a301c0d08a6484f30a1470f40379b0e021c01b80cd08d20f8c9b093c704f24f7a9e6c0dd01be50749658e00a6c3068c3a5929fa53e378201bcd870a4600dc9e393df279a118413c4523810e019c39d80d101ba034c06f93ef054e008406784a91c0100de0d183a71a72361c9f681ed00f60154058877510ca1dac3a58036806700cc04943bd8a4634b201bc08700f61cec6fa82a3054e0aa4017822308ce372423583bd006e024c6a24d878b3e361ca11859f034650826c3c1a30b3e38fc6c38deb05a64fb40f6807b00aa4d8405880db1b494d860d1859f03da019c02a873b26c1361e2cf8d86a84738541709384a6c31de442b8787270a508470a83c3064e0cec9f493611b4950863a58e3e9b0f1cec6c354018656375a9fcc087096a11a40118e53a8021aaa0d1c1a328424fe425781a30d561b3c703827f1ca54fe60d193f928430b8ca0553f98346391c9fc86af034610a471892a70c6a37741368e52a7f3068c72384b9085238c20d1d3f903460b8c06680bf0b3e5054922846508fa507ea0d9334a83b03740698d32a837108c6e982651bf150666f1941784ca372aa0ac2e327090ab6156884ca7f3068c171859f270a49149fc540f886a38829fcd3f9280b37649fec2651c014fe621493359baa2fd61328dfa8347167c033933503465052456c2651bad068e0d188ad0b3e1d04375873b0dea12e425a8e2b280a155c9f485290b7a17cc5fa48ad8b3e019c4569335895e1aaca0d8e29895e1aac3678e289c7b1cec04282a700424ff2456d417266a0b44456859f03da01ec02a93e91c6e037c24c80b10ef2215c3d493f90d5e18742148e2b254e375c1988219049922b62cf81a300ce1cec02f8e3d095e1aac9fe94011bd637f4a0780cf010234fc15f82af1159503e6fe8deb0e7603a46d294099a7e0afca01c2af1a795006043940308c94ff639d808505460a9c0678223280138f6a0b859f1c6e4ff435784291c564a9c31a8e3ca7fb167c9fcce37097210a471553358b3e4cd49fa93fd26c94cd639d8deb1b0f02149bf93f88347068c6c382e52812386a6c3c0670e7650241df8e1a834706840d1807b00aa)))) (q (q (ReplayFast.packedGroup 6 0x378c9e48dcf1a6e2ff413680b10cf21a945fd87770db21c3c43386530c4e1e4441781ab10da03dc07a8792a54f0dfc7274e218d7a3882952cdf71c1e4a7e3a58e06a447385433b8cd09c9f00cc03d873b03562ffc00582ef051d38be39d93c91c1e2ff43498bfe9c4f381c2948d689c43334434b8ccc9c3337dc3a58e0e852734e414992d69a8f09946f04d2b84d2373a22fc6750ce221320bcc51b00aa37a42a485391ace37bc079817902990f7e39d8e311be23954922837f07be38ea1dec03300f639546f883bd08be38ea658cd470421117e1ed845e981733142df8cb08f0b07ac0f68e1a88c3124c03385d1265a38b423085eb1c4210e471744659c8e1d2c726400f84322ff40d481ab051e19cc33c874901ee03d400743dd810e11920c2c499092a1d6a01ccddd0e963782019cd4b00ce1cec01992df00664f1c69583dd0072384c6fb9245089e08049c58e18806734ac0198067030a4cd499b9320830b06143478d2b0072384c72792452715061601c8279030a09e4291c2e500ce4ba20c2c03300720f7403385d50ba2148c69585d70a3601ec0328dd11c2637dc6058d9f248a4cdc602937b030a078470a8d6b1bca386422a80f3043205c43c2878910ca20fc3ce87b3041a068414a45239a560f7401c85231c4e09e424d87591bee0b3470c45239a5600cc03383dd0baa146c01c852304f2126c1499335266e488c94f81e904ca359294fc49b00f60154058877910ae1e1c1328bf4a44701ec0cf8dcf25e635a4079832f2699393e69c8e199a5600cc03383dd0baa146c01c807b00aa384c99b85391ad6386407981e902f238e605892f10299148e1ee84bd1a56148c712c2e50d561abc711c6d91aff194c31a87312571148e01c85229a5700cc03383dd0ba200e42148d2b1afe1d642168c0a9aff102401980670ba2175401c86eb0dea0b8c35586af0c6e1b642f58553280e35fc6fb4d2b88520f7401c803300f601546958279094a239c14987dd10ae1de405881e11b3a09946cc4d2b88521024019806707ba174401c86f30dd610b460582e50d561abc32686cf2809302e70b85eb1c31239e03385d111ce0f541ed821d17d7021c23448e7894a019c2ea851b0ba20154207842d0c4a4f32398c2651ba90f7603380cd0e7600e401984b707ba384c1e18327097609e4249807b00aa368c0f0818311ce4f1c19d8de90e6235b2473c033096e4cd41eec067019a1cec01c8033095a10a470b83c3064e12ec13c849300f601546d381e103060f749e3833b1bda35c4398c2d3263d0f762148033095a5012149c2cd05ae373a10bc67716f1068e71b8e4d0cee068a01cc069007100363c887af0fd600320d1c4090de61bac39d81a31bb100e6019806707ba0dfc10b844d010e491425984650ba200e414988e717d21cc4911869b256d2fa625e849b256e1206171848091cf491499a4293807200cc03382170966129424b829308b60b8c9fc84819c9e1aaa22dc087096611a41f180670ba250142f5842d08463892149c087006612cc6958468807300cc033821709661744043846907c61194235924507ba0b440f5807b00aa02c43ba88650ed60a4c71080391bf610d424082af01250a4e214842d084638942f58e22842f07ac019806700aa085c24985d50ba2146c2eb845b052638ac99b85391ade38e40798179029a1e14432879d1b4a08441e58dfc889f0b8c953429380660f7410b845b00ce124c2e885d70baa0dfc16881eb00f6019439d84a1092a113c22a8beb253e1cc49968be91c9a4cdc29c87850f12134c432883f1b6a239c605879d0f66084414982f11c1d1cc61718730a53f0e9c03386f70dd61cec9119337069236f2911c73b1bf6368c719c3cb17c11cc635586af09a638b431a86d888b7102424e8497265a38dca0a8e28842f0f7416881eb006601ec033805501621ddc3bc886710ae1e443d787eb0f0e085c22d800d1c564cdc25b8d6f0baa03cc28d8539029a05e471c445b842e0f74168807b03d60154058877910ae1e1c019806708b6175428d8be91c4e2fd439880d31c564cdc6b74e2785c64a9c3578dfb0c6e38ca5f4c06708b6175428d80551c6a33a429c80f3029a05e472847318066019c22d85d10bae175428d83dd05a201ec0f5805501621de442b87870eee219c3d7877510ca1fdc1bf85b90dd61cec5fa8219052a114c0698ce904da1a9435892231bb617ac36784d30e622fa45f6865b04ca382a6edd33f1ae109b6132826d257133a671a93371af1034e0f5807b01a5116e25b84bb1c69085e1ee82d100f607ac02a80b10eee219c3f587af0f2200cc0338ddb001a085c2e8821d885a10a471c85eb1c6d085e1ee82d100f607ac02a80b10eee219c3c887af0fd6376c0068033095a4a92006c37f05a207ac03d873b0b42003433b845b052a23dc149846b0d1a002c10b821d04360aa43a381a5037a0e94046884d19d233b402480aa9bb700cc7138ddb1c7e12ec17186ab1c52393e35786370db1376e0198067253e033417185d1085a10a46ed4e27a70a0f74168807b03d60154058877910ae1f743bb88670f5e1e4414183a70066019c00684291ba6389c2ea85d105ce146c207842f085a187435294050bd61b3c72752a5885238da94fc3dd05a201ec0f5805501621de442b87dd0eee219c3d78791006600342148e2780ce) (ReplayFast.packedGroup 6 0x1a6007806700aa1cec06080c7019a124c25784bb0972037c03487ab1a9a06ec01580ed01f60a9c10084611bf638ac6b68d5700fe05b4058877910ae1e1c132814b1baa213e193825288c31cec06680c100ce1eac0dd802b1a9a12bc063884f08c218dc4734201a7ee08046f148e78852392413f8e00909f12bc21494048f57003c25784b9276636323c9c0551af237d46f08e3503de0cc410c87930f1220fc3d5824d0c3a10523f6c73b0106019c0dd80fb01da353400787f900aa01fc25086771b9635446b3816d0662052c3c4883f0ef602c406d8d9a8fd7003c6ca47db819a030400787f900ce1cec2568dd30966363471b81bb0cee00ac1538dec8eb71d2c3ad43df8926003c3fc805507be01f4058877910ae1e1c3c986771bae35bc2918d588f2701546bc8d5d0a4637821efc493019a030402a806507be372c6b3807f066202c4978935a8f0b07bc6bc8d6f0edb19dc6b3452386624d6226bc5292781118637b86eb0686096a06fc0db01be369a22dc5292782356a149c00f00ce1cec6c28de501060a4a1efc00f00ce1cec6c58deb05274c3c0dd406983de07cc6ba8d4d1b2100ce97687da801f01a4007803305260a143ac82ad04ca4d42149c523006500e66fe849f1c0d00ce00780330e760a4c1ef82ad00720dfc5fe869b1b6a11461e58bda8073003c1ef93ed00724e2c13c8e1b248a129423043df8526003c249806708b60f7c030844f05c64fe42288e13093a3852228c4930d56019c9fc80330e760dfc7148bfd11e6114406784d717cd0f7e1ef8bfb006611769da82e888b70a4c0078493007200cc03386f70dd61cec70b848106fe376422d8e2d248a38dc24f8ddb267e0cc41a48b7288b7003c2498481007212742518e3708b6391a1efc00f092600e40338e0107be0b8c9f993f9093a37f21efcdf7001e00cc03386f70dd60f7c6fd92c1093e381c99b834905d31db417443df801e00e424e84a31bfa116c7034293801e00e401980670dee1bac14993ed055a0ef425284a127ce02149bf875b08c236fc9229337069238541e582e8877b1bdc37582791bea02149bf8db507960d0417442ada5c2383a149c00f00ce0a4c6f282ad26ca113424f8a671be10ab62518d8714ca37c2149c49327ea30146db418584fe377a0bcc51b0ba9003e13d800e81ef01849d040f583d607846cf400f801e03d43ac8d2a81eb003c01c8e0125620a04705400f80723804019807b00aa37dc0f5800f1c1e0b6405887770ef2219c42b87910f5e1fac3c380f51bf64b0407b93c727d6378a07bc4ab1bee383c0f587931b9d03d66fb81eb00f601540078e0f05b202c43bc88570fba1ddc43387eb0072380403380f5278e386421683bd1c3e380a07ace0f1c024a9425688e6801f00e470084af001e0b8c9f986ab0d9e4e5a007c0391c0212bc6fb81eb19e200cc03d806700aa1cec69b8dcf01621ddc3bc886710ae1e443d7878701ea37ec9608c05055a378c9e4800f1c0d03d66fb81eb00723804019807b08124ffc9e481ab035210b421180ed01e203cc0de8e031bf2354c6b4818d009e143409e40398066019c37b86eb0e7612f401c8493092e126c24a8185256e2fa471280f7248a4cdc70a8dd701ea299a07bc497092a124c715808708d20f8ca0740f5869235bc1bf833116e500e613d842901ea00e43ac92d7266a0a4c25e86d500f6067c03380551b9e03dc05881ed25e64cdc70340f78eee219c3f580f71bc60b743f640f7a48a37f4019807b0cee11742618cd0807312f407a86d5085200cc03d806700aa1cec07b80390f0a4f1c9ee8d6b03d602c43bc88570f0e213c35e874b17fe0f7c1bf81790ba9213e07a8785278e4f7403d8055006610a425e86d501ee35ac0f580b10eee219c3d78791033e33da3c2c03901ee12f407a86d5085200cc033884f17ea07ac0f48ced0f092fd607b8bfb01ea34e403d805501621de442b878701ee10a467a874b04ca2fd46ee4cf581ea351c07b403981ee12f407a86d5085200cc01c93c727ba35ac0f58cf49ad709e47098de50d7a49149114cf580f60154058877710ce1ebc3c893c7097a03d436a84290066067c67a84b707be1d2c67bcdf527a6393a67ac73b1c6a37a435e837f17fd00e607b8bfb006610a407a84bd0daa213c25b82650071213e37986eb1c6a194471040f7897a03d436a8429006601ec02a8df71bf6383c71781eb05b202149bf80b11b9e1de442b878701ee1e4e94f82ad80ce17542a4851b0a7238f207bc08526fe373c14180cd0fd903d621484bd01ea09ec6fd84b9089e389207ac429097a00cc03d80550e761e4c42793c70902080425d84b509721e1467b8e2b1c62384c6f480b106fe1ddc5fe88670ce619e43a487910f5e06ac00580f701ea0ab4147484f897a10a43c9806725d2213c0f581e90f0a384c676d2f51ad5213e21484bd0f26213c5fdc2651ba1213e25e84290f261a3c019807b00aa1cec16580b10eee219c3c887af254e1b64329932106fe2ff40d58435001603dc07a828f055635fc5fd85fb0e1e189c417886d109e1ba4676861119e94c8625e84290f264ba4a0b8067180a4cd2953c07b00aa12f42148793059602c43bb88670f5e1e449538429097a1e4c97486ab05be505a974c4b90e611e4e347803300f6019c02a873b1bee37ec67881eb248a12e46028dfd089e)) (q (ReplayFast.packedGroup 6 0x2c43bd883f0f9e0dfc0f5800f0e82340c22b83cb097617442ea8d630bee0cc429d8cfe88c3070450c40358b3e1d2c01a445b816e030c00792db1a110ef63a0873b091a0764230837f077a11941988dd91b32116c69644658e7635846b8845b1a4911866f68d9b1b9634bc6b3846f03820cc450e445f8e7635046d78e4708b707042378a2688af1d042f9800f0e76485c68d8d171a0617745fc43bd8e762de45b9845316d9085e1bf821686ef0df41bb874710990a4e0078d210e96346a136c52918c505f6010801900e105b6999809281bf28641d68a2480d30df41bb85a10e8e117a033c74906ea0dec23040399c36367c3a085f31c2e177466240359caa1d042f98e4d0e760dfc3a58bf90bba36d2007c03500ce003c01c80690eb100e6007808700ce1cec06f81bb005a11a40668038801f00d4033873b25be003c3fc803500720b741728185050a506433b88ac80731cec03383bf006b003c03380550e7600d46c2939d010635340dd8d4b005600b407680fb0072385492284691c26033424984b5095212cc14982a727ba386c03e81f104da02c201cc00f006a4e746c2873b0106019c0dd80fb1aaa05b4076801f0056352c3fc807f007237449e38de5040219dc13c82e3043a05f40f18d9e82fb01540be80b0843b124c24e844f1c2505f602a877910ae1e1c427814a80734f8401ac00f00ce00d401c93c7040201a40be81e50eae35346bd417da48a021c226800f00ce1cec0be92b71b1206ec016846909661d6a0bec08700ce015439d821d02fa06ec6a5802d01da03ec2348493095212cc13680b100fa359c3ef8df084db01543bc88570f0e10a46b8845b1c8d05f6007817c843b003c6a6817d82fa149c5f5417d801e12a49db406980c212d41718e53090100e601a9245089a00e439892c0807300d401c808700ce1cec06f81bb005a11a421484a90966119201cc00f00ce12d45f5802d252a1a6201ac00f0ff200d401c93c70fd635343c2803500724f1c3f5873b0106019c0dd80fb01da00b40158d4b1a9a003c3fc845700d201540be92b71c5635bc6ac8deb02da01f410e869b0161087603080550ef2215c3c3814d0296146c193821c82fb00d401c93c70fd61cec0418067037603ec076802d0056352c6a6800f0ff2061422b806900aa019403f83df02fa02c4249932d093e128422a8d5d1caa05b42ea85391b6a06541e589c082fb003c3fc93c707be018402a80650ef2215c3c3817d0cee37a46a8935b02da0c9c0a6851b043b094c066841282fb1de442b878700c201546ae8e3502da053413f851b1cae18ec20b403981be35343ab8069007222b49604039806a34e403480df010635346a5873b00ce06ec01580ed01f600e400787f902fa0a0c10e82ad094211541de421da7120aa403f873b0106019c0dd80fb01da4b640de8d4b1a9a015405887750ef2219442b876b0f0e08741328dc1011e34b415c9376843b01546b48d530a46373a0bec73b0106019c0dd80fb01da00b400f8d4d0fda1e4a034c035001e1fe403493c70fd635346a581850f0a1fac033845708124cb4136817d085208743ed85d082fb1cec0418067037603b46a68457001e1fe402a807f07be02c43bc88570f0e135c2ea851b02fa053226bc45700aa01fc058877510ca1e7400787f91a9a0f7c39d808300ce06ec07d92d9037a12b49e58677270236d41e5820a84db1fac39d808300ce06ec07d80ed1a9a1024996800f0ff20154136807f01621de442b878707be135c33b93f12782357226bc0551aa2135c6f843df8eda35e2136c0551bd635bc6ac8e3b00fa05b42948e38830b37f46f186771c1d01a606f8d4d0eae00d469c80df0e76020c03381bb01f603b401586eb1a9a352c204932d0dea00e403485d50ba2154c2f58429043a39346ec807f260101a601a8d3901be020c6a68d4b0e76019c0dd802b01da03ec01c8409265a01540c280b10ef2215c3c388e7006a34e406f8d4d0e76020c03381bb01da352c204932d04ca01a20c2c6f50dd610242ab86f30ca201fc71f8d6f1c764d14294893480d337f49eb8d691c4e01fc9a640398e76033415383de806b003c033873b00d200d401c806109020b8c2278d8901064b640dd80cf01f61eaa01cc0df1a9a1d5c034803501be020c6a6806725b2352c39d81bb003e03ec47982df01da34dc02a80390baa146c1368dcb1aca353c6eb807d02da05343c4883f0ef60614058426d80d2019c01a80df01061cec0dd801f005a09b413284151bf509b601a826c94cb0cc40a841858dee1bac1a4800f0ff21154174403980d200d406f808300ce1cec0dd801f005a00e46e78dd5082a18d40c2403980d200d406f80831a9a019c6a5873b0376007c076802d1a6e09946fe8dfb27ae35a401c807f269a09b428d841a91e7019c35786ab019e388c3d5c7410f5511862ce884c806b01a403387410e76118404192d90376007c07d803509020b8c06787ab81d2077201ac06908c235343ab8d4b0f560b7c01a93848eaf07bc0f28d60806b0f6c24e807f1a6e1cec0418067037603ec0768d4d00aa02c43bb877910ce215c3ab8787283200d4473cd651a9e4d2c9e040358e76020c03381bb01f603b402a8219002200d41328d528f57102437986eb0d5e1aac333864c88c301a40078d8301be0b8c357863704fe364a06fc00f0d31) (q (ReplayFast.packedGroup 6 0x1e74234852308ca1742291c059010a1cec06684ad05460aa415c930904ba3712234c1eb00f6038402c84a101621de442b87dd0796003c23485d50a36034c67f9337264a344a234c085001e1cec06684ad05460aa497c446180b203841e581eb00f6003c69084610ba2175428d84650f421e8c42b883f0f0e1dec058849d19d203cc53244658bae039c01f805d26460842230c0850e76033415182b908bf09746e4437d8b7234dc0f5807b0e8207640d480cd0ba217542eb851b06fa36646da8dbf1a52016406b80b101a61de46b08857266e1f749928da286fb07ac03d83cb01c20df469681c1114a1e221bec1eb00f601643c481c11a8a128406980b11a4a1de499e885707b618943ee840e852b01bc14a81a305250a563a081d9052a1d246d742958e760f2c14a874919f23504156c1c1147228940348a3e852b39546a2859f038228e2147cd37001e34346e78d9d055a383c02e87491c0e4d9c02c81eb00f634cc06a80b10ef2215c3ee81a9019a175428d80d31ad24cdc99341a9810a1cec96182a2801b01bc14a83bd001a068e07387de806f1af4988400d80de0a543a0873b057e076401b877d035234dc00684ad0ba217542eb8790801b01bc14a874103b200dc1bf82bf0eda06a437b86eb08ca086402c837f1a6e07ac03d8493096e003443387770a4e068c716400d86fe01ec3d7800d051e0abc6a24037857e1cec6fa8cef1b3634bc1e581c1147227ec5128a3f0b421a1c1cb837d0e8e00da1dec00f0e7634846848d030cee0dfc71941a980de148c22f873108a234dc0d480351bb90a5669b86f70dd61cec0c28dcf1bc64f241568e0f11ea2ff45f0874b075a00349c78e0710ce0d243d3933726be37ea037c06f0e760b7c04282a704460a546eb8dfd04ba370a14ac06f010a0b7c39d82a70446008400c8295016e116c03883bc88b7008400c800f26190a5604282df0e760a8c15382230586008400782950976033c07383bd1a190a563a08295077a039c06784af0be6116c6ec8d9908d2377222dc74904ba371a1dec00f26ae341a14ac00f0e821cec6868d9d1c0e039c2cf80cf095e17cc70085dd18720eac5fc406f80de0a540078d15016e030c6d292db041d0a5603780b701861bdc375879303fa0d2414a845b06fe4b6c007873b1a0e34346818cff07960cc45b542958dee1bac03780c3016e032c06486af0d561e4c0fe834905d2187469b81eb00f61d0439d82bf03b20ef436787db06fe118414a877d9b32500c696429580b2086414a824d04ce0cc46bb4295843201643d687a9103e215c3be87b1052a0a3c22a82af26e202c2230c6f70dd60d2439d8dcf1b3a4f5c2308d328fb7378c6e582671be51eae15f800f1a121eac686479388a21d5e96d873088bf1d5c22f45239b961d5c26b406f8dee1bac39d806f1bfa37ac1bf834128020f1c5b5445d8cae494a22bc73b17b6003c68a805d0e8238ec2e085bd17b22f7429185f0841f37ac6fe873b281101be22b84af1a6e07ac03d800f0e7611746838dcb1b9e366402e80eb06fe0f2c07088ef17c22f6c22a859f016237743ba85d110ca175c3ce820f042206fc0e081691a9e34b4023806e88bb115c2578d3700b21d5c2e885d50bae146c3c880e90f260dfc22e87db0fbf00fc2aa47db8bd6003c39d8d031a324d241e58be117b6114c22a8bd501a6121467f8d11266e107c689445d88ae01643ab8d37095e17542e885d70f221e4c1bf85eb1b3a380c22e83c9095e1cec5f0845317aa12142698df90d4a10dc20f92b88f2712bc2e885eb0bae34dc39d8de31b3637bc1e580e108ba1e4c5f0845308aa2f5460384851bd2107c6f3479383d601ec37b86eb0342083c3d1883f0ef602c422a8db727224cdc1a447918a3601640f5807b0e821cec15f81d90f220dfc10c87930eda1f6c69482af01ae2a8c147845526a91f6e3d5837f0eda1d040ec873b0796038469e8be1144a0abc9a384551a4e010c0698d250316482a3d5c00f0e76340ca018cfa8f270dfc39d8d9d1a6607041e48a248f2307ac03d8de31a5e366c0e080d707961e261078a3f14721e8c22a8daa8eb71dec058475780b234dc0f5807b0e761cc43ad837f0f0a11742cf8daf079603845f0845501621dec41f87cf0ead1e163a48e068eb7022425e93ef08b91cc63a0873b057e0764398837f0eb61db42cf8daf280635023b6c73b17b62a841e582af1a511d6e39d8d9d1a66381c0e0859f14551cc66f18d2f1b3637c40e083cb0b3e28e2228c00f0e7634246868d03242e0dfc228469996d60d6c5f2445f8e92377222bc7311b960dfc6e7845700ba1d0439d845f1b32039c01f83cb17b6167c34c8ddc8eaf0cac6b147498b3e1172398c45700ba34dc3a0845f01ce00fc0d48699897617442ea85f70a47161c03741a981ce01640f5807b09ae0dfc10c86990eee219c3c887af051e0aa49988523037a06a40d280f327d11a662938e011b4e391c07093da8a4f125405880e501c63672291c0e725c5135e3a085f31bc6366c6f88ded08d30f2c2cf85dd1871117e3a086f70dd612340ec845f097611962e885d50bee14ec1a483bc88bf0afc3a0873b0be611941bf845f0b3e28ac5f38bf917b62a8404682071a5111963a085f31bc634bc6cd8df11bda11bc1e585dd1829115e69b81eb00f6003c6838d171a12343402c80e5092a) (ReplayFast.packedGroup 6 0x1cfa374c8710e7d1a6e42a86e88ce3214c374421f8f4a087a008c75d002116861bf81eb05a20ed207bc4ab01ed149e38e928c8a47021492b44d780c64822055c0810155029e04080a684a701841294463810e118a233c08708cd096e030825a84af018412b425580c2095212cc06104b10a9e04282a6853f021414f42a1810a0a82151c085054511a604291f8854b0214152438d8e760e3220ac0630829057e02f815e82cb017c0b2416780be059a03ac05d00e9029604080a48147020405140a9810202a20b1c05f02c5058602f8160871f1cec1c7438b8e760e2a232c08323c506d604181b48367020c0d941b9810606e220bc063082d106603184188827018c2094461801e4d4a22fc71b24b9116e1f4923488af003c68d4455801e3462228c00f1a2d113e0078d148837003c68943df801e34421dec00f1a190df60078d0886ef003c68342e9801e3412173c00f1a050ab60078cfe852b003c67e428f801e33ea13cc00f1a1d09ce0078d1e843b0b949be421590921ee2107c20f038206fc78f420f9ea2070c7df41bb807e017494d416b80c6106a058c81f0fa101c613182691d8d01a60078cff065e341a033c5bf15a900e63e987ee806b21943c7400d801e1bdc375873b001a067c6a68343110600d468a8e151bfa35bc96e805d078e2dac03393c71bd60a2401c9367057d019e01a8dfd04c6375a01cc73b150e0eac5424035801a00e4006803500ba019c05b807080cf003401a805d01061d0439d92d9037603ec94b81dc8073020c0078d0f1a1a0b2c01c937f04c6341a01cc07f1a9a003c686934919fe340c02b81ef079600e467e80ef02d6019c0fc8d1b093e02c43ba877910ca215c3ce87870422052c0a683270b760ba2033c00f1a9a33fc02b807f25b206f410587a10f46215c41f87870ef60534058851b0926127c2ea8d1a8073003c6848d0d19ce1cec9c180fb19f60afc94a82af272a2ab40fc8a9b0ce619e40338d1a806f03bc0b5814a806b010404187410e764b92006c00d278e00d46c58d95051e362424e83db278e4bfc6c28d7b03ca0a3c6c4805b1b020b446c180e101621de442b87dd0eea21943ce83cb05c6003c68080610dee1bac01b80430442491c129825502d20d0c30e8211031e103c2b18d8e806f360c1478d8900b60b8c9e38d8125fe35f4155936f04e618dc6c94035801a4f1c97f8061001e00d46878e151bee379401b82790cee00e407580710082010c01f932f057a4d1c6938a00807300d470a800d278e379497f803704f219dc6cf8df70daa385c35e83d118a100de0078d0f05c60a3c7098037095e1aac3678e1d08424a747084037843a367c0f08df701c24f1c100828f1c26016c058877b107e206c6f28cf30e821cec70b8481097617cc70d859f0bba00e45fc85c50ce619e41bc8381042900d600693c700c2003c01a8d151b4a4d9c1074035801a0a541738035006e0dfc1be806880e7054c085406981d64c0a01bc0eb278e01846f18df51b360f2c96d8d9b19de1d0439d81d9055a34ba01ac00d052a4f1c173803706fe0df401a806100e21d0405b80bb0baa17442fb858700e500de36a873b1bc637d46778d9b1bda0f2c35e8c51187e01a45f1403589ae00d41bf8e071b5e0f2c01b42e7801a0a549e3806105c60b9c25780eb0d561b3c1bb837f24220df63a0873b008200fc99780451a4e123c5158a2f08a6289a1bbcde31be609cc9858db885cf003414a93c700c2120405d84bb0ead0a569e3800f0e7634246868d0308a21eac1bf83bd07960b8c25d828f17c22f6c24086ab1a26114c3678bd51a3e12142108d10851f12e42274217810a47ea006c00d27510616022920a801b00346e882631bed034e16f86ae80df1684426400d80de34dc0f5807b0dee1bac39d800d017a03240698dd71bfa38fc6d2805907960384a108e3b03fa0d246b7939306622dac1bf869b0d2637ac497930681a7003405b80c9017a01bc37b86eb0e760a3c0fe834901a60a8c15381a90572085c6cc8ceb1b3a36d46b08331078e061210bc2a90dee1bac1a482e91a6e07ac03d845b079603849c98455042e0b9c6b2805705290b9e9c98059052b1a4c983421788be37820c2c2e90b421cec1bb939281a71bdc37583491a6e1cec0c280d31b32366c6da8d610662085a069c2e90b4207ac03d873b079603849c9845507be015c058877b107e1f3c14a86770cea19c46778dcb0662034c5b5871126c50a560f58de11bea0cc46b141858e7606149e48dbc851f0a543c240378e762f6c5f0859f0cee3952006c06f1a6e07ac03d800f001a34546eb8dfd1c7e369402c83cb01c200dca108e3b051e022429185d108ca1e8c41f877b26d202c2147cdfd1b4a038403d87411a7e07640d481c1019a28fc2e8869b0bae4ab201bcdfd1b4a0f2c0078d1500ba38fc39d82e71bd6083c1bf8081007e039c5f08457019e1a4c25686d517c50036037800d051e0a541be8037078e36d46758d990dee1bac39d8461266e0d246b082e927260cc42d083778cea19c41bb8b6a88c336d46758d990de61bac39d86511b46189461d8bdf00d2312a01bcd3703d601ec00783cb01c211846f08d0726a200dc2e884650f4620fc3bd80b100ae4ca499b8d64806f378437986eb095a12dc36a8dd90ca200da230c0e1079607ac03d805908c21284058877510ca))))) (q (q (q (ReplayFast.packedGroup 6 0x15c46f2c4e909f9376e273856109f91c6638c81490ac2044c296925909f91e4e3c988049ba3376c01280bd02be059c6e88de49bcf19b439b4dd1a4ee37426f2c025017a057c0b3927711d9378e374872b0d891f263bc87c88ecb1d943744de181020afa6efcbfd0cf937769a0874e8f070e5c3c14ddb86b6376a6e2cdc31b89376e1b588d69b87370c7dc81c31e9537166e290569bb313842464dd78b7a16926eac081010616bc0ec4dd38696233a6e8c353122d1d9e3b384fc9b9f06340ea4dcb838a06fc7a247b78f6e21f26e4c72b0dd1318e631886e9b8f347c27d4dc59f5a071479f4dc3837e070478c4dc185b608a412a4dbf8096029a6dec6e10dca14aa2e7c15909de14442a88553096e173a6dcc6870d2e1cc443d8d9e8f071a1c14487829b6f08bc11886fe9b6b088412a4daf81e636126d5c07f093e1e8a6d2cda50bb2177c8534da5a342177485241b383ee0e240d94d9f8e1e1d3a6cec4b90831366e0168d8123be04f26cccd991d9e09a48794d9984fa098c13d8eb490ef21dc42c4d978d8e365639588609b271ffc41c4d918b3e11626c7c2af011e4ec49dd4d8d8f1e1d1a6c5c08505ba033a6c4c0ef01e63c326c3c10715ad361602b8e389b0701440184d818c0e35fe39186fe9afb033405d817d82fa09526bdc1f50202059a6bcc5391aef12dc20c4d3d896234f26bac1e32632053a6b7c67d074e0a0c1c54d6d8f12220440b87790d2619ec370874c9ad70a2434991309a1f16d46874d6990f617ec3ec4d67879e355a6b2d1e50e99358e2aa819a9ac3164439c4d5d865a40226adc4e70ab613f26a8c4e71aa13566273855b0b7e49e427e4d578ab616fc9c68d558bc6354e3c788809aa3156c9c684fd0ffe21f26a7c5af0be1353637883209a9716ac3a14d478b5614420a2c71f17f504fe0a28017027d3516349874e9a8308fc18f4d3f81f606d269ec3e9082934de37587429a671bbc39a4d2f8dd21cac3664d2d81d2029a695c04b090634a61f184069a4b19b439c4d218df6186268fc7850e8d346e38e87349a3316f42f14d1786020e4268ac4e70ffa13ea689c23f0645344618083229a1f02840ee4d0d847e0c92684c1591a0f1c942ab4cf385fe33ca682c7250685340e30a86f30e85340637487790d0133fe37c86150c2601441f2840699fb13bc2894cfb85fe0c8a67cc3ff0c3133de39d8cf58b5e1d0a679c72502b20d0a678c73b0e8533be3fe85bf19db208c2f04ceb8e4a05642c1855099d318140184ce78b7a169a631c7ff09f9301e16e83be980b08fc91c48718c0a21c25fec75d10d119fe03f807d0d0619fa5fdc66d0e652fe69c3872c97eb0c041c54be984460a825f3c65317c30fd43094bd5895a13640674b7989d216a25b6c07f09421e8a551c01704892a8604081d894cf18a4338c7770ce129961058803011d28be02580a494570b3416c8f6a944f45941659184943b015c29487cb247a0542500c03b00ae03544978037126b365c3b5492f838a023a47ac2cb07960ed2479c2cb07964e7c05883b491df035c238803d02d9239e2d781dc915b22b48ac8439229d22b6211842d22a5229601f80a4910707d408081b290f3023c401820c90eb041c18081b290e701142aa48718c0600c2049c0d9007a11d4049486d90da126425191a890db470c24b91aa90d716cc3a148678b6a029a1f5c3ed07d61bfa432c3e7080d217e255841490af13bc28848558dda1cca429c4b90829214617f831e909f12643d1484980be07ec067483f802a155241dc01525dd20d602085549067033426e483183a61d0a416c5b10e8520ae1df83c1060e0e423b7c1ff0edd20a609e814501fa0c7a40fc0f902cd206e0288406843b07ec02f821c903308340488803a3fa1e7a3c1c80307051dbe172922c8233023c08c87830edd203e23a80909017177c106414d829a48ec00848038f8a21a23fcc3e10a72104a3fac3e1080d1fce3d192ea8fe30b9435647ef864e4d323f5c02b002e1faa3f6c4b90b9d1fae08192fa806b03cc0f0876f0ed64c5401a814b034a0c9c1b983b88fd303a424280a687cf0f9c1f286fe8fcf4d043a647e58e8e1f7e3c785e08fbb1df43a347db89d20fdc27d47d780864bba1a3c1610e4a0d0219fc33f0de20d1a3d9c7b327c60ed23eac1ed25a905b603c816c8c73018c31c47d3809e48823e8c07d277d1f3e02d935e8f97127c98b45ef80c617ba3e1c65324851efe39d9248806f078c01b417183c605c23dec00f242d1ee621f9240834b01ec0d2409380f2024a148c07d0521069e03d81a6835701ec0d5408f80f2023a207c05b081d093602c824c82a3015c0a8414d80ae05320a7c057029d052e02b814a88b301fc22c409180f2024204ac07901290c6e382831a89ff1c0c27f45038e06140a280c7030a0113f638184fc89f71c0c27d47b790be21423d8c85f10611ebe42f880a8f5b217c3f247ab90be1efa398c86d0e611ea643687f08f4f21b43db47a590ae1f0a3c1c8570f051e8e432934e8f4321943f4479b8fae1f523ccc7d70f951e4e3eb87bc8f231f5c3cd478f905620a23c4c82b10311e1e415880e8f0b20ac401477d90561fd23bdc82b0f31087e424821e8ef3212441d4777909220ca3bac8490fe51db642487e68ebb21e441a475790f220b23a4c83f0f451cfe43a873e8e8f21cc39f473190d6) (ReplayFast.packedGroup 6 0x354532524389f21bfa920d241086a10ec8da5241a31a11048c9523d84c2433291ac1c501aa0242916c725069120660e28818a447184c910c6f90a2d3a367468e91083a3a3a90bc06300c21c843264e67884e399a908c5b9018e030c031805f00ba008c00f86f50dd60ab45f592950aae14a43de892aa413180430947618ec213328fdc06300be1be43768556a3f310ac21b8ee0a3c7478c8c784432325478e21c843b2375445e211842f085a468a820c42d085210bc8e445cf8e4a173a802cef7083e3baa7cdc41f1d893d0e02e83bc9d0305d40f182109cf350441be4e6fa14210a48514e699cd210fc22091ba9cd346c422191b49ccf10847724e5d8c02185272dc6f90dda154a327c66f0c021862325c64f0dda192a6d7c5b119f90026004840e926f24dc82d81c31e9d24de0e281bf1e852496384874c91bb028424848d983d236ba44ec1430325222e4168e691cb20704733482d905a39740e18e80905b07140df8e5a89ff04340c941818302222c41684ff0b1e227433688d9105913fe41684ff11b31ccc73c91f889ff19b433488dd021a0604445882d113a162446c84ff1242131c49244ff911615644168937098e13fa46cc88b105a19b40c0889d0b1210d446c494f89ce49fa27fc92d1282139c93f925909fd24de4a1894f126e139c93f92591ab5237602f805d03260604416866d1139236641680c70186018c02e841d0ba63bd20c0c88b018e030c031806100be478c3978181068a1bf446c85d10aad23660b488d90b2a222a46cc88b105a031c06185810ba6410402f805d0852107473e8ee902de14347374181911620b4031805f1f3623642148435030205dc7d0850d20652366030805f00ba47ec4458f9b0b02478c416806300ba401426084c711ba445c47488d90cd616c4471840d08361d0a88bc149222d237649b866b11b9445e4458581018e030c02f805d0ba639f2802c35911c13e6e8f1882d222e05a4416806100be0174011801f00260ddc9048435030205dc7cd9005027a4814203520980c2017402f91fb9ce605cc74451f980c6017478391bf08823bd28f1c82d00ba1ccc73c90411e0f10a42138f06a083018c02f805d1dea05dc82050498e3a1cca44ec895098e2272445d049105a018c02e888b1e0610a48dc51c389ce13ea8d4c71f1f594126416888b2092018c02e8269084a3bd288bc6690cda39c426388e90496253a138d0c104e243a2824c06300c20174212843f1d553e662b6855d125924ce46982f311d1237646e824b126539e606380c30e3a174a738c8e10496250246dc06300be01747818e7d0a423bd2416c82d00c6018402f805d1116153c46d8f031cfa3acc77a832f0a4249ec46e48db905a222c030826904f643c2445c0c70186346c2e9417b82f639c2416c88b105922660c1818102ee3e620a8c24d259e0542445c0c701861742416c8db00ba115c44580c7016a226441684dc9133017c02e889891b7222c0b485950e3a1ccc06380b511b639e244cd04902ee3bf2445c8991116156488b8589112a1c3c2f0882123ca1d3434a866d1139445e44588990186031c2e9866d0c3a031c06280b500c6018427086ad222e46cc31291ce9133222c8d48669113146a644580c7018602d4030805d0b12174c33684e11dfa09a488b48db8cda1382445c8db111544c66b2882091b716242c785592062498489888db11c544c693090310186031c2c485d30ab20314030805f21f60f046fe91a90e2e103489851a9875a2422898c0c3018e174c030892d1266178441091e50e9a189430f9122a1f7018c030805f20820cbc88650578fbe1d42445d031111622542ac888d075a49d43efc7df110140c638f8732a05b49bc27d4fbf847e3ee6690831e9f5b018402f82ff06893dae7b5836906c622ea7b5c88706ba223273cc05f00ba3dac73c81731d213dae0c181771ff93d4603180610cbe103488748db91c2237472b88da9e97018c0308f3f8c021932767c0611d9e09ec13a90be9d9f018402e8ea504de3a52763c2691da1395e273927f0bc2201c41048f583ca23d272ac10701fa075a729c045248d145600d8023005200bc8ef85149b1f48dc20a47d18c7636d23cbc0bb01721aba3b8c3e308c5023e0f283c925cd000e945825280030dfc1578003034a00040058d8e80071e5c3ca87b50ee21f44001808e8357167c0d54d8f858e363a727c3f10dfd3926202804d0c3138fe43a83229c7b1de440b4e3b80be058401280ce9c73018412a8027019d38de34684769c6713bc718c7250dfd38be2d785f29adb1a0c2de8d6d0dca1b8c33d92c70e9938b614282e50d4d35b62de86831ada388a715c7090e5938a61d28e289a53185430980511a5138a6346808d1c4f1ba43ba847a8a9b1c942a64e25860a04941914e238b7a168a710c6910bf619ea70fc0a1057d387602580aa9c3719644aa4e198102021411f82c09c2f163c39a4e158cee43d2709c7fb1c23201c2964e0fa0620cac8074e0b8226376a703c7170bf62132701c70305fa0ebc3c14e0189861b12237c46f1e6611b4796446f88de11c481b4dfda05a0cbc87d4dfb898a1f926fccd8d0bc537de2c28d1a9bdb16b46f64df5a3ca1d3a34dc69b0f0a13ea6f9c6fb063d22ce34288b29be316ac2bf8cfc9bdf3ed40e08f109bdb021c04084d3091937ae144867c9bd3)) (q (ReplayFast.packedGroup 6 0x1bbca355475963a0e7453e547394f60e7458d547187220e3416e82a0a8df13042f0546d860e38caa35c24f0ca12fe63808bf8a8d30e9c1c7518d887a10dc215918ca8cf18043338612a8cb1c8437f4cd9a8163362a1cc4a92871518e39192c0a8c320e43d88628a8bf1cec183871f0dfd4cc699882a0a8bb2cd453a8b3716721a1c2de92c689c7138c71552c7a8164b1ca27545b86962eeaa03c5af280d5166274945789ce32d2a03c1b5072127d6a0389f5073a2822a2ac39b07460e844fd53318c0a4cc2a29c5f90c2550463a694110bc151062549440a8a32204a27c6970e1e1d32a26c4e91b8d512e1fb8dc6a8930d44548544786a22a3aa22c39d0e8d510e1ae8c40a883134c1ee543fa68a0f72a1ec71d0dfd50ee33686d8a87312d43685437a68a2faaa1ac5bf0e9950ce125840d21d150c62fd8697266533a630d8615080633a2a17c351174550b61048d8ca6b31e3c3c387850e22139c2df9358a8571bec3df5429860e509e3918344a84b1624a11c71d0e6d508638e8de69b8f1c0c6e3541f86c625daa08c4bd0d1e1b42566cab9159a1a14a08541d809202aaa0dc351171d2a2e1a88a8aa833156422f54178de21ccaa0ac4e709f9393e1f78e4ea8231ba43bc940aa81f0d445445249805e006c924540b8bf61a5c33d54098d0e1a145395407874a0e7c538540587360e8455441cb8e7e02343c881caa8071df423c524987e20f8c9245401880e18629ffc04901494ff61a58bc6a7f70d9462453f98d2e2c729fbc34b17394fd6683854d02b2166a9bbc6010cce18529a2c4a9268919ae3359376a7e7347c28153f18e760c1c6c053ef8b7e37e29f6c34b177d4fae1a98b06a7d30eb45d053e787de042491b8beaa7cb1c6c32853e1840e42e29efc5c10b454f7638885c126854cd65f584a909214bfe06583c0947f28fc97f5117a22e4cd448a835111a52f8e1ca8be2a7b70d7462953d9902633b29ebc35d18a94f4e26985f2a79b00ac56b53cb86c20d9c4de53c986ce0d844e453c386a22e0a9e0c4c70cc61b12978c02325e14efe27a8030a76f1c4c1d6874ea72b4e5458d53b386ae2bf2978c0c717d534062da8cf08dbb340436e86df0d0238f42d44d0190d2340440892f0846308c41118614a6f72cd49bd8b3a9427284c1cf8b1ca763198439653a98d2a19548f353a183ea04040da539d875a2c0a9cbc36118494e561ab8afea7270e8c1cd8a42a723285c1cf8b22862f1ffc18b84fca71f19a43009376a71719a490453899a3e14029c3c4c71b194e162ac8d1aa70721543095381898e1b129bfc66924c14df638786950e994dee59e880f166d4dbe9b78ca8a6ef1c6c323537198a21a54625536f8d2a328a9b4c35d069a2e2a9b3c6c10d6e3fb29b2c6930d2e335a9b1c6930d2e3292643c5bd0b7e321a88ec26522394d86349869716c14d7e2de84c7239d4d6e2748e22a6b313ec295841d0bc14d5e2b6855d16854d56018830f0f8713dc37f47b98f861ee292fc4e924be2de29a9ce2324bf497c27d53518b8232da9a7c0f906894d2e27b815b1a0d4d1e4088820a68b12d436a533f8ade140a96ed2dd03354cf601080c5054d4cde1b78996a66b0d841a588eaa6671034313533184461862997c78510c638aa5e1c34b1785478e1b091e2a65b100c993c2410c314c963808703167d4c8e34a8d9e945b0e541d18a2c9aeb015c6ba532186ba311298cc6230ec54c5e2ac8736a61f26fc20689c4a61b081c6c6530b8e62216c7154a3f87460e6c51f53098bf62662981c35b1311281e5038b0907322822980d30107460e6c51a530194160e7c58a52ff942a0e7c58f52fb84520b6c15352f996422c141ab8b68a5eb0e541d1839b1449478e1a88b88a22f22ec46683571171281e1cf8393140d0006165800090f3035443c481981aa20622e7c5830b9d28760f88a1ca08312f482041c78732071a733c42f1ccd35b688b91e2901f1a4c6b641ab83da06aa06cc0d9101d1c662738718925f00ec49747cf85a61f3a3e5c05b0f954bce0fc86a6a46b07e40da5233807648d246ec5b511b938863418e20a4230eb493a403780ae00da7a1c00f24651fbe39d81b9005a06dc0658beb03ee00321e1c73b00420314153801f01864a5497f805f00ba0ab49d580f300c6106c01180c717d6113c24e8f4300c20ddc164921108ae175428d81e9001a4d243f783c2a47b07e491e48b38d1a22ca234c2db08d14bc637285a88ff312dc3fc52ed898a1782975c30706814ba63778736a5cf088412b52e58df61932971c6fd06894b8602193c2a5bf0c041c652dd82ca207c0ce52db81d202a296cc1ff0ba14b5e0268142a5ab2b3c3458ca89cdb0e8c1d28a829133226473d816f1cd94b3e2d58512a5871c943918416a08310a49204e698e46180432347c39cd21f0a3dcce691dfe1ee47824e69a08239a2452c0e711494b0637f83e72573182401847638e121d8c3a652b787220f0a956c63510a5148e1148522a47b042456b427184e2099491e46a789661742352c6a5019a1a9a953c04b01454a9603a924701764a7e00d8412923b4a7c490856512394a7e2b7855f12594a6e1cd82f91099219e05a801310ce028a94bc5b503b94a362d88516a4f3107477e525d89d213ea40cc03b103136366c685e4a4b317ac2e6447f88fe1d0a92bc5ed0e854926122861894cb) (q (ReplayFast.packedGroup 6 0x169ea0485a7021f13a41fb84c1021e497422987fd29e633b22d3c35b15ed0c360088d012906541ca418b35164a2cec229937b0b4e51749bb830d28ce25260288244928b16f49ec8e228bff2bfc1ad8b5c80231f746808010821f0fdc260810e8bfb0fdc2608453021f13ec23b806f8eea2002008d4831516004403783a1021e2b945788ac5062f13a4229856d07ee4d4a087c3a1288e043c274856f0b7a0c5c412946e821f0e84a07406f821e52ec9f6870510d247943a387891bae01bc2b683f7289901be3828c83173a1a0438985bd05f201bc33a874c821f043c1a881a5834a1a343428a94834b2e643438a88821f15bc382866526150046a418a8b037a549c00883a128922ba2008c70506e61d1c3be87850f124b045e38c7b12922514a858cc919ba336417c83f70e26480c426845308f254240f685ff0bfa00ec08781a50f2a0042960d5130e0a1d1c3c28351172a1f6c5db4a8ba5822a2c5d0835119312a2e998941b07422a2c569541b8e0a506c65594e118c1506e382941b06a253845d35331a6621a343428acea66331743438ab8a58350bc65047dda9061f74a8383071a02169c9989325258253b499292c128f62054a7194ef08a64d6aa3dd32525821ffc92e83f729dd4b06a0483070e761d1c398878910b64b04a3d8b54a58350246eb944d033e0fd4a8892c0a8f72c9c1fb92851b8e54bc5a75409a812536c53f533196522d34a9383f728e651322d3d483164a2cd459d8b3708a616f4260937b28ba54dc2d347dd9a020d943ee522d89d2169266ccc7b2a1633248f48cdc8fbb520ca9a94bb0e0a0c1ca3d87dd19b2148c916829da8e20064017829d080e4cc2916c7470f121e14183819f0712375c6398c4109820fdca16924f13d632d40ac922c99b352ec38287470f120c1c39d83910716067c1d38dd718e6545c1fb856d1afe13946e347dda9761c14434875d0e8e1e24a418c7b2a16332466e845307ee47a466c87dd2a6f067c333952aaa6b52ec3828c99194232ac5698c6107425382a99c019005e101a2a2c5450dfd54c61fb8c12aa5f13946bf552d8dc6371aa95d5110f7e18526bfc6011afd31be63795298d0a1a1c55d4dd789d2375aa93d5270d0a1a1c55e552798ee1a3457354d78c0a180ca6b524baa22184c30a83fb2496535aa92c3fb0c31548ea3d8b23073a2a0aa90c5752a014b5696a86830d0e2b42a8fc35b06d62bd2a8ec5b5003602742019334aa371a4c9e055198ada2f1aa8bc70519a62b946679515874236e2651cca31951544e1a8856f2a0947ee0d881af01061814301923723f6535aa88c6fb0c0a51c2a87c577184554361c6838f003a0c34a6f550b999213a465055098a023282a83d50716ba15b459f55078aee15cc59b55058ae62e8aa81c365298f0d34a63550193da15b44ef54f985e234ba6ecc081010e02cc0608dd8a9d7139c6e354d9a9d62d4a00ec083003a5362a7bd4f90ada15dca7b54fd805613e4a6154f9a9fa15cca7c54ff83ae35ec0cb54dfa9be535aa7ecc890ad23282a7dc083004e51c2a7cc55d19794bc605a92f0a9ef158c64754f582c20cfa978c0c725e2138424454f38b7a2d42a78c39d29c153be539839d162553b653c839d163153ae53c8b5116322d3c17884c70d2245922d3c5e1268e169aa74c6610cae2d8aa73c5790ac6264aa72c5bf0b7a2d029f5d3eb164547ee2e891faa9c729fc1ce8b1ea9c3114c34054df818a0a82a6ec66116c9536e3468b2ca9b30e341c7808529a1535ea688031036251c2a6ac57d0ad2278aa69c0bb0b991f763ee8cc8a9a30c341878030a99f020c04081daa99b181411954cb86c60d344d154c9898e4772a63c35d17194cd699a848ea90f0e6ca4354c5976e2e54434881123d152fe3498713297d1dc61ff8770924b1a4c49254c38e760c3430286fe8fbb1c1466f8c7b15d2114c1d084c30fba38daa46c5b3291953063299260a3b70bbc6974ac38b764f648ed4ac195821a14343868315854c7e02b931ea97f1f7c3a6542d8af250b26cfc5fb0d2e35bc6cf54bda97a33443438ae2a97b1a0c3458ae0a93b5274343868315e552eea5d86850d0e2b12a5dcaf10d1a320aa5cc669244952de3348736a96b1a1c3418a96a96716fc2b287df124952c609581dc98df2b843468c6ea95f2acc3468c18a95b16fc61654ab86962edaa51c4c30d9147de349845323ee528c33d8283074e1b941c7819f23d152a660a93b7172950ae309942b0c35195634a86550d89529e9fe835106c22e12a34c24f19cf193432484b908251a0643488110dd21de42de8ce71c46067c37286e30d024d0c1419468a94b16fc2b28762a7bf13b49ef548d8b1e5232a51c6930cf61b843a7549b8aee526a9afcc3d26e24d7aa50c2f10d91527e3298616a93b33943458af099473254a4a8ca2a937198498552c18f7e1862944c73b00620c349604aef8b7e4a22560cac119021a34577549987c6119aa4bc8691acb1c3c34a85bf1ac92b06344868b158152562de937ca8b7516c61e5493808e028aa48d19b2366108c77e548f87360e84559548d82561462a45c367130551b639d946ca9130e84558548787422abaa42c3ad2719520e2d98cf0a9030e84501547f8b7a513aa3ec5bd242151ee1cd83a1156d51e639186090dfd4ff69fe8c48a8ef17042de8cbca7db4fb4620546b8df2) (ReplayFast.packedGroup 6 0x2afea048abf021e2cec229926128b9043e2b6810e957f2cd41fb84c10ada41245a094e524de493a553d273152b1ccc39c871d0b29237e2de881b87ee13042b6926f24b9205638885bf2821069618881a48ebb16fc9be46818f1e212a33ad4e1192d185e30b8c5918e251fc63f466ba6c64f0462f461798fa2e6464045ff992e0bc456445fd898250b2186c73110860c3426282f31a5d0c36a648c9f157d069633580112906069439e83a107365014a478aad0b7a3404553845326b6203c9638815156a2ac43ff845f28ce15641fa925c834b2a545d381a510362a5433586750e0a0c34560873110f6210c2fe861709b617fa30bcccd177230ec34993b68bff1a9434b85ff187e304c262865723a117fe9db8a8f17862ef22fec6810b7a114ca278c1724222e5a186d483060e185c0cf8ac110d21d7439888430d4a136c46f85fd0bfe13041868ccd15be1a4ca50430d8d2e0c348e8865715c5237e56087470f121cc443d86810b7a375c229944f18b519d60d2881b152a19ac5dd94832a3a19d40cf8aeb010630f463783fb0e0a2f2463b94d111be0d2c4804c778e0a21a43ae87470f121cc442185ff194a0d2c1868bb898df1c14398874710f61e242de8dd7289e4d8c5d293b718492eee0d2881b152a19ac0089483060e54ac0cf8aeb177530f6a8e85b525e2535c3094bbb860e54ac0cf94fb2a3a1c14a418bbb10d21d7461e8c6f29ae47ec66b4c6f8e3e184ca2f83f509ca4c5c6e34c3d95920c346494bbb860e53ec2de874703021e24a6b85a509ca517a0d2ca950022498439d80110e8616d440d8a950cd6520c0a28bbb0e0a31bc99881a50d0a1a1c2de84e905f21c4c5538abf1ad248425ddc7050e621d1c4348c6d10f61e243ae819f0e0a2eec3828c3d0696505c2ff4c3d951e2ee4a0b830c97932b246498c2127d236e25ddc6811bae16f42298c0f24222e3a40dca950cd6004440d8ba7a4c2004240dcba70e0a31dc40d8ac10e6221ec5dd8bc9069630f25e4c5bd1791206ea41951d0cea067c57092d5297a16f46eb93a3179119d6a15867507f6206a63bcba729061c1463b8ac10c2e067c5704c77860e54ac0cf951d29f61c7ca418ae125aa52f42de8dd703022054a6b87ff0c260fd498b925c95c31cc43a3884310f61e246518dd719a2332c61e8ae11787195ca644ba7a9061cec3a185b5028a2e9ca57834b03492e9e636819f0e0a1d1c3c4873110f62e9c6eb945a974f3254613947d174d2a5633580110ca619b43348a950e7a0e841cd948f156a2ac434984c70e1e494c2de8aac952b00443368d01152a194c3358bc30e0a2b04398884326d2316634993809787520c6808a95002219a433686530cd61c141838acd033e3162566cac10e8e1e243988843159a31dc6524acd97862b3455c84531591335e0c085bf12552bae96a94bd0d061a1c6eb85bd15d632e63c49450994b375ca8d8ae2993f1a449e04c7790d21d743a387890e62210c1868dd7199a17fc3498cec978721a43ae873110860c349b18ca519da309254ac0110cda340426d8ac10cd2194c335870529061cc443d8ca31786067c62c887b152a1a945e48bbb0b7216f41d6935f19a13166a41830705392f265e4871324224dc43a64bc9979e4df45e44a9590f631645708ab328fa2a5262cc87b10862eec38992750e9e16f49b894c919a12eee5dd8bcf292a2f225e1c7310e8e210c3c48dd719a2332c5ccc69527811d5e3ab884095e3549c5738c7719b60bbc65c466b9a02549ca43866b0e0a00445e18c6d19b21cc4437874710d221ec3ff87890eba549c636948318b22e643498617295247dc5784617aa220c1c3df94712a66185a5ccd52718da331c63c8cd70e362e6262ccc59193e47dc6484cd9aa4e004432986690e621d1c434884310f61e243ae8cd899db0bb43634cd9a6ca335c36382ef157a47dc56e4cd7998e31e466b84532815331626d8acb18b2327c17784c322c931b633694172a552f0e6809527290e19ac3828ae718ee311443787ff18da336c1788cb915ce311466d82f118ee521ca88870517860a0c8fa82350c292f0e6228391060e2f0a65cc65318eb130c6974c6da906327463b80110cda3314a158c6d07ea493c65c481b818603141e0950c8e8b1a5436346758b6a50ac2018dd9249519ae0cf87050022520ca438d012a4e1cc43a38869108621ec3c4875d19b219ac33a81450e8a2b7461c8cc718d60bc434994a28e8b1c7c183870509d247a455e830d1a9231d233ad4870cea52ac61c46758e0a1d1c3c4873110f613a45bc91e90b4a531460a94a90e8a19d2335cc9118b247a422991f70dca13b4a058c9f0cf6322464d868f0c0219aca3393770822206a66cd4870e0a549c3a38789193a331462284e90b4a2f0c6228ae70e0a521ca93886f0ffe331463b85c1197231b466d82f10e62210c39d83072946336c66285c119721a3c34a8cd50cd235fc9c78535244931b638e866d17331cdc2ac87da95e330e49db8bb68ceb19d494d46e19086210441b91e50e9a1d4c3708d6e853b0a741c84a8b87ee493a53ac8610eee18a23eecb2514ea53c458a45ff955a0c3461d45fd95760c3463645a78c02185a186cdb90d2e17ec6b740119a020044a0494832a0e1f742ff830d16622cfc5aa8b6709d217f2186c0111a02520c3ee85ff2a0e0c342d3835b15f9)))) (q (q (ReplayFast.packedGroup 6 0x395615e933d26660ff42d993170096028499880810c164a4414b82dd192200c4006850d0b32395471991fea52316cc04c80a10daa1d0c26e929100194da65f283af17194cce02580a12662101c01782bd26660a9c67a82dd00194cce02580a1080e00bc04c9332a6cb16fc65a49e3990e278a9add5212a0215e46505333857a1b54419c833054d4c5e98b82bc835b06b40eb4c45988a1a5c62153178096028499980cd01964c5c1535333a6b604ac2d981a323fe075c0c9933302ae2b5a9afce2506460c0c018535b809602849988099080e00bc15382dd001a33d49abc4dd0da94d4e5c48697170d435e9fc8b1e9813303434b8c08a093435c82453338202064a998c2bd05be034c15380cb096a4c5e0178c07001a21ac20352f189da170493f4c918b66477c01881230a252cfea83836121b9206e5988b5d167e2d54648881aa13f427c62452d5aa0e0d7486e5297a52e30aa960c159067d4ae60948324a4971bf41a04b7187560eb45b8514baa322eaa86ed0dd185615b462450dd8ae6543a84fd24b21b932465aa85c1169532264ca85c1132527a61e383c92121278e64485c1192127864f089e90b82278a849d093078e0f4484f5093a2960f248494cdb99b60d741b189caa5374a6c1a9836913694a6e5c6835913954a5e1ae8b3ea4df0eb41d58b7aa4bf0574683524b988216f4624522d816e465a8ffc3251be947ee5df8b9d1756206c5e347ab8f5621f26cccd99050209f41358ea4a3d31c7c8f451f781fa03fc37f51f58cd21c6c32651e986160d028f0c5b5091d465e56b81d4a2c719744a0513186b6234a86ecc1d1882206c61550d786ba4fea824cb5d06d62c6a708c4c11c21392e58d8b191626237c58a4dff9bfe34ba71ec05f01860efc19f4e238b9205742ab4df59bae37d2708c3f70ada46626fad4c727d5376659182f316d1375e1b2951e9ad31a4c9294d559ad215d46aa49dd8ae615f44ee49d98ae615f44ec4c8d8ae615a46464d978ad2307a6b7c6530e7135a6647856b13bd35562ae89e697d32fa45fa4d0b8e7633d40084cefa91e538a65fc70f197d336e5918369133d336605c80b70781335e9ed8b6699a31bc439a4ccda192435c33b90dc99970f8420b4cc588a631a265cc7230c9132ce27484e7185932a63498d971c553296348933299471c44636874c993f02ec2ea4c958b221cd2640c4e909da323a26ac4d5099e033a63fc36d117531f639086ff18f3181c95c4c778ad22d0a637c3f90a2d31b69cd852c8b4b1b9c2d24c65a4d6266a62ec147067d316e708885898b310842954bc99792307262bc725250d30f69fe8b5c982b30541b093b2982b4f0c58c4bc9a7ee2cc25e1d3ed16a91e863d0876a856b0a0c15a4bbb8812191a420cdf510812e9e2c087369733114c9ef4b97a90e51ca5bcc5c118c92d0604e9296966b35543a84b2b80ce0e84a724b2987ea123a593d1310bc52c962de85bf1965019e2de806695e31c443898afa95d704ac2c7851293c316f42df89e095cf16f4a564ae186ba532a56fc24b0c512b561ac898c959f12cc2e6467b96f238f433d4acd88a611da564c55909f92aee261847693a3075c0ec80470281252601794fc902f0b8c00148159292184a3eecd5115b51e2634394448ef313d4903476586de26ea370c35b134519d634085e08cd7208c43d88148c2f12cc1ee429d85de1b1a0e7cd951c55043e27a86fe8023340408780110602520c39d8743053a073c19045ff87924d0a186c83723ca367a178cb25166a2cec229937a835f53cc596881b16a1043e680810e834b0bc43b2410f835e1de433686690ca60694a41810f16b22cdca39870319b1043e26d8ac10d4a53640878b2f16262c94a778b2d0e060c320d7cd010ef219b433486a5290606bc2ff8c9d26c633122ffc1af0ef219b456086530e0617fc56e8c3918d6331c1ce84c329f117fe3bc81af0e0617fc3368c4515ce0e7457845ff8ef219b418081af24e62afc92386690d4a4d942ff8abd182a31e44e882f100d63b422ffc1af29062bac0cf8301157e49cc3bc866d0cd21a9456f845307ee2b242338407232d06be3bc866d09b6520c9398301157e491c33486a5035e185c6108c570bfe325c64a84c10d26459230bcac10d4a185c62e8acf184e27742608ca9073a50b4178806b1a15185e2de93630dc219ac22984c1101e392c8f08674835f520c575819f06021de433686690ca61c0c0d78ac1159a2b820d7c7790ca619a43368aeb033e185c0d78c13073a2aea0d7c7790ca619a4336830115d6067c30b81af03622afca7d83f7098225143ee8ac915a9185e56088df1bae205c3c4872b1102185a575c3010f7e48e2571d1ff24592b5691c823b15aa481a56fc46b2a4e13a41fb8adf24be371c2298c45073a2b9a56fc55d0aea278a56ad1a915a92b2627a8ac895ab0c04a7d803129be03141e08bf495931cec38e91fb0dfd2afe099824306452a9e3319162928b15b4677924e8fbb30b41ce8ad4821f11aca04810f1676114c3ee84c126f6517436f94191289043e2359409021d1de60d294831a022a9ca048abf16522cdc5a683f70ef21564a1193568ef32d64229925d24be20043fd819f0ef247944088c6d23ee2d6a55fd031157e2bdc5938b25165a16f42b68ac9165e131ca5f4ac98b7a2cb45928c6d24c2067c5958cb91bad) (ReplayFast.packedGroup 6 0x6c65f5800c835b0fbc231409d835a02742d981b1026e145c14cc6fd064106c604e81ad28ce02043e78d0b0132026c6fa8307076e18640e886ed0c0618146e0829903621a821dbc307013616cc04093d104720e441c581cd076e145c6da86ef23be017c1a247cf813a16cc0d680810f9e37d471e88310a2e1be430c80490a2e37c428c86ef0dfa13cc8ef858d044238be1a2834103f60582418c12b18051f3e04e8c03025602742d981ad0a2e13cc0eb85b30346073456b85170a3207d427781930b31027604e873b0f9e0c04418832098f72ba41ce8c7a93a315dca8247799c624e8c3bc47cf813a1cec67a89d11a1507461c881d119e108760e88742813b06b4a3381a30f9e02749188cf50dee2afc10e845107be38bc21884549c5f0f7c2288e2f1af24a1e20e841aa46302743e781a3246215649438cdb258f15cc9e052878b5e17dc0ce8127043948c604e81ad246218643798cf4a46306b4a33809d0b5e1f3c0248245043a00bc30286130ca617cc2fb85b9197e336c2c38c9f014e48c42444c9f816e327a89fce4b0d0e4b1c7dcc35d16c5392e1ae8a82997f0dac3ea469b90ce30746208b2317ca313c61583f705f61c3c274869a90cf1c1499247898e2232fa10ec4d31a5902760d681a30102392c04e855921ba4b547dc8049043a21241b5805f253604a40cc409d9c961f3c0d68081013a3ee402488490786219c3a1421da4fa38f49fe409d9bea38f472587cf035a519c0d18081043a186430d86fb0dda181432982a51806435c3258789013a0954170803102a60d0a86bc15918ae3414604c2e104a9300e66d8bf786d62d3e1b2836f131908766fa8e3d2092392c3e781ad28ce068c0408049048a4f44998802b0c0a08843098653043a1e243928c570dfe1f762cd84548f1341242c985cb0f122b9c3ea913f156e435c66b47898b2637d4824836b19b64a5c5a78789074e0eac19f8c0317ee30240a38ca2843b37d437784f9250e0d0466d83a706d60d943ea821d23cd1e261b5929719ae1e24086819c8f131c0c27e87dd0f0a1e229f6c2e50d5d4cee403894ea66712dc20a50d785122f92718c2ff1c61392e01787cf003606b43018619048a184ca3390d71c964374999836b27f24a6a999d28124df0dac9ad50d7805e006c12281a31c96435c99983baa1af00bc00d86531c960914937933b1a564fb455b4d2b9a56435a9fcd39927031bdc902535386de27829a4cf03223b44748b3526f83464cec1b5926f04f2481299dc1a326674a042cd84552409435e3b1835b26a5392e696933d014d34ae1ad8c80868f0d1c19f4c7b994231ec34683f72a16371a640cb830b7a2e1240dcec922a2108c8ab47cf835a519c0d182a90142206c64085af19ea1bcc30c846705724e04227800d06fa1b541de92ab07761d64163885f0cee0c9c1bb841b04321f3c99d8290990306b47df89d090a7108477946d790be214c36b4b4f9902515a4eecc8128ae326240dc0a1035a519c0d1802d0c06186411f82b910362d3c2d78cf50dea1bac1ef837d1bea50fc1f99381089e003436a92ab0cee4b443ac84d119ae0d1420c93c11a5605644ee4d2b88aa35e43de836b2a612d3e30181ad0c3208fc4e8c0a10c95206e30181ad0c3208fc05086f719ea192a3eac76306ca435a325d0490c961dbe7258365213d192e1b582ada52e335c1ae8b31062e2d5210ed4f30b7a1a5c5a741ad835a1cec435821c836316cc91b81230362075a10ec1ad0e7633d400881ad0e7633d40508099043a08c636c93330da508760d686112472194c02580a1080e1cec67a83f51bea0c1c1f3872529ee4f6c40d835d213d06b602581a3010208c49bb86670c9616bc9fc809904721d0c10e86d307864e941fe86a30062033c09181ac843b34ac0258081037a028404c823f05721d0c203924d0db21b4c1e1844f001a0df496883bd07c201fc10e876f13a24eac9a482c708360ab422b82e702d212743ea53fd8242481a8e6c6f105fe4e6c00183e10c99192e11886670c964fe2424d20727364732350c34110920d12325c2310cce4ddc050809904721a8432553fb8e464cc437f464b8cce1b5c26e80cd0956192c7348252a6d349bc9b446a18d42137436c53eda7da30aa601cc030b7e2fda9fcc7e90db14fde1f08d8ea7db2e345f28e0318a54fae2bb94d4a7d32d2c9efc35d186d4f6e715885b0ffa4f0427d84e727b30dac9e1c365162d4f061b2836b16292fce61583ab17e52fbe5f783ab18414ece1a281050dfd47360908320a37f46fc78391cca7471c943e14df39be618529bdc6150df6180c3028323024200c2118c23126f60f8c2418dbf01762faa9cdc303060a00c272ac3fd1ca94dee118937b0b6a4e043f486d4a6630c249984e3d80c2031471e5381a3fe1d0a9bdc2310fd236fc99ec7970da91fa602587e8a5232ba42b68ad28a8307f40cd45378a8214dc37f4ae582a606523b8cae90b7a2b92118c2310c224a4469594390ee14a4611886110472026405081a325224cf436b84dd019a09546cc533da5263662999c4af09b94cc61858030a62f3b142948e74a5270b8c12a529199ea1b4c8ffd293001908c605094990096028499881a301024c5c99983fd046233d41e192ab1caa336c1b2836b21ad395609b935e906711543a14231809602849988099057a395411888330dad)) (q (ReplayFast.packedGroup 6 0x1dbe1d589a08dc307fc1df410f8e46193204ec9d12295000604e8001021e192e11f82c2821f043c2d9809d2962300a2cdc46700190b7612a833e83b7181411c8614821f000404e8df505ba043c9bb82410472199c3918f4b28ce0fec2da86e10e760c1c6958d7f0062042407f81da85bb043c2cd8df5013a00042da82bf0586370411182a70e860b749da459b9a02043e6018001013a0afc16182230c964c2c2cd810e8c9733dc32546e18b6a2b743a1469b86162b5a324d47726ca33222cdccf511ce076455e811b198a032c18bc3dd00190ace3028e78856313d41f9410f857e0a9c05c80cd05be4d5a011c725021d003e08d807280030004007802328ce4ddc333860107fa10141588137299e0c8442486f11e950ac66fa8c03048a1c8c93594688047003c0008023026e0c94190927d1caa1bf4973805d0a2e08c63088d988047003c000809d00460ffc247924907fe4cd2011c09d0002003c01194b119b508962df87e48047008c8248cf717ee04ac2c685f103aa48f4289402386d62d3c93585770cca2ca471584c110c61e3c2f085bf2785003e000809d001e519c11282b3062e008c1fd80111b660ac494d4023a6ee519c02886010cce49342038cff0052008c1f0823106424e64565937925364d6c22a9462862f0dac18b42318dee08c218bc09d001e0894159946700020c5c1fd80111b661b8218bc09d001e089415990dd26ee519c02886010cce49342038cff1a5200a401183e1062e4a0417f94630b36491c22a431780220eec006823127321a6a118c6f1239a1a8c3234225a6ee519c02886010cce37d418b8aa3044a0914391824f07f600840138345068219343248ce702ba151c3519289077d003e000809d001e0acc118876f0ee20ac42cd929b106649f23b8c77125024d6a3b7c231013a003c1598c2b156e1c0c0088c5317ca1a1c3b7839717f91f5612188488463027400782b304620dac04e800f0faa0ace67a86f707862afc190831f2732491c090823b051e20540069441287e0acc90e47d5801e00043ea928124fa166c419d379106536ce71e885104760bfc55f8f548fab003c000809d0dc30ac434dc36f0dc10ab637b8742801f000404e8df510ce003c2ac92d519ee4b1ca918cdb252e17dc2f884d309b20ab48c3844b8aba30da156c1590b92066c9188554801f0274156800f09a648a490e83fb286d003e1568cf710ce0004601800f2a464a5c66b94bb0896392c71b913f0b0e37ac2fb8453097a36ca225cc4f0bf61a6a007d3c106d619943ea8b291c5616e443085f30eda12f43a183f7001e112a8c3ce4b1c6e1a3489fc7470f0a0d745458b4a9c6f0d745984db390ce1a343a3877d07ee38da65fc4bd25512ca61b28b12855b000404e9049197e0ab40088deb19ae4a5ca9185bd1b66392c89f8687089a2ca4a264db3956e1a1c6d94deba8862d52156ccbf05591dbe6278ab717ca1a5c2fd8dea855b4124156876e997f0dac86490490b7a32fa8a0c245225b088462b50c986ca2c6285dc36b185932fe3328cbe9eab07740ec81211ea9427e17f8d80902b20541de4a6f872629ba6cbc5731b2d41f61de8815051d3e561fb8b129cab000409b94cf1f2a3d9c72a4f958a2e1be47b385170c3213cc9034e55880a212472a4f6787fa13c428b47c38e421f0a7aac083006136ce6298c2b189e2f94a278703072e4d02695c083010a0e42622c12700a50a7e9e6829e95974e642cd42b3810e2b2a158c12903b90aae155912d1ee60ac486842ab988a0aac1598f66988b3d5415790c898030eac1c246a1877a003435082e897df12b42e94aed8c064bda55ec743274e07623b8c36b06a6452a18bd46715da4dda000c5af0b6602746d992cd0002156418b926f26b50c5e2d985af04630dac86e4001a59a36cc2d785b50b66000484f836906a60c5c940877123f500066d992cd17de090c2da85af0b661d0404e80010ca633fc11886d90da64c9405980b5017202dc05d80eb28ce180490b91cd109230042e8859307ce19049a99348800336cc9668bef04760a9412185b50b5e16cc3a0809d037a2af4a338667242e493411885930b9602dc06892a322d23e5485d914123a62b5c8c381e7000241f255ec36b17de16bc2da93250c1a4b346d985b30e8234ac715928124fa38f442d8863021a1ff43c78c450ec62af48f34c4585fe1a3c62286d5097a17849a985bd12061de290bd4670cce18043909217080e33fc11886ff005202e48e6526f825230040ea81f5032d2fbe96685af0b664ddc5f790dd257249ba5f7c5af0b6a4c9432992b910a24a6c1b58d2a957b2fbc55e8bdc97df16f45f79531267d4c9611887970da5465e0fa816098f701443094c01a73204a418291968ee331ec3b885bd18012af6a938abc95db01445768406a61716bc32552cd8b6616bc2da864aa463005c09391969b6716bc0084815a59a36cc157837c81b300f406c4317862e27b2112c6fb044a205218bc9f113d6277c18b89d69c0707d4080815e998b07dc56b4aa380562a8a65accb5198a330256ec3c303b2077404183b701f64dcc027800d15970f8c0184abd8e0238ac985885b0ffa0e5c5658abd0fb62b72600cc0119a632647018bbe9cf3006401794009a17127c436483185ba0a9a3e7c70917f11a869628e78852319dc14843b7805e00ac56b92d10196) (q (ReplayFast.packedGroup 6 0x16c428c4ca98e061cc254fc58b0e6d29d653a81c3037e3d3253acf41038a416249ac9351e39200e4018f12928f03ac26bc4d7003615524a1cfaf03823eea49acfbd03823ec2401cfab03823eda109c0d5038a48cc401821292570b94355492582e6060c0c38e7a8817016c20587a2924310b48774229845218dc12a48f98fde4eaa46dc10502cd230e17e838482cb07f40b248b9893612947c1489583c6225244cc1e302e62256658814a91230cbc738484581d601d240ec353069a2c6a405c1fd241d1ede071880a8f6708a416d82528eff03e4036815e8cff04048cb416b89620fa40b5467185fe0134190465585c60962313c1fb02c90d5e1ab8b7d06c22bda1abc35706a22c4a303c1590335176609883248a3b14749988c568b8b093c122459da73600c408e83208a3b181c208864c8997139c2af932f09f9116617f912d21ad0dee09b927c86eb1edc3a843158de20c7a175c6710c4d0b46273831484931ddc43f421b8d62187435285fb0d261c24393870106b60dac54f84591a8a24940f9821b0d8e210c42288370f6219fc710867d0c4e18a424f82d100b609a412482eb05120ed49f1875b083e132c33791d1234e4a7478442eb85a207cc39883750efd086e38486930bf62a7c6a2892503e611641b5835b0e020bbc17582630c5220bc3d88837108a388433e8655093e176410d8a670a3a16742e2881d01620ed41ba873084370dec10d877f8f664eea22cc5fb0d261c24654872d04c629d204ac82310f6178435c874c80730f6c24e805b00fe07a43bf93cf00724ce48fe84592776068404a47e38442094a312d233126a00da2bdc24b0c5905063fe87e2802715ec0a08013018e030c2e9852500420d942df88910ab2189408788949123018402f88b88c4b16fc0318061271a21dc43e865310ba193494288c48af705041b288be828305044a18938828300842df8013028205a40c085988283004c06380c30ba61494010806100be05042bd810d12560604466862511d60cfc1a283a7060e4e346a888f910f6249c3e3812b118622a40d0893c8c4b1c44086855900ba43ec31289270a1a248482b8429083a3ba2312c9211aa115ee0a0805f00ba064a0a0c8910041004e06380c30ba61494010805f00ba004c0cc81410af61894448c89f128e0602312c567113115ee39a89388283017c02e8199028222442bd88988283017c02e819900c2159444c8947223a236a009c01f002618940a088a380be01740cd46259256060431288bf1272017c02e836703362242312c92b0302031c06185d30042017c02e88db0c4a228c0cd889e9147159c0bb904c8c4b0d9446d81810042017c4668565209a39f4451812b0c4939f601093e1117531fe010891503021c742df88fe92830d9c63f492d83424ef2461c2fb072a0e12292c52506ca2502292c021118622fc06380c30ba616fc4968021118622fc2df80c70186174c4a0856500c2017c02e85251d6610bc43b88b9874e248419f88b88c4b05dc44345258e0e017c02e8625118a1c8c45c8f510a4a39f421788b9124221da312c62526313d464909283065e31b24a0c8c30042250446688bf0b7e0602738c32d21ed341e211919c925724ac01049478b7e22424a0c8c3128124b6031806100ba24b24a0c021018e030c2e98941128700840c0892b8b7e16f4495494180c6018402e89390b7e0d34475872312a61034496cef504d24432490c06100be2476196832b2015230e392871d118623341a688ea91c3045c28148c38e4a0d9444ac35b1171043e030805f0df61bb41a240218042251c0318061123a23841ac834d112a230c93b892d021e1bc438d9267128239c4490840d1ea23e64397910a821f00844a38bfb021d24760108947028a043a010c021128625048b1870b06ca0dbc1ad88c3112a238417f92670642435c490810d125a247427387678ece1cb24a1c36506b6250c461410f821e230c68383651cfe251a4a1c8e10c671c8c7d6410f9a0e250c73f8947021e18cc1ad8fad11c1043e6838e7f128e18040318061021e0d6c4704e7f8c02018c03091f49a0f250c06380c50d59250e4a1806100be341c4a3836506de0d6c461889511c20bfc933833f18ae3eb448e83a70e464ea44a04d0780c64e3c0c0806300c2017c02e89410d2a341c75b900f222205dc294889524ee24b2683c1810b72018c030805f00ba39c4134871f068a39fc77c86fd0a52341c49651e7a44218628f0d3932721461e38e91869a1716e468551d381424782575c5b315d527d6a2a89f4925f035449743b78e760eda71ac71f19290a1671a8285248a00326cdc02f1b35473602b931291e7079447948d980f623628dcc04f249a04f28c3c5850e6d452e2f58734a27f1ff4545509d809e101a7a5c58d259d39e62c685f0909b081c2f1431590de1ffc27e8dc7062a0fd4a29884c90ef21dc7154e558b7a49d2550c0831541392e0408087091d214e6b68ee710a63c126d9c15b0aa64ccc2a84cdb82b60d12664d1d3237210bc7814bfda6624e8a5a7c153068920ae37786f1021500760418085017a02fc415801c9597228448b835f119d27a61b683611111039e07380a693a3180c1fe86128897112c61549a193d245241e8909c9093529c9ca48338c36185430184068f131c243c448158076079453246418c821bfa3b8c4e90a01) (ReplayFast.packedGroup 6 0x240a695c04312052dde12f8f1295c718ec6be841493d3079416587a293b709a4789495d9e2625561318f1692a309ec78b494d87ce360a49bc41d1e363c5c13786111e2124d6791818f27a924c603f84271e4e3c5c1148f0f01c6125c02d81e70f4624c2114c2c5058e0b241668f151e2608a479449319e1e17740f3841d1e363c5c02280e30f3a491c491c169123f0f44108490b883e242a48ec2631e25243613d8e5892174a7478d490384be3c4204cc09903b915f69ad85730afa15dc4ed48e5863e49f4026813c86cf2394481836706be3072481cb1306da2cc229ec395072e0e7458445359cfa0eb41d58b76831314f429a86fe82f705ec74981771ffd05ee0c4817a91fb30ac5218117164523de2a586fe91e34cc4682439587360e841ca8a9a91db16d424448e593ae263c1b089ba906b20d40cb48cf83c614840a748b380361052458c0ef2399229e0ac85929143013c0a1483f873e4c323b7c91d1bf919e61c881f7071519ce3b789a28ba310a420e8eea8b9b10cc8d845718b2216242e5442f9dfa10bc8d9401d8cca00720e3c207038d157e2779464875304dc1d4434f869e22c21d4c5b3299d0e3e1c7855f0ade24c21c7c91f0aca248a1bcc0c1017e1aba1bac4e70abe13f21a7c8a7121a240c47e88f10512021c0408085010602347b28f3d08a6068447b428b8b620ffc725420f93d2223c1b388bc807305841a1401d875224fc1d4803911560074145820f11f60d3c4a588a10102020c48b8aa1072607542d985b5021a24a448d87031bd21e143a38e1911650d3e1d488cf075200741b188a0841f22840d588cf1a560d3c4764039875225641d4801d11420a2c4a58205041e00e404080850106114c48d837520aa0de40d588fb05120afc45b4379837a228401280150106233c09d81111f4d0dd6450894b040a02f40de820f0182009400a859f034223ec0d588cf027604447e285cd0a7236bc2b88fc2841f06f40438081004a0054041905d0342083c47d81ab0275007614580c1017a174400e8039018200a491f841309de160c6758dd10aa100761d4828b12b2252c4948703018202f40438029002a020c49f85d10b7a13a41ba891b08a641dc1bc801d11f50dd649484e90b7a1c0c0438083107e22ac472837511f606841cc90770ce62b8a1bac8ab12521c0c0438025002a021404181ab1a560e3c1c888cf028623b41d382f7022e1c4c1ba86791fcd23964558081004a0054042808320ce3da40d081c311f63f340d5814286f3021c042920308a60de489d483f8b6a15b40438081091a392c25e83f520590ea601c8029004a005401394c11b1d0a2e01c80c10052194c145918708250a2e1458ded12360ea445b808512b2021c0408dd51156023449f84531eca0a2447d81ab107e22162d58cf0907f233c45580870102009400a89290286045c78f43a98752245a3cac6f10df6191a311c08d08f51886329842f2481187e6f78fa8850f3d1c82881c31f6901de92b86d880730a0406080bf010a009c01c828704aa01dc695814512b2255447d808b1c3222dc14486af0c3d01de14380770071187e31186210c3e4382311d1370c46438a1d4ce191d6d0a360e18f4880ef194c81880768517198c4ae42878072194c734883f010202141439377057e00540428027048a05140d5895911f622dc144827d1d710a1e06080bf0d55022e467835d122d01de70d895c807302fc05e80850106194c01c83a700ee499c0d5808b256e1bc43998959119e22dc4aa87052a29069e49b89348117020404282be80ef00e405f80270ca6094c05f80bd010a020c92d92b68073021c0408077010a020c41f88e5110a23b44ac89171216374447d925307523a0c75d8e611dae3b0473b828b05120a3406b849d07b607a407980390eb60a1c22987950116069a485c91711da06ac6e948e5907e194c4729261129a242a472c83f018202fc32992610d5e253436988e4929b02fc06086af004e096c751924a91cb02fc06086af12a223944a68693075a3b7a929c08501063afc9298e849d47188c7515267817e02f41dc525b8de24b9241dc0b3107515c62b889289d6f0d74467483f816620fa695c3071a553a8e05f80c10d5e02fc013825b010e3ab40428d171d6e187c4a64d179d4619dc75b47cb838208320d5c0850106345a019c7cb006606aa929c37f1da9492e77c86211d5548862d883ff244233e2924c405264d48f6302823919f148ce1d28730a463068c0c95217898e2d22907c36527bd47ee0d182bea3eb121451751d1822e2d8a1a4c72306912b7e38b8adea34f195436940038ca2000c19a86fea32f094c115831e80070b840015163a3ee00c2896c303063d447611f8e5ca1f7130c36650d3886a454a863c5b107fe14425fecbfd00614166222814124b9329632b8ca4a09b2ac4625828917bd3a4606e80e101ca3a42807c4ef18db1c940ac85528ea31c446368750a017139c388938d0b7e156c63640e78b1a146201fc03f01cd06c60d883e3001933ae2778cea9f6f37c42d5857f1f63013c2884faba386139c92d4f998e061c144c84f518b66145a7a0c6950e1e494a79dc1c5037e3cea784c6ef249539f65ef83af170d39ee110833b1ce30b841294e2185be0a9a6a2c4ab083109de6a2827d04ee09ac85f4d459a8a097c13790f29a8b434c13190c69963)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf440a88f250bba02c43ce87a300fa00141318f15112a3c4c19387b2800f001c73e40b19d06247a003c0071e1e02c40f38f250a92052a003c00702fa05840848f21020e052e49b8f1c8213041c78e818f12163c8a083c1691e1e054479281e70162251c79040b19e2e02c41148f0f1dae12f449b8f1d07a2041c0b4818f02a23c942fa84991e1e0f440b482110f3a08a448389050f45041e7878ed7097a001c0be81610a7e15247918f250bea061c24c889711264afa058cf0f000e17742ef89351e4900ce26f85ad09c1007e0f38daa800f05f4012801f005a001c78e81071e1a00cc24984a50946127424b8f291e4a3c7c790846325e613541718f131e2e39dc148403392ba3c3c084814b1e4a0b6c78a807d00663c5c74180b11e16015c1708f1903de4cac98a80cd01da005c0be81791b0a05c40b492471cb104260838f0d021200b400b801f004a00ac691825304aa4fec3188e4a829700ac4aa8f1302960b840cf832704a5067e4aa8f1302960b840588f0b03e2001c78e8529020e3c3401980ed033e4d3403e8f1507124bea0cfc02b033d052e0a581e8833f067c30e825483d33c640038f1d01da02c4785833d03e214a4019934d03d21d2c79441e9805a01fc78f84b517d5041e083895c833f001c78e80b11e1603b400f802502fa034476b80cf1e4212b42548f25143a3c7a083c14b033e041c0f480b11e1609fc16d82e11e2a3c6478b832d049909fe08382d683d3001c78e80b1003e0094015817d092612942518f291e4a0b8c12d80cf0616042c27b8c9e820f067c0038f1d0162007c012802b02fa041c170814b04a60c9c185810b09ee07a424984a3019e327c79241e981623c2c0f4807b006603b46e991cc820f041c0a5ce831e2d041e78b8f19020e3c9c31b8f29067a001c78e84a5049a3c540a5837325f5052e0588f0b00f6015c0a5424d81623c2c03d805706fe052e4798f0e820f3c640cf80071e3a02c400f802502fa194c08382e30296124c24b8331019d052e0588007033e194c08382e3049a3c2c0f4807b00ae00cc076875b24760cf40a5410790561e5432386f90215001e00380b11e16041c2578e59070e18ec793827f1e2d12be003832701623c2c00b802b0aaa02e41298106870f00b420a8007064e02c4785802b019a096c083c32f1e25001e00384b71e4a02c4785849303e212ac7908ed701da00cc2588f1f00fe47340b480bb002e4bbc7304007802e001c790810724263962083cf17005a10541328f130c7609fc7934007805a104c0588f0b000e3c9429c8f23020e10fc72c410782a205d478740079dae00b420a861d082613dc28d80b11e1600cc0768d2303e212649a6807b000e3c34789810709710cf66e880b19e2e243405880b9002e1552148c2651cb1093600f802502fa034476b80cf095e3c82058c95d02023c3403d8105020600cc6918387064e054c19d8f1903d60cf478e805b05ae0934794829125f6129478a84d7273e02c42d083c91e1d135e00b80d125de254472c433d870e040c0828d23067a1bfc015863f04a912e631f86450dfd0e1e01582528297374c0a543319e4203ac6fe42d780560952019c0331e520b3478b4033806612bc25c84bb096a3c8478e8f251e3e10a44988e5885230c2c080833b071900ce162802b00660a9c78a82c71e2d00ce01282c5003e3aec01680171a46534401986af049b18f43204033805a0dcc75d82c501da05f4082810909ee3c2c5f58f0d1e3e1abc30e86431e3a00cc12641df861251aca3c418385a60a420a8c17d02a2006c70d8f2704ce03ac905818303be065a133cf1707c23c6c790826708623c8a133cd790c7624720efc54909ad060e25b853924b1054625b9333082614e479181511e2618ec793843d1e4203ac94e931b0b4d054625b84130a923c2c2a1851b2666187402e817d1a46360c79081df1dae060c793862f0c6a18e479482d711b205447868f191a56020c1c3855527f64aca0efcd831e42126c79492ad1e4e060e1338f1682fb077c0be8f1316ee3c8476b8f0f0e923c940fe81ff03f23c2c78c8f0d1b120b54198807b0306473425f8f108e93276c72c817d1e2602dc3a481690fae240a3a4cb771e423c3c2ee84991dae05f4789805903be36bc78581fb03ea3c6478682d500f61d6c3a483c9042136be5bb8f210932276c72c8f0f1dae36bc78e817d1e26032c75b81f71e320b541988de90c3a106469e851b1e3e01fc6ba4eb782fa3c4c75b8f0d00f636245bb8f2109323b5c0be8f1303be0cbc8e64f11879222526f4c17d1e262ddc7908ed705aa36bc78e81510a3637a276bc0e31e1d3aee7898eb785923c5a6d7cb771e4210a472c80b71b5d2dde4ed8e59263a3c440be8b7687d30fa495649db82fa276a751cdb7054d3a4e06580b709c13a0e0708f0e9cc305dc72c4dd382e63c3a6d7cdd31b5d37a606580b7253e15520c1c0b702d2060c72c92ef008639820becde902fa392c31d8f1d016e21cc78d841d1cfb3c8473bd31d1cc3374c7884e4b9e4e386e13e8f1682fb02dc064817c8307060c7874de99cb237a46fe8f271cb203243e88f1d0846184478d4dfd850239626f7c1fb02cd37a613a8f109ba709bc78b4dd1865a3c2a6d7d31b1e2109362ea8f2482a307bc02b8331000e4cac9a6935d00160932003c005000e05426c1c0eb2636) (ReplayFast.packedGroup 6 0x1b2c58f45618cda247c4cd858f25d22baa1aac71d174d01ae0358b1f06aa2d9438c866d0af60d445ac8561284a2cec5a387ad07ea493c3fe866a8f5b19b49c1435586aa01aa2b0c3ff29190d561a88b59163e48143758b510b7a1584399406b8af60d445ac8b1f142a081c4248b650f62266c26385e5104e1cac0358a7f23ba0d5432988da80d728542bd88c7119201ac3d683ff218e48f465886f91c92477a3d6c35113362c7c5ac8a15040e2cec09f81131f8501ae1a88b59163e15ec10384c70bca20943d688230ffa266c0358b470b0224dc59d406b86a22d64263899b0af6146c2ca83ff27162d7c206865700d51ec63d89277168d1ec64248b65163e0d445ac8a15040e15ec3d8866916be131c2f28d6510411ec658f835116b2081c81887b10e65212658f835116b22854103866d0a5a40c4a128b470e6619b458f835116b21ec63768613273a0ffc6ab8b3a8e330da44cd46cb8e3e2c0c2df94851aa621322bdc57b270a2d1a35bc5bd20ad191e34a88488af70d442b18b588a3f180479f851f0c8d15861a88b590ca619a45af82f3098e4df434a92510d95147e17189308467093c119435186a22d9c28f8b031c6a14b648f899a8a3f0d445b3852d0af60d445b38c950a36147c2b08a1506a22d9c35b85b913361c640a48b3b0b56162c93293791ca614622bdc95506a22d9c35b85b9124a2d94383871f0e3a1c6c5818b4716be4df434a887d0f6210342bd495586a22d9c4928b6512aa1c6c32b8b5e92ab0d445b38653230e2d1c2b08a150d6e16e439b8a9f0b222cec4cd871911b740c458145618ac22d7c1a88b670e361adc8a5835116ce15845af85af0bee16444cd835912062c0a2b0c5af06a22d9c35b85b9124a2d949be887d0f5e158425e85f70ab2162c2c28b3b129e2d1a2b0c92516ca1adc2dc937d10fe1cac34a86590d960bcc58f453b8e06318a296cdf7168d147e28f85af0d6e07f429d852d06a249ec5b3453b8b5e0d445b386b70b2214ec9ea80f903ad14b66bd881f03ad147e58f8955142a0d445b386b703fa236c59d851f168e139c0a385b91c6a266c0b081130ac20c2c0828ddb0ff6201c29687151afe2d7a46dc5ab0b1649ec46d881f0a252546095819c928f316c396493189761aaa3a7c60119f11ade35b895d16cd1ade4a385590b16161459d8b4709ce2c7c35b874f12622cb41fb8dc719ea28fa498cb1f168e16b43a1874f8e061cec9dc8b0f16a20eac9ee46b7963e251c2c28b470e22162c59d874f133624c44928b650e7a1a2c3448a7f165a16b46788b0f075625449028a150406044c6ed87fb100a47943cd86b692a31bcc9968b510b82115c9058e46928f1d3c4cd89251a9e28544a8895d16ce17c42d58b3b027e044c2ba89470cd23fc24aec74f06de266a4a8c9251ade25424aac35316052546a6e8b668e9f1d3c5818353163d1d3e71a88d88d6f1d3c35b83d28fb715cc3ed45f38b5617ca4a3cb6516be1a9434a8ff2926312f44988b2d0b5a17ca49bc1131bca2d4249ac3a50d1621ba498c92509862d92492d3af123e266c2c88d2492471614a10491f86d22c7a48ec727000124362d58e788a3f285439d87ef0a3e2c3c0d08b508893115c3a1406b80d61122485c5ad27a5241e69285eb2875241632f824b221d240e334903091b3335c1a8c36527590d2e97c834b17160d845e9434b86960d4462a48b3912e22cc349869523c62d7a459c8b326c21a5c1a88bca9167478c5b24897912e338c34b8ce4912f1a4c34a8ce08c5317ec34b862891270e9404691f1056d213e34692329093210436248478ad22762415c07d26d91f2655192d681630d0c1a282e101611de618f86f117f51d6e668831e8ea7162c39c474985fe1de2254c159253212a4998914088b31164428469b8ada175c2bb92910ac62b1c2bc927712f519f61a98ad48a7714ec33f4673908e1d4a32ac5630b761f92315c6370ca9169638a8dbd0c550e1643d87c7102616941c246718ce227ec1c989f88ce30e741cb8a2489670e941cc8aa4890712cc24146458e064fca321c46f206919061f584128c7b0064015813c8c7300ac0178ce92a65128e2518529081d18be24f8d908bbb03fc9df44ab8b8e17d4255854e8b4719f43e483828a9321c411f8618808f011c052454387d6105a126c23f049a3484191453f96e22e02287c8491879135e2de8b2689ab178c9a385a28973485c5a144678ade2fe21f8c3f108cd12d69cd83228963100494644af8ce22142256c6e318c512a602680430331127617f8c5689070f8c5f543ad8b5617da1c3c68928950dfe016801b02750cf665785bf19850cc65928cc683f307e456742db860e1a6a16bc6ef0dfa0d0a148c40d0c5909fea0585fb28c109b6064825482f724940bd426789de431a129c58319f909361fe84050a1e4d7a11ecd7b071908a608d8d0e83d308f409c8322833f03a405141878df61bb41a0417d890652620bcc673075a0ebc4db41718b3e09b20a8c0e3109d052e922848a82130e2456b41078172094a002cf17000a2432058d28b04a9001e2aa8d7d116500167258e771e423b5c78780071e16078c02b8f170452001479480b11e3a18d49568d3d0036099c78f92471e4a36ac2ee879d124500160028f1d016339dc49b8f20800b39dc790849b1e2e08a476b8f0f000e3c2c0f1805702e6)) (q (ReplayFast.packedGroup 6 0xb660b8819124f905c68b582c7228502b60218555017236d49b58221020e39a419380eb03460aa48fd93c7015a05c416c82cb0d3a21e45138611083a42a2513c1a326d6010c2aa80eb0442041c19382a910f202e46da86310e4602cc02e8a27032247dc8c48335129a10748d24a27864e18445138a01083a3dfa513c41d1fbd21e68e590b71f2206445008fec8d3b107c2128611233d0b668b2842519f905c60218555017236d411081071cd203ac1668171084a107c308915082e30b34056805d0086155405c8db526d602cc11081071cd247ec9e382a90c621c8c19380eb017602dc0d182d9066a000c011869d18ca1aec1f783e51792122c1c485d502e11a760218555044202e46da936b020e39a419a8191064219a434e88d885b30b3416c8a2b2116452450081911f9d02b69b591fb278e0aa40568a2705b20b3453288791cf6063c8a448798086155405c8db500ba4dac0598221020e39a4318872302d2068c80f90171fea3cac0c8833500063e7401191df0cd200ec0e285930bae21e2532ca27059a010c2aa82a901d62994212901c94cb0b3416c80ad26d605a4021855501d6068c73d818b1456451c8458fcf0bbe00ec0e28878944f010c2aa936b01d6289c8119165031e10948b54a27808615549b582a9015a03ac0d182cb14ca343c6918e7b084a289a691cd0f008615540758425209529960b4818f0322400479b8fa5007607141e88a649a1f413c73d918899fb45ac7ba9095032228047ec420187b633f2057c0430aaa02e46da8221020e18749b5816901d602ec05783db040233f680a82c7204508062ac80430aaa02e46da86310442041c39180eb017602dc059936b00ba39ec19c815904021bfc33485d523be33b62fa94f687b70b6416982cd202239ec89240af815e02b41938521029e1e343f0840f07aa0f6c2128beb238a0b4c89c4ce599ca4574169912899cb0b1c166913699c74b44658800299c3078c0f7909a99af01ec98f43ef810e1bfc1f786ba99a3331c21291a508ea3e5a663d19508ea3e1a56bc2db07162b5a661c07d00f641a2658d1eb1a7d32be05e81ab077d05c68ac915322ce457c8b0906d08da05c244cc3d11131154e39285531cb61bd437e802298df46c435e915898d70bb41798af297fb477c28b402380462ff2632cf73212228047eb4c63850a10947264bb5976a0d4c1ad8c36976b2ed41b58b8098b70dac5bf4c3d8e46305617f8342980313b46104bd3837a48d25e4d2fb057d1a661cf83990d31190e1f7909e88df11bc3218f3108ea41125e1ca011fa52e9e5a38a1694d338dc60e46cba2b2423c8358f6f0bbe1b2a523ca690d0a291a3d5c42522b90cce3d5833296ef0d6c5c54b6796ce14841e5915696cf40a4290917a80db062c07c806d02c129060e2808e8a1314249154a3ba5ae228430c4a379c6a28ec93b8a3716ca28d45b38a3d24c62904263894507ea4e2a5b3cb67028a29025b3ce35147649dc51b8b65146a233c440875c96cb1c7c70b4ae389b21b52234c469258a0d02003cae30c7600bc00380b904a92d7e2e08b42958f2b1c9134107820e15525acc32f205d1aee02e804122c50466938927d077503c68e586bb22c1035e01d80d7055e03c40e1811896a323240ea448d80fa01e47b14445891a4a9c24441418aba493c0a08444968f0d745214b3b8c821942596d0c70df233e2594c30b00e52c9e1a68b7e963f2c7c2bc8575166d2c7e4cb856d132116062c0826694ff29fc42d4b0f898a1b32585c4ef04a6160c479895d07c21442581c41524bd20fe263883e95d7370415d4add8d061a145974ad5805a006c0a14acfa6ce3f5435a8fd88217056c0854ac7a666396a170c2d705c219aa08ac0bf26622b1a06fc0df07560452565d24d11412b1e39292c911e104561d78a1a8223044408a898a822304440898b0a953f13bc6a34a7f8ffa3792516cca910461c0c1fb84c10ada19142f281c51c4d28a63818705162928961038df8943b4f5c5b44a1581ae05b24fdc9fb16420d8c4e449fb86ba0da44ce42dd81724a8c16e49f986d62ca24dcc4d30db104564dc8a29022a25924dcc117022226e23c9cd1b06ae2f2218dc7930635276e37886f70dfa3a8a4ecc1031bdd26de5168a11145a0e64586452b89da1704295499b898e130c635495d823e04bc01846cb83c21b2a4aac68b19d918a63878628919f15749ac467d869a19f20bac175119d24de38894348ba3109c2e849318e762b7229ec2a90a7924962d88c6e923f4b4c83e477f83161dfa479c583201d236e2778fb6919307d495048c781d247d2426c0291b35212618593b2908f038447946a18e761a82413c3931801083e1078aca8f971c9471147b1908e35523d6cc151785089e02682268e33078c0b982108d9703543e5429f8b5a17da04cc389016e02e4662829f01f60262335c6ef25c517f637686fb0de6150a2bdc2e104b11586a9684668a5b1134476435182a6064a035c8d9163e01ac51f93b906a22d649028b2d10d62d4446f8b3a835f16fc82b406b8a5a2cec1a88b5900d606ba296c56106a201ac26d85fd168e2d645968b65098a1a242bd852d1c8219545a845fd80d615842bd858106a22d645968b65098a1a2458f84db1c824c342fe8c65142915862b08527168d15862b08a150cd6379c296c58f0a5919ae2bd835116b2) (q (ReplayFast.packedGroup 6 0xf48fb83d111323a04079879f0f3a41d48fe815101222f4c8e0400b8346010c2aa80d10442041c193936b02d200d405c8db51cd218440d680370bbe078c0a3805700f2126c8e68cd70f464e7c076800b0ed61e743da87b71d0206f404984311fb5024e0218221020e155405c8db51cd2184405785230552024c1e8914e815f010c0d18221015e0afc12240afa6d600dc2ac80430aaa02e46da8221020e39a4318872302d2068c61e8ce30eaa036483286cb20de0abc0c14037806a010c2aa936b01d603440d180af00ae035c0b8803703223e148ac90ad237a01e40f183d118de126c98382a9055e148c89a403782e2035c057804303460884083936b0aaa02e46da8e690c2200d40b4832701d60344334946702da3d3c7c38f6f000a078c45c86bd01de00dc8e6895b0f1612341b5875f0a460aa417a416d82e2035c05780350086155405c8db500ba4dac0598221020e39a43188169064e034403c816d1f7a42c46d180ef093647340f781f121320804857416d82e2035c05780570086068c110810726d6155405c8db51cd2184401a8169064e03440f181ad1fca3f6c7e9849b08ea00f40b682a9055e148c7e541ad83c601e40778625239a126c663417181ae02bc021855526d60884083832701d6068c8ab8f83236242ac0c88fe114020aa415785232265035e0218555017236d49b58221020e39a40d180d101d60c9c3918631006a184405780d7035a18740b481f902e2369c10941f99ee23dec7a98f91000a0f5c0f184a507a203bc01b8cd7239a22543c68f4500fe175c3f08f89081e128c28d81f91f1d084e0218555017236d402e936b016608840838e690346034407583270e4618c401a8611015e035c0d6816900f205c47e090b701de12948e681f119c242d4100c3350046327a0b8c07926d605a41108043020e0c9c2aa80eb01a2078c0b891651faa1294458417180f24dac0b482210086041c193855501d6034405d80b7034605c4252887905520abc291913c82e3078c02b8d750f46473428d85290f3a03bc0b88fea835b015c0b4819122c2390c8e590b31f1a47dc25283d103c601e43d18cd71aea1e7483c852904162f4c8e340d7883a06b411081a30086041c9b5855501a202e46da8035015e035c7348169064e02ec05b8f7d1efe3d340c886bd0cd2519c100895b06ca49f446541ad8442068c021810726d6155406880b91b6a00d405780d7092e02cc73486310e4605a419380bb016e01e420e81ad032208046d08fbb01de47340f781f1212e429c0018533193d080624b805703c635d43d191cd0a3614a43ce80ef02e23f720d6c497028e015c0b4832700ba154c85281e31aea1e8c294879d234205c62e985d707a21c6206bc0d7032210748a940d782d20c9c06b841d1ed9035e24b8079083a42347e881e3116102be01a80430aaa02e46da8221020e39a407580af01ae05c480e8611083a40620b8c0430aaa02e46da8221020e39a401a80af01ae03ac30881712096107481d417180ba010c2aa80b91b6a4dac0598221020e39a401a80af02e20644334861101ae016c318872302d203ac06880bb034612941008d711ffa3ccc7d18079038a0f440479029066a000c01191df0b26175c90e8213035a11ba100c0af094a010c2aa80b91b6a4dac11081071cd200d40b881910c22035c02d816901a2068c35e8201083a3cb403c8ff91e5a40945208f9e840301740218555017236d40598221020e39a430894670cd200d405780d700b618c439180eb01a202ec0d183350eaa000c01184e523be164c2eb921d035a11bc6428c5f18e224643b08c670e1a107492e85c31c2505c606b805b0086155405c8db50c620884083872301d60344059936b034635cc79a904f208e3ffc03c84a50d7a065c35d83d102e20cd41f3841d207105c661e902b048a0794154930681af016c0218555017236d4110810726d605a407580d1017602dc0d18e7b0316063c0ac89a10c22519c2ea85f501ae0b4c16c82011f1a05c47cb42d98bea3fcc0b88fe885a717d485981712179080603c805b038a08048ea91892396126404742018bea016c2528171011e460a0b8c6bd188e10746d240d7a2d642447b9916122923f5c24d8079148102be9b580af2036063c8ac40af80864dac110810702d2068c05782a925c2148c188928102e2062c0c793a11fc63e1489a80d720e505c679782af202502be01a80430aaa03ac068936b034602bc81f90431ff63cbc81e81910d7a3e8449783d10f761dca057d36b02d2068c73d818b031e26847f18f8522fa42b40e28814806b010c9b58221020e0c9c0d1803519ca148c15480af040205c473d818f22fa0b2c8ac420184020b347c391bd216228040c88fe4840345648478f6f03222f0a057c0430aaa02e46da8221020e39a433480ae82e3410c166901a815f00d467280430aaa02e46da805d0442041c73486310a464f1c39180eb034602bc5e440d98442010c0838555017236d4391936b1cf60cd41f78196815f156405983070dfe008c8ef94f7015b327c2fa40358086155405c8db50442041c73480ad006a148c057936b07b608040c78170806b010c1108555017236d49b581071cd218c439180ad25c24a04308816901d602dc0d18147187a1d5400184650a4602bc16c82d3059a418c7b0912b2112449c0e0803501b1) (ReplayFast.packedGroup 6 0x13f235cc4a30dfd1a7627a85d2870b0e641d78e550b7a06841c2466b8afe2a7a330c4d3053d196e05085b503b119362d788e703ae068c46481948c7f36dc1524639826233ea319c13124f9189609585b30b1a07742fb87e902e1187e37c86fd1675004e0098bfc8aa7004c2a940238026008a0a8c01302a118760098b0a844f004c11345df8026257208ac013022912a600984a8849b004c12644b5802612d22a4c0130a91177600985dc8bb7004c63c45d3802631f228ec0130a391746009894c8b9b004c47845c380264fea2cec01310e1152e00993548a67004c2ce452980264dea292c0131ea9148600987d48a2b004c3a444c580263242255c0132735128e0099330891b004c67444818026213223ac0131b1511be0098bd48843004c90340cf8026033a018c0130061103e00991de87df19fc1a143dba5b61b521ebc27b1d510f0e17f8640878316442fb434b81420b0219ac4051c92145a18cc3f9251d06de1c481b685b3093c65c425ba76219846ca816c830303e40b041778846440a09bc5fb1949043e3668d950e59031e273853a818b08fc6f940c3902224b205ac27504d24312031c27b0695018621190aa80bf0284161405d8d0e381a010c13705323d42009c0130186031c05a802100260f0c031806100be0174335810f1c6218cc71e927106d624e44a9840d018a165c44f81371152080c74781771ff503160098021016a3eb40638e3d06d618cc4a9805f00c219ac1e1810f1c6224e42069271021a1c1c2ac9269018a249a063c0b50042004c1e1806100be031c335810f1c6218cc451836b00c6017c02e889f1272254c2b5840d1de605dc81f40c78026030e1b5802100260d4c47540b5816a030c02e805f004223344a0819b110d030e1ae8012816b017c0308021222e0cfc1d380130ab238f4a148307068a1c1c392852501860d7c1b0889f12a624e42c6840d124e02d4062c0c50ff6201c295893c818b139c56440c38ab2233446288bf0cb621dc2e088c0816b017c02e84fe8043018402f80210cd6043ca2f8e3c804300841a980128043031412d8013018e018402e866d1cfe008447186ad0d2a24cc76390f480430d4c4744013804222ec7b58365069a24544698e3524ee004a010c0c31222031c05a806300c2017c02e825b05b20c6419a88d306b60d6448a888d0b12164447f802109c2060426393170697098c7574335a35218cc337431984b6018c030826904f643a476784230c22439a16cc06300c20b64134827b124243a216cc25b01862444031805d05b2184411f88af05de0bd67618f9b1d950b6602e8ecf04be0b4e1318e96850f0cb4707425b80c201746cc4221865a0cac806421396b243f2061c2132262088406280c300c2017c1a2833f060e0efa110c2130442242439191308443084c11088ff0e4a44c2110c2130cb6018402f856904420cfc1d388770b822402110d13104270314061806300c2017c48a82131bee23fc110871b0e3e0f0448488d3081a094e44890270656401a110cbfb1229084e48a8c7f17f5083634186910d8908061cb83991405062e0c58eff1a0e46d20fcc1311a1906b637d86f10dee1bf432688170f29062e82085d11ded060e1ae8a7a82eb0ffc2d8922280170e8c00541718b6614620b6c6891c01054639d94c326a9041e30282210c2902be057861e81e703cc0e181c11f8103ce00281bf1ea503b652e85c114a90366324809306c22b9a06bc3190125034635c86c322d502be14381c5037e3ce2049d4e516be2d3202bc7590019001e02b8093008a0f84003800900ba332c20a854b0a8e030406680bb25de062c0ac825b0c724a2c3a0825280af0f84003800900ba015c729809319964ccc20a920d0fda1b5c06080cd04b618e427785830aa21c74057813109560ffc3d687931166143c1a585bd098a473a057c583032d024e00380091cb9015e022855507c24b0c022805d016602ec998841508260d0c127863f0eaa008a004c05d008608842aa810726d602cc05c80bb1b6a0024003863f24120f8499880310826054c011875511e100de21085cc806b468c8dd841d2391002e4708117063500260218555001203ac05d84808013088402181070aaa02e46da936b01d639a401a8611006e024c00584250012107c85140098c3a05a419380d100ae14840ba878d0fc202bc25280091ae902be20f919e80af107c81b400b80ba010c11081070aaa02cc01b8559017236d473480930aa603ac05d80b7001642ac02b85d70bb6174c8d9405780861554075800b236e017405c8db5016608840838e69006e024c2ac8553017602dc02b84a70baa46ca02bc0430aaa02e46da936b0442041c7348037012603ac005903d2156078c0d18f8300f2015c01a86310e4605a419380d11aea1e8c8e68cd70f3a03b40779071041a3a047f081bd19c62d9a005c0430aaa02e46da8221020e39a401b81a30c22002c2188f788017010c2aa80b91b6a08840838e69006e024c308800b086240ca049c55900860884083936b0aaa02e46da861101d602ec05b80b300ba062c0a98159006219a42ea851519d9002e01b80430442041c2aa80b91b6a39a4308800b08624282005c05700f200dc2ac804303460884083936b0aaa02e46da87231cd218c4308803502d20c9c07580d103c6177c0d6800b19a21eac8ca8c631fca)))) (q (q (ReplayFast.packedGroup 6 0x375c1cd8ac70ac308fc25a8325063e48e40968a05014a0b0a1cdcdd700222b1c2d78b0c83d300441ad8ac70cca1c9c0f4839b1bae12c40fc895314021c242a4cbf90ad22ed2287c683143107a69358ae4823f2dfc50f8b6f17420684413409d8516488467c811f025e1672008c1e906b62b1c3938dd7096202741b58ac703d2375c25a835b0022199454386870f9d0d5e2a491e683d30d6c0f4836b170907a60f4835706d60d6c3328b7d16fe0fdc5be8b7f0d0a15821abc35b158e375c008c0110a7a30144ec401195ba00420f4c35b158e19940f4835703f200849348a010a1e15dc5108b9515222edc5ba845303420a2436e49f78e1a1c9c5da450f83d20d6c563866506ae07e450087ce86af1c9c28783570d0a15dc3e741e986b62b1c393839b025600440f48df4873714f40fc839b15ea0e8c50d49d993ee28aa29ec9d914690046008853c89630a2c09884b0957f0ebc99145498482004a25ace19047e12d4096811d0a920fec55f44b5847e0c8c25a86fb2a4912d611f8e19064612d437d932c96ef15cc5fc40a78b0e198201fc5870b5e04a447381d7007e06544648d110092029c05c8cd917d12b7e2fd869715bd2d9e11f8587025248e432645d38ba619ba3edcc2918361f6c61f4b5f877600325accc0f24ba304a181c31f0df60c14181861907f6100c0184b4f8ae615a45994b4583460b0a59dc28b247a0fe2503c69302d912ae4e888b8849b32cc50341e9849a386411f81e91a263d9c20284aa96230e4433c8d3e961b04a40ee81d71af648c2585caed0842123212dc69304b52b962d7812b0b1a53fa56ec1291a192b261cf839d12bd12c62588320958f0d6c1b7836b13450ad691c8bf5046a0ad255fc4ab063d2a7e1768ad8953b193c30d43a985de2aaa010c02107520ff45374135826a048c2ce4a058172276c15e439b873e0e6c5024a9b8d0e1a0c55a447b898611ea106c4c704192a163428c1a8a53386430a86fb0a5128663428b9a94031a1c3428a8893fb0e7c1ce89fc8a532afc29449f7873e0e4c50c49d9873e0e744fb41e99c4a152430c86fb03d1254650089f48fab18043ea452b8b1a254216cc7110a55086e341821a83ef182416c41b783ee06da1e0c5af078124c6269921c8a130f9428446db8e8224c22b7c33713b115862b785608a3b1c9428e454b8e76152a13fc69704fd12b636d84ac821307dc08448e585fe23924f4c7012935197607089e88437197410d424d9c3209322a4ce190a9104de38a813694df14840994829809e20a22afc6010abd29965328aa9072e2f5a532c39d07262a72520c967074a25da51aca1b074a2a1a515cb6b0732286a509caa9074a28d222dc45b09111c8639086fb142612aa513c0bf195d2896a068650942710443284925a48a120c2ab429982620a647a544b18dfa24941818401096212aa503cc01183d03c6278840081a3034407847b78f6e5224a3a4a0180220e524aec68f1775256e4ad8be31641256e1c9839b1621254e0988df0929b4b740fd819a92830dac5bb493d8d2652ca49cca1307460e6c51e4933833a03e40cd41cd83ea07340c9492fa5ea281a401c11700d50a364018f3b051a414a19ec33d0b7a4d42493d29d123d04ce18f8325026612aa29ec53d073a0e4c542453d96d60e5c5434395872a14f45378a70924305543ea4887910e0af248cc3fd0061245648a839d07362a0248acab507422c82215c42b1da918863108e671dc210cc778491181d24ffa484c4ab08020c822d3c3f50b4d0c6e92e8b5285f70e8c18d400b85f6002a480c3970512371c3728dde898b0ff426248ff8c02007432989d10c26339c12788ba911b183c44648f1807e0772475cdc1057923a68fb813c91c72b7403548e18c023cfc1f08ce681631bec05848d389ee224245dc3fd117523361ff86129197103c28848c593de1a1c4c248c187c2154a45cc40f117122fe2e08faa91330cec0c941758c2605d437686fb0de61be405880f902c203240fd889885e3371c17848bb8c0210143c548b3a79622ca45cc5df1e95089e438865313a2007430986f90de61bb411348b393220db458a48b1981e1a3455448af961a0eac58d48a99f2641ec0e090b89147056c058489fa5261b4a44cc60504aa061a44ac11b15c9224e22a91f7033122463928db2911b141437f4887a7fe0afa083c6fb020d21e61b2940890e30074329861b0c2a2136202859c9093184c2858742820f1bb4083448d8c360fec2464107868a041c1a14817809a067240ac01d0ca61fb64e883ff02ea184c30285de8fc3160c13347d58c062b1a083c107181101ce3f780728f772b2c0c947b7873651d23dac3a3022e14ea3d6c36116891eae1e485e28ee716fc1038b348ce319c43b98399074a2a6a3cfc67f067d1e560cb819b0082484a1d6c58d0759145e0c988730a2d1e4e05b94d28f1b012c0ee478b881e170a38ccd1510f5120600d84808a270bfc0b080f90641100609c871887f316c420085130a220fe42ef44018b6213c420785df080214621f7c30707de0e323b9c39f0ce11dae7d885128ec3136436c4227844e145a3afc39f144906e607d81b88e931a344494719824a00c2365c5c109da0d041a283a7028e1d42359c30b169d02562df8701012a1acc39846bf82a600c235dc8491c5d1ace35f86b329650c6e27381170636) (ReplayFast.packedGroup 6 0xd845a74a1f943e319a4ffc68b0a06470c4ff811714ed287e55c868d143d323615e804701720a9a4e3c24f0466509c7848157180d1e5e99e887287b702a43cb83da84370dbc1b589c7138a086c4e44c7f90a20042577c56715dd31f6630808d15a5260e1b5835b16fd23164628683130531e61fb8faa928f1c344a3422d845a167405f82548577021404082ba98e3009401484f898df081c6d44c6b98a61a1c55b4c6584e23aac12e8ec4958f2b1c94d4c1398d631546358c1298bf04740968030806b4c7401a4ad1983a314c2298c4095732ae462f868d15a12ae6345868915712f361a98bcc98c7131c8ed4c1385de2ada526ca970d1a2e6a525cc13149613b45264c5b84ae4b9c8964c1389d2139c5294463a68a118a5fec40d1209293e5278ac50d122bca5f8c9ab06a627025e9c81b07a20182564c58b24f5069634581a49037206c413cbd3104d29d63bd86189287323c2068ca6800b29d44a18004949f1a343458c848aa300c42ee80f90aa124c61fe84008ef70f9c92146e39262028e33c80a2838f1c043a38bf90ef61e14371870b038d1e7e3cf838c93cb1b84682436d97f21c2c38681e906da27920e3c4fd149e324c6128bf1038e326a465c68d10dd19e63cb8ae2806f2b2401b8ab6854351c41508d3e806f2b2401b42039396080c52140619d1a39bc21a8060854303241508678834b0e740d2409f813e014a25dc4bb0ba90e7e629839f14d51f5e4f8869313e50e4e5fe83928da336746a286d08ec31d843eb48578ab2215c2e941398272232a4a5cc5b1826252a62dd1731da610b48bb45418a824b7260bc58b1a66351a609c439083e3b52607d09907a24512600cff7065e42025fec397073a2f925f4c0cd25fd2a9627a943c87272a941c98ab697c74d8c9b74a038de24e62356c2492645152637e85488a7f02e405d86ac888314fc1d78b7117b110be21784411e0e3bd201bc39f140500d601a918d17c646742129192806b00d401b9199084e463a5f1c431083e46d25ebcedf22f210d48c24a138b221d6a4fec9fd14252b261d2839d1485080e102820318910abe897914d055e3dda0b7c16f02f129060089368886f10dc76d4a31959229024a5cedb084645f249dd4590a7524a69d0819a871f0e3c494894b0ab624ea323c70f0c8d25961d2839712c9288688f826322d118863378d9889671d0400681b11441080610084b3146101c6038862097ab0bfc2af4ae595ca09d413490c2851b222c134828c96cf476464284c119bd2b9674d825f1d5d06b620881ac945720a41318b66905320a45158439087e4542515cec908623b0a414c8291d95214e6c381d48feb344c11f8a2a8e2f14348dc40af815e222a21dc71704962b9221bd183086a45da219c7b90fea10ec2198443086e10f4772467590a635b48fc867492132f544848423086a45ea5ead1751da610a48b94ae588a609fa3e1c1a71116108c53a800515ca07047d7469d8f861a740184bd3886a10a48a74ae59f76108c7de443b886610ec21c84311dfd10ee775843f233910ce572843b086610d4782443b9df610ec8e44bc98dd633d2130c66d000102be05782610519242676a841d1db11b7636e808707c624224f5c9e70b8227aa5e1c3df08a2107431d841a92a705dc13189531d8a206c20e8ec28ba74fac2e94bbb8b62123a5bcc3311336131c5bc4b6f9d56107c7544b6796ce3abc21c910296cf10fc2188ea8964b097c759496d8b8225b2586cee924f23bd2572d1a3233211047734add804a2392414d0d322c101c6131826900e11886310827b10511f162ac88ad1f361f1256ccad904c609a47654ad99d6209ec8774a1994323ac251aca35065e0cac8154a359aba43e24fbd0e7084643a24f7cc8d19821574655417782ee27da4c1c9ef0d16260a515c6fb0c290a061408eb4944312441ee4a1fa3862b6250cd1050846442a4bac39912e90fae1f592370c810a061408269221e10a488c4a0184f609d413490be93ef3abc754841d1d5515be2b7819280e301c476886771d71254e134817782ee10d4214910082ef05dc8844829a1be385487548279d86107476246219a2e3ab2108c0db0421062e310818a8f8b3af477686771dc51b76027805106491af626385208ceb35b4802464d88a24a1c1ef45d38ba615e42b189e68ba727b42b58cbc8ac34de49b5832481a303448eb91690d7a4722198cb250661152637d83f2866332ec2e083308a4319d4366450f863e0c84026921e895b3efc11f882906490e6e2ce84a31c65004e0099220851736fc69680ac81d350c460b401385160ffc2d88f67266a0124009923d014602ec0748beb24a90c0e6c085db0b8507a6385870d1861047e2568bf8814f1c342b28bf880230d6c008836b171100fe1e386c680230d6c0538ac70cca375c008803f096a14f4a5a811e807f00441ad80a70cca143c01f853d023f1f3c0f4835b0ae6316a01fc35b014e143c0088dd703d21c0411f8fbf24720c9418f83f513b2043417b88690f8a047c2b986448023375c0538011158e0e6c2c3872716ce04a401f8b411baa0c0c290864d005a13d4576873b0602174a053c727158e00441cd800103d20d6c3328549014e14f45008c5b0ae61f3a2a4cac71bae1c9c000856087370d6c36e8827073614f44fb86650a91209e343836b150d152639385488dbb)) (q (ReplayFast.packedGroup 6 0x27949a545138192055c4ed83448a07055c0cd44ff8192032c35742d7877e0b5a27dc11b198913c60938b40861f0c3c1c6447b8b7e294a231cc8d05850f363c783cf0bc90dfe1b5876486cf29fc7154361814e4f6218dc36b06de259a18cc36516ad0c4e04684531f150c361b2836f260507ee01688d2836f07ec0db42178c12085a15dc23f0a510aae278831885171c0c480417587fe05d204ac7110129036606c904884ff1a246fd41078c02041a0f4c601124106de2898626835f27e453441958e2206ba088c1bd0221026604c81b682e31c3c13f416d8d2a05b2029cc7f00a64ddc0b889f90e4e300c15d86010c2a186454086650e1207a492483fd032a128c46c86a104b64f642b48e2b10c21cac503895b17f1096e479863b18ad07a6540805302e231fc3938c030c0218641fa8665278215cc9ed8e2b02b2216c5a287fd09fe140a0efca45148d0656300861907fa492439d823306fd05c663f8a8100a6065430f937715721c9c601866502e207a42bb856920924f6447981590cd6236c20881df0b9907a61ca87ce82e32a04029819518fe1c9c9bb89f918061804332870128da4f642b48e2b10c2217439588d902e2281c4378361062505c64fa89510b5e04ac2c6817108c60a2c473419598fe1c9c6018a8100a631fc39388d913f24ddc55c86010cca07a40ca861883d31c245fc825b1229014e39380530e521e340f48727153907a663f81e9055607a45408c7f032b29dc3cb819483d331fc3938c030e4e0c3402981e9000231fc35083f50cca1f3c715885b06ce1ea43fe83cd06360b0c5ac808908f50d9e42d88610ffa1cac18d86c70d9a2f8c92e899a861b014c39385af0002118c337883283d331fc43c83f500a62a04332878d03d225440ca8bf90e1613ec9cb8b3883d307a453b8797055507a61b3839510f20fd418681e90f2f54cc2c381590c0e065c022909d005223021b3c73b060e0d9c53b872507ce219484e879686cf21e41b3804f0f2f012c4734367860e1cec38088650e0e1cb442d83670e611e3648e805283d307a45fc430d91660c3427d47298b6600043378d028b9f026c622431b86360d843ed4463824e1e321b3c85923ca216c41b8cef1b3e1eda189cc1b11962ad2029cc7f0e4e014c601430d8e4e0d9c5398689279103a61b28b1c80a7014c5408c7f0cca066418980e9125e287c2e740e998fe014c54081990626287c0f48665060e1cb407485cf10b6216451f830d12710c4e5408053033231fc3328463125e0c4a30fc36b06ca22f2189c3130b9f07a45fc80e983d21c9c396886111b21ddc1b580e888c7221402943138ad24f62074c68501d20c4a0ccc5830c3d04ee2d585cf0275061e1b28b2080a731fc9e0805327b2139c53b86651c56216c3fe836b0331014e0298c7f15021c9c3948186855715cc459418785660b0c2318187140a0aaa394cc7f15021c9c18384628d43238c1b086a1150a3142350c6890d06306227dc7010e62216ca96872c88c70acc86b8c02862730cc3428c10830f23ac0c3883105790aae517861880a7014c63f89f50cca1c9c45983670ae61c245fc94090d0a1a34a4541e98e1a1c2c3d681e8833313ec27e8f95022e0fdc51940538cca31fc02982aa832b1c9c59f405380a60e9c63f89f50cca065456087cf03321ca456087011bb906662b98be2832b014c63f89f51502199439382b3032a1c2453b88a70c32302437d86ed27b223645fc86cb2a5106560ac8c770b0e186456587970329014e63f8a810cca1c9c0cc80530d420c4c59f84628d4329dc231c709158227d45fc431398ee1862029cc7f0cca014c155c70913ea1c9c82493c110f2119a029c1990c3231fc5408c7714ee066430c86ed0df62a04029834105664a4c6e0866518fe31dc30184630e120f6c2fc87270e024f049ec88d90162139c715818f10b626841558ccd0fb20c4c53840539502066430c83db0d42014c0868c7718fe19949e084cb27b11a8654081990c3208b637686fb068202c40a9822c833331fc4fa8a810cca0fd45659533249a27fc56086a102b20b5c0cc85590f9d27fe3cb89ff18fe2b2c5408727054527fe926953318fe2b2c1fa8a810cca229c35081590b0e0b5c0cc48a798fe2b2c1fa8a810cca1e5c4538a7727b5229e0ac8587032922461b28a708d4329dc384872d10b61ff44fa89ff17f109c61388c651d3104d637c81351ea102c637c86f3016118fe30c88eb030d0e6e27783fd112210141fe839a8c3f33ac479815926661f541fe861883bf1804962821703be22ec3aa88728a8f19bc649437f842e22ea1a4cefb04ea4362152c60111e613bc30e84110c321d0420285c285470674453819283bf1804a4c86a11176077c10b42338e760a6c3c5422f8b262b6210bc3090465077e39192c50a460a9415182170c7e08bc06681df0692151c30f413b9be2236c277857f06fe224409d419982b20664636804527ed324e08386148f2f4a743cb4c91a5f620c41a04c7782b2161c3ea4a1f86ca287a597c0010cdd151639285451a092ae61b28a72950331fc6eb4a4d95722932262d249098921be539886e86370c6c59e4a7394e62a043468b2e98cf16dc6784b4f8cca1f3a522c6830d12291255cc68b0d122a22539c6890d1629ca1d1ca11074a0e8c53d4a1f8aee31da4ffcab913fe470c50f4a779b2e) (q (ReplayFast.packedGroup 6 0x135426b8b63074e113434794670cce00340fb88ba80271c2c047800106ba004c11b85ff28862d1c61584e918d61ed22ffc5590afa12a40ac93770faa105e0fd8a3b032d08de1ae808f000219242e5859329ee0cd447e82371fde1f2486d40138e16023c009809d897e300a009c70b011e000450087050c92172c2ff8335241e19540d783ff013a519c94c8417013a4a642d883ff0eca004c99a812f278a067c4a945ff8bfe174c2cc823721b64dac781827b22cd1c2e04781cf14391a7e3468a2c8cab158c34684c1044906662c184a9033112fe25b9377033110be21791be87434bc43c3876a839f023c82483a10aee131c1b28663097e1a2c17781cf0d9912fe53c85bd09c50e86331808f097e219c32a8b5d15d20e84345873110860a743498cdc8cab023c25f86b1293a131c43386630d62304ca918d2e8bff2a0c1b18986897f12fc290c08f209112fe33186b1011e131c6018c132a460cd43458dff09b61f8434584be8993382469744bf8c92172c7028d2e866b281454141838e1a1c2c65b4123898e048c61b86551881048e26388a71a5d023e0c1808f028a25d2047c18302460cd40a28903011e49dc3db85ff06ba276c25f8b60811f048c0c18335028a240c0b48c4d18522c84489890f011e49dc61a408f8ada023a25fc8cf0ed62172047c5bf119e217472b888110121ebc26484bf126e4e343fe88250d3e356c2f18117011d060e2908903066a25943818b9712a2060c34587310cc60d7401f8b5692a3310c55786630d2a232e3458dc9053914860919277066a131c48187b70a421a2c4a8835d119629f23dbc56d0ac6266a290c7b7098e198c1ae82f3012614823dbca290f6d25465548aab156224662df8e5691c716fc42648cb80ce213244ec5fd1996184a426c5e11aa64df23dbc4c7113a195c3db884c913b22143db8b2b1e812216442884d867a1f9235bc3a70d6d117634a845c8ed722043d788250f550cd65b281238246149c48a8a53124205144fd89510cc61a2c63141358b7a2792091c8cb0e3e35240a2889d02461c7c0a2889d0b6604d43b5891511c61bd419a89e50b96491c504476b909a1bf418485110ed62462426c915120227ec2638161165a27942e584db0b7a471a09ac84d0269238e38f85050c32058494c86fd11c518c630581348247254448a890113f6131c490868b1546048c91084db13ca172c2de8e450fc9056e00b802d02b613dc31885cc92732a6c559868b18a1227638f8d49122a27d431e89fb12421a2c44e852714a6247441f9387040a24e248ecb1f06ba2472529c70312bd22764fd89010c7a27d44f2889d0b7a081c49089470cbe0bbc35e48e3866a128a44ec9e50b9616f46d68df88677302419d80190056227205acae5016a0cc42618b788e8b16d455e425f91c6097c13a8e888d5b0bbc3a240b58d5a02d459249e38e061c14599806b166e2cf41068b3891e723cc5f189e30fcd1ae61fd84030945141638f84050a0a0ff435c49df93be0da46154a4784c645b2061cc49186e290c6158be51ab61fec0618c40948b32ac6608c530d4233724ebc9d706d2307251fcab715d22b6c3508ad294670da46248c370406159c9f74a31956e0da44c34a098b7a115a4f9cc5506d227ca503c6a5140d20d63918834940f225c8b84a0586ba2ada500ce6d2901257e4af836306ba26f24f2c9e506c60d744e049bb86c60d744dd49ff86d2263a4f2cb1906d226523b4c7690ff5156e39a818d0ab51a866a883c91ab1156e17f86a118290f162ad83c493b730d41ae8b4893372ccc1ae8c1e92eb311c1ae8b5a92cb2cdc1ae8c228bff2cf41ae8c28878b17fc1e28d6692bf2c541b4899092b7251c1b4899892ab264c1b48b169203539c1b1835d1201251e4e283631639058671788b51b6a0d0c0648160927327244bb8a310cc6318a490c92106d20d744b94921a83e29c23c6c3a70f1924762bc856d1379245648a836906ba265a48acb1b06c6270a480c563137d18f631e836906ba258231ec96706c62822136c63d03030604604934f1c5d06061a1834104da0602479c70f0e22322a478c075108a4cf2356c0b51d3d0b4e35682d291c741fc1348e8685a728041698e948d5b09bc12f82751d4918a6356862891a70c2c66d48cb8b2a49ea460c6f710d522f68f494f4807f210c43d803e91671c7c37c86fd0d75229e1e8938690831574a75475790822552362c4c703291a0634086c48e331c6449b420d8eae0832442c6951bc521e6615887919411eae2df87ab271900fe34a803e8bff1c442df85ff27dd21e641f8a508eaf1d5c09b486f8982251242ec56d09ce16fc93f403f807e4c8a41bc96512ea257a1d1c3a30f9d20d6a1380f91c5d1f6e1278c5686070c0c2ed89c68f5b19949c685bf074e31744a3452b8b5604ac478852a8ca319441df410b89ee042a3cbc159106a181a35fc72309460d041a1824f0d7d14c6298878d848e31723b2c1a3263603ac2484631822a18c2394c8db0b561474127861c81d30dac0744631877e1b840658b02896f33ac47984b70b064b6496080090c0d03fe359803080730bfc01280bd144e00e2001c72305fe239428780ff284e0d0c31b863b0c621d640014701a5261b52363c36b184d1a8645a83448ca302dc0ab8d628c4f37941ba90ba8c131c8ca1383410ca2055ca06452982b6) (ReplayFast.packedGroup 6 0x12e644294970f6a12e22ffc695190e23cc42686c122dd133e25184ce813f17bc30180b10c1a054c0c7818d013e00c22f7c3fb0d72100c26745c586322d94337840513a200c42ef8b2902a61fbc0838849032d145e0c985170b4f0024951833e8ad315a44818c028ad324542b48135923a27ec2638467026a21322d2c915123a131c47184d68ad3119c4fd8915098e300c29384d71202238a085c4a30062008c3f7810a8a9b1be437986030951151e300861302b24cb425185cd18ae1a7431b87588693136c0298b45069114c6298909d147647dc54e86b300121152298c4db002614c41208a9d00a601141a4cb67069114c60188153032d14be300872302a61acc4498009168903fe309861b0dda090407f452d936e14ac43491e500e24c8c66a452b8d062b3c531806b022e3272290ca5d0d96295223dc5bd08f512360ed80310482123226ac4a3080e0e54267c03102a61acc604834281af0a5422b80d705d112a639284a3114600c2202c241080a2a72207cb0d085210d48c843ff968a0672039c4a30f1601cc01843958c0a08e430c43198df2492420742e18d4a172c22b92ab066216ec19e86911815029e05394a50aca1ad427142d78d061ed20fdc1fb1a310b464338d2f05a236341e888fc85a3191443c8cac853f0b8416b41fba4da37920fbc72511a5060e1fb94ea823716fc04e40e78b7e01be263884c8027004c037872701ce046c2c38159095231dc02984c9165a07ec0c1861900020b4208dc06f0e4e046c000806f03ee27d426a89f90d1a4f6433285690f9d07de037811b03ee03a49ec85690026134c07386651c56242c1d688590b724cec9e0411b80de13540c3868b27b21c34332856927622184395811b13f2130c17786cc823701bc0738013053e18949ec93c109ce061c332811b01d21c8c18c433586d6432218cc72727b215a426a81870d161c349ed8bf907ea0e5454e84f11292091214fc9f500de061c9ec856909aa1a2c5a741998b56163445c840f07fa144208dc70d0ad24ec442c880710c21ddc332840d27521a54297878d0c59039e5fb806f80de004c0738df72a46300c19a80010b0e0564254926b143a181c6f5819710ce4a5c345804109d2043408d859d0e8e1e1428083f50c31039e0378013099e38d40009523066a4fa450e868b01ce14ac0d78867252e1d1c3c28a8a81cf004c2678e3500de039c94b8867066a000450e868b18264fa4a9185af033218042ae829f097a37aca268be71a5d0a7e00984cf1c6a4fa403780e7252e15740008867066a287434595231bd6139c2e0944d24020fd429640e78b5e04ac1ff80e683330cd450e868b27d21c4460995230cde0c643f68867252e15740cc84bd053d066619a8a1d0d16304ca91819907ea51346f544cf9806248438f8733028a194c33489fb08ce133c26b84ed8b822792044c089137627fa26bc95506c60d744df44cf8d2a1a2c9be887f0e560a7222dc8d9035e2b44229835d16a902264dd8b1280df27d400984d71c6a0cd45d3806f0112161c25493771826287422d84c9a6ee056454e8e5d08061ae462b824f0c76154a044c06f03ee01bc00984d71c6a2e9c19a89f518262874044845b835e023434586010986116c96d8d310e9231d471482350ca6169a22dcf711bfe3874a0e949e8113004c26b8e35066a28743458c1327d201bc30089f50b5a132454e8613046a4a643b2865308b612f426786cd10861e9c65482b7252e02245f58bba88b7116c40d44c987ea0ffc420929683332a743b2881a80df004c26b806f0e4a161c0ac81990162105a168c8a1032d060e0ac854680df004c26b8e3527d22e9c19a818305a212f426981af0d1a132494b83f7151601bc31144c989a216ac2c687950be2055c2ea42d1a7d20cd44fa82d1075a06bc94b868d09ce0fdc2ae8dc685a34fa43c48ba70cc2242c2ac858d0b724a5c168874d0d1e1b52168c4e710f621f43fe87af09fa253c8e841838f122e9c19a89f5182628743458183097a0b440d792db011a34c43988843112e1b22168c335143a1a2c60993e913ea19bc3f68867252e0a7e2ae82d129d213220c1cc13030606bc50e866f09862a9a0c1c335143a1a2c9f4878913ea0a7c33785590b1a219c94b82d10305135e4fa8c0312421c7c3998ac9028a194c334895f13f61a2c65488430d5a119e4a3835d12b50e8e5798a6d0e9232121d0c7d70ce5042e185810a873715fc33584ef0a9a17bc1cd42678afe099a1b2ca510e9231820c1cb6916462d8c0c1952329d232a401f431982d6351466588ec846f16ac30e416d8cae05b20e7c28323e5060e541868b16d1023e34b86870fcd004e04781cf0026199411b83a108ce00040c184bf0bfe0d940358a7b0d0e0e8a0c1c013046e287c0e783a103ee0c640fb81830cca1cb442c880706ca2d0c9788b4c88cf0d9499b43a186ca2d6a11bc2370742004c332808f0e12300c00089f511b212fc9e084670d0e13561b588908743004c2bb8665046e07dc384872d10c221643bb91e5100e4f64074938d081a16fc1d385310b4908de0e78013030f0dac0c34013802614820fbc72328ce199c9bb88e100a2171204ec711289e0924a184013811e1c2c000801315062d5450b85bd013a219ca838b230ebe1a1c46c409d813a2d542de8001142e2d2c2b184ed0e222c8c10383a1166a))))) (q (q (q (ReplayFast.packedGroup 6 0xd40a2807301da0364049818709ce412442e88cf10121ebc43188810ffa209494287ab11fa13f2039c035028a300c009809d26ee519c300823904820ff418c85df00e5027601a81450126412400980d7005608e491e88710139035e01a8145209203642df809301da300c00980d7167606bca37882123ca513c46c40d9a7b24fa206bc013063200d40a280ed180641243c480d713a21fb42ef81af0982050c12080310946133c0a986ed0c26142c28b809f01b1050e0498c03192602740a9887081af00d40a2809301da194c06b40d99806054c19f86b70295027602993e90b7e027446c40d791b2036434b809d0ec64fa201ac0350612004c0ed80d70286300c3ed866e82871c9418481db047219a447594cd068a0d0414d829702ba0efa06bc013006a0c2411c802b01ae1c8c12782171c5e0d141a0829b052e055c1df40d7806a004c0ed866f0e3e1cd4009803503b619bc1ca86050032035ca998b650a0a245492382e109ad035e009803503b60c2411c86050056006491e81430cde1c7c06b40e9a64201aa06bc595168a15c406b8a74806b00d43918569002603a40ac81df296e412400384db03ee06bc0d982259596065a0fbc4b70549001e0ac860107f24cb40cb855315aa28ec2a381f7000e24ca0efc0e90ad216240ef81af209203cc263858310ce15640ac80350c021c8c0098225153a184c120825f09ea08c212fc54b0062128c08a81f70fa214a2112c68910ce089472e8cff0482101c118c41127e2342449785b904fd08961fa86530c22014c8f082d083bf00d4300801301d215a42c480f32092042c2a384f508220fcc226814b101e2362085c60100264cb42c481590e460fec35c854b021600c435f81150d3a177407d8191124a052c37087bc836738440c3d3c1252d052e19a8dea81ff0fec018815323ee065a074c0e9006a1c8c0a594b701da41243008569036606bc26d8531003603fc3298e5d0c262384004843281ff03cc34484c7030e03fc1fb9300836700d4391814b296e03b407486010ad2004c0d98e5d0c2623845768009091a054c44941b3a09203cc26388670ca6236434186931bc6478449e93d8830f4f6c9f48945252d052e07480351206164a091c6ab271d03a601a86010e4615a4009831924922d9482480f3098e03a459d81af09b61a240768e431c8223fc3c593f1125e0d8409140eda092287c2b193e881d3004c01a86010ad20c6492480ed0c26194c2ac8b65209203cc26380e9035e1a2407f91e101b2138a07fc0f3098e27a49f485bf044a1af43828dd881db18041fe850d00e503a65b29049102a036446c85e10d061a4c34040d18c26180c07f409381d23ee462740358ad2004c2e280350e4a056486b80b10dfa1bdc1858307147624bc04990490cde219c0798c930c26065c26382410bde156425481af07c21a2468485b90fc9024e0ac8589032d00d600985690b8a024ca7b859301e619bc44e80ed01a200d454e40d190e64a7429f80d081e7061c50e40ed8f72140c5f780d91991001600281a7083a025e079905f01e6372c7d940938e3e1cd404b80130ad217140498c66813f3704604838a812f15a438f814b0026171404b80b10c3209042678ad50326169c98d40978ad2052c009809309b6063c04f80ed012e4ffc05d81958832254a04bc0130ad2024c0a5809f02a61c7c30c86fb0b3a324404b888681db370412a80b9110d027e4418569031a063c00985c5012616dc2b88195146e112404f80ec832b349c3a1414b81261c7c00985690b8a2b2c0a587370c220ffa0a5c0130ad21714049924d0e3e052c39d83070ba22194475804b008a0d1497582c1028e06cc0ca414b802615a42e280931596052c0c982dd10e506565658241051a28dc12f835d0792282c508900b1419052e4418569031e24bc2ac80130b8a024c9268acb07ea136c38f857102960f8c35281df032a28bc05c8255046202d20cac1950519077e51b8a4b03be0d74178419586722bac02b85d08297004c2b485c50126136c38f84d50482012c57580b4812749ec0499030813f0d7450685bb141d024e2b4871f0bde004c2e2809f265a18642678ad50126064c004931b068a0cfc18392a2812715a438f80130b8a027c99684cf15aa00b42f786190ab2051c0ab818f01261cec183945f07d6393c2728465071a0e441d3833b0572122c25e814b0f8614820a5c14b032a276a0a5c28d08f61d444268a568127063c56a85590ae2024c14a88f908ae0b9c0df847b01d9024e38f888315aa186416b896501260bdc19b8339029635142a492cb0f8628dc07690928297259438186a5046a12e44a9816b02960ae42968071264222ba049c6a5265a00b456a83eb0dfe324427287430126121c15f4093881e024c19880ed0a561ed216bc88302ae051c30c865305ca0cdc17b8ad5046a12e416b8d450a924b2c3e1861c89730cc48498c35146e2c8417d8c2885af24bc16b84b904990b5e35282d68973424c1ae809285cb4cb4016892f15aa194c38f83eb0dfe13943a1862d06820e9c1df8c07057e0b94243862509720cf420744b993c61a5438785ff09723774805868314b118b6329825518124a4c05c80cd09c20b5c312c331081f103ca4842d78c3a12e419e909318962c7416b8c248973278c25c85fe8c3b28dc23d9092897312e43418803159d) (ReplayFast.packedGroup 6 0x45437085cc813b001c0118e350112004c06c809d26ee199c11c8241137206640d7818715161fec46c88111732052a04ec007004638d406c808901e6026c0c384e70aba1804009809d1cba184c12080d1035e33fc203838727e224ba068c007004638d430080130c260fd4388872315da1ae4246815302960d0c2e0925d074e1da204ec007004638d406c808901e6026c0c384e70aba194c04e81af07ee0e1c9ed91e0813b027400380890e760c1c8f78d7e813b001c0118e3501b20224079809b030e139c2ae8601002624bc1c381af265a03442978a3b033a068c2aa80eb2436027490e40d1800e008c71a80f30112036404d81870aba139c4978387035e16b4068864f0eca052c39185c123da1bdc22b86cb0bd62f0a068c007004638d406c809b030e15741fa88d902961a0ca2640cd8c0218441fd86b90d7e170c95189c7245615541a88030813b180439186110d720c0c07f409b800e008c3008723002649240cc802f04720c24127821704660d042898c068113001c01180890b0e056463b813b082d022600380231c6a024c32f809b000e008c71a80d90112061c2ae80930e2a103404e80cd035e0fdc7d58cbf0281033638a81870aba242c2dc894f101a1ddca1888d8813b15742d681af02960fdc45f409b800e008c71a8089030e024c06c801301e619bc05a83f50cae003e2ae800e8113001c0118e35002616ac2c6805f075a17c4268879503fa175202fc66f080a076c255402380be008c3348c028047001c0118df71805008e011805fa062300a011cc03000e05140118cf50d4a135c23389fb081a1a54142402389ae001c564895f09ce119c20687150c7a294c0a289fb027e1c7c39a85590ca6004c34a800f07ea0fdc1ca80890b5a33c44978023046a183402f809b074e38b46048ddd0d761a0c17b82fb00d5026e156834280bf135c0a384ed1945008e30c85f90df602c42fe86a505d6324433f913720ea3f941c08110801f1a542068715238620043b68777088e09a41484007813a001c000809b00be004c01180cd02b2041c003809d0c2a090428e800903b649ac39282a3001e1774208851f27e9026e009802300be03340ac81070c26076c003809d0e4a17bc0d7926b01d2061a011c0d10cce035c04e8013000e017c066926b030e026c076400f894600c462b802309ee003c004930481370e5430081590e4a23742a38e930822026a06bc0d100be001c066926b013a004c308818701ae03b60d780e9a092237c0a540d7814216d41fd8403069607640ee86bf071213ea068c007013a2cba066cc03013b017c392873300be49dc334805f0a4e051409a8914813713d415886a70aad017e02f86010026033430983f51cba09040ed809b01b24124391809d000e03b4470800901a206bc06b84c510de061a06bce5d0c02184c39188e10012164c4e8850d11321afa068c7ed0b26115407f40cd8136412402f809d000e004c33380cd01a206bc26d80d7030e164c70840d7872a16cc095835681a3004c02f809b0cce033482480f3098e03b406c800723a61134561814a819b026c824805f0cce03cc26380ed013a004c0038611168a033426d8451069221ac2c940cd8c222d1430080a10e9e0fec20186db0b26170c44a84f88137240c02fc09d0026001c02f81db016a026c066809301b222742068001209206bc26080f309b6195c8da40cd8b6a34dc2f740b583b6034430d861318120904116409ba062017e0038b2f0e3e017c39a407384320b3c415405f8026001c04e871f00be02d41ca8c090d6601cc0d18191057e04240ea40738e3e02740098395000e3024359809b01ae03a415c80cd03a2004c1ca809d00e6001a066c6f7066e03343a14073828a136c38f8c09068a01cc3a0854312a503a638f839518120afc41883070712373c1a240d78142247c902409b8c3202c42ce818f0b9d017e0098007013a163c05a860b0c221c7c02f82c3057a54cc04d84cf07ca517c41840cd83a6064a05ac007165e027400980070e3e02d41ca863f0482133c39a802d0c7e52340a2871f02d206f42ac80cd067e0d049758147031e0634464938116a215c415c80d702d61a9403880e900d60d741268c3326e22b9c65140d78d4a136c40d89090596035a066c63f072a05140de8dc104aa4a4c0048e1f0192033416285d509b62b5c20c80d79036103c5e9806112123a4419e81e704161e743a5827b1986102c77c40b58e3e0274009861111d62d141a086b924f6051426d88eb0ae202d204ecc030e3e352448a8c03028a27ec38f84d708ce027439b85590b7e1d74440878f25da02240ba8594813b119c601814513f61c7c26b8013000e10342d286312492491c04e8ccb0c220ff420d88eb09461aea04ec3950e3e16cc1ab88c1030101ce0c680359192075a015caed04521232003c013006a0514601807302b200ac9bb94670cce08e412081f70a3a00243dd802b00e600d40a28c0300264ddc11c94670216001a015c035028a300c03981590e4a02c400984bf00560e5430c90d704820c2c18392d70546155400492a3258100ae01a814500e6300c25f815900260274015823911422d140c9409d8e4a435c2f7830715960a8c0d1887301724a8c1618db5258101ce01a814501b241240768073030e027439194670cce18041fa85bf0e221c644ae8faa813b)) (q (ReplayFast.packedGroup 6 0x18dc1df92ab04f212941e381eb1abe168204dc9310afe04e2044c0070026008c01586f50e4a0bfc1908851009a1cec0338d4900ae02242be87dc8113001c009802300561bd439282ff06422144026873b00ce08ec6a4805f00ae1d041bd81251262215c113867128ce0b9c1de8c1307a224e43e7406799e61274128824f0dc2317c2088d088057008c00980070c02145442840238026001c22c800700be004c93e802305fe1c9439d846910a2013402b802b028a08ec3a0815b0002239449881390afe019c036c37704c60ef2033c8b50e024a4c682827910160a4a02bd2ef00121d541a0402b8d4a0df41de92ab00560f44173402b8e76413434a93108047001c0098851095e08ec2a685148027001c011801300be519c333802b274a06c436c87e9124d00ae011800705fe004ca338d7f0a120c82009c013000e017c011872300564a0402b8d4910a201b400483bd18261994033827280db1cec39182ff284e0d0403692a32926247a033c851026218dc0048759077a30f4609818d013a115202bc023000e0bfc01580131afe019c62f813100ae2bb467f40678c020bfc11d9239138d015e00380230e46004c015811d05fe35fc6a4812d2502017c3008c5f19620fac1f3864300ae51c4304405790a208d432982ff1afe04c40969281021a017c12886370a4600243df867100ae19440338709013a268449c8bf880cf19c4609949d00ce1f144f74067934224ec6154057a50219c4098810d0ab206342c9829f24ae4aec9148ac10f9e304c033402b8046001c009805f26f2240c015805704e60ef43328c1280af008c3918601000e0bfc0098835049e00ac428804d01124de46bf91f707d6142433a402b8112001c01182ff002620d4127890326f218dc01586f50e82115402b87b10dba1442015c00705fe008c00988350ca60224127890326f2017c3918d7f09ca03c43d8802b28e20fbc33f83a702f602c446289f31826027a015c7b126f2043402f809b036e05ec462802a81630dac43b89bf0b82270204fc9eb0741026e3d8810d00be268449c802b80561c243e7876714c900ae1c9802a8113001c01182ff002620d4127890326f2017c2ac859706f61004498850709024fc490483bd0ca6304c38480b48047001c17f80232502214493e812102c21c7c0008089000e008c940821a8113001c011928110a20bfc93e812102c21c7c000800700464a0442882ff24fa04840b0871f00be031a033ca4f006e24ec5288ad306ca31f4698402b9276277a011c00700be02c4009810d00ce008c3328709013a00ac396885b0ffa189a015c9fd06d622c43e7402380ce001c02f80230162507411a802b013e026404d844b01122b4c17680c28137001c02f802b0162019c01182350026507411d82ff29760a8404d8092818731845288ad3128631f469d8748813f19bc6098a070d4a225c70686630745019e003805f004602c4a0e8013047600ac17f813103021bac061837f1a9604c4332936b05fe174c2cc8067013e1e7c1d381b710ee05ec4f040678b960c6c33881b906da22a4346806706d62aba061c23b05fe04c40c086eb00be352c06140c78cde304c4f98663140d030e01b8131018d02d61b788c5106e2fe2058c013000e008c121823b0056017c06680b1016a047462f8b0b07f619bc3718007004608ec009805f0056033405887090cca043417f94f70e5a216c42c87fd23ca030c04f862706d6308c60f824d0f59030e33881c70c4e1b1c343836b155102d6332810d05fe143c3d8859726d638ac42d87fd06d605ec4de8375137d02c6003802b0026008c11d8243019a043402f82ff0162047462f8b0b07f619bc15089dd0dc600dc51f94f70186291405a86870a7502c608682ff04da143c2cb936b0dd647b405840cd85fe04c42d88d370301031e51885d30b32275c34680c706d227b44f3897118de1952063c9cb040636a451940b5994e32846478a5117e61c3c3b940b193be05ec4f689e70d42272a04ec36b1b2d0226381809d0aba296c0448ada813b1574634409b8ce2026c38187470f0a027417680b114b62a2c52440b18e061ba410a82b70e7e1e6c3a48c6917da031c1d581c507a5027660e8a8b186d026e56d8183158902666a28d9d0da9024e6158a5118c22b4c63e82ed1a621d22044c2ed0e91017e11f88508057001c009871f00560bfc136855b10a100ae38f82ff0c6649f40c0823b10a1008e4288006802749f4003400f8dda02c2003c013000e008c04485af001e161c0ac8c770c0e1e5c3ca81a3016e17d490d81d9057e0b6c04c8544801f001c0118e350026022400080f301b21c44007809b030e157401581af15161a241fb88010f0a1dd44318abb2762116a015c6010e4616bc050822909e20764015873b060e35fc3bd894927ce474a015c5af01420764278802b1c6a000402f864f0eca2374982925711921e5202fc6db0199003e00380231c6a004c044800101e6024c337805f0cae02d40c383f5001d022604e80890026001c01180d101da199c0118007013a161c0098e35011203440ac80ed01ae061c32981af029603cc07491e10ae60d9c086819681db05642c386010e52089430940e989861a2400380231c6a194c06b88671bc61a4c46c40d7846e0c2412d40d182b2161c30087231c6a099c99684c90472065c56a85510a96) (q (ReplayFast.packedGroup 6 0x3ae09289a0806304940189149003243bc16a832b24e204341b9831115b204e43bf89a12122407c0f28173076a268c3e69269262a1e945bf814f09960dc2018d27106e60c440928019006204ec07d8ad90272098c3bf80eb210a28d4804911511ea05cc46a88d10f9a211c3d2849b09321d8c1b840fb8032049407d413b878e03ee13190f88063098c9389239009a049496f83730622006487c83c7059603ec018827d223d03ee39380fb024a006487c8a35201207bc56c83b525de1f340b487a506e103ee0fa8d1b103d00c69388125003200c45c68ad90efe28d2018c1ab24e248e40928bf50446013496f810d0ca602149348301273204ec28d816901f600c41ea8235050600644c18e2b047e216c43094930c221ff47ae910509fa01e401e86e50dce13ac10f93a121f228d480488d103de053209dc125003235ec5da8a35171a132c5bf4125803233641dd812524724c6c56c413984fa09ac877412599b2022c0928d1b0aaa01d400b80411bde065a09ad12104c645aa092cad900331ecc00c8df502462fd4092813904de04d40048a411db504d66fa813521a904e63d98df502462fd47659149001204d663f9368824b1ecc00c8df502462fd413d8a412291006600c827b04ea04948684019826a52e412b8259003202e42aa41359d9609bc74e8125a9724b9a091c3bb255e48e208ac003022a308a090c453235902762fd8697013904561a98ba2813b1a1c14482fd0139044600192e6821727c4655811314d502460e0809082130c7496b41079a6e1cca07ac0031305002e2ae894e800f1bcc99680a10fde1cec0038615119a184c11a823f07ea03d40be848503461b641de845104e61b0c213843d083611543fc87bd192e2ffc52f800b16a503d607a8555017206a415f40f584e60324226847d08c2109c22840c9923e0032003c7410e76028423582a9000e4bec06482390c220ae44188e21091e124469c844d248a4c74230932907be23e41de828f2556129401e80f5142903260038b4505d21cec97d837704ba0ef2003c2bd057e028415480070e821844244924503461932003d2cb263a003447c837d077a0b9c22792b103c2038495587590cee128400383768143028432d8d01240a1d141db80c9054e387a027c23f10661fd4027861a808f00043258047145e008a076c0ed189d03fe18b874281e71a0c38985bd1ad103c634681ca81db000c5e640e98d0635a206cc00313520d4c4df40d781b61fca068ca2b086d033631b82e31b69031e0e19402817716fc3ef893681230f64238862f0f420242036c221042500be00d80bb0e7600bc03682571ce209e4008937f26d101b600d806d01771cec0d18555017603ac95a84b2818700a40d6869c817f1c0c1e240b5a1ca09a476040b18d160a7204fc23f18fd02761d785a281371a14a0540898112285a04bc241047200c2045c0031be902261a68a22810f021c30c929d0da9021e98e86d4810b000c563408380ea491c05b801702bd01f6667824b177d01ce001801080e30e9446540678cc643ea02fc6351b39016e02d897705e60bb44c2405b85de0bb44e4401380260ea461a40578c561b5201cc56b088100ae6bb8d450be900969bc81bb00ea344419180b710a5008e689823f1a41004e1798a9e801f222c04b8429034d001e02c80728007000c04380bd017e001c39d83bf0019001e001800f000e004c5138cf28027000c00382ff0046004c6388d7e8027001c0018015016615540d5800f2502004c71a8e19018202fc05e8e390d5e00946f6834f06d6021c042807112b1009606080bd016602fc71c80150aaa1882011c0070006003c0098e351c32289c94081ab0c7204c4258858d0b560d3c28c861106d60074040808511f622dc1d582ae8027001c17f8013000635fc39180c1078631c40038003002a02cc2aa8e19001e4a040d582ff018218e409884b1033a13741a7888d17a5004e00180c1017a001c513800f25020bfc05f80b31c720d0438f80c1017e02f40598e39002a1554009838f045d004e70c81ab0102020c09884b1051a0d3c1b588aa800f003c003800324ee004a003c003000e051400940078006030405f80290026104c0918003016600542aa80851bc2001a009c61f0115003e0018029001e015c0408015004e02f40098023144e0bfc39180390abe18046bf81ab053e14dc012802b0b5e149202bc003001e004c17f87230072157c56e402b8afa2682012c88f06de245a011c90300270bfc00180c1017e02f405980251c72289c1a3400f8006083c38f8d490006083c0a280c1017e02f405980150d5238e4977846713f6003c6fb891509c2131c009869111360d8c0354013a23609a4780400f8006083c05980c1017a02fc71c8e3b117a22cc007945f077d001e05980c1017e02f471c8015004e09141694003800e0bfc0098725004600ac37a873b0e820c8442880671a9208ec044809b0006519c3338001137246e2001c007002600ac3a086f50e4a0bfc379832100461cec03388510476022404d804d1a92017c02b83bd18261994139800314de10443e5805b144a0d0202dc00705fe004c392802b10a21bd43798321009a008c39d806700ae1d0411d80890136352402f83bd182619941398003024229bc20887cb252a4eac30882b125fa106c02d846906fa0b1c03e832704a2) (ReplayFast.packedGroup 6 0xc7415083bb26d20534018402995960672013c00f0be201242d58833003a180c300860f0dae19d200ec00f0092007401380290c2a186c37986fb0dda011448688648053009c02186d909b21552013c667004e19e498d402780521b3c909808700821bec19180268053003c00e85f503220c94013c66d0115007600e866711e1007600780490ec2185430d8603008a06142f98406802b371c049400f920e003c0248015016e011c045400f801e009a00ac01d0cda005422f85eb0db1005600e866d001e005427f86d2804f12ec95e86d4803b01cc0078085003a005436c81fd0bd61e5200ec0032a060124329866702ae03b200ad2bd0db1003e0248015003a009c49185c7005200041ed85c90daa19e406993ed001e4c6c43980750aaa014c30c858718ee07a402086fb0bee06d4a03936906463714044400f80521b5400a80270b8e1abc17182d30b8e012400a801d004e00a436a93ed12461b6400083db0b921844335808115464a6496b81b5082a01840078909103601cc1e58a428103183430886af05c6185c8ff93ed01a605745fa801126d2242429c80d08053012430b85c709b217a401486cf02b24862014c0290de64862014c4d90092005400e8923000202a430b86152636032490c40278b92199ca09846f0d461b4a00ec01d09b2504c33c401d9246171c2e480010092033c44380ff05be17a436a4015817a248c00a8e19011500560248617017a248c0008015016615540ad801d06f24aac0b0401d810200a400a80270cce4ddca3380fb003a09142038bd5002102f606080bd0ba9058690c86d482af055c046415d8a2a17520adc68f00921b542f4861715c613443a181598da619b436a86f3001a000404381ff123e03fc96d41258d2e01aa07fc0ff08ea221a024c4d32876000448584d30b5a01249bb87430de6001c30c84830249012626985ad0e86001c02486d8803b007445b88ab12b2246c189893e82af52ec1a9824b18a62b440b8415390be48541f68618829f0d4c046414d829a110c2169180829b10ac76e40a39dea127c777404989a6184433384910092028a0a5c7330115049699e8444811b000c0a589b5160e053454c808d0e760c0491c927124d24e6411a810d1756288c3818b8d05da1d245ce8bbf23da2f1ca8c820703f50236001814d15322dec1cb808d06420c7c098823517561c0c5e88687051204945c6408d85ee000c5bd814d15322e349b483bb011a12c40a78baa811b000c0a68a9905da2e740a98bab004217645118235283a023469a874882a7000c0a68a9905ee053e381878317a105360fc84b51f7e08fc91c8325257254cc231414b82d2021209cd323049204da083c05d0012041c1a989c2820f0d6402ec009000604e402e80f186d22e12062c00306d22dfa02ec00300ba031457685b501e2052c0a640f1954229ba062c139018a000c1b48b7c818b04e4062820901e2000c0a640f180ba008408340c580ba021409c80c501e20d7c083800306aa008457d40f1810a00240018b8106aa2a52062c05d0272159c2df85e310461ff40018a8b06d22dfc010814c80bb04e41b4808501e20d5402e813900062df450d8b81040a2bbc2b385bf0e22130441188250f521ebc0898af5018a2a1c346884f0c461b7c62c8db08227000c57040f180ba04e4001814b16fa2dfc50d87030226081407880c5029b2b8457a40f1943614f40788a8682970da409c405d810a01740a58084827302140018107027226940a5c855119904e600181070e72156400489ad06aa26a42df84c128de02ec41091e51362000c349944f1366498c4d74107810a017654a80098006052c0a68009136a461c39c87530e661c6c4d48559134e1bb438389af081a2f847d585c1135500260a58139029a00244b887330dda184c1fa871b12de461c4b5840d0e0e1d4c4b487390ab225b47d540098296002404291870ea61ccc38d810713a6273c4e6870309ce053c4bc83a513aa36e4194805c829f053c0424107810a16b40834009810a00240a7c7330dda1bac38d8739230e052c062861526d61d0c44e85ed0bce10bc1a68c88801305340a58009130e461c39c87530e661c6c4be855912f61c1c4c0840d07ee3eac2e0897e80130e9400482350d1a052c1a68085230e1ce43a9873301b2156418a818313210026046846b001204e40a78d31283a36ea0a7c27d04f6350c4528d1c8013023423581390e9209f413d8263029e0024452941d1d4100267ab80091cc9053e6cc81bb1ebd053639380848297052c8c38084829704e404287390ea61ccc38d855906b2000c1b48b8116fe286c5c38e0b081a1fec40382d91705051632f8b8682872bec2e08afc827302145e48732826b04e409a813a827f469c6cc413b800604ea09cc003027204ee186899e827316b43368106826b19b439987390dda1c744668594824b0bb48f940fb8cce519c064929d0db103ae2068a5a81cb049400c80fa81c708fc15e403180322b64075812500321dfc51a88d511a200c45b58041021a0c4409c8a21242603ec1d883b301c643bc88a9085201203940b989a302622dfc09d8495092e126c88981352215038e09c8a2111aa2344086831104c6424480f916102e6038c4d1813116fe04ec24a84970936457c8ac813587d204d209dc1731aea1e8c26587c106e103ee87c82632291)))) (q (q (ReplayFast.packedGroup 6 0x2f74001835316e90046570836906b22bd2007cc03001b0034293800f097a003400a899d098e265c2d5858b0bed003e4c9800d002a2674007937f132e2664a7388e2801b300c008801d131e0054006899c803b300c00e89911326139c7cc937f1326266400a899d0e2201ac09c81370bf620bc3ec80030652262200ec13b003a37dc58f401d827601ac00e85b5014225cc678898b05120e5c00a899d0d261a0c4c88f9905160fd46ef938b2611007600a899d00d61a0c09d8f9912c200744cb883f1319007600a899d00d61a4c2d68585230e19a43528e510e85005600a8c03001219b454a4015826a263c00a801f003a539a00fc4c117ee267c336835513264dfc05d81251331007600e9385133d00762bb80158012265a008d37f1331003e2c5800f002252e44cc401193261c4444480110556431c59684f3012e32244b9868b08b900464c98711131e1a24644845c801f222438e84ef0b0219ac8c388db131e0ff430586530cd2054434489991316191c387845d075e16e41cd8988801b130c344870f08ba00346fb8c88801b265c2de8994801301cc00880090cce19b4007804901da000400a8a6b14922944530800d07ee026c41c883d0ffe1df40134015801219b400080110092199c07680150812194c00e800f0052000c01e8cd3195610341fb87031982007c1cf802307b6347c3b8925d0ab210b42a793a11059008e004866d000201243298667002203b40148003007a0e7c00f8cab0e060fdc66984e900464e2200fc01f001219b400880490ca6199c0768029000600f465583f719a613a45e8873d297611cc01185010ff620148f287910392167c9088c52803f002433680490ca6199c00880ed0052000c01e801517a2092c65583f719a613a4000801d003e52ec01185010ff620442d481a1181a30141a6806a8047002433680490ca6199c00880ed0052000c01e8015081a33046558001001e043408581170b0e01ac2fa8023047e231c161401f8e060fdc274804124ba007c3be839f0e8d010640087fb0eea204423c84770b52070425e842900ae3a2201ec685007a326421d8baa807b0fdc342804100fa2efc0b8803d15a1010634286970bf6114c04d867b0082031c41e404188a61dc46c9809a80530024336866701da194c0248c8300520c4460e808d007b1a5c56f8249276d00a60088049001219b4630870318e613a433380ed19061a5c2fd870f0ca62cc40018b9d04960be453340278d0a2b3492e84bd0ab217d200fc425083e11da00ac015003e00243338d3d002219b400e80490daa2b8c6a2815310be1834016801b09ea000405280c924ae02140ce819b021223da00fc0090cda003c367805f0bea161c04240158012003c024801509260f7402586cf10da342c24a91b2802b00243338011003a012400a86cf003e254c33380cd05664a4a00fc6112a664a4c13840158daa00243368667003e00540b480110ca6003c02485d7097a5104013802922aa456c8478045007a370413490e8807b01fc8ae915b00aa339489480d70cee06f46418cd31956167c1fb814120b200f4835402984f6009e00e80090052510425e801f002a05a420d80110cce19b4329800f0092175c7478ef51df23bbc7628045059a010433b8ebf1b8209c492b8026808301fc77a8c8312ae334c65587f30b3e0fdc0a081bd1d0a416401eccb5274215642a74029809e3a3c0708ec4803f0024007801f005200f4367804b0082013e06e80db211d012e025849f094e46ba025d1ab09424702020c049003a106c0298029007a012c004801f00aa00540b48667001e175c0278041215e44348ad88b522fe07941e5865d0f3a0842027c269003d012e03c807f00f63e04837821d122101160f381ed03e607c482d90991ff604046628cf7274101062eb8049001e00540b480530012184400f8029007a1b3c020866702220154883908321d2444403f81e7059a2db406b879d037a084448882ed11de3d6a020c055231646448a790a1232a03840f382cd16da1e741e88210807b007c004804900a6184436a80cd007a453c1329100807b00f421a826522ad00f621a910880530124a1f401f809250fc007801d01463bbc004804900a618447708ef51d1e1ac42eb8ec501c200a477886d508da03342668eab0fee0164164801e80530124029801d1dde3a3c07080270836495a013c01d1d1e003c77a80090c223b8400a80490bea17c426c85af27fe398c01e809112523a1200ac0090cda0212008c0090cda003c2d585f10b1a0212006ca6b14c2114c52440098012000c013858d009216442c3800d0dda18543098029002227741fa82350ab20004045804f006e52ec0558014801b010402480270b1a34a4022800d00ed011602086130092009c2c68029080e34a430a8cff0b0e164400e808b009e000405580c90dfe1f4c2b74041804e1bcc02486fb0b1a010443286010b0e17f402240478622022a022c027003a495c0c54041804e1644020861b0486022a020c6f319ea009c2c886010092014402980ed0096180c2c6909d0b0e17f41f88605003a064c9d0889f015e29ac5308a4901d6197c0904027804e003c00d85f10b56007402480410c3642740ce4041804e007440b402998f61852013c73900e6012400785f10b5600742d78833004e184c014804f080e0f84a998003033a) (q (ReplayFast.packedGroup 6 0x469c2b8805e8083011c020800300ce0174336809280df000c06c83691701019e01f80470082000c0338bc524c619b43999425234e48bc054805e80cf011c9bf8003008201bc5c58067007e011c05e8ba911be2e6c25a8a97073a1c0c2de8bcb0e1e023c5e7406f807e16f4023800324c619b439991a7245e017a033c04700fe01040018023160a000c9318b010e1e0044006866d284a1ce40a58afb0ab2163c37685bf081a01dc57c4047808e01cc04640418082198c0018047011602341b5809f0e122e1454384c70aee1a2c177810e8083000c03f804100ce163c05e94b900462c04043852715f5019e001805d017219a403383690af22e1c640806e80cf02e402e86690082000c4d780870a4e0362020c0030082017405c8669098e019c04489af01622132044c041000602e403384c700ba19a41b48b871902213203dc0030111019e03d80ba8083000c020855900ce15b42ae8d1b175d019e0208559000604542b18d1b173d010635880c100fe198c00180b309b6019c08a8b7f171e131c02082f30d12212c35e878f0b7e17945cf83cf0b12390469740678d6201fc33180b309b6000c0338b9516fa131c179809507ea3efc5268a89073a37fa04ac003012a25145c840678d6201fc33180b309b6000c261868907ee025406282f3017e019c5d7913f108503165c28945170102560018589284a00c404a9198818301fc331800315ea008c57c84c70ada02cc57b80bf80821a24421884b079a32a205ece170262353205dc56d134d02e600180f1135902ce00180b30962163c2c0802315f652e40438b00816749dc9bf800301662bec5cf8bb1096a1c0c34a8b81034a2a32059c003016604540438ba4816702cc0018b01178212d426388cf170e2a4c42591dc81671c0c00180b3004612d434a8b85034a2a42059c4c7123101fe03f8046816316f401f407f8016000c1a6835d022601fca128b8101622e2c9318b87028a046c5c440b197021c442df8663098e03a45c4407f80060d341ae81130cda19a45c58b87010e49dc5c0400b86ba000c1a68311004637dc5c0803f0b82044c64a871b170e1bbc2c887390cda2e2c9be887d10fe1ebc395800b02da01fc8638b7c815f196410640ab898e03cc03540a98b7a17045d7405f80be09ac057405fa24609f487840598e760c0491c8b1104461a7201fc00300be2e0c1ae8afd06d6016405d80b9007e1c6c93194b90cd2447464a8e17177a16245478bb717421a2c05f8bac807f017c0018b8306ba2bf41b58059017602e405580a9047e4b9c547803f177a19b40048739284a2edc2b880b30cbe02ba01fc00300be2e0c176839d06ba2bf438786590d2a1a2c3ab803f074e0eac3d382b516e502a602f800317060d7457e836b00b202ec05c923916e60eac3bc8bbd0cb21c3c00193230d2a21fc3ab872b151e05b425a8b9280bf02ec05c8353069a0d6c6208b1900be48e495c8bdb14720bf41d78399015230fc331937f01562afc34a887b10fe1f1c395838301620a0c0718aac81530d4c02f834d16320c54060405f817602e41ad8353188202f464a834d1632385c6108c390ada030461f8663047e2ab4054868b00be1af4a5c858915cd017e1a980bd018230fc1a68b19017602e41ad8c41192a30e470b8c21047e02a42b6800325ce02ac125805f0b1243ba060c35b06a62fec62040bd86a60d3458c835b1882000c378871d0e3630b497380ab1a82103402f866d0da2241202fc65f049630b461f8695015250cc87a805f21e502ee001836906b22e0a05cc00317e102ce0018ae70b7e0d4c5d640af948e448a055c00318760d4c5dc40a985de0bcc55640a7864604cc43a409d8ffe0272008c00302d20042052c73b16bd028e30182b08143028421c84311df902868cd843f1dd102762ae9414813728645b78439085a440201cc03902f1025e4a982d3063a190204ac6110649015e9bf858900ae02542068353186902569bf809480af015c125809586a6313202bd0e904de09ec8608eab2636015c0c880b9016e094c93883b88027004c1778149150d024e049835906d22e2a049c9b306a62722048c09104c609a473a40919ce609ec8014089818a269a040c08901023b0a044c26307ad01161cc80450b7e02241d78003098e021c2b185e11046204c4968bb926fe2efa044c5630d8901162df8045014d021e2b180e6810737dc04188290e6a1c6c6a288ad05e9020e2eb8591020e16446fb872f0106021c04490cb219e108c86680f705a50226044881b0006024413490ec812318ec97340899bee000c134823b26fe095c6a289f6810f164439780830b160ef42eb8ec91d2e3b0c2f58e8b1d9a079c121860d19ea23a40cf8e6b1cbe05fc40c81c507ee25a2041cdf7104e020c74b866900060ef42a18419063a0c141808be91cd6058c760816f1ce9020e0018435219619a4973808184d2439a020c2f3008101fe0018b2680fb098415d407b8af215d408a40798882252a03bcbe11f550186001869880b30d740a74057831e020a02ac3f710dd014e001894080a3000c5da404f81fa0422025c003253501262ac8a2a808b159404a40418d122c3a00bcdf70b2238d42fb85f10a82484c3ca801703fa059a01ec397013900a65fe8c2e804f05dc30882808047000c40e8b8506ba2bfa00fc68b1bfd007698d9238802b) (ReplayFast.packedGroup 6 0xd4c00180090126380c0af816325be37dc0bc89c3016e000403a8e93098e018c8a340219d4e09ec872401f8d362aba004c01900120c9400c800900260c843788c950026001c00586690c2249dc000800302ce02dc0658e9326360652004c013001619a400c80bd000e0014001877f025a0634094803105a6013c308860d047600240248d3d1b1e35140528aa48027002c00980010cdd004e002835b00020d4c62a800b003200740a38653000a0d6c1a98003122e30ac381801f189200849389369064a0c848058c37047e2adc00983931196010c3478720804300141ad83530096000c0c690dd0061007e002835b0016006400e835318561c0c000804b0006007c3bf812900420c7c11a823f156e004c60980370d16073c5fa402180061dfc18e82d2803f0064938801f0b5e00d200fc019064a08fc002835306b6290c00c92711106000c9b4801326ea371200ec00506b6012c14c800506b6012c934865300020d4c62484c703f212c40108201156e304c26d801e803300643788147000200141a9807f0006022c38e823d0039006603f800500160d6c1a98b230cd2005e002835300fe0d64007801900460004590835b16462c740439277162d001e0a3800506b60d641a9807f020603e40038323001e0554013802516462c2458b8c951c2e0ebc00b8022804f04041874019992a022a003c0f902020414081802d028e002c00c838d0642009430686ff000e166a012c00500fe00041a9808b003b1c1c38d8b21163a2c24125801b957e0bf41d78332803303e43f54013800200141ad800326d2304c05a400b800a002c197832b04960d641a9807f0026003c0458b1d284a35849128b170046163c00bd00b1629004e002800b065e098c1358003002604646cc877f2041004e002800b0656098c135914c8017002c0328d98801700141ac835300fe002c009800f011650946b08b17004616fc2e591228027002c75a80050006004c00b800b1d6a00141ad80030efe380c6bd9271284a0eec9b490fc802f002c75a800506b60d640019061002e1dfc84392711f920eec0df90fd02f24da406f818f14061cda00bc00b1d6a0014001801380da00461dd8cd9003900360f180ef01aa071401d878080173664005800506b600041a9866318a9002e13b8001000a0d4c9b594251ac24c6c3318793186a311c2df805e8013026c195894a800300141ad835300fe000c00580011646498c3369425163a469c58b889d17f90006005800103f208fc7df807d096a54cc91c846306490006002835b06a6003400489171892002c0018ab70002194c1308667148600dc076824b0022090c11d860d0c224b9c009873b060249c493485331856437434f8031183a164c0c88189004e11fc0514013800a0d4c1ad8a4317ca0e1401f4011800a0d6c1a99239002100060028353001a0d6c55b80011cba48e4076801198a600f45f24001800a0d4c006835b156e245c00580030476004400980ed25ce092c000842118be055493883bb26d201b413e90e480030024624860313a22bb43098c2b183a00041fa8703098238a452140138476090c00186010a6600bc06140118476090c0028353001a0d6c48b80091892002c028853313a22bb46158055183900360058009000a0d4c00192630cda50948d3806701322b9c0148c42801700141ad80030096498c33687330dda184c729813e800b000c02085d7008e002c0028df715f600440068c950e362c042068af10286004c2d685ab15ee2be42ae8c78802701042eb8047001600140088017001900160208311000a0214046836b0cca1c24009801902524e642d788e703ae068c0e68d868033000c46b89d9001231fc04f8053048608ec54381990d162ddc07a4013862202340428003060249c49399269021a03d40048d410ae6014c543853d0d16047a002c01900ba001400992390c220014009923924e201340208df7003201bc03c805d0036305c039813d0e5e18348fb401b800a01046fb801900de01e467a4005803201046fb8003034601d441d8e53248e4de49b592a5108a02dc00d8025014e00144b183691435004e0208df7003201bc01c8079002647b418f83250df6186467a8716802700fc020801900ee01746fb806f0c2208fc11a85c1001237dc001801301060594131827b1d6501e600180a5005e00fc2e08f428027000c0498df701060244179801300b501de9bf808e8073000c1dd80411bee006403787350dde1c6c0398d47259e332c018856b0072268c4d7840d181d01ce02087350de237dc00c806f000601cc03d4019808237dc0018c950b2202f438d807917622e9403b855d0032020429a80e480f301040448c950de21c6c2c88d611bee000c04a8409081a023c04083bb00f2184418f4081811216446b0800324e248e4018841f0c22020204ac0410112325438d85911bee000c03b808f012a253464a86f10b2237dc001838d1af6066a04ac003008237dc5c08c950e360eec5b88095199635146ce8bd70d2e2eca04aced504d243da047c00318b501de0208089192a1c6c0018c5b00ed0226509931d0b2237dc3ad80ad263501de0208c950e361bc42c88df7000601dc6bb8ccb1a8a0c8401f80310b82028203bc0410b22358403b827504d24304308809a80ef3aac1318ec480e71574018832080cf000c931866d0e72))) (q (ReplayFast.packedGroup 5 0x141ad83530002315411f823b156e1a7449a809d00a10036004800700060eec0058001002249cc006866e80230024003800317d200043f883bb247200141ac83530126271411f824b0d2a016c87a400d8012000c00383bb2472002c3298001000a0d641a9800d017a024c4e28967047e092c34a897700b63734038400d801a00240038003077648e4938804d19b21cec5f4800b00020044397860d0c2223a43a185890066025a008c009000e000c1dd92710062004400680090006001c66c83bb24721cec5f4800b000218448f684df00910046004800700060eec9388031001a336491c8be90016000430884e100910036004800700060042004c00506a601fc0048b1d049600045908007074e002c329862900d5002603f800506a60d6c59186690015001e0058013001a001c004800506a60d6c521808b0002315400e8c2b0e06012c00181a3032249c49b48be500c237146e188c300421e647df873f0d162ada003c013000a0d4c1ad800d0016022c0008c55003a30ac38187130096001c0018197033628d43ca812d023a068c2aa90dd016e17d432585b9156e00dc0da868b26864b7c9b4400d8002001c005800506a601fc00c800d0b1e02f40cb819b164204bc2aa8669163a14fc1258695050e43fa006c007001600141a9807f0cd2003458a80170e5e1c7451a855d162d0036005866900320004003800506a6000c0048089001a311c614856d146a162461a80570b7e35e43b7400d8002006400586690012001c0028353001a04b433481a3032202242aa8a350a7e192c00f82ef002a092c34a90f4802b30942b68c42801b00640098007000a0d4c0c9819724e2068c0448589001a28f45ef8c43008a30c2006d271000a1c4c003835906a601fc1258015075e006c6008fc7001a3d6200ac015010e2f62010c8730c2202dc71f40198026002c3298001000a0d641a980030cfa024c4b38669138a1a5400c89bd0e0601c42568976803300141a98359001619a44e280010006024c00c89c3010e149c4df4019801619a4003800506b20d4c6fb858b00564c3c1294013800a004c33e85610011004e003800500260d4c03f801900d2066c0c985890b1e16440949205162a2c5c011805516250066003800500260d4c03f8019025604a40938191162a484c51a83c10ada008a00cc00b000e00140098669034600041a9807f032e07542c4859100324c6c95c8b21162e2c7401180af00d500663c9876f00322c5c2df8022803302dc9cc92731b0d004e002835b0096022c09492b9273249cc0c98305034648b498d4009800e0014048832f065a0082003c0130032001c000800506b2) (q (ReplayFast.packedGroup 3 0x141ad8353001e0034000800705c6000c00487b302462fd415e800a801f002400380030fc6465a006c007000600249bf8c5a801731549b48be5156e35ac6294009800a0d4c03f80011642000c00387b3048e198c004857b04ae2c74115838b00d62c241d78628801301fc000800506a62c84331803f06b62c8c1ac800f0e3632540558022800f002c002835b001a001c334804a800f001c0018be9000224ac0068009000e289c00183bb247249c4026811d0bb649cc180873b17d2004438d93e500b21902008c00d0012001c5138003077648e4938804d023a176c9399269021a0c0439d800506b60d4c6158a430e06) (ReplayFast.packedGroup 1 0xa0d6c1a9800f001a000c00387b30012048c00082e300222fd411f800a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36155 : (runProg 6 (evenMask 217) (s36155,get4 s36155 0) p36155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h88 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36155 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7201 u80 80),(R u1 Z5 1)⟩,⟨(R Z754 u80 80),(R Z4933 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,(R Z5564 u109 109),Z1756,Z1756⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6516 u88 88),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R Z7414 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5205,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1954,(R Z5747 u117 117),Z1954,Z1954⟩,⟨(R Z2744 u61 61),(R Z6764 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4438 u96 96) u109 109),Z7605,(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5322,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z5968,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6877,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4779,Z7780,(R u28 Z560 28)⟩,⟨Z1464,(R Z5434 u96 96),Z1464,Z1464⟩,⟨Z2271,Z6248,Z2271,Z2271⟩,⟨Z3413,Z7016,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7246 u88 88),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4959,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1821 36),(R (R Z5609 u96 96) u109 109),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2620,Z6604,Z2620,Z2620⟩⟩,⟨⟨Z293,Z4044,(R Z7461 u80 80),Z293⟩,⟨(R Z1072 u117 117),(R Z5227 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,Z6804,Z2857,Z2857⟩⟩,⟨⟨Z472,Z4562,Z7629,Z472⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5349 u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2198,Z6028,Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z6896,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,Z4799,Z7812,Z609⟩,⟨(R u62 Z1518 62),(R Z5465 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2313,(R Z6320 u80 80),Z2313,Z2313⟩,⟨Z3471,Z7046,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,Z7275,(R u65 Z63 65)⟩,⟨(R u114 Z909 114),(R Z4988 u96 96),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1837 36),(R (R Z5630 u96 96) u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2657,Z6673,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),(R Z4282 u109 109),Z7494,(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5264 u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2041 36),(R Z5812 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2894,(R Z6830 u88 88),Z2894,Z2894⟩⟩,⟨⟨Z490,Z4654,Z7683,Z490⟩,⟨(R Z1389 u92 92),(R Z5382 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨(R u126 Z3198 126),Z6924,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z654,(R (R Z4830 u96 96) u109 109),Z7831,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),Z5489,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u63 Z2413 63),Z6376,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3581,(R Z7077 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,Z7330,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z973 20),(R Z5034 u109 109),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1919 u109 109),Z5715,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u36 Z2683 36),Z6722,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4342,Z7571,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5288 u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z5864 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2939 57),Z6856,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z541,Z4735,(R Z7723 u88 88),Z541⟩,⟨(R u28 Z1407 28),Z5409,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2246,(R Z6176 u80 80),Z2246,Z2246⟩,⟨Z3328,(R Z6971 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),(R Z4868 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5517 u96 96) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6448,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3651,Z7153,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,Z7223,(R u1 Z14 1)⟩,⟨Z777,(R Z4939 u96 96),Z777,Z777⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z6525 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3988,(R (R Z7423 u80 80) u88 88),Z247⟩,⟨Z1032,Z5211,Z1032,Z1032⟩,⟨(R Z1971 u118 118),Z5754,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 Z2786 62),(R Z6780 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4450 u96 96),Z7613,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5327 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5984,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6883,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z566 28),Z4784,Z7793,(R u28 Z566 28)⟩,⟨Z1487,(R (R Z5439 u96 96) u117 117),Z1487,Z1487⟩,⟨Z2278,Z6268,Z2278,Z2278⟩,⟨Z3427,Z7022,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7260,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4969,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1825 36),(R Z5614 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2635,Z6628,Z2635,Z2635⟩⟩,⟨⟨Z297,Z4114,(R Z7467 u80 80),Z297⟩,⟨Z1076,(R Z5237 u96 96),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5783 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u117 117),Z6810,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z478,Z4584,(R Z7636 u88 88),Z478⟩,⟨(R u28 Z1342 28),Z5366,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2207,(R Z6044 u80 80),Z2207,Z2207⟩,⟨(R u28 Z3081 28),Z6900,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z623,Z4804,Z7818,Z623⟩,⟨Z1554,Z5470,Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6333 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7284,(R u65 Z67 65)⟩,⟨(R u20 Z921 20),Z5010,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u36 Z1843 36),(R Z5636 u96 96),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2661,Z6684,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),(R Z4300 u117 117),Z7508,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5269 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2048 36),(R Z5821 u109 109),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2902 u64 64),(R Z6834 u88 88),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z503,Z4667,(R Z7701 u88 88),Z503⟩,⟨Z1393,Z5387,Z1393,Z1393⟩,⟨Z2233,Z6108,Z2233,Z2233⟩,⟨(R u63 Z3230 63),(R Z6933 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4835 u96 96),Z7844,(R Z677 u46 46)⟩,⟨(R u28 Z1612 28),(R Z5499 u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2434,Z6400,Z2434,Z2434⟩,⟨Z3594,Z7105,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3873,Z7342,(R u36 (R u20 Z160 20) 36)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5051 u117 117),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5723,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u114 Z2694 114),(R Z6733 u80 80),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z364 71),Z4358,(R Z7581 u88 88),(R u71 Z364 71)⟩,⟨(R u20 Z1187 20),Z5296,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2089 57),Z5878,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6860,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z546,Z4741,(R Z7728 u88 88),Z546⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5415,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u36 Z2250 36),(R Z6192 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3341,Z6979,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R Z4876 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6468,Z2482,Z2482⟩,⟨Z3661,Z7163,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7227 u88 88),(R u1 Z18 1)⟩,⟨Z783,Z4945,Z783,Z783⟩,⟨Z1805,(R Z5599 u96 96),Z1805,Z1805⟩,⟨(R u114 Z2602 114),Z6572,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z269,Z4014,(R (R Z7440 u80 80) u88 88),Z269⟩,⟨Z1046,Z5215,Z1046,Z1046⟩,⟨(R Z1976 u118 118),(R Z5761 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2826,(R Z6788 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z452,(R Z4458 u96 96),Z7617,Z452⟩,⟨Z1288,Z5337,Z1288,Z1288⟩,⟨(R Z2183 u122 122),Z6000,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6887,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z587,Z4789,Z7800,Z587⟩,⟨(R Z1498 u94 94),Z5455,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2287,Z6284,Z2287,Z2287⟩,⟨Z3443,Z7030,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7264,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4977,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1829 36),(R Z5620 u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2643,Z6644,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),(R Z4204 u96 96),(R Z7473 u80 80),(R u7 Z317 7)⟩,⟨Z1082,(R Z5242 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6814,Z2878,Z2878⟩⟩,⟨⟨Z482,Z4596,Z7659,Z482⟩,⟨Z1358,Z5371,Z1358,Z1358⟩,⟨Z2214,(R Z6057 u88 88),Z2214,Z2214⟩,⟨(R (R Z3118 u122 122) u128 128),Z6911,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z631,(R Z4809 u117 117),Z7823,Z631⟩,⟨(R u63 Z1568 63),Z5476,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2391 126),(R Z6341 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7061,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R Z7293 u80 80),(R u65 Z71 65)⟩,⟨Z961,Z5019,Z961,Z961⟩,⟨Z1874,(R (R Z5647 u96 96) u117 117),Z1874,Z1874⟩,⟨Z2665,Z6700,Z2665,Z2665⟩⟩,⟨⟨Z334,(R Z4317 u96 96),(R Z7518 u88 88),Z334⟩,⟨(R u7 Z1143 7),Z5274,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R (R Z5832 u109 109) u117 117),Z2064,Z2064⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z6838 u88 88),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z519,Z4700,(R Z7707 u88 88),Z519⟩,⟨(R u28 Z1398 28),(R (R Z5393 u109 109) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6940 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4852,Z7848,Z687⟩,⟨(R u28 Z1623 28),(R Z5504 u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6416,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3611,(R Z7120 u88 88),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3877,Z7378,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z982 20),(R Z5195 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,(R Z5729 u109 109),Z1931,Z1931⟩,⟨Z2722,(R Z6749 u80 80),Z2722,Z2722⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u96 96),(R Z7585 u88 88),(R u1 Z392 1)⟩,⟨Z1197,(R Z5308 u117 117),Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R Z5910 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z6864,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4749,(R Z7732 u88 88),Z551⟩,⟨(R u28 Z1417 28),Z5422,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2255,Z6216,Z2255,Z2255⟩,⟨Z3376,(R Z6987 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R Z4899 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5546,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6484,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3672,Z7168,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7240 u88 88),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4952,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),(R (R Z5604 u96 96) u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6588,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨Z287,Z4030,(R Z7454 u80 80),Z287⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5766 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,Z6799,Z2837,Z2837⟩⟩,⟨⟨Z461,Z4543,Z7625,Z461⟩,⟨(R u28 Z1302 28),(R (R Z5344 u96 96) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2188 u122 122),Z6016,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3034 57),Z6892,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4794,Z7808,(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),(R Z5460 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2293 u100 100),(R Z6300 u80 80),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3456,(R Z7038 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z7268,(R u1 Z39 1)⟩,⟨(R u114 Z897 114),(R (R Z4983 u96 96) u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1833 36),(R (R Z5625 u96 96) u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),Z4254,(R Z7483 u80 80),(R u71 Z321 71)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5798 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,(R Z6818 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z486,Z4614,Z7673,Z486⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨Z2220,Z6072,Z2220,Z2220⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6918,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z650 u109 109),Z4816,Z7827,(R Z650 u109 109)⟩,⟨(R Z1600 u96 96),(R Z5483 u109 109),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨Z3531,(R Z7073 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R Z7299 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z5025 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,Z5710,Z1893,Z1893⟩,⟨(R u20 Z2673 20),Z6713,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z338 7),Z4326,Z7557,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5282,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z5845,Z2076,Z2076⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6851,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z529,(R Z4716 u117 117),(R Z7714 u88 88),Z529⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z5399 u117 117),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨Z3320,Z6962,Z3320,Z3320⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4859,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5512 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6432,Z2459,Z2459⟩,⟨Z3642,(R Z7127 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z7388,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z986 20),(R Z5200 u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1949 u46 46),Z5735,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2738,Z6759,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z415 65),Z4414,Z7601,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5317,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u109 109),Z5942,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2961 121),Z6868,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,Z4773,Z7775,Z555⟩,⟨Z1455,(R Z5427 u117 117),Z1455,Z1455⟩,⟨(R u36 Z2260 36),Z6232,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),Z4923,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5559 u109 109),Z1743,Z1743⟩,⟨Z2507,(R Z6504 u88 88),Z2507,Z2507⟩,⟨Z3696,(R Z7194 u80 80),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7216 u88 88),(R u1 Z6 1)⟩,⟨Z770,Z4935,Z770,Z770⟩,⟨(R u114 Z1757 114),Z5570,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6520 u88 88),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R Z7416 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5206,Z1023,Z1023⟩,⟨Z1957,(R Z5748 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2774 62),Z6770,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4440 u96 96) u109 109),Z7607,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5323 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),(R Z5972 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6878,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4780 u117 117),Z7787,(R u28 Z563 28)⟩,⟨(R Z1469 u61 61),(R (R Z5435 u96 96) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2272,(R Z6252 u88 88),Z2272,Z2272⟩,⟨Z3415,Z7017,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7247 u88 88),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),(R Z5610 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2623,Z6612,Z2623,Z2623⟩⟩,⟨⟨Z294,Z4058,(R Z7463 u80 80),Z294⟩,⟨(R Z1073 u117 117),(R Z5231 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5779 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z6806,Z2858,Z2858⟩⟩,⟨⟨Z473,Z4564,Z7630,Z473⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5350 u96 96),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2200,Z6032,Z2200,Z2200⟩,⟨(R u121 Z3059 121),Z6897,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,(R Z4800 u96 96),Z7813,Z615⟩,⟨(R u62 Z1519 62),Z5466,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6324 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,Z7048,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,Z7277,(R u65 Z64 65)⟩,⟨(R u114 Z910 114),(R Z4989 u96 96),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1838 36),(R Z5633 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2658,Z6676,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z4286,Z7496,(R u71 Z327 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5265,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u36 Z2042 36),(R Z5818 u109 109),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2897,(R Z6831 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z491,Z4662,Z7684,Z491⟩,⟨(R Z1390 u92 92),Z5383,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2226,Z6093,Z2226,Z2226⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6925,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z657,(R Z4831 u96 96),Z7834,Z657⟩,⟨(R Z1605 u127 127),(R Z5490 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2414,Z6380,Z2414,Z2414⟩,⟨Z3583,(R Z7078 u80 80),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R Z7332 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z5038 u117 117),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1920 u117 117),(R Z5717 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u36 (R u20 Z2685 20) 36),Z6724,(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩⟩,⟨⟨(R u7 Z343 7),Z4350,Z7577,(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5289 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u100 100),Z5866,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2940 57),Z6857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z543,Z4736,(R Z7725 u88 88),Z543⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5410,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u36 Z2247 36),Z6180,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3333,Z6975,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),Z4869,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5518 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6452 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3653,Z7154,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7224,(R u1 Z15 1)⟩,⟨Z779,Z4942,Z779,Z779⟩,⟨(R u36 Z1771 36),(R Z5581 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u114 Z2589 114),(R Z6528 u88 88),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z265,Z3990,(R (R Z7435 u80 80) u88 88),Z265⟩,⟨Z1038,Z5212,Z1038,Z1038⟩,⟨(R Z1973 u118 118),Z5756,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2787 62),(R (R Z6782 u80 80) u88 88),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z436,(R Z4452 u96 96),Z7614,Z436⟩,⟨(R u121 Z1277 121),Z5330,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R Z5985 u88 88),Z2173,Z2173⟩,⟨(R u57 Z3020 57),Z6884,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,Z4785,Z7797,Z574⟩,⟨(R Z1495 u94 94),(R Z5440 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2280,Z6272,Z2280,Z2280⟩,⟨Z3428,Z7025,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7261,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4971 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1826 36),(R Z5615 u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2637,Z6632,Z2637,Z2637⟩⟩,⟨⟨Z298,Z4116,(R Z7469 u80 80),Z298⟩,⟨Z1077,(R Z5238 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5784 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6811,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z479,(R Z4590 u109 109),(R Z7638 u88 88),Z479⟩,⟨(R u28 Z1346 28),Z5368,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2210,Z6048,Z2210,Z2210⟩,⟨(R u28 Z3091 28),(R Z6906 u88 88),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z625,(R Z4805 u109 109),Z7820,Z625⟩,⟨(R u63 Z1557 63),Z5471,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2386 126),(R Z6336 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,Z7286,(R u65 Z68 65)⟩,⟨(R u20 Z926 20),Z5012,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u36 Z1844 36),(R (R Z5643 u96 96) u117 117),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2662,Z6685,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),Z4303,(R Z7514 u88 88),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5270,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2049 36),(R (R Z5828 u109 109) u117 117),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2903 u64 64),(R Z6835 u88 88),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z514,Z4668,(R Z7702 u88 88),Z514⟩,⟨(R u28 Z1395 28),Z5388,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2235,(R Z6112 u80 80),Z2235,Z2235⟩,⟨(R u63 Z3231 63),(R Z6937 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4836 u96 96),Z7845,(R Z678 u46 46)⟩,⟨Z1614,Z5500,Z1614,Z1614⟩,⟨(R (R Z2448 u109 109) u127 127),Z6404,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3596,Z7111,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3874,(R Z7346 u88 88),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5052 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1924,(R Z5725 u109 109),Z1924,Z1924⟩,⟨Z2697,(R Z6737 u88 88),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z367 71),Z4362,(R Z7582 u88 88),(R u71 Z367 71)⟩,⟨(R u20 Z1189 20),Z5304,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2093 57),(R Z5894 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),Z6861,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z547,Z4742,(R Z7729 u88 88),Z547⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5418 u96 96),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u36 Z2251 36),Z6200,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3372,(R Z6983 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R Z4881 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5538 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6472,Z2485,Z2485⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,Z7231,(R u65 Z19 65)⟩,⟨Z784,Z4947,Z784,Z784⟩,⟨(R Z1813 u100 100),(R (R Z5600 u96 96) u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6576,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨Z270,Z4021,(R (R Z7441 u80 80) u88 88),Z270⟩,⟨Z1047,Z5217,Z1047,Z1047⟩,⟨Z1977,(R Z5763 u109 109),Z1977,Z1977⟩,⟨(R u63 Z2827 63),(R Z6789 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z453,(R Z4459 u96 96),Z7619,Z453⟩,⟨(R u28 Z1290 28),(R Z5341 u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2185 u122 122),Z6004,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6888,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4790,Z7801,(R (R Z593 u80 80) u92 92)⟩,⟨(R u62 Z1504 62),(R Z5456 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2289 u100 100),Z6288,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3445,Z7031,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z7265,(R u1 Z36 1)⟩,⟨Z859,(R Z4980 u96 96),Z859,Z859⟩,⟨(R u36 Z1830 36),(R (R Z5621 u96 96) u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2644,Z6648,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R Z7479 u80 80),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5243 u96 96) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5793 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2879,Z6815,Z2879,Z2879⟩⟩,⟨⟨Z483,Z4602,Z7668,Z483⟩,⟨Z1367,Z5373,Z1367,Z1367⟩,⟨Z2216,(R Z6060 u88 88),Z2216,Z2216⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6912,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z646,Z4810,Z7824,Z646⟩,⟨(R u63 Z1569 63),(R Z5477 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2393 126),(R Z6344 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7063,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z87,Z3839,(R Z7294 u80 80),Z87⟩,⟨(R Z964 u84 84),(R Z5021 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R (R Z5648 u96 96) u117 117),Z1879,Z1879⟩,⟨Z2666,Z6704,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),(R Z4318 u96 96),(R Z7520 u88 88),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R (R Z5833 u109 109) u117 117),Z2070,Z2070⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6848,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z522,Z4702,(R Z7708 u88 88),Z522⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5394 u109 109),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2239,(R Z6128 u88 88),Z2239,Z2239⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6941 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4854,Z7849,Z696⟩,⟨(R Z1630 u64 64),Z5506,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2452 u127 127),Z6420,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3613,(R Z7121 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3878,Z7379,(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z983 20),Z5197,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1934,(R Z5730 u109 109),Z1934,Z1934⟩,⟨Z2729,Z6751,Z2729,Z2729⟩⟩,⟨⟨(R u1 Z398 1),(R Z4392 u109 109),(R Z7586 u88 88),(R u1 Z398 1)⟩,⟨(R u20 Z1200 20),Z5310,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2119 121),Z5918,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z6865,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4768,Z7769,(R u28 Z552 28)⟩,⟨Z1447,(R Z5423 u109 109),Z1447,Z1447⟩,⟨(R u36 Z2256 36),Z6220,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3378,(R Z6988 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5549,Z1706,Z1706⟩,⟨(R (R Z2504 u80 80) u128 128),Z6488,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3675,Z7169,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7241 u88 88),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z4953 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1817,(R Z5605 u96 96),Z1817,Z1817⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6592,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z290,(R Z4036 u117 117),(R Z7456 u80 80),Z290⟩,⟨Z1054,(R Z5222 u96 96),Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z5769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),Z6801,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z467,Z4548,Z7626,Z467⟩,⟨Z1313,(R Z5345 u96 96),Z1313,Z1313⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4795 u117 117),Z7809,(R (R Z597 u80 80) u92 92)⟩,⟨(R u62 Z1513 62),Z5461,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2294 u100 100),(R Z6304 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3458,Z7040,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z7271,(R u1 Z40 1)⟩,⟨(R u114 Z899 114),(R Z4984 u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1834 36),(R (R Z5627 u96 96) u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2649,Z6664,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),(R Z4262 u96 96),(R Z7484 u80 80),(R u71 Z322 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5260 u109 109),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2023 71),Z5799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2885,Z6820,Z2885,Z2885⟩⟩,⟨⟨Z487,Z4616,Z7675,Z487⟩,⟨Z1384,(R Z5378 u117 117),Z1384,Z1384⟩,⟨Z2222,Z6073,Z2222,Z2222⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6919,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4827 u96 96),Z7828,(R Z651 u109 109)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5484 u109 109) u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2402,(R Z6357 u88 88),Z2402,Z2402⟩,⟨Z3550,(R Z7074 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R Z7300 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z5027,Z969,Z969⟩,⟨Z1894,Z5712,Z1894,Z1894⟩,⟨(R u36 Z2674 36),Z6715,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z339 7),Z4330,Z7561,(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z5283,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),(R Z5847 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2933 57),Z6852,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z535,Z4723,(R Z7715 u88 88),Z535⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5400,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2243,Z6152,Z2243,Z2243⟩,⟨Z3322,Z6964,Z3322,Z3322⟩⟩,⟨⟨(R Z703 u94 94),Z4861,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5513 u96 96) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6436,Z2461,Z2461⟩,⟨Z3644,Z7145,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,Z7392,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5201,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z1950 u46 46),Z5736,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2740 u61 61),Z6760,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,Z7602,(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5318,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z5956,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2962 121),Z6874,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4774,Z7777,(R u28 Z556 28)⟩,⟨Z1458,Z5429,Z1458,Z1458⟩,⟨Z2261,(R Z6236 u80 80),Z2261,Z2261⟩,⟨Z3386,Z7011,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R Z4924 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1744 114),(R Z5561 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z2518 57),(R Z6508 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7195 u80 80),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7219,(R u1 Z12 1)⟩,⟨Z771,Z4937,Z771,Z771⟩,⟨(R u114 Z1758 114),(R Z5577 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6521 u88 88),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3966,(R Z7419 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z5208,Z1025,Z1025⟩,⟨Z1963,Z5750,Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z6772,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4441 u96 96),Z7608,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5324,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z5976,Z2164,Z2164⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6879,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z564,Z4781,Z7790,Z564⟩,⟨(R Z1470 u61 61),(R Z5436 u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2274,Z6260,Z2274,Z2274⟩,⟨Z3422,Z7018,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,Z7257,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4966 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),(R Z5612 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2632,Z6616,Z2632,Z2632⟩⟩,⟨⟨Z295,(R Z4069 u96 96),(R Z7464 u80 80),Z295⟩,⟨(R Z1074 u117 117),Z5233,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1996 7),Z5780,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6807 u88 88),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z476,Z4578,(R Z7634 u88 88),Z476⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5363,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2204,Z6036,Z2204,Z2204⟩,⟨(R u121 Z3060 121),Z6898,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,Z4802,Z7814,Z620⟩,⟨(R u62 Z1520 62),Z5468,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6328 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3483,Z7052,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,Z7278,(R u65 Z65 65)⟩,⟨(R Z911 u84 84),(R Z5008 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u36 Z1839 36),(R (R Z5634 u96 96) u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2659,Z6677,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z4294,Z7498,(R u71 Z328 71)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z2044,(R (R Z5819 u109 109) u117 117),Z2044,Z2044⟩,⟨(R Z2899 u64 64),(R Z6832 u88 88),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z492,Z4665,(R Z7698 u88 88),Z492⟩,⟨(R Z1391 u92 92),Z5385,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2228,Z6100,Z2228,Z2228⟩,⟨(R u63 Z3228 63),Z6927,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z663,(R Z4833 u96 96),Z7836,Z663⟩,⟨(R u28 Z1607 28),Z5491,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2423,Z6384,Z2423,Z2423⟩,⟨Z3589,(R Z7079 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7336,Z141⟩,⟨(R u20 Z976 20),(R Z5047 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5718,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u36 (R u20 Z2686 20) 36),Z6729,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4352,(R Z7579 u88 88),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5290 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5869 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6858,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z544,Z4737,(R Z7726 u88 88),Z544⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5412 u117 117),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨Z3335,Z6976,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),Z4871,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5519 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6460,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3654,Z7157,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,Z7225,(R u1 Z16 1)⟩,⟨Z780,Z4943,Z780,Z780⟩,⟨(R u36 Z1773 36),(R Z5582 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u114 Z2590 114),(R Z6529 u88 88),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z267,(R Z3998 u96 96),(R (R Z7436 u80 80) u88 88),Z267⟩,⟨Z1041,Z5213,Z1041,Z1041⟩,⟨(R Z1974 u118 118),(R Z5757 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 Z2792 62),(R Z6785 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z440,(R (R Z4456 u96 96) u117 117),Z7615,Z440⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z5988 u88 88),Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z6885,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z576,(R Z4786 u96 96),Z7798,Z576⟩,⟨(R Z1496 u94 94),(R Z5441 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2281,Z6276,Z2281,Z2281⟩,⟨Z3430,Z7027,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7262,(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4972,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),(R (R Z5617 u96 96) u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2638,Z6636,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z314 7),Z4200,(R Z7470 u80 80),(R u7 Z314 7)⟩,⟨Z1078,(R (R Z5239 u96 96) u109 109),Z1078,Z1078⟩,⟨(R u71 Z2012 71),Z5786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),Z6812,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z480,Z4594,(R Z7639 u88 88),Z480⟩,⟨(R u28 Z1347 28),(R Z5369 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨(R Z3092 u64 64),Z6909,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z626,Z4806,Z7821,Z626⟩,⟨(R u63 Z1560 63),(R Z5473 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2388 126),(R Z6337 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3505,Z7059,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7287,(R u65 Z69 65)⟩,⟨Z943,(R Z5013 u109 109),Z943,Z943⟩,⟨Z1871,(R Z5644 u96 96),Z1871,Z1871⟩,⟨Z2663,Z6688,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z4306,(R Z7515 u88 88),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5272,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z5829 u109 109),Z2054,Z2054⟩,⟨(R Z2904 u64 64),(R Z6836 u88 88),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z515,(R Z4696 u117 117),(R Z7703 u88 88),Z515⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5390 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2236,Z6116,Z2236,Z2236⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6938 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4849,Z7846,Z683⟩,⟨(R u28 Z1617 28),Z5501,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2449 u109 109),(R Z6405 u88 88),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3609,Z7115,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3875,(R Z7349 u88 88),(R Z188 u84 84)⟩,⟨(R u20 Z980 20),Z5054,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,(R Z5727 u109 109),Z1925,Z1925⟩,⟨(R u114 Z2703 114),Z6744,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z387,Z4364,(R Z7583 u88 88),Z387⟩,⟨(R u20 Z1193 20),Z5305,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2095 57),Z5898,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6862,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,(R Z4743 u109 109),(R Z7730 u88 88),Z548⟩,⟨(R u28 Z1413 28),Z5420,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u36 Z2253 36),Z6208,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3373,(R Z6984 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5540,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,Z6476,Z2491,Z2491⟩,⟨Z3666,Z7166,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7237,(R u65 Z20 65)⟩,⟨Z811,(R Z4948 u117 117),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z5601 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6580,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨Z271,Z4022,(R (R Z7443 u80 80) u88 88),Z271⟩,⟨Z1049,(R Z5218 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2830 63),Z6793,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z456,(R Z4462 u96 96),Z7623,Z456⟩,⟨(R u28 Z1291 28),(R Z5342 u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2186 u122 122),Z6008,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3032 57),Z6889,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4791 u109 109),Z7802,(R Z594 u80 80)⟩,⟨(R u62 Z1507 62),Z5457,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2290 u100 100),Z6292,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3446,Z7032,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z7266,(R u1 Z37 1)⟩,⟨Z864,(R Z4981 u96 96),Z864,Z864⟩,⟨(R u36 Z1831 36),(R Z5622 u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2645,Z6652,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R Z7480 u80 80),(R u71 Z319 71)⟩,⟨Z1098,(R Z5244 u96 96),Z1098,Z1098⟩,⟨(R u71 Z2019 71),(R Z5794 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2881,Z6816,Z2881,Z2881⟩⟩,⟨⟨Z484,Z4603,Z7669,Z484⟩,⟨Z1378,(R Z5374 u109 109),Z1378,Z1378⟩,⟨Z2217,Z6065,Z2217,Z2217⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6913,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z647 u109 109),Z4811,Z7825,(R Z647 u109 109)⟩,⟨Z1574,Z5479,Z1574,Z1574⟩,⟨(R u126 Z2394 126),(R Z6348 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z7068 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R Z7295 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z5022,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R Z5650 u96 96),Z1885,Z1885⟩,⟨Z2671,Z6708,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),(R Z4319 u96 96),Z7535,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5277 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z5843 u117 117),Z2071,Z2071⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6849,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z523,Z4704,(R Z7712 u88 88),Z523⟩,⟨(R u28 Z1400 28),(R Z5395 u109 109),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨Z3318,Z6955,Z3318,Z3318⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4855 u117 117),Z7850,(R (R Z699 u80 80) u94 94)⟩,⟨Z1659,(R Z5510 u96 96),Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),Z6424,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3619,(R Z7123 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3879,Z7382,(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5198,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1937,Z5733,Z1937,Z1937⟩,⟨Z2731,(R Z6753 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z404 1),(R Z4405 u117 117),(R Z7587 u88 88),(R u1 Z404 1)⟩,⟨Z1206,(R Z5314 u96 96),Z1206,Z1206⟩,⟨(R u121 Z2123 121),Z5922,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),Z6866,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z553,Z4770,Z7771,Z553⟩,⟨Z1449,Z5424,Z1449,Z1449⟩,⟨(R u36 Z2257 36),Z6224,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3382,(R Z6991 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z4921,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨(R (R Z2505 u80 80) u128 128),Z6492,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3677,(R (R Z7191 u80 80) u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3755,(R Z7243 u88 88),(R u65 Z24 65)⟩,⟨(R u1 Z830 1),Z4955,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1819 36),(R Z5606 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2613,Z6596,Z2613,Z2613⟩⟩,⟨⟨Z291,Z4038,(R Z7457 u80 80),Z291⟩,⟨Z1060,Z5225,Z1060,Z1060⟩,⟨(R u7 Z1990 7),(R Z5770 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2840 63),Z6802,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z469,Z4554,Z7627,Z469⟩,⟨Z1322,(R Z5347 u96 96),Z1322,Z1322⟩,⟨Z2190,Z6021,Z2190,Z2190⟩,⟨(R u121 Z3047 121),Z6894,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4796,Z7810,(R (R Z598 u80 80) u92 92)⟩,⟨(R u62 Z1515 62),Z5462,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2306,(R (R Z6308 u80 80) u88 88),Z2306,Z2306⟩,⟨Z3469,(R Z7042 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,Z7273,(R u1 Z42 1)⟩,⟨Z907,(R Z4986 u96 96),Z907,Z907⟩,⟨(R u36 Z1835 36),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2652,Z6668,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),(R Z4264 u96 96),(R Z7485 u80 80),(R u71 Z324 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5261,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨Z2888,Z6821,Z2888,Z2888⟩⟩,⟨⟨Z488,(R Z4642 u109 109),Z7681,Z488⟩,⟨Z1387,Z5379,Z1387,Z1387⟩,⟨Z2223,Z6076,Z2223,Z2223⟩,⟨(R u62 Z3192 62),Z6920,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z652,(R Z4828 u96 96),Z7829,Z652⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5485 u109 109),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u63 Z2404 63),(R Z6360 u88 88),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3570,(R Z7075 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R Z7301 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),(R Z5029 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1895,(R Z5713 u117 117),Z1895,Z1895⟩,⟨(R u20 Z2675 20),(R Z6716 u80 80),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,Z7563,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5285 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R Z5848 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2935 57),Z6854,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z538,Z4724,(R Z7717 u88 88),Z538⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5401,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u36 Z2244 36),Z6168,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3323,Z6967,Z3323,Z3323⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4864 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1677 1),(R Z5514 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2463,Z6440,Z2463,Z2463⟩,⟨Z3645,Z7149,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,Z7393,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5203,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1951,(R Z5743 u117 117),Z1951,Z1951⟩,⟨(R Z2741 u61 61),Z6761,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4428 u96 96),Z7603,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5319 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z5960,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2963 121),Z6875,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,Z4775,Z7778,Z557⟩,⟨Z1459,(R Z5432 u96 96),Z1459,Z1459⟩,⟨(R u36 Z2262 36),Z6240,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3388,Z7012,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),Z4927,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1746 114),(R (R Z5562 u109 109) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u57 Z2524 57),(R Z6512 u88 88),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3708,(R Z7197 u80 80),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7220,(R u1 Z13 1)⟩,⟨Z774,Z4938,Z774,Z774⟩,⟨(R Z1760 u100 100),Z5578,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),(R Z6524 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3986,(R Z7421 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R Z5209 u96 96),Z1027,Z1027⟩,⟨Z1965,(R Z5753 u109 109),Z1965,Z1965⟩,⟨(R u62 Z2781 62),(R Z6779 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4443 u96 96),Z7612,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5325,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z5980,Z2166,Z2166⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z565 28),Z4782,Z7792,(R u28 Z565 28)⟩,⟨Z1485,(R Z5438 u96 96),Z1485,Z1485⟩,⟨Z2275,Z6264,Z2275,Z2275⟩,⟨Z3425,Z7021,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,Z7258,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z4968,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1824 36),(R (R Z5613 u96 96) u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2634,Z6620,Z2634,Z2634⟩⟩,⟨⟨Z296,(R Z4072 u96 96),(R Z7465 u80 80),Z296⟩,⟨(R Z1075 u117 117),(R Z5236 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),Z5781,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6809,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z477,Z4582,(R Z7635 u88 88),Z477⟩,⟨Z1341,(R Z5365 u109 109),Z1341,Z1341⟩,⟨Z2206,Z6040,Z2206,Z2206⟩,⟨Z3071,Z6899,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4803,Z7817,Z621⟩,⟨Z1553,(R Z5469 u117 117),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6332 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,(R Z7053 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7283,(R u65 Z66 65)⟩,⟨Z917,Z5009,Z917,Z917⟩,⟨(R u36 Z1842 36),(R Z5635 u96 96),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2660,Z6680,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z329 71),(R Z4298 u117 117),Z7499,(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5268,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2047 36),(R Z5820 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2900 u64 64),(R Z6833 u88 88),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z493,Z4666,(R Z7700 u88 88),Z493⟩,⟨(R Z1392 u92 92),(R Z5386 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2230,Z6104,Z2230,Z2230⟩,⟨(R u63 Z3229 63),(R Z6932 u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4834 u96 96) u117 117),Z7843,(R Z675 u46 46)⟩,⟨(R u28 Z1611 28),Z5492,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2432,Z6392,Z2432,Z2432⟩,⟨Z3591,Z7098,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3868,Z7340,(R u36 (R u20 Z157 20) 36)⟩,⟨(R u20 Z977 20),Z5048,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5722,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u114 Z2693 114),Z6732,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4354 u117 117),(R Z7580 u88 88),(R u71 Z361 71)⟩,⟨(R Z1177 u88 88),(R Z5294 u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u57 Z2086 57),Z5874,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z545,(R Z4738 u96 96),(R Z7727 u88 88),Z545⟩,⟨(R u28 Z1410 28),(R Z5413 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2249,Z6188,Z2249,Z2249⟩,⟨Z3337,Z6978,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),Z4874,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5534 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2481,Z6464,Z2481,Z2481⟩,⟨Z3656,Z7160,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,Z7226,(R u1 Z17 1)⟩,⟨Z782,(R Z4944 u109 109),Z782,Z782⟩,⟨Z1791,(R Z5598 u96 96),Z1791,Z1791⟩,⟨(R u114 Z2596 114),(R Z6532 u88 88),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z268,(R Z4000 u96 96),(R (R Z7437 u80 80) u88 88),Z268⟩,⟨Z1044,(R Z5214 u109 109),Z1044,Z1044⟩,⟨(R Z1975 u118 118),Z5759,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2825,(R Z6786 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z450,(R Z4457 u96 96),Z7616,Z450⟩,⟨(R u121 Z1280 121),(R Z5336 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6886 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z581,Z4788,Z7799,Z581⟩,⟨(R Z1497 u94 94),Z5454,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2284,Z6280,Z2284,Z2284⟩,⟨Z3441,Z7028,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z7263,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4975 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1828 36),(R Z5618 u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2642,Z6640,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),(R Z4202 u96 96),(R Z7471 u80 80),(R u7 Z316 7)⟩,⟨Z1079,(R Z5240 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5791 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6813,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z481,Z4595,Z7658,Z481⟩,⟨(R u28 Z1349 28),Z5370,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2213,Z6056,Z2213,Z2213⟩,⟨Z3105,Z6910,Z3105,Z3105⟩⟩,⟨⟨Z628,Z4808,Z7822,Z628⟩,⟨(R u63 Z1566 63),Z5474,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2390 126),(R Z6340 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7060,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,Z7289,(R u65 Z70 65)⟩,⟨Z958,Z5016,Z958,Z958⟩,⟨Z1873,(R Z5645 u96 96),Z1873,Z1873⟩,⟨Z2664,Z6696,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R Z7517 u88 88),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5830 u109 109),Z2058,Z2058⟩,⟨Z2910,(R Z6837 u88 88),Z2910,Z2910⟩⟩,⟨⟨Z518,Z4698,(R Z7705 u88 88),Z518⟩,⟨(R u28 Z1397 28),(R Z5392 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6939 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z685,Z4850,Z7847,Z685⟩,⟨(R u28 Z1618 28),(R Z5503 u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6408 u88 88),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3610,(R Z7119 u88 88),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3876,Z7377,(R Z189 u100 100)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5194,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1928,(R (R Z5728 u109 109) u117 117),Z1928,Z1928⟩,⟨(R (R Z2717 u84 84) u100 100),Z6745,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4369 u96 96),(R Z7584 u88 88),(R u1 Z389 1)⟩,⟨(R u20 Z1195 20),(R Z5307 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2112 121),Z5906,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6863,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4746,(R Z7731 u88 88),(R u28 Z549 28)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5421,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2254,Z6212,Z2254,Z2254⟩,⟨Z3375,(R Z6985 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4898 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5543 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),Z6480,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3670,Z7167,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7239 u88 88),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4950,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),(R Z5603 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6584,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z285,Z4023,(R Z7453 u80 80),Z285⟩,⟨Z1050,Z5219,Z1050,Z1050⟩,⟨(R u7 Z1984 7),(R Z5765 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2836 63),(R Z6795 u88 88),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z459,(R Z4464 u96 96),Z7624,Z459⟩,⟨(R u28 Z1300 28),(R Z5343 u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2187 u122 122),Z6012,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3033 57),(R Z6890 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4792,Z7807,(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 Z1509 62),Z5459,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2292 u100 100),(R Z6296 u80 80),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3447,Z7033,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z7267,(R u1 Z38 1)⟩,⟨(R u20 Z875 20),(R Z4982 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u36 Z1832 36),(R Z5623 u96 96),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2646,Z6656,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R Z7482 u80 80),(R u71 Z320 71)⟩,⟨Z1102,(R Z5245 u96 96),Z1102,Z1102⟩,⟨(R u71 Z2021 71),Z5797,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2882,Z6817,Z2882,Z2882⟩⟩,⟨⟨Z485,Z4610,Z7672,Z485⟩,⟨Z1379,Z5375,Z1379,Z1379⟩,⟨Z2219,Z6068,Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u122 122),Z6916,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4813 u96 96),Z7826,(R Z649 u109 109)⟩,⟨Z1590,(R Z5481 u109 109),Z1590,Z1590⟩,⟨(R Z2396 u109 109),Z6352,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3528,(R Z7069 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R Z7298 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z5024,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1888,(R Z5709 u109 109),Z1888,Z1888⟩,⟨(R u36 Z2672 36),Z6712,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4320 u96 96),Z7553,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5278,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z5844,Z2072,Z2072⟩,⟨(R (R Z2929 u88 88) u128 128),Z6850,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z525,(R Z4713 u117 117),(R Z7713 u88 88),Z525⟩,⟨(R u28 Z1401 28),Z5398,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨Z3319,Z6957,Z3319,Z3319⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4857,Z7851,(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5511 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨Z3620,(R Z7124 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z7385,Z194⟩,⟨(R u28 (R u20 Z985 20) 28),Z5199,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z1945 u46 46),(R Z5734 u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2735,Z6755,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z405 1),(R Z4408 u117 117),Z7598,(R u1 Z405 1)⟩,⟨Z1235,Z5316,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5926,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2960 121),Z6867,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4771 u96 96),Z7772,(R u28 Z554 28)⟩,⟨Z1450,Z5426,Z1450,Z1450⟩,⟨(R u36 Z2259 36),Z6228,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3384,Z7007,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z4922,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1723 36),Z5557,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6500 u88 88),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3689,(R Z7193 u80 80),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7244 u88 88),(R u65 Z25 65)⟩,⟨Z833,Z4956,Z833,Z833⟩,⟨(R u36 Z1820 36),(R Z5608 u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2619,Z6600,Z2619,Z2619⟩⟩,⟨⟨Z292,Z4042,(R Z7458 u80 80),Z292⟩,⟨Z1070,Z5226,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5771,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2843 63),Z6803,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z470,Z4556,Z7628,Z470⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5348 u96 96) u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2196,Z6024,Z2196,Z2196⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4797,Z7811,Z599⟩,⟨(R u62 Z1516 62),Z5464,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2310,(R Z6316 u80 80),Z2310,Z2310⟩,⟨Z3470,Z7045,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7274,(R u65 Z62 65)⟩,⟨(R u114 Z908 114),(R (R Z4987 u96 96) u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1836 36),(R (R Z5629 u96 96) u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2655,Z6672,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z4278,(R Z7490 u88 88),(R u71 Z325 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5263,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u36 Z2035 36),Z5809,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2890,Z6822,Z2890,Z2890⟩⟩,⟨⟨Z489,(R Z4644 u109 109),Z7682,Z489⟩,⟨(R Z1388 u92 92),Z5380,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2224,Z6080,Z2224,Z2224⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6923,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z653,(R Z4829 u96 96),Z7830,Z653⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5486 u109 109),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u63 Z2407 63),Z6368,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,(R Z7076 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7302 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5033 u109 109),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1897,Z5714,Z1897,Z1897⟩,⟨(R u36 (R u20 Z2676 20) 36),(R Z6720 u88 88),(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4338 u109 109),(R Z7567 u88 88),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5287 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u100 100),Z5850,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2936 57),Z6855,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z540,Z4734,(R Z7719 u88 88),Z540⟩,⟨(R u28 Z1406 28),(R Z5408 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2245,Z6172,Z2245,Z2245⟩,⟨Z3326,Z6969,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4866,Z705,Z705⟩,⟨(R u1 Z1678 1),(R Z5516 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2472,Z6444,Z2472,Z2472⟩,⟨Z3647,Z7151,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R Z7398 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z989 20),(R Z5204 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1952,Z5744,Z1952,Z1952⟩,⟨(R Z2743 u61 61),Z6763,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4434 u96 96),Z7604,(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5320,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2160,Z5964,Z2160,Z2160⟩,⟨(R (R u121 Z2964 121) u122 122),Z6876,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4776 u109 109),Z7779,(R u28 Z558 28)⟩,⟨Z1461,(R Z5433 u96 96),Z1461,Z1461⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,⟨Z3390,Z7015,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z4928,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1755 114),(R Z5563 u109 109),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u57 Z2525 57),(R Z6513 u88 88),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3710,(R Z7198 u80 80),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36155 ok36155)
