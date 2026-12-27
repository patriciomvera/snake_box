import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s9234 : Store4 := (node (node (node (node (node (lf 155653) (lf 66527500738633) (lf 155653) (lf 155653)) (node (lf 46732801155093) (lf 3522869) (lf 46732801155093) (lf 46732801155093)) (node (lf 1351104630041640972) (lf 16107044904) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410282221763) (lf 84671790792716) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 4630618117) (lf 140203907735783) (lf 4630618117) (lf 4630618117)) (node (lf 48932092846101) (lf 3359067) (lf 48932092846101) (lf 48932092846101)) (node (lf 11879678096) (lf 524340) (lf 11879678096) (lf 11879678096)) (node (lf 6376005711) (lf 10066788374) (lf 6376005711) (lf 6376005711))) (node (node (lf 13422952585) (lf 17114710238) (lf 13422952585) (lf 13422952585)) (node (lf 87971467575436) (lf 524295) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414162721943142426) (lf 16107044928) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865689) (lf 122056797306916) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 2214731789) (lf 3178765) (lf 2214731789) (lf 2214731789)) (node (lf 55528894341157) (lf 11543085096) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 14630715482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 852038) (lf 57731139018789) (lf 57731139018789)))) (node (node (node (lf 1204359) (lf 66528037642281) (lf 1204359) (lf 1204359)) (node (lf 1278101) (lf 3547567) (lf 1278101) (lf 1278101)) (node (lf 97318390243469) (lf 8053882920) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398221003) (lf 9395699724) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 319495) (lf 1974385) (lf 319495) (lf 319495)) (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387139475112869924) (lf 983092) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040845519) (lf 10737877024) (lf 16040845519) (lf 16040845519))) (node (node (lf 80999653353768227677749252) (lf 1040449) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2080595991) (lf 327704) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1080990361923141696) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 11408965674) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 5435957257) (lf 3162383) (lf 5435957257) (lf 5435957257)) (node (lf 126455045701766) (lf 426024) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874311) (lf 16107110512) (lf 57729796874311) (lf 57729796874311)) (lf 1892455))) (node (node (node (lf 1597587) (lf 1630361895557480490) (lf 1597587) (lf 1597587)) (node (lf 117657878806662) (lf 3260743) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228243499) (lf 11543150636) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 122055186694156) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 1368199) (lf 1974448) (lf 1368199) (lf 1368199)) (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (node (lf 12752044182) (lf 13690830912) (lf 12752044182) (lf 12752044182)) (node (lf 6107603027) (lf 93469494558756) (lf 6107603027) (lf 6107603027))) (node (node (lf 112711552868493) (lf 3195139) (lf 112711552868493) (lf 112711552868493)) (node (lf 2886000675) (lf 688152) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1080973869248708680) (lf 4765294659) (lf 4765294659)) (node (lf 14899962010) (lf 655416) (lf 14899962010) (lf 14899962010))) (node (node (lf 10805715081) (lf 3277079) (lf 10805715081) (lf 10805715081)) (node (lf 1400875) (lf 131948912050216) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 131949449314404) (lf 44535120437257) (lf 44535120437257)) (lf 66527500755045))) (node (node (node (lf 1409359877) (lf 15772237994) (lf 1409359877) (lf 1409359877)) (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695672361) (lf 94566053576748) (lf 62125695672361) (lf 62125695672361)) (node (lf 13758922892) (lf 9932570644) (lf 13758922892) (lf 13758922892))) (node (node (lf 79791760605869320014209030) (lf 679987) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15944730714125) (lf 3187075) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023593) (lf 14630469696) (lf 66524816023593) (lf 66524816023593)) (node (lf 122610110881943) (lf 11006427172) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 81605370723245044590002182) (lf 3211529) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351717) (lf 10469310492) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1080976068808933452) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 15972810808) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1543675923) (lf 3457325) (lf 1543675923) (lf 1543675923)) (node (lf 128654404575394) (lf 1080973869248479272) (lf 128654404575394) (lf 128654404575394)) (node (lf 119310502109321) (lf 9127378952) (lf 119310502109321) (lf 119310502109321)) (lf 66527500754985)))) (node (node (node (node (lf 548869) (lf 66527500738601) (lf 548869) (lf 548869)) (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292645) (lf 983080) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 87970325725196) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 4630683653) (lf 140203907735759) (lf 4630683653) (lf 4630683653)) (node (lf 31338296188937) (lf 3473755) (lf 31338296188937) (lf 31338296188937)) (node (lf 16107577516) (lf 109957874253876) (lf 16107577516) (lf 16107577516)) (node (lf 7449747535) (lf 90170288537626) (lf 7449747535) (lf 7449747535))) (node (node (lf 106507) (lf 17114710206) (lf 106507) (lf 106507)) (node (lf 87971467526284) (lf 1105984) (lf 87971467526284) (lf 87971467526284)) (node (lf 12752216234) (lf 983104) (lf 12752216234) (lf 12752216234)) (node (lf 1777878) (lf 11006705700) (lf 1777878) (lf 1777878))) (node (node (lf 3288473613) (lf 3195149) (lf 3288473613) (lf 3288473613)) (node (lf 1351842) (lf 1080958476085461032) (lf 1351842) (lf 1351842)) (node (lf 98531217785703672605851654) (lf 16107044964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339076) (lf 852048) (lf 1603338648727339076) (lf 1603338648727339076)))) (node (node (node (lf 1335431) (lf 62129453998121) (lf 1335431) (lf 1335431)) (node (lf 10256524826167014998022) (lf 3162439) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96768634470540) (lf 1080990361923141672) (lf 96768634470540) (lf 96768634470540)) (node (lf 1053962173398212802) (lf 107761535320076) (lf 1053962173398212802) (lf 1053962173398212802))) (node (node (lf 581639) (lf 7584161841) (lf 581639) (lf 581639)) (node (lf 85231410240267290920763402) (lf 3539301) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1387139475112869908) (lf 8053882932) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553901283135817486237712) (lf 107762877497376) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 81000833945388945089052676) (lf 991345) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228112411) (lf 5637668888) (lf 4228112411) (lf 4228112411)) (node (lf 17114325179) (lf 131949449314368) (lf 17114325179) (lf 17114325179)) (node (lf 1558297154224275530) (lf 11811618864) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 5436088337) (lf 3211535) (lf 5436088337) (lf 5436088337)) (node (lf 57727112241161) (lf 131948911951912) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 17046683768) (lf 44535120453641) (lf 44535120453641)) (lf 57731273252903))) (node (node (node (lf 1597603) (lf 15973834954) (lf 1597603) (lf 1597603)) (node (lf 18143619768341) (lf 3342663) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 1080958476085526572) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 9396092940) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 1122313) (lf 974947) (lf 1122313) (lf 1122313)) (node (lf 119857237680274) (lf 3482023) (lf 119857237680274) (lf 119857237680274)) (node (lf 35737953542185) (lf 117653516222528) (lf 35737953542185) (lf 35737953542185)) (node (lf 1531272257522516036) (lf 11006312484) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 112711552966797) (lf 3227907) (lf 112711552966797) (lf 112711552966797)) (node (lf 11208532131) (lf 983064) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 109959216660552) (lf 5033746499) (lf 5033746499)) (node (lf 14698496154) (lf 14496235576) (lf 14698496154) (lf 14698496154))) (node (node (lf 11879456905) (lf 3162395) (lf 11879456905) (lf 11879456905)) (node (lf 58827831877675) (lf 8053588008) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 1080990362460094566) (lf 57729259970569) (lf 57729259970569)) (lf 57731273498665))) (node (node (node (lf 2483101701) (lf 1957999) (lf 2483101701) (lf 2483101701)) (node (lf 48930482233365) (lf 3391829) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446957) (lf 11543543852) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 107762072190996) (lf 1695823) (lf 1695823))) (node (node (lf 9664798854) (lf 8121147479) (lf 9664798854) (lf 9664798854)) (node (lf 18143888187405) (lf 3219847) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 819264) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 111061680865316) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 29140078370853) (lf 10469507100) (lf 29140078370853) (lf 29140078370853)) (node (lf 13423386818) (lf 14362001492) (lf 13423386818) (lf 13423386818)) (node (lf 139652943790286) (lf 13153992772) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (node (lf 128655344107691) (lf 109959216431144) (lf 128655344107691) (lf 128655344107691)) (node (lf 13490487432) (lf 9127460872) (lf 13490487432) (lf 13490487432)) (lf 66528037642341)))) (node (node (node (node (lf 548883) (lf 57731139051561) (lf 548883) (lf 548883)) (node (lf 1220754) (lf 3391803) (lf 1220754) (lf 1220754)) (node (lf 97318390292621) (lf 126450683117608) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300482) (lf 90169349013516) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 73735) (lf 140203773485287) (lf 73735) (lf 73735)) (node (lf 48930482233353) (lf 3375461) (lf 48930482233353) (lf 48930482233353)) (node (lf 16107577488) (lf 109959216431156) (lf 16107577488) (lf 16107577488)) (node (lf 7449731147) (lf 10335223834) (lf 7449731147) (lf 7449731147))) (node (node (lf 221195) (lf 17114579134) (lf 221195) (lf 221195)) (node (lf 2214846491) (lf 524299) (lf 2214846491) (lf 2214846491)) (node (lf 12752216218) (lf 17046683712) (lf 12752216218) (lf 12752216218)) (node (lf 1777864) (lf 130852890460196) (lf 1777864) (lf 1777864))) (node (node (lf 5435957261) (lf 3244301) (lf 5435957261) (lf 5435957261)) (node (lf 1409189) (lf 94566053412904) (lf 1409189) (lf 1409189)) (node (lf 98531217821735768226848774) (lf 983140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727339044) (lf 792723698129174564) (lf 1603338648727339044) (lf 1603338648727339044)))) (node (node (node (lf 1597575) (lf 66527500509225) (lf 1597575) (lf 1597575)) (node (lf 84023517438318590189256710) (lf 3211591) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 95119165653132) (lf 126451891093544) (lf 95119165653132) (lf 95119165653132)) (node (lf 1679437) (lf 111060070252556) (lf 1679437) (lf 1679437))) (node (node (lf 1122439) (lf 1974510) (lf 1122439) (lf 1122439)) (node (lf 85232590831888008332066826) (lf 3359083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1387139475112755220) (lf 12482773050) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12396716465226540187664) (lf 10738073632) (lf 12396716465226540187664) (lf 12396716465226540187664))) (node (node (lf 81000834017446539126980612) (lf 991297) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6375596059) (lf 524312) (lf 6375596059) (lf 6375596059)) (node (lf 17047216314) (lf 109957874352200) (lf 17047216314) (lf 17047216314)) (node (lf 1558297154224275482) (lf 13153894456) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 9731940489) (lf 3260687) (lf 9731940489) (lf 9731940489)) (node (lf 57727112224777) (lf 8053489704) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1080990361923141732) (lf 57729259986953) (lf 57729259986953)) (lf 1892518))) (node (node (node (lf 106663500726406) (lf 15973834922) (lf 106663500726406) (lf 106663500726406)) (node (lf 13745439023113) (lf 3178833) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 94566053478444) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 130851279847436) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 79791760533807327459983364) (lf 974931) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 688192) (lf 66524816023605) (lf 66524816023605)) (node (lf 1531272257522515988) (lf 104464611000356) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 11476967587) (lf 139646433263640) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1080973869785677896) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 14898937912) (lf 1826911) (lf 1826911))) (node (node (lf 11879587985) (lf 3195163) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 109956800512040) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 9127264264) (lf 48933703852041) (lf 48933703852041)) (lf 66528037642343))) (node (node (node (lf 4630585349) (lf 132507192090855) (lf 4630585349) (lf 4630585349)) (node (lf 31337759285257) (lf 3473749) (lf 31337759285257) (lf 31337759285257)) (node (lf 62126769446953) (lf 94566053871660) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465227) (lf 9932767252) (lf 5436465227) (lf 5436465227))) (node (node (lf 109960827576454) (lf 13872496543862660726840) (lf 109960827576454) (lf 109960827576454)) (node (lf 88521223397517) (lf 3416479) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 15435874368) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 48934106603545) (lf 11006509092) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 13825605766) (lf 3260681) (lf 13825605766) (lf 13825605766)) (node (lf 55528357437477) (lf 900805694092541980) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691822274) (lf 983124) (lf 13691822274) (lf 13691822274)) (node (lf 6913040483) (lf 13154189380) (lf 6913040483) (lf 6913040483))) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 112158239719464) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 9127657480) (lf 58829979623499) (lf 58829979623499)) (lf 62129454227529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 66528037642313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10470203538) (lf 3350935) (lf 10470203538) (lf 10470203538)) (node (lf 95119232770189) (lf 131948912345128) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053955576194228418) (lf 91268860657676) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 188423) (lf 1144045712696983758) (lf 188423) (lf 188423)) (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 819252) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 90170691190816) (lf 14966972619) (lf 14966972619))) (node (node (lf 352267) (lf 1040505) (lf 352267) (lf 352267)) (node (lf 2214846487) (lf 1106040) (lf 2214846487) (lf 2214846487)) (node (lf 12550750362) (lf 131948912345152) (lf 12550750362) (lf 12550750362)) (node (lf 1794139) (lf 11140530214) (lf 1794139) (lf 1794139))) (node (node (lf 2214731785) (lf 3326221) (lf 2214731785) (lf 2214731785)) (node (lf 56627600613411) (lf 109955995041832) (lf 56627600613411) (lf 56627600613411)) (node (lf 1646665) (lf 15704457322) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 90166933258276) (lf 1603336999258325028) (lf 1603336999258325028)))) (node (node (node (lf 1335443) (lf 1630363545429098538) (lf 1335443) (lf 1335443)) (node (lf 14429642899) (lf 3227975) (lf 14429642899) (lf 14429642899)) (node (lf 96768634421388) (lf 131949449314344) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388921925) (lf 9395896332) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 1237127) (lf 16175186096) (lf 1237127) (lf 1237127)) (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (node (lf 1556630) (lf 12483231802) (lf 1556630) (lf 1556630)) (node (lf 5839167571) (lf 91270471270436) (lf 5839167571) (lf 5839167571))) (node (node (lf 95118293082253) (lf 925761) (lf 95118293082253) (lf 95118293082253)) (node (lf 1319056) (lf 6711410712) (lf 1319056) (lf 1319056)) (node (lf 1597507) (lf 109959216529480) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 573496) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 11879456909) (lf 3162391) (lf 11879456909) (lf 11879456909)) (node (lf 57727649128457) (lf 524328) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 126451891093604) (lf 57729796874309) (lf 57729796874309)) (lf 62129454243941))) (node (node (node (lf 872488965) (lf 130857655943338) (lf 872488965) (lf 872488965)) (node (lf 18143619768329) (lf 3244369) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 11543248940) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758972044) (lf 90169885884436) (lf 13758972044) (lf 13758972044))) (node (node (lf 79791760605864921497911300) (lf 974899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 18143888236565) (lf 3408249) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119913) (lf 14362001472) (lf 66524279119913) (lf 66524279119913)) (node (lf 1761367) (lf 107763145932836) (lf 1761367) (lf 1761367))) (node (node (lf 112160656195725) (lf 3178761) (lf 112160656195725) (lf 112160656195725)) (node (lf 11476983971) (lf 900805692213231644) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 112158239916108) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 852024) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 109957874253864) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 107761266884616) (lf 57729796874249) (lf 57729796874249)) (lf 62129454243881))) (node (node (node (lf 1409392645) (lf 140203907735787) (lf 1409392645) (lf 1409392645)) (node (lf 48929945329673) (lf 3539285) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030833297) (lf 1080958476622889004) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465223) (lf 118757188632596) (lf 5436465223) (lf 5436465223))) (node (node (lf 13422895238) (lf 140203773386943) (lf 13422895238) (lf 13422895238)) (node (lf 88521223348365) (lf 3383707) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 15704342592) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882073) (lf 118758262374436) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1140957193) (lf 3326217) (lf 1140957193) (lf 1140957193)) (node (lf 55528894308389) (lf 900805695434719260) (lf 55528894308389) (lf 55528894308389)) (node (lf 13691846853) (lf 14362280022) (lf 13691846853) (lf 13691846853)) (node (lf 7181475939) (lf 655430) (lf 7181475939) (lf 7181475939))) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458404) (lf 819240) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416455883) (lf 81373255860236) (lf 120410416455883) (lf 120410416455883)) (lf 62129454227497)))))
set_option maxRecDepth 524288 in
private def p9234 : Prog := (q (q (ReplayFast.packedGroup 6 0x1de1ca8215034604d40d5818f0719008600280fd005a008202dc0a30765008600e8045006a005c12c80b50176098404380210739011604c808501cd004607c83a8801302141cb400581f20274002806907a1001600483f70336004403e83a100fe0e940648045013a01dc08f80cf0752025c0978089018204141e4828f04460f6408980048023002408f805d00b6027407c82b107660f44034801101da056c1e6817307ad016e04e80f901ce047c04a809907420ea402d802e81db027400d819b006600441148167006a097c12881ab031a0762073c0f90731027608f83ed021900de01a8037013a03b41d94007804a09b412d8007005600d401b80e703d2027401883c6808306c417a402d823e059c01683e307be05b4020837a821b03e41ba406d80260432016c167005a05bc0b883eb06f900b60b3802d00da050c0b4817706f100b60b3811f02be059c1ee8177005a0dda0afc15f032e05540ad41d982ba05ea0a1c37d07c605ac1f040a185d20c9c06e8310813f0ad415c831a8137050c04f809b01420ea40388374832b06540ae41d3869e0c9404182de839b076412041b185ce020c16b417d844a0852027c04f021d050e169824d0599031e0d483f8815f06c40ef815903c605f405740b7818e02dc184830f03de0c3207dc30905da038417240db81b6037419540c7818e03ec18381f5060903ee0f881fb0615031e0fc820304120db205bc0b706e207dc1b740b783e607fc1b94093840a0dc2048c01b0069022e0ce81aa80f3006403d80b700ce02b40a1803480c3084c07d404d843e0852001c0930005007e030801e804f01f40484005804e022a001c0c700f1000604b800302d609c41448005000201320dfc08304d106ce113822c828709d412c40c38186030403f808481ff03cc07f413984a6083a046c21d042900560aa801480f301e404640f9827203e41a1813705dd04e619482e902720c82099c2c7066606fc16540b18162074a098c0e101be0b92088c201040607ec17c40a784060bc2040c1b30251003e0da800f057e0d94007c06b014e050c12681a10262093c00782cd037202040e08085073d029e0a1811106c204cc0a5836703be090c122821b03aa051405381cd05460a6411c820e83670a1c0f340af83660a92007c00f015d061e1268330826b069c0c3411183ae0442099c36103620d7207cc13502660c0a057c0af01f1050e16e80af012204c60a5814302610b760a58144847303c411c42b581c20ad20a1c0d7028503e607c8146825b0aa409642db849a0b1e0dd833685870d9415fc24d06750aee12683168573036c17f42b581be0b82159c24d05b50abe12781b4850701641b3424f8296091211cc14b0285081e103824f049a0da2103c34304960d020dac1b5039709341238344836b0d0c124836a83430ca4095c24d0641034615b8255050604ac11c81b480cb01940e5813e80d70d74126833480b3093419f404981960162001c069000500a601480d0803f007c024404380d6068200bc0170085058e02f81628203038408041db835208fc0ed41fd83fa081a14dc07302490a46191834d01060b72105c20706a6082417b42078416081c18440d781ae03e20dec1bd037e0d72059c1cf016503a614882c281a3011c06880e885230934163425d80a606620b0c18d02b905060a0829a80070974148816b02c2000c01a406d80da00b2129c25304f50aae125824d06810a060ef81e2846b08d411b828083cb077c0f2814182820aaa110c22104590ab60a4824285530794143c28704fd0a7e0ef81e4850306d40958281053d0436071810c84cb0a1c0f141e1802e00d4132816282e705cc07681e105ed079e0ef81e6809b01340b0429b83ba07920a0c2810251044605881d081ef03dc0a14065824e0502024c0bb009101361fd803480430194010819300990166023811100b109061118240842f087c10b428f828e0532017c02f00b906b6093813c834306840d6404380860a3a144c0c70535058e02183f2806f009401b4035804a00d201cc02500710136021804c815b0114056402b8056058a024c04300910586015816082cb00ac0b2408d804e0232003c2b5000d0a06144828085330acc157428785660aa2129c2bf05590946143829881d30aec074400784a6001a074c251000d02ae06280aa806300c40744091805e0242055c04500f602dc0554279856609e2139c2b904e500f6009815c805b00b401e403b805a00ea1fdc28b04ad0fe603a805c87ef047c02e405b80b6033a1fac03100b90fce00b804c857b0674012815302d6058a150c06f04610a6e012809701190a4e01781b9012109ae143829280b304ec02c826b01550a3e012805f009200d4132c25b04c90a1615e8284824301bc084812085070af414d4269824e04aa09fc127025102a60548127027d096e15a825a827f04a40e5813e84c70afc14142618576098a025c059009609a415c826084db0ad4147408b80b209b4138808a84df0ae41374275857609d2145c2b9051509ae13a82bb04d500ee036803a807f00b401f427d8442090a0e5c1cb0505095615e827c83970afc13d41b384aa0a840e541af835e06ca1f8c02d00e600ea158c00f01c509c615882708317069c0c543ef83520172038c07107db00b401d43eb805a01cc01e43e980ea0492153c2bd054d) (ReplayFast.packedGroup 6 0x39401b8008800f003c14182bf000e0adc1538049053e0684126802a801f0afc0d080f9001e001c15b8255002a01ac0148013037e037c16c401580b200e4008400f800e0adc142800f0556005c01c8149009a03c40d081ad0029003e0078007056e0a9c024824d05060afc140815704ba015a007c2bb001e0afa009c1a1027e0052003c04901f2091c12682ab068a068400981cd0676001c18b806b003600b401880d9009e0aca00dc24d00a9004e02480f9049a0cdc11d81330479003e0da8007840e068407080f9000e0934159800f002e00e40a48015027e049c13d801d04c60cf4010813c801f0b0416281a101fa003c19f801503be008c012400781fa09340e581a1006e004c00882ef000e0cfc0ef801b010601aa003c1a101f2005c01c8007029200540548338805b012407c823d00a608cc1544019811200ec03880c2800f001c00c402381c2077c09380f3027e0194040827f04f6008c13c829904c6040407f820f042206b403180b9032204540d280cb0095009607980f904d2019c02f827a802b0cb4126832e800f0054003802d03020abc0128146802b00b400a81cf055d00560e88015045a08fc0a24015805a060c0bf81b3002a035c0f6402d832e02c400a82a1005900561578003002a00bc0874015802a0abc01e8107032d00f6001810b005f0144020822e802b05fc0178003007a014400a402f82fe00f402180510562043a00ac10b033203d400a40118022092c008804701f200bc02e80e507cd00be017801182460044072806901f20f92036c0e5078601a607d806901b604c418a40698612036c18e406781e604e4134406184560c0202fc26304360ab40d6405d80be0174171405f81ba03841754059829603da010c0f102f9004e15f80f9030e004c0e5814b0092093412781d5055609f400b806b0506008405781d70671004e126812b0026012402c832d024e00ac0f24013849a0bbc12581a101be072c1968127027e007413d826300be004c1a4405f84420cf202ec0df062500c6041823501a208f2008c0110061016e01d83f102150046008834b0022046418c4021849a01ac161833700ae008419e40578662056419a405580aa0b32027c043009e00f202ac1c10669014e0948237047900060338000803704dc00d402f849600ba024c2c3049a080c177402f849a00ba023c24b06c501160378124802b03a400a404381d20fda020c0e907dd00f6074805c8033087c0c18061003100e60a58016806f027c0504035806a04441058351041a0c1a01ac03506aa024c187403583fa082c0ff82fa80670bf41ac81ff06ad004608b811d063d002e008800a80630c3c172811b05e500be1a380a7069500b602a81968057037c1774029849a0cb2009c2250486004c10a4025839e062a010c1dd03e206ec0d782650539004e0a480128003067c000401d83e2050200dc0df040604b200cc183042d005e10f8242802703c409e4011837a00440e0835a802306f41af400b85a60b6c168400783060862002c3bd076e064c1c24003813a047c0678007000a08a407c83a900ce0214073809901360f4c0e2816707a20244005825f04de0944001804307a9000e0e18293036e000c1d0400b80ce006c12b800b07a602940ba809080170a5412b8067038607140b380350086025c1ea81b90741001e0168007001a00440038009020601b4002811f01fa08a400b80130326002a009c0690025005e034815d031a004e0f0816304ce03e404280e704a202540d583a1033600ba008c0f907a1003607c8388801703e41e6400981f20eca003c011001604240048033000a047c11483b902d608b41e1800702f6003401581d30522080c020400d82120ee4114811f000a00240058011045a0f0c00383b702a200740b5819f020a0ec401280b5017a02fc1d18147072e01ec01b804904b20ed4014814d075e088c1fa400782d6067c08481050762011c01083bb02a6004c01e815d00ae003405a80bd017e031c1d18397078201ec00c81c9019a001c13b80ac8027063402981ab010e0a5c1cb825b003200da008c1090779002e084806907790026004806700be0e9c0908382801300b4009800501fa00241de83db075a04840818045071e01b40b081e08013004c00280fd001200c400583ab0716011400b80b50176021c1cd400b8022038c069800b020601b40ae818d000a03f40228039010e07841bf8019006a097c128805a807301b40ae818d01fa02d400b838700b60a5c12d803901d60e4a02dc2290356066c1fb4031874e0e1402d8017016a02ec015c087072d00260098109076e0024010c155032900260098109076e0e9c02d800504520eec010803500320022010c19d04ae097c14582510356063401e83b9057a0f0c0f481eb00620eba009c22902ae0074008802102120ef40b8805b006a096c12f8297002601f41dd40138212016c01a825704e60ef408283b1000a08a4135825100860f040d3802b0026063412e81ab010e02cc0d1839707460f1405581db02760ed2009c013078500ae0e381cf00ee0e8a009c1850312004c0a783b9011a00c40cf802b03d60eba03bc0c500f20022010c011003a055c0028229033200841c7838502e2040c022806d006a097c1288043072201dc0d4807d071a06140e381cf070203040628079010e0dfa03ec18f0115)) (q (ReplayFast.packedGroup 3 0x26004809b0006001c00083bf00d200ec0874009800e00640008009021e000c007400b807e001a004c03b000f001c0008230800f03e41ba83d700020f2c077806080030004001c0f900920f5a000c0070002000c0344001800e0004001c0030249000600080e50016070c1df400780ea01cc07c800107ae002416982c9000e080c16a8249059d00261d4810d0132002401380e68013004c1d0400180120fa407c80150022011414d80fd002e03e40f481b702ce043400683a907a20f3c0cf800102ca0e84146808f04c2021400f80e6802f00d41eb401581f2002405b83d680270dd404b83a8801f01a41cb40098006) (ReplayFast.packedGroup 1 0xe000407280e301aa016a000c00b0006001c000800902f208c401d810f033201b403480050065)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9234 : (runProg 5 (evenMask 217) (s9234,get4 s9234 0) p9234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  intro h48 h64 h66 h69 h76 h79 h84 h87 h91 h96 h99 h104 h112 h116 h122 h123 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u58 := (R u122 Z2965 122)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u126 (R u122 Z3200 122) 126)
  have u118 := (R u126 (R u122 Z3204 122) 126)
  have u110 := (R u126 (R u122 Z3205 122) 126)
  have u94 := (R u126 (R u122 Z3206 122) 126)
  have u124 := (R u126 (R u122 (R u121 Z2992 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2996 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2998 121) 122) 126)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have good : Claims4 f s9234 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z456,Z3570,Z456,Z456⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5175 u48 48) u84 84) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1902,(R u122 Z6038 122),Z1902,Z1902⟩⟩,⟨⟨(R u1 Z42 1),Z2856,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z562,Z3733,Z562,Z562⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u7 Z1986 7),(R u122 (R Z6194 u92 92) 122),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4441 u48 48) u96 96) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5635 u48 48) u96 96) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2258,(R u122 Z6390 122),Z2258,Z2258⟩⟩,⟨⟨(R u7 Z336 7),Z3372,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z882,(R (R (R Z5066 u48 48) u84 84) u112 112),Z882,Z882⟩,⟨Z1787,(R (R (R Z5821 u48 48) u112 112) u124 124),Z1787,Z1787⟩,⟨Z2576,(R u122 (R (R Z6646 u99 99) u116 116) 122),Z2576,Z2576⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z492 u66 66) u76 76) u90 90) u106 106),Z3620,(R (R (R (R Z492 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z492 u66 66) u76 76) u90 90) u106 106)⟩,⟨Z1114,(R (R (R Z5181 u84 84) u114 114) u124 124),Z1114,Z1114⟩,⟨(R Z1921 u69 69),(R u122 (R Z6062 u92 92) 122),(R Z1921 u69 69),(R Z1921 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z609,Z3780,Z609,Z609⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R u122 (R Z6310 u92 92) 122),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨Z268,(R u64 (R u62 Z3268 62) 64),Z268,Z268⟩,⟨(R u7 Z716 7),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5644 u96 96),Z1553,Z1553⟩,⟨Z2310,(R u122 (R Z6454 u92 92) 122),Z2310,Z2310⟩⟩,⟨⟨(R u7 Z341 7),Z3382,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1824,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1824,Z1824⟩,Z2613⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2744 u54 54) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z541 u76 76) u79 79),Z3647,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u7 Z1143 7),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,(R u122 Z6090 122),Z1931,Z1931⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z635,Z3823,Z635,Z635⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u57 Z2089 57),(R u122 Z6354 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨Z289,Z3319,Z289,Z289⟩,⟨(R u1 Z823 1),(R (R (R (R Z4861 u48 48) u76 76) u106 106) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5695 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R u122 (R (R Z6550 u92 92) u104 104) 122),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z3427,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1023,(R (R Z5124 u84 84) u96 96),Z1023,Z1023⟩,⟨Z1831,(R (R Z5860 u114 114) u124 124),Z1831,Z1831⟩,Z2668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z2770 u113 113) u118 118) u125 125),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z557,Z3696,Z557,Z557⟩,⟨Z1195,(R (R Z5245 u96 96) u124 124),Z1195,Z1195⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R u122 (R Z6130 u92 92) 122),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩⟩,⟨⟨Z166,(R u57 Z2947 57),Z166,Z166⟩,⟨Z657,Z3866,Z657,Z657⟩,⟨Z1412,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1412,Z1412⟩,⟨Z2222,(R u122 (R Z6374 u99 99) 122),Z2222,Z2222⟩⟩,⟨⟨(R u7 Z317 7),Z3352,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z864,(R (R (R Z4914 u48 48) u84 84) u112 112),Z864,Z864⟩,⟨Z1729,(R Z5750 u124 124),Z1729,Z1729⟩,⟨Z2444,(R u122 (R Z6566 u92 92) 122),Z2444,Z2444⟩⟩,⟨⟨(R u1 Z389 1),Z3531,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5135 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1859,(R u122 (R Z6002 u99 99) 122),Z1859,Z1859⟩,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2681,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z459,Z3589,Z459,Z459⟩,⟨Z1103,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z1103,Z1103⟩,⟨Z1905,(R u122 Z6042 122),Z1905,Z1905⟩⟩,⟨⟨(R u1 Z44 1),Z2859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z563,Z3738,Z563,Z563⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5357 u90 90) u114 114),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u7 Z1987 7),(R u122 Z6238 122),(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4442 u48 48) u96 96) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R u122 (R Z6394 u116 116) 122),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),Z3373,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R Z5070 u84 84),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,⟨Z1788,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1788,Z1788⟩,⟨(R (R Z2581 u54 54) u58 58),(R u122 (R (R Z6682 u104 104) u116 116) 122),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2685,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z514 u27 27),Z3642,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5184 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1923 u69 69),(R u122 Z6070 122),(R Z1923 u69 69),(R Z1923 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z2896 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z620,Z3783,Z620,Z620⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5406 u90 90) u114 114) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2053,(R u122 Z6318 122),Z2053,Z2053⟩⟩,⟨⟨Z269,(R u64 (R u62 Z3275 62) 64),Z269,Z269⟩,⟨(R u7 Z719 7),(R (R (R Z4828 u76 76) u96 96) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1592 91),(R (R Z5650 u96 96) u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R u122 (R Z6494 u92 92) 122),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z3384,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z980,(R (R Z5085 u84 84) u90 90),Z980,Z980⟩,⟨Z1825,(R (R (R Z5852 u48 48) u112 112) u124 124),Z1825,Z1825⟩,Z2623⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z2766 u113 113) u118 118) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z547,Z3651,Z547,Z547⟩,⟨(R u7 Z1145 7),(R Z5205 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,(R u122 (R Z6094 u116 116) 122),Z1937,Z1937⟩⟩,⟨⟨Z141,(R u57 Z2939 57),Z141,Z141⟩,⟨(R (R Z647 u69 69) u79 79),Z3830,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1405,(R (R Z5608 u96 96) u106 106),Z1405,Z1405⟩,⟨(R (R Z2157 u46 46) u58 58),(R u122 (R Z6362 u92 92) 122),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨Z293,Z3321,Z293,Z293⟩,⟨(R u65 Z840 65),(R (R (R (R Z4887 u48 48) u76 76) u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5696 u114 114) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R u122 (R Z6554 u92 92) 122),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3441,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1032,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1032,Z1032⟩,⟨Z1834,(R Z5866 u124 124),Z1834,Z1834⟩,Z2670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z559,Z3708,Z559,Z559⟩,⟨Z1197,(R (R (R Z5292 u48 48) u112 112) u114 114),Z1197,Z1197⟩,⟨Z1977,(R u122 Z6138 122),Z1977,Z1977⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R u57 Z3021 57),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z663,Z3868,Z663,Z663⟩,⟨Z1461,(R (R (R (R Z5632 u48 48) u96 96) u112 112) u114 114),Z1461,Z1461⟩,⟨Z2245,(R u122 Z6378 122),Z2245,Z2245⟩⟩,⟨⟨(R u71 Z322 71),Z3353,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z875,(R (R (R Z4984 u48 48) u96 96) u112 112),Z875,Z875⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z5754 u48 48) u106 106) u112 112),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,⟨(R (R Z2451 u79 79) u112 112),(R u122 (R Z6610 u104 104) 122),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3563,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5136 u84 84) u124 124),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R u122 (R Z6010 u104 104) 122),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z490 u66 66) u76 76) u90 90) u106 106),Z3591,(R (R (R (R Z490 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z490 u66 66) u76 76) u90 90) u106 106)⟩,⟨Z1105,(R (R Z5178 u84 84) u114 114),Z1105,Z1105⟩,⟨(R Z1919 u69 69),(R u122 Z6046 122),(R Z1919 u69 69),(R Z1919 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z2862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z564,Z3775,Z564,Z564⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5361 u90 90) u124 124),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u7 Z1993 7),(R u122 (R Z6254 u92 92) 122),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z707 7),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z5637 u48 48) u96 96) u112 112),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R u122 Z6398 122),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩⟩,⟨⟨(R u7 Z338 7),Z3375,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),(R (R Z5071 u84 84) u124 124),(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z916 u66 66) u84 84) u90 90) u114 114)⟩,⟨Z1790,(R (R (R (R Z5841 u48 48) u112 112) u114 114) u124 124),Z1790,Z1790⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7512 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z515,Z3644,Z515,Z515⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5185 u84 84) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1924,(R u122 Z6078 122),Z1924,Z1924⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z621,Z3801,Z621,Z621⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2055 u48 48),(R u122 (R Z6330 u104 104) 122),(R Z2055 u48 48),(R Z2055 u48 48)⟩⟩,⟨⟨Z270,(R u64 (R u62 Z3277 62) 64),Z270,Z270⟩,⟨(R u7 Z720 7),(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5666 u106 106) u114 114),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R u122 (R Z6538 u92 92) 122),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3386,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z986,(R (R (R Z5086 u84 84) u90 90) u124 124),Z986,Z986⟩,⟨Z1828,(R Z5854 u114 114),Z1828,Z1828⟩,(R (R (R (R Z2663 u99 99) u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z548,Z3689,Z548,Z548⟩,⟨(R u7 Z1149 7),(R (R Z5206 u90 90) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R u122 Z6098 122),Z1957,Z1957⟩⟩,⟨⟨Z163,(R u57 Z2940 57),Z163,Z163⟩,⟨Z652,Z3854,Z652,Z652⟩,⟨Z1407,(R (R (R (R Z5610 u48 48) u96 96) u106 106) u112 112),Z1407,Z1407⟩,⟨(R (R Z2159 u46 46) u58 58),(R u122 Z6366 122),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3341,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u65 Z843 65),(R (R Z4893 u76 76) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5705 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R u122 (R Z6558 u92 92) 122),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z368 71),Z3443,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,(R (R Z5128 u84 84) u106 106),Z1054,Z1054⟩,⟨Z1836,(R u122 (R Z5990 u92 92) 122),Z1836,Z1836⟩,Z2671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z560,Z3712,Z560,Z560⟩,⟨Z1200,(R (R Z5301 u114 114) u124 124),Z1200,Z1200⟩,⟨(R u7 Z1981 7),(R u122 (R Z6150 u104 104) 122),(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z3095 u58 58),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z680,Z3875,Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5633 u48 48) u96 96) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2246,(R u122 (R Z6382 u104 104) 122),Z2246,Z2246⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z3355,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z877,(R Z4996 u114 114),Z877,Z877⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R (R Z5772 u48 48) u106 106) u112 112) u124 124),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,⟨(R u57 Z2509 57),(R u122 (R Z6622 u116 116) 122),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1076,(R (R Z5146 u84 84) u124 124),Z1076,Z1076⟩,⟨Z1879,(R u122 (R Z6022 u116 116) 122),Z1879,Z1879⟩,Z2678⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z491 u66 66) u90 90) u106 106),Z3613,(R (R (R Z491 u66 66) u90 90) u106 106),(R (R (R Z491 u66 66) u90 90) u106 106)⟩,⟨Z1108,(R (R Z5180 u84 84) u114 114),Z1108,Z1108⟩,⟨(R Z1920 u69 69),(R u122 Z6050 122),(R Z1920 u69 69),(R Z1920 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2877 u87 87),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z599,Z3776,Z599,Z599⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R u122 Z6294 122),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u64 (R u62 Z3265 62) 64),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z710 7),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5640 u96 96) u114 114),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2295,(R u122 (R Z6410 u92 92) 122),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z339 7),Z3380,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z921,(R (R Z5076 u84 84) u90 90),Z921,Z921⟩,⟨Z1818,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1818,Z1818⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7529 u92 92) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2741 u54 54) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z535 91),Z3645,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5190 u84 84) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1925,(R u122 (R Z6082 u104 104) 122),Z1925,Z1925⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z2928 u104 104) u118 118) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z631,Z3806,Z631,Z631⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R Z5570 u48 48) u112 112) u124 124),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,⟨(R u57 Z2086 57),(R u122 Z6350 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨Z287,(R u64 (R u62 Z3279 62) 64),Z287,Z287⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R Z4832 u76 76) u96 96) u114 114),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1659,(R (R Z5670 u106 106) u124 124),Z1659,Z1659⟩,⟨Z2336,(R u122 (R (R Z6542 u92 92) u99 99) 122),Z2336,Z2336⟩⟩,⟨⟨(R u71 Z363 71),Z3422,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z989,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z989,Z989⟩,⟨Z1830,(R (R Z5855 u114 114) u124 124),Z1830,Z1830⟩,Z2667⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2769 u118 118) u125 125),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z551,Z3691,Z551,Z551⟩,⟨Z1193,(R (R (R Z5240 u48 48) u96 96) u112 112),Z1193,Z1193⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R u122 Z6114 122),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩⟩,⟨⟨Z164,(R u57 Z2941 57),Z164,Z164⟩,⟨Z653,Z3859,Z653,Z653⟩,⟨Z1409,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1409,Z1409⟩,⟨Z2189,(R u122 Z6370 122),Z2189,Z2189⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3351,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u65 Z849 65),(R Z4909 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5741 u114 114) u124 124),Z1712,Z1712⟩,⟨Z2439,(R u122 (R (R Z6562 u92 92) u116 116) 122),Z2439,Z2439⟩⟩,⟨⟨Z387,Z3445,Z387,Z387⟩,⟨Z1058,(R (R Z5132 u84 84) u114 114),Z1058,Z1058⟩,⟨Z1837,(R u122 Z5998 122),Z1837,Z1837⟩,Z2673⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2853,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z561,Z3715,Z561,Z561⟩,⟨Z1224,(R Z5310 u124 124),Z1224,Z1224⟩,⟨(R u7 Z1984 7),(R u122 Z6154 122),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3257,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z689,Z3881,Z689,Z689⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5634 u48 48) u96 96) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2252,(R u122 Z6386 122),Z2252,Z2252⟩⟩,⟨⟨(R u7 Z335 7),Z3359,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z879,(R Z5000 u124 124),Z879,Z879⟩,⟨(R (R (R Z1764 u66 66) u106 106) u114 114),(R (R (R Z5800 u48 48) u112 112) u124 124),(R (R (R Z1764 u66 66) u106 106) u114 114),(R (R (R Z1764 u66 66) u106 106) u114 114)⟩,⟨(R u57 Z2512 57),(R u122 (R (R Z6634 u99 99) u104 104) 122),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3568,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z5172 u48 48) u84 84) u112 112) u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1899,(R u122 Z6030 122),Z1899,Z1899⟩,Z2679⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9234 ok9234)
