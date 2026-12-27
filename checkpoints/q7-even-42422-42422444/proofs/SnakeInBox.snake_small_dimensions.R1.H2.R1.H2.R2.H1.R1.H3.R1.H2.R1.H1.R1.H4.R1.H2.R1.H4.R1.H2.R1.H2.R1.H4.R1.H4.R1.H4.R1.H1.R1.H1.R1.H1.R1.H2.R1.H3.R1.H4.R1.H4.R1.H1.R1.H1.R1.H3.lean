import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s35492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774702701744422923) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 9371954890327439704108) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 134703328395332) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 972868784883367974) (lf 1958125) (lf 1958125))) (node (node (lf 900803497552822404) (lf 1053952273028038728) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 1035940071327039564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967054487) (lf 101164197216264) (lf 14967054487) (lf 14967054487)) (lf 17249067201)) (node (node (lf 11879587985) (lf 1008889885857480728) (lf 11879587985) (lf 11879587985)) (node (lf 12752224410) (lf 134702523547656) (lf 12752224410) (lf 12752224410)) (node (lf 14832853197) (lf 891797398547382298) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 14698111123) (lf 1116998268757737512) (lf 14698111123) (lf 14698111123)) (node (lf 5704818693) (lf 1103486373048336416) (lf 5704818693) (lf 5704818693)) (node (lf 13208400242012121219110) (lf 7010501426313609642016) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277145))) (node (node (node (lf 1597573) (lf 123154362794024) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9150503900445091135552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 1103512765488545886) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 7969885257028256448574) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 1117004867103031372) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 9371999943915899535436) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 738671712144752652) (lf 48933972287513) (lf 48933972287513)) (lf 3514795)) (node (node (lf 10201768068) (lf 8486367048604578218008) (lf 10201768068) (lf 10201768068)) (node (lf 17114341567) (lf 1103490769752735756) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 882795696850763812) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 6375596059) (lf 128649974677544) (lf 6375596059) (lf 6375596059)) (node (lf 13490512067) (lf 1103492970386636836) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261609034) (lf 828753601907441700) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 1008900880973791243) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 9150639008433912496192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 6272568599774962565128) (lf 13893198023) (lf 13893198023)) (lf 1007723)) (node (node (lf 647215) (lf 1035947767908483083) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 1144050653250650196) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454455960) (lf 6272586616372495335436) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3293455)) (node (node (lf 18143619768329) (lf 1035911484024717336) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926222913568) (lf 134703328952388) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517664) (lf 891820488291565636) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162439)) (node (node (lf 4362346527) (lf 7379562415175108132908) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852041) (lf 134702523826218) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 882806693040783396) (lf 7315742765) (lf 7315742765)) (lf 3162479))) (node (node (node (lf 581639) (lf 1035933474257109003) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 8265123239698251857992) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933443) (lf 7969732104954111623176) (lf 5704933443) (lf 5704933443)) (lf 1153055660864929980)) (node (node (lf 1187857) (lf 1117019160485757030) (lf 1187857) (lf 1187857)) (node (lf 12416508055) (lf 9150639029324633423974) (lf 12416508055) (lf 12416508055)) (node (lf 999920078253867162) (lf 7010555458514021908492) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391773)) (node (node (lf 101715094446217) (lf 900814488306286632) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 1103492969447112726) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 828753600967917590) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 1008894837821472912) (lf 8633995055385167888428) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99739700883462732043010058) (lf 134703329247300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 8191264186018032074788) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 981868287690473483) (lf 548869) (lf 548869)) (node (lf 335909) (lf 9371999926323713490988) (lf 335909) (lf 335909)) (node (lf 44535388872717) (lf 1103492972668338246) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105521) (lf 7453367404769078444074) (lf 2105521) (lf 2105521))) (node (node (lf 221195) (lf 1144024264971190283) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8265123241897275113548) (lf 1433647) (lf 1433647)) (node (lf 14161600663) (lf 7969849198544423469064) (lf 14161600663) (lf 14161600663)) (lf 2105569)) (node (node (lf 10134659219) (lf 1143997876691861528) (lf 10134659219) (lf 10134659219)) (node (lf 1581245) (lf 1103492968507588616) (lf 1581245) (lf 1581245)) (node (lf 69825498701915) (lf 765699907515662368) (lf 69825498701915) (lf 69825498701915)) (lf 3375405)) (node (node (lf 156132798840844) (lf 981894675969933352) (lf 156132798840844) (lf 156132798840844)) (node (lf 112163609419970) (lf 1103500666699710496) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040911047) (lf 7969741125347505913888) (lf 16040911047) (lf 16040911047)) (lf 3473755))) (node (node (node (lf 1204363) (lf 128651921014824) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1053947873035190336) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097415308) (lf 675621317093015560) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2040053) (lf 972885277557784644) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 123154631229524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1053962166686400596) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 101165003014156) (lf 66526963769369) (lf 66526963769369)) (lf 3227913)) (node (node (lf 1252013892092182534) (lf 7527172385566955733016) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 140200686117023) (lf 1103512759985618956) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587355) (lf 972867689398337572) (lf 17114587355) (lf 17114587355)) (lf 3162431)) (node (node (lf 10805829787) (lf 1035947767908483112) (lf 10805829787) (lf 10805829787)) (node (lf 15503843527) (lf 1103512761596231716) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176132714901618730) (lf 7010528450110397169700) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 8043699260418551283784) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 6272586614173472079880) (lf 16040714439) (lf 16040714439)) (lf 893021)) (node (node (lf 1302673) (lf 1144034160575987723) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 8634112174264247173210) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 6493992581253686394892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 1261056276323049480) (lf 8265123213309972791320) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 106115557171377) (lf 16442884176) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179297) (lf 999906879348654148) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 6510092321) (lf 9150449846254446313516) (lf 6510092321) (lf 6510092321)) (node (lf 110514274869385) (lf 134701583564842) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 972878685588357156) (lf 1941739) (lf 1941739)) (lf 3309935))) (node (node (node (lf 1630343) (lf 1116998268757737483) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 9371927884122838220872) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 7969741112153366380552) (lf 1728659) (lf 1728659)) (lf 14093884496544902529086)) (node (node (lf 5435957261) (lf 1144040758518464614) (lf 5435957261) (lf 5435957261)) (node (lf 12752191638) (lf 16442884219) (lf 12752191638) (lf 12752191638)) (node (lf 1810525) (lf 882806691430170636) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 119307817394313) (lf 1008900880973791272) (lf 119307817394313) (lf 119307817394313)) (node (lf 13624729795) (lf 1103512760656707606) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 765694405394120726) (lf 15772442819) (lf 15772442819)) (lf 3244369)) (node (node (lf 1008911880453030032) (lf 1008900880974118956) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 120410416455883) (lf 134704671424600) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943847) (lf 828759099599880230) (lf 16040943847) (lf 16040943847)) (lf 3441021)))) (node (node (node (node (lf 286739) (lf 94567060045864) (lf 286739) (lf 286739)) (node (lf 11544076450) (lf 8043681241621995257920) (lf 11544076450) (lf 11544076450)) (node (lf 100344237589254090412032012) (lf 1103512763877933126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974931) (lf 891820490707484740) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 1008918475777507404) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9371927886321861476428) (lf 7449485359) (lf 7449485359)) (node (lf 118761350283414) (lf 891787498379329544) (lf 118761350283414) (lf 118761350283414)) (lf 3187075)) (node (node (lf 14161207443) (lf 8043555118842196099096) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956079) (lf 1103512759717183496) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913153249393756454942) (lf 909815095591780384) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506477)) (node (node (lf 156136825421836) (lf 1144024264971190312) (lf 156136825421836) (lf 156136825421836)) (node (lf 112163408068740) (lf 1103475378200330276) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143297191) (lf 7969849211738563002400) (lf 131407143297191) (lf 131407143297191)) (lf 3244383))) (node (node (node (lf 1597587) (lf 139646432772107) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 8486484164185122619456) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 747678911131074568) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 999910174259544138) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 128649974677515) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 1053965465221333076) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 909808497985142796) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 10268893331) (lf 8486403077401597247512) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 87970863341600) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 972868788909965350) (lf 17114587343) (lf 17114587343)) (lf 3326271)) (node (node (lf 10671579287) (lf 1053965465221333032) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 1103486373450989606) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690250) (lf 7969759141945038684196) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 918839882200645643) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 9150503904843137646664) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 720650712538939400) (lf 53331750395977) (lf 53331750395977)) (lf 2105565)) (node (node (lf 1433739) (lf 1053965467167572064) (lf 1433739) (lf 1433739)) (node (lf 417827) (lf 9371999951612480929882) (lf 417827) (lf 417827)) (node (lf 122610379350219) (lf 738667310071709708) (lf 122610379350219) (lf 122610379350219)) (lf 3408153)) (node (node (lf 101715631349911) (lf 8486511163792654336024) (lf 101715631349911) (lf 101715631349911)) (node (lf 9445602264933595545776) (lf 1103469879702585366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976714764448) (lf 118757188632656) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195211)) (node (node (lf 106113677910169) (lf 8265042159511796252716) (lf 106113677910169) (lf 106113677910169)) (node (lf 14564270277) (lf 1103486374122078256) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 8191210142822503530532) (lf 1941677) (lf 1941677)) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 918844284475113544) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125901) (lf 9371954905720602493000) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544200349672429731908) (lf 765686708812726280) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 140754603065566)) (node (node (lf 3288604689) (lf 1144042956669141003) (lf 3288604689) (lf 3288604689)) (node (lf 16711688377) (lf 134700107628552) (lf 16711688377) (lf 16711688377)) (node (lf 761947) (lf 891789697402585100) (lf 761947) (lf 761947)) (lf 3211559)) (node (node (lf 7969714099905612644488) (lf 1144008871808172072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235375299) (lf 1103490770692259866) (lf 15235375299) (lf 15235375299)) (node (lf 195720318304324) (lf 7969885235038023893014) (lf 195720318304324) (lf 195720318304324)) (lf 3375445)) (node (node (lf 2886000675) (lf 1144008871808499756) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 1103490773108179006) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114718439) (lf 891813892429758502) (lf 17114718439) (lf 17114718439)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 1106053) (lf 1106053)) (node (lf 11544076420) (lf 9150485886046581620800) (lf 11544076420) (lf 11544076420)) (node (lf 112713566560397) (lf 134704670638160) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 111063023091786) (lf 1007667) (lf 1007667))) (node (node (lf 5167489029) (lf 1053954470104891403) (lf 5167489029) (lf 5167489029)) (node (lf 4228243495) (lf 8634112166567665778764) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 8781623031379431981064) (lf 53332287332425) (lf 53332287332425)) (lf 3293443)) (node (node (lf 83572884127876) (lf 9150359763266782461976) (lf 83572884127876) (lf 83572884127876)) (node (lf 1432213954964602910) (lf 1103472078054785036) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123710025195727) (lf 747687708029403172) (lf 123710025195727) (lf 123710025195727)) (lf 3244337)) (node (node (lf 4228128799) (lf 1144026463994478632) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 1103486373316771876) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040009) (lf 891800692518862880) (lf 2040009) (lf 2040009)) (lf 3342687))) (node (node (node (lf 872488965) (lf 918828887084204043) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8634085138372831739968) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 891794099207192584) (lf 7449731147) (lf 7449731147)) (lf 25233924184)) (node (node (lf 647179) (lf 139646433132555) (lf 647179) (lf 647179)) (node (lf 35737416605737) (lf 1117019159478976596) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711884953) (lf 1071938084570775564) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 1253527) (lf 918817892505059352) (lf 1253527) (lf 1253527)) (node (lf 35738356162593) (lf 134701584121898) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 12349243472) (lf 53332690018385) (lf 53332690018385)) (lf 3506497)) (node (node (lf 14966579351) (lf 1144040757645852712) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 134701315129382) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 7453277329477995986980) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441003))) (node (node (node (lf 7231862348606289805445) (lf 981890277923356683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 1035937872303784008) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 828752500516749320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007229)) (node (node (lf 1433759) (lf 1117015860944044043) (lf 1433759) (lf 1433759)) (node (lf 20669939748) (lf 9371981940512506298464) (lf 20669939748) (lf 20669939748)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 119309428007063) (lf 9371981900930087698456) (lf 119309428007063) (lf 119309428007063)) (node (lf 1597507) (lf 134702523662358) (lf 1597507) (lf 1597507)) (node (lf 1153045214430691488) (lf 6493992586751244533782) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375437)) (node (node (lf 123705863905425) (lf 9371846803936382615596) (lf 123705863905425) (lf 123705863905425)) (node (lf 972888033719779464) (lf 134701986218032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833839) (lf 7969876235535350530084) (lf 61030076833839) (lf 61030076833839)) (lf 3473785))) (node (node (node (lf 79791760605869320014209030) (lf 1008916276754251848) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915728511117) (lf 9371999941716876279880) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531274456747122756) (lf 7305703361494888349704) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 140203706269886)) (node (node (lf 10805715085) (lf 900803493189976088) (lf 10805715085) (lf 10805715085)) (node (lf 12819341467) (lf 1103472077786349576) (lf 12819341467) (lf 12819341467)) (node (lf 6241820749) (lf 972859992816943126) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 7969822190145161560200) (lf 981890277923356712) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 1103472079396962336) (lf 46734412161093) (lf 46734412161093)) (node (lf 195720318058532) (lf 7231889373497756303386) (lf 195720318058532) (lf 195720318058532)) (lf 3490133)) (node (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 8634004080183119200394) (lf 1103503967247908926) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718383) (lf 999900283486847014) (lf 17114718383) (lf 17114718383)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 864774700399067160) (lf 90117) (lf 90117)) (node (lf 303139) (lf 9150620983040286703660) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 1103500669115629636) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105583) (lf 7453277332776530870314) (lf 2105583) (lf 2105583))) (node (node (lf 900803498022609030) (lf 1053952273296474184) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 1053954470104957004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564253847) (lf 7231979435594699227144) (lf 14564253847) (lf 14564253847)) (lf 2105593)) (node (node (lf 792721505079361672) (lf 1035911484024356888) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 104466222497946) (lf 1103486371437723656) (lf 104466222497946) (lf 104466222497946)) (node (lf 15101305037) (lf 84672328106010) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 981871590588432522) (lf 1144019866924613672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 1103489671583268896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911075) (lf 7969732118148251156512) (lf 16040911075) (lf 16040911075)) (lf 3359067))) (node (node (node (lf 1204359) (lf 126452897726504) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 981890277923520576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1062962225558880396) (lf 666609719791681544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 972881979022901310) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 1144026463994478603) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 9372062994310682837068) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 747678911399510028) (lf 66526426865689) (lf 66526426865689)) (lf 3383707)) (node (node (lf 1237015) (lf 8633941001194523066392) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1103492968776024076) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862863) (lf 891802896105521188) (lf 140202833862863) (lf 140202833862863)) (lf 3473717)) (node (node (lf 4228112407) (lf 136347495596072) (lf 4228112407) (lf 4228112407)) (node (lf 13893181639) (lf 134701180911652) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261609002) (lf 7305658340891777351716) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1035922479140667399) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 9371999937318829768768) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (lf 1007707)) (node (node (lf 81605370723245044590002182) (lf 1053962166686400523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8486511200076538052698) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 48930482233367) (lf 1053925882802634776) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 107762072641604) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600452128) (lf 909834886801080388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211591)) (node (node (lf 4362346521) (lf 7527136367765052981292) (lf 4362346521) (lf 4362346521)) (node (lf 12101460473106039078920) (lf 1103489672254357546) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 893005) (lf 891813892295540772) (lf 893005) (lf 893005)) (lf 3244399))) (node (node (node (lf 1122439) (lf 1053947874981527616) (lf 1122439) (lf 1122439)) (node (lf 11068532857727317475340) (lf 8486484168583169130568) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 8191093033839028895752) (lf 5704933395) (lf 5704933395)) (lf 2089087)) (node (node (lf 1140957193) (lf 1117019159478976523) (lf 1140957193) (lf 1140957193)) (node (lf 12819161239) (lf 9371999958209550696550) (lf 12819161239) (lf 12819161239)) (node (lf 999920078253801626) (lf 7453277316283856453644) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440925)) (node (node (lf 119307280490633) (lf 918828887084204072) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 134700241387542) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 7969741119849947774998) (lf 15772475619) (lf 15772475619)) (lf 3539277)) (node (node (lf 1008911880453079192) (lf 9150503889449974857772) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99740291179273090748661770) (lf 134703463465030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 972867685371740196) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 1008889888475185176) (lf 155659) (lf 155659)) (node (lf 368677) (lf 9372062976718496792620) (lf 368677) (lf 368677)) (node (lf 51132727140365) (lf 134703462613062) (lf 51132727140365) (lf 51132727140365)) (node (lf 140753462198448) (lf 7969876238833885413418) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 352267) (lf 1144024265844047944) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8486484170782192386124) (lf 3288719403) (lf 3288719403)) (node (lf 14966907031) (lf 7305793433487435923464) (lf 14966907031) (lf 14966907031)) (lf 2105537)) (node (node (lf 10403094675) (lf 7379472332187444281368) (lf 10403094675) (lf 10403094675)) (node (lf 1548461) (lf 134699301863432) (lf 1548461) (lf 1548461)) (node (lf 69825498701855) (lf 101165808386080) (lf 69825498701855) (lf 69825498701855)) (lf 3391789)) (node (node (lf 156136825421850) (lf 1008916274136809512) (lf 156136825421850) (lf 156136825421850)) (node (lf 918844288368394372) (lf 1103503965234642976) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 7453250305681208459296) (lf 16040911015) (lf 16040911015)) (lf 3490139))) (node (node (node (lf 1335435) (lf 128652189450280) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1116998268757901376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 693635715602530312) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 909835981749305414) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828891648401546) (lf 126450682986507) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452267) (lf 1117012562409111636) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 855765302456598540) (lf 66526426767385) (lf 66526426767385)) (lf 3260681)) (node (node (lf 1252017190694215686) (lf 900803493995544600) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1564847) (lf 134700241944598) (lf 1564847) (lf 1564847)) (node (lf 14967070879) (lf 999889287162609700) (lf 14967070879) (lf 14967070879)) (lf 3244351)) (node (node (lf 10805829783) (lf 1117012562409111592) (lf 10805829783) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 1103475378334548006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 7231889378995314442276) (lf 131407411962059) (lf 131407411962059)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 1116987274648551468) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 8265060189303468556360) (lf 15771984035) (lf 15771984035)) (node (lf 16040845519) (lf 828750301493461000) (lf 16040845519) (lf 16040845519)) (lf 208915397443676)) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 9150621008329054142554) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 7010501415318493364236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277079)) (node (node (lf 88520954929301) (lf 8486484142194890063896) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115557171361) (lf 134704671129688) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490593) (lf 108861583917126) (lf 141302345490593) (lf 141302345490593)) (lf 3342663)) (node (node (lf 53330676293657) (lf 7527172396562072010796) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270279) (lf 1103500667370799146) (lf 14564270279) (lf 14564270279)) (node (lf 15906726093) (lf 999900283352629284) (lf 15906726093) (lf 15906726093)) (lf 3342703))) (node (node (node (lf 1122313) (lf 1144019867529101376) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8486511190180933402696) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 6494019600652427411464) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902398014)) (node (node (lf 2214731785) (lf 1117021358502264839) (lf 2214731785) (lf 2214731785)) (node (lf 12349390998) (lf 134701181263908) (lf 12349390998) (lf 12349390998)) (node (lf 6510321755) (lf 909828289194442764) (lf 6510321755) (lf 6510321755)) (lf 3244321)) (node (node (lf 119309428072601) (lf 1035922479140667432) (lf 119309428072601) (lf 119309428072601)) (node (lf 14161600707) (lf 1103472078994309146) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 8191120063133374562326) (lf 15772442787) (lf 15772442787)) (lf 3260753)) (node (node (lf 1335331) (lf 1035922479140995116) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 134705074077790) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114718443) (lf 7305703377987562766374) (lf 17114718443) (lf 17114718443)) (lf 3473789)))) (node (node (node (node (lf 548883) (lf 94560953106443) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 8265042170506912530496) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114947084) (lf 134703731048522) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974899) (lf 909834889216999492) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 1008918473160097803) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8634085144969901506636) (lf 3154468903) (lf 3154468903)) (node (lf 122060287819926) (lf 7969885227341442498568) (lf 122060287819926) (lf 122060287819926)) (lf 3195139)) (node (node (lf 14161240211) (lf 8264916047727113371672) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 134700107661324) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 87970862989344) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522861)) (node (node (lf 1302559) (lf 112155823800360) (lf 1302559) (lf 1302559)) (node (lf 112163609419908) (lf 1103478676735262756) (lf 112163609419908) (lf 112163609419908)) (node (lf 1071983720075411622) (lf 7305793446681575456800) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151))) (node (node (node (lf 1597603) (lf 864785695515344940) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 8634058116775067467840) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 765693309640589320) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 1071975465952673872) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385041) (lf 136348502523988) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 1117015860944044116) (lf 1450033) (lf 1450033)) (node (lf 15101272217) (lf 81373256351756) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 10268893331) (lf 8633977029991542095896) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 134701181468708) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 972870987933220906) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1103489671985922086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 828759099465662500) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457383))) (node (node (node (lf 11074183301) (lf 105562176651328) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 9371864833728054919240) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 7969714090555602108424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105533)) (node (node (lf 1695883) (lf 1053965465221333003) (lf 1695883) (lf 1695883)) (node (lf 417811) (lf 9372063002007264231514) (lf 417811) (lf 417811)) (node (lf 122610379350171) (lf 7969732107153134878732) (lf 122610379350171) (lf 122610379350171)) (lf 3424537)) (node (node (lf 119307817394327) (lf 8634085116382599184408) (lf 119307817394327) (lf 119307817394327)) (node (lf 9445602264933595545760) (lf 1103472078725873686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 122055723565136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244363)) (node (node (lf 123705863954585) (lf 8486403088396713525292) (lf 123705863954585) (lf 123705863954585)) (node (lf 119310502109321) (lf 1103489672657010736) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 7305793448880598712356) (lf 15906480301) (lf 15906480301)) (lf 3408249))) (node (node (node (lf 79790579942186610048679940) (lf 109956800512007) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 9150620998433449492552) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531274456747122770) (lf 8191120055436793167880) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 140754603065534)) (node (node (lf 5436088337) (lf 1144050653250650123) (lf 5436088337) (lf 5436088337)) (node (lf 16711622809) (lf 1103464381204840456) (lf 16711622809) (lf 16711622809)) (node (lf 6510321749) (lf 720658413683736598) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 7969822190145161576596) (lf 900825483422728232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 1103492969715548186) (lf 1613893) (lf 1613893)) (node (lf 195720318304292) (lf 6272631660065350516762) (lf 195720318304292) (lf 195720318304292)) (lf 3391829)) (node (node (lf 11208532131) (lf 8265123224305089069100) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 1103492972131467326) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 909828290939273254) (lf 16040911055) (lf 16040911055)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 109955994943499) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9371846814931498893376) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 134705073340496) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7305793463174249873470) (lf 811091) (lf 811091))) (node (node (lf 5167751181) (lf 1053954472319729740) (lf 5167751181) (lf 5167751181)) (node (lf 7449468967) (lf 9150621000632472748108) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 675621317361451020) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 10201768082) (lf 7379562404179991855128) (lf 10201768082) (lf 10201768082)) (node (lf 1581247) (lf 1103473177566429196) (lf 1581247) (lf 1581247)) (node (lf 140202833862875) (lf 792723704303190052) (lf 140202833862875) (lf 140202833862875)) (lf 3309873)) (node (node (lf 6375612447) (lf 119852807913512) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 855774097408770084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644882632) (lf 7969885240535582031904) (lf 16644882632) (lf 16644882632)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 94567060373548) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 9150593972437638709312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 81372987916296) (lf 6375989319) (lf 6375989319)) (lf 16711884985)) (node (node (lf 385031) (lf 1008926172358901850) (lf 385031) (lf 385031)) (node (lf 91880723694654925561987088) (lf 1144040757645852756) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930377) (lf 6051207673089068548108) (lf 136904298930377) (lf 136904298930377)) (lf 3211535)) (node (node (lf 1237139) (lf 8633995044390051610648) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 134701986775088) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 118759605043288) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 14966841503) (lf 1117021358502264872) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 1103500667102363686) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 792723699739787300) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 73735) (lf 1008911878707740736) (lf 73735) (lf 73735)) (node (lf 59926672416781) (lf 1053952271081701448) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632368042000) (lf 7231862342004387381256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1941725)) (node (node (lf 1695903) (lf 1144037459715145824) (lf 1695903) (lf 1695903)) (node (lf 2523172) (lf 9150639026026098540640) (lf 2523172) (lf 2523172)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 88520954912905) (lf 9150638986443679940632) (lf 88520954912905) (lf 88520954912905)) (node (lf 4765294659) (lf 1103486372377247766) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7231862349700968775702) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 123708011454617) (lf 918828887621337132) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663051) (lf 1103500667773452336) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 891802891542118436) (lf 69826438324303) (lf 69826438324303)) (lf 3506553))) (node (node (node (lf 684626317392527492) (lf 1035937872303685639) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577741) (lf 9372062992111659581512) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352199) (lf 8781442887394336833544) (lf 14564352199) (lf 14564352199)) (lf 17249067257)) (node (node (lf 11879456909) (lf 918817891967893528) (lf 11879456909) (lf 11879456909)) (node (lf 12684976283) (lf 1103473177297993736) (lf 12684976283) (lf 12684976283)) (node (lf 761941) (lf 999881590581215254) (lf 761941) (lf 761941)) (lf 3408169)) (node (node (lf 1269787) (lf 1008911876090232872) (lf 1269787) (lf 1269787)) (node (lf 5167980613) (lf 1103473178908606496) (lf 5167980613) (lf 5167980613)) (node (lf 1892455) (lf 7305676349792728727578) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 1103512763341062206) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485287) (lf 1071957877524906022) (lf 140203773485287) (lf 140203773485287)) (lf 9060024331))))) (node (node (node (node (node (lf 155653) (lf 900803497418096664) (lf 155653) (lf 155653)) (node (lf 3020234789) (lf 9371981911925203976236) (lf 3020234789) (lf 3020234789)) (node (lf 44535388921869) (lf 1103503967650562116) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958065) (lf 792726998274670634) (lf 1958065) (lf 1958065))) (node (node (lf 1138699) (lf 1117002666804314119) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1117004865827668044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967005383) (lf 7305766411889671651336) (lf 14967005383) (lf 14967005383)) (lf 17249018081)) (node (node (lf 1204243) (lf 1053925882802274328) (lf 1204243) (lf 1204243)) (node (lf 12617859226) (lf 1103489669972656136) (lf 12617859226) (lf 12617859226)) (node (lf 123160135155916) (lf 972862191840198682) (lf 123160135155916) (lf 123160135155916)) (lf 3309867)) (node (node (lf 2214813709) (lf 918844280247222312) (lf 2214813709) (lf 2214813709)) (node (lf 112713432342723) (lf 1103490771094913056) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007367) (lf 8191093047033168429088) (lf 15504007367) (lf 15504007367)) (lf 3391835))) (node (node (node (lf 1335431) (lf 126450682626059) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 1008911876090396736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062970472097464460) (lf 6051162634893771505672) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 891820483728162884) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 119852807913483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 1008926169741606996) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 765693309909024780) (lf 66526963769417) (lf 66526963769417)) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 9150449835259330035736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 134699570298892) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862815) (lf 909817294615035940) (lf 140202833862815) (lf 140202833862815)) (lf 3506485)) (node (node (lf 6375596055) (lf 139646433132584) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 1103500666968145956) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261412394) (lf 7969741127546529169444) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539297))) (node (node (node (lf 9463472261) (lf 1035922481355735084) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 9372062987713613070400) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 675614716265152520) (lf 16040714443) (lf 16040714443)) (lf 1007725)) (node (node (lf 1187979) (lf 1053962168901124186) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 8634085152666482901082) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 6125057699778824273932) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 48929945346057) (lf 1116976278525345816) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389089) (lf 134703463170118) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944727638820388896) (lf 107762072289348) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227975)) (node (node (lf 6509830169) (lf 864785692092792876) (lf 6509830169) (lf 6509830169)) (node (lf 119310502125765) (lf 1103490771766001706) (lf 119310502125765) (lf 119310502125765)) (node (lf 892973) (lf 909828290805055524) (lf 892973) (lf 892973)) (lf 3260783))) (node (node (node (lf 1237127) (lf 1053947873035026443) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 8634058121173113978952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 828753600028393480) (lf 1794259) (lf 1794259)) (lf 69826438225983)) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 2214731789) (lf 2214731789)) (node (lf 104465954029718) (lf 9372063008604333998182) (lf 104465954029718) (lf 104465954029718)) (node (lf 990912328639266970) (lf 792710505600253964) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473693)) (node (node (lf 119309428007061) (lf 94563637493800) (lf 119309428007061) (lf 119309428007061)) (node (lf 14161584323) (lf 1103500666028621846) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 6494019608349008805910) (lf 15504007363) (lf 15504007363)) (lf 3178833)) (node (node (lf 1008911880453079184) (lf 9371864818334892130348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385788735498) (lf 134703731900490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538449985582) (lf 999889283538616356) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 1035911484024225803) (lf 286731) (lf 286731)) (node (lf 303109) (lf 7527172407557188288576) (lf 303109) (lf 303109)) (node (lf 59928820162573) (lf 1103500669249847366) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007735) (lf 909820588586516522) (lf 1007735) (lf 1007735))) (node (node (lf 614411) (lf 112155823800331) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8634058123372137234508) (lf 3288719399) (lf 3288719399)) (node (lf 122060287918278) (lf 882780299124572168) (lf 122060287918278) (lf 122060287918278)) (lf 17248821441)) (node (node (lf 14161191059) (lf 7527046284777389129752) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 1103500665089097736) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 882793497827508256) (lf 69825364451407) (lf 69825364451407)) (lf 3440941)) (node (node (lf 1279072873855795212) (lf 1053952271081603112) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 918844288368394372) (lf 1103512761327796256) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 882806692772347936) (lf 15503777959) (lf 15503777959)) (lf 3539291))) (node (node (node (lf 1597579) (lf 136348502523944) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 1144019866924777536) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 720657313366802440) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 8191264204709729747014) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828891447050372) (lf 126453166162004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226791) (lf 1144034160575987796) (lf 12819226791) (lf 12819226791)) (node (lf 12691900407449987383320) (lf 882786900220870668) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293449)) (node (node (lf 1252017190627065862) (lf 8043681219631762702360) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1564831) (lf 134700510380058) (lf 1564831) (lf 1564831)) (node (lf 140202699612367) (lf 1071946881200668708) (lf 140202699612367) (lf 140202699612367)) (lf 3277119)) (node (node (lf 12819112095) (lf 1144034160575987752) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 1103478676869480486) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 7453250307880231714852) (lf 131407411962027) (lf 131407411962027)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 900825487650652224) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 8486421118188385828936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998051014) (lf 7010483398720960593928) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105589)) (node (node (lf 1695889) (lf 1035951066443415563) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 9371981937213971415130) (lf 12953460881) (lf 12953460881)) (node (lf 104576584816600607743361050) (lf 7305649320498383061004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293463)) (node (node (lf 84122774184073) (lf 8634058094784834912280) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288670369) (lf 134705073782878) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961569) (lf 111060607172682) (lf 123709890961569) (lf 123709890961569)) (lf 3408201)) (node (node (lf 53330676293649) (lf 900814489111822380) (lf 53330676293649) (lf 53330676293649)) (node (lf 119310502125705) (lf 1103512761998884906) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 1071957877390688292) (lf 15906726061) (lf 15906726061)) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 1144019866924613643) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 8634085142770878251080) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7010528434717234380808) (lf 14698569875) (lf 14698569875)) (lf 14093884496544365527102)) (node (node (lf 3288473609) (lf 1117021358502264843) (lf 3288473609) (lf 3288473609)) (node (lf 12752044182) (lf 134703328747588) (lf 12752044182) (lf 12752044182)) (node (lf 6241869909) (lf 101164465651724) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 119309428007049) (lf 1053936877918584872) (lf 119309428007049) (lf 119309428007049)) (node (lf 15235342531) (lf 134702523695130) (lf 15235342531) (lf 15235342531)) (node (lf 1053968771877191842) (lf 7010555464011580047382) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3293521)) (node (node (lf 2617548835) (lf 1053936877918912556) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 134706147819630) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943823) (lf 855785095410728998) (lf 16040943823) (lf 16040943823)) (lf 3506557)))) (node (node (node (node (lf 548899) (lf 94567328481320) (lf 548899) (lf 548899)) (node (lf 11074289796) (lf 8486403099391829803072) (lf 11074289796) (lf 11074289796)) (node (lf 100344827939107644646129676) (lf 1103500669518282826) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007715) (lf 107764488208452) (lf 1007715) (lf 1007715))) (node (node (lf 1663115) (lf 1035940073541779532) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9150593979034708475980) (lf 4228243499) (lf 4228243499)) (node (lf 122059885166742) (lf 972852292208951304) (lf 122059885166742) (lf 122059885166742)) (lf 3227907)) (node (node (lf 945840594210685075) (lf 8486276976612030644248) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1432179870104141854) (lf 1103464381473275916) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 12913288357382577569822) (lf 972865490375082016) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178801)) (node (node (lf 2214846491) (lf 1053954470104891432) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 134702523777060) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 882793493264105504) (lf 2040039) (lf 2040039)) (lf 3293535))) (node (node (node (lf 7158066364012550996100) (lf 864785690750451723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508196) (lf 9150566950839874437184) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 101165002981384) (lf 5302214727) (lf 5302214727)) (lf 25233924214)) (node (node (lf 647185) (lf 136347495596043) (lf 647185) (lf 647185)) (node (lf 26941189365801) (lf 1144037459110920276) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711885001) (lf 972858892768444428) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 10671562903) (lf 9150485864056349065240) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 90169886597156) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 972874286468104240) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408193)) (node (node (lf 14966579355) (lf 1144037459110920232) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 1103490771497566246) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458493610) (lf 7010555471708161441828) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 105558753935371) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 981894675970031688) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 6125057697579801018376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2007277)) (node (node (lf 1302663) (lf 1117015860944044039) (lf 1302663) (lf 1302663)) (node (lf 20669939748) (lf 8634112177562782056544) (lf 20669939748) (lf 20669939748)) (node (lf 121510733373595) (lf 8191093036038052151308) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 101715094462601) (lf 9150593950447406153752) (lf 101715094462601) (lf 101715094462601)) (node (lf 9445602264933595480224) (lf 1103473178237517846) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564941984) (lf 999917874464931928) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293515)) (node (node (lf 123708011454623) (lf 8633977040986658373676) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495625) (lf 1103490772168654896) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 7453367401470543560740) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 109956800512011) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 9371981927318366765128) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 828759097586614280) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140754602934462)) (node (node (lf 5436219409) (lf 774702701744554008) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261784) (lf 1103466580228128776) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321741) (lf 101165137297430) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 7969822186296669536392) (lf 918839882200645672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734143692867) (lf 134700509823002) (lf 46734143692867) (lf 46734143692867)) (node (lf 195719646969892) (lf 828753601236353050) (lf 195719646969892) (lf 195719646969892)) (lf 3424597)) (node (node (lf 11476967587) (lf 8486484153190006341676) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 134702925742142) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911023) (lf 101166210482214) (lf 16040911023) (lf 16040911023)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 112159246352424) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 918839882737614912) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793800333) (lf 134706147213392) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 7969876249829001691198) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 1117004865827602439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 9371981929517390020684) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 693635715870965772) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 83572884127876) (lf 864774696976515096) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953575599) (lf 134702523580428) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 101166076821540) (lf 15101321423) (lf 15101321423)) (lf 3375413)) (node (node (lf 2080595991) (lf 123151745450024) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 1103489671851704356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 7969903254934091546656) (lf 1925227) (lf 1925227)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 94563637493771) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9371954901322555981888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 972858892500008968) (lf 7449731143) (lf 7449731143)) (lf 1153058410180837560)) (node (node (lf 385055) (lf 1008926169741606923) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 1117021358502264916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622395033) (lf 6493929530858903093260) (lf 123709622395033) (lf 123709622395033)) (lf 3244303)) (node (node (lf 1302679) (lf 9150503878454858579992) (lf 1302679) (lf 1302679)) (node (lf 175926223028256) (lf 16443179156) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 122058139926622) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 1144042956669141032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120437257) (lf 1103503965637296166) (lf 44535120437257) (lf 44535120437257)) (node (lf 893035) (lf 7969786163542802956324) (lf 893035) (lf 893035)) (lf 3506539))) (node (node (node (lf 188423) (lf 1008911876090232843) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 1117002666804412488) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (lf 1941693)) (node (node (lf 1695919) (lf 1144037459110920203) (lf 1695919) (lf 1695919)) (node (lf 12819308711) (lf 9371999954911015813216) (lf 12819308711) (lf 12819308711)) (node (lf 120410684874907) (lf 7453250294686092181516) (lf 120410684874907) (lf 120410684874907)) (lf 3326235)) (node (node (lf 101715631349909) (lf 9372062965723380514840) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033730115) (lf 1103489670912180246) (lf 5033730115) (lf 5033730115)) (node (lf 843875) (lf 7453223278585886048278) (lf 843875) (lf 843875)) (lf 3440973)) (node (node (lf 123708011454609) (lf 8265060173910305767468) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 1103503966308384816) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324271) (lf 7969885242734605287460) (lf 69826438324271) (lf 69826438324271)) (lf 3539321))) (node (node (node (lf 7379382255801213173892) (lf 1035937874518523976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 981896874993287244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564352151) (lf 882806691161735176) (lf 14564352151) (lf 14564352151)) (lf 2105599)) (node (node (lf 10805715081) (lf 83568521183256) (lf 10805715081) (lf 10805715081)) (node (lf 12819194011) (lf 1103475376321282056) (lf 12819194011) (lf 12819194011)) (node (lf 761933) (lf 738675011216506906) (lf 761933) (lf 761933)) (lf 3457321)) (node (node (lf 10404368998033136959498) (lf 1035933474257109032) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5704851525) (lf 1103475377931894816) (lf 5704851525) (lf 5704851525)) (node (lf 61029808136231) (lf 7453250302382673575962) (lf 61029808136231) (lf 61029808136231)) (lf 3178841)) (node (node (lf 15235113123) (lf 8634085127377715462188) (lf 15235113123) (lf 15235113123)) (node (lf 8634058123378647646346) (lf 1103490773510832196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994831) (lf 7969876236634862157862) (lf 131407411994831) (lf 131407411994831)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 83568521052171) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 9150638997438796218412) (lf 3020234789) (lf 3020234789)) (node (lf 42336231399437) (lf 1103512763743715396) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941681) (lf 7969786166841337839658) (lf 1941681) (lf 1941681))) (node (node (lf 106507) (lf 1117002667811340360) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 1144026463994544204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967005335) (lf 855758701360300040) (lf 14967005335) (lf 14967005335)) (lf 17249018049)) (node (node (lf 1812127763) (lf 1116976278524985368) (lf 1812127763) (lf 1812127763)) (node (lf 12752076954) (lf 1103490769484300296) (lf 12752076954) (lf 12752076954)) (node (lf 1826911) (lf 738678309751390240) (lf 1826911) (lf 1826911)) (lf 3326251)) (node (node (lf 6241394701) (lf 109956800512040) (lf 6241394701) (lf 6241394701)) (node (lf 112713432342661) (lf 134700912476192) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007335) (lf 828753601639006240) (lf 15504007335) (lf 15504007335)) (lf 3440987))) (node (node (node (lf 1597575) (lf 126453166161960) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1035933474257272896) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 6493884492663606050824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16376414418) (lf 7969885260326791331908) (lf 16376414418) (lf 16376414418))) (node (node (lf 918813498284261508) (lf 123154362794068) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 1035947767908483156) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 792714907673296908) (lf 53332287234073) (lf 53332287234073)) (lf 3211529)) (node (node (lf 10256524826167014998022) (lf 9371810764144247308312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117039) (lf 1103503963892465676) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070927) (lf 90169886244900) (lf 14967070927) (lf 14967070927)) (lf 3522869)) (node (node (lf 6375858207) (lf 1008926169741606952) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1103503965503078436) (lf 15503777987) (lf 15503777987)) (node (lf 109412288167125515646877738) (lf 6494019616045590200356) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 918844280784126024) (lf 15772000427) (lf 15772000427)) (node (lf 14966972615) (lf 8191029983444245594120) (lf 14966972615) (lf 14966972615)) (lf 1007709)) (node (node (lf 1187975) (lf 1117012562409111563) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 9150593986731289870426) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961290) (lf 6272631652368769122316) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 48930482233353) (lf 1143997876692221976) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691323553) (lf 134703731605578) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 972885281584382020) (lf 123710025212065) (lf 123710025212065)) (lf 3260743)) (node (node (lf 4362346513) (lf 8633941012189639344172) (lf 4362346513) (lf 4362346513)) (node (lf 13490512069) (lf 1103492970789290026) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 101166076264484) (lf 7315497005) (lf 7315497005)) (lf 3285391))) (node (node (node (lf 1368199) (lf 1116998269764829248) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 9150566955237920948296) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 7305658325498614562824) (lf 1728707) (lf 1728707)) (lf 14093884496544902529118)) (node (node (lf 3288473613) (lf 1144040757645852683) (lf 3288473613) (lf 3288473613)) (node (lf 12752191654) (lf 9372063010803357253738) (lf 12752191654) (lf 12752191654)) (node (lf 999919527894007962) (lf 7969786150348663422988) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077)) (node (node (lf 101715631349897) (lf 981879282806915112) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235326147) (lf 1103503964563554326) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7010528442413815775254) (lf 15504007331) (lf 15504007331)) (lf 3211601)) (node (node (lf 8265006124671624741008) (lf 981879282807242796) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 113813212455107) (lf 16443179088) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 828755801064947750) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 1143997876691730443) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 900825484228100160) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939109294114947140) (lf 1103503967784779846) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 8191264189316566958122) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 981896874993221643) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 9150566957436944203852) (lf 4228259887) (lf 4228259887)) (node (lf 122060287918230) (lf 7969876220142187741192) (lf 122060287918230) (lf 122060287918230)) (lf 3162371)) (node (node (lf 10403111059) (lf 774702704428941336) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1103503963624030216) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 891800697082265632) (lf 69825364451359) (lf 69825364451359)) (lf 3457325)) (node (node (lf 156136825372684) (lf 1117002666804314152) (lf 156136825372684) (lf 156136825372684)) (node (lf 109964384813188) (lf 1103473179177041956) (lf 109964384813188) (lf 109964384813188)) (node (lf 127008828350631) (lf 972878685319921696) (lf 127008828350631) (lf 127008828350631)) (lf 3162463))) (node (node (node (lf 1335443) (lf 139647037456424) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8265123235300205346880) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 738671711876317192) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 972886377069412422) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 128651921014868) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 1035951066443415636) (lf 16040452263) (lf 16040452263)) (node (lf 15101272265) (lf 891794099475628044) (lf 15101272265) (lf 15101272265)) (lf 3326217)) (node (node (lf 87421443301523) (lf 8265042148516679974936) (lf 87421443301523) (lf 87421443301523)) (node (lf 2089151) (lf 134700913033248) (lf 2089151) (lf 2089151)) (node (lf 140202699612319) (lf 101166211039270) (lf 140202699612319) (lf 140202699612319)) (lf 3309887)) (node (node (lf 14966595743) (lf 1035951066443415592) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 765702101975515172) (lf 131407411765419) (lf 131407411765419)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 918839886160166976) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8633995070778330677320) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 7305631303900850290696) (lf 44535523156041) (lf 44535523156041)) (lf 2105581)) (node (node (lf 1302667) (lf 1035951068926492768) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 9150639022727563657306) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 7453223273088327909388) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326231)) (node (node (lf 101715094462613) (lf 9150566928849641881624) (lf 101715094462613) (lf 101715094462613)) (node (lf 141300197695665) (lf 134706147524718) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942040) (lf 972888580119265354) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162443)) (node (node (lf 87046201075363972919787536) (lf 8043681230626878980140) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512009) (lf 134702523875376) (lf 13490512009) (lf 13490512009)) (node (lf 1941709) (lf 855774094523088932) (lf 1941709) (lf 1941709)) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 918844280247222279) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059277) (lf 9150593976835685220424) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 7453250292487068925960) (lf 51132995625029) (lf 51132995625029)) (lf 140203773386943)) (node (node (lf 5435957257) (lf 1144042957273284714) (lf 5435957257) (lf 5435957257)) (node (lf 12953526425) (lf 1103458883646619656) (lf 12953526425) (lf 12953526425)) (node (lf 6241869901) (lf 7969876222341210996748) (lf 6241869901) (lf 6241869901)) (lf 3162407)) (node (node (lf 6789122479188201341064) (lf 1116987273641295912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14161633475) (lf 1103489671180615706) (lf 14161633475) (lf 14161633475)) (node (lf 7315431461) (lf 792716003158392854) (lf 7315431461) (lf 7315431461)) (lf 3342673)) (node (node (lf 2885984291) (lf 1116987273641623596) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 1103489673596534846) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 882806693175001126) (lf 16040943791) (lf 16040943791)) (lf 3539325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8633977051981774651456) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849541) (lf 1103512764146368586) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007699) (lf 108863999836230) (lf 1007699) (lf 1007699))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9371954907919625748556) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 8191327221019652587528) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 83572884127876) (lf 8633850929201975492632) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732696719620923834398) (lf 1103469879031496716) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321435) (lf 999887088139354144) (lf 15101321435) (lf 15101321435)) (lf 3211569)) (node (node (lf 2214846487) (lf 1117004865827602472) (lf 2214846487) (lf 2214846487)) (node (lf 56629748359235) (lf 101166076616740) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892553) (lf 7969876233336327274528) (lf 1892553) (lf 1892553)) (lf 3318163))) (node (node (node (lf 1089541) (lf 900814488306286603) (lf 1089541) (lf 1089541)) (node (lf 1333091880732491784) (lf 8486511185782886891584) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989323) (lf 882786899952435208) (lf 6375989323) (lf 6375989323)) (lf 206716307161176)) (node (node (lf 385035) (lf 139647037456468) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 1053968763756265556) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564270233) (lf 999880490532716556) (lf 14564270233) (lf 14564270233)) (lf 3326221)) (node (node (lf 10671562903) (lf 9371846792941266337816) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 134701315686438) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 107764488765508) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 12819095703) (lf 1117019159478976552) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 1103492970520854566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062978719843958954) (lf 7305703376888051138596) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391851))) (node (node (node (lf 13221798021) (lf 105562445086784) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1008916274136907848) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 6493992579054663139336) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007261)) (node (node (lf 1695879) (lf 1117015861950873696) (lf 1695879) (lf 1695879)) (node (lf 2523186) (lf 9150621011627589025888) (lf 2523186) (lf 2523186)) (node (lf 122610245066955) (lf 8781388846397831544844) (lf 122610245066955) (lf 122610245066955)) (lf 3195163)) (node (node (lf 119307280507017) (lf 9371954879332323426328) (lf 119307280507017) (lf 119307280507017)) (node (lf 9445602263833815416992) (lf 1103478675795738646) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564909216) (lf 6272586621870053474326) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342667)) (node (node (lf 106113677861009) (lf 9150485875051465343020) (lf 106113677861009) (lf 106113677861009)) (node (lf 14564270217) (lf 1103492971191943216) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324327) (lf 882795692287361060) (lf 69826438324327) (lf 69826438324327)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 1008916274136809479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577765) (lf 9150639012831959007304) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531274456545771588) (lf 7010555456314998652936) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 1153061708313116862)) (node (node (lf 9731940489) (lf 864774695634141208) (lf 9731940489) (lf 9731940489)) (node (lf 12819341483) (lf 1103469878763061256) (lf 12819341483) (lf 12819341483)) (node (lf 794717) (lf 891795199524126742) (lf 794717) (lf 794717)) (lf 3309863)) (node (node (lf 7969822190145161576584) (lf 105558753935400) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5167947843) (lf 1103500666297057306) (lf 5167947843) (lf 5167947843)) (node (lf 1603340847549022244) (lf 6494019610548032061466) (lf 1603340847549022244) (lf 1603340847549022244)) (lf 3473749)) (node (node (lf 15235063971) (lf 8634058105779951190060) (lf 15235063971) (lf 15235063971)) (node (lf 8043708269824413548682) (lf 1103500668712976446) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 972878685722574886) (lf 17114718415) (lf 17114718415)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 5637472267) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 8633995066380284166208) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1062970472097464516) (lf 1103503968992739416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 891817185193279550) (lf 679987) (lf 679987))) (node (node (lf 112709673787525) (lf 1117004865827602443) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 9150639015030982262860) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 720657313635237900) (lf 66526426865737) (lf 66526426865737)) (lf 3449251)) (node (node (lf 10000416900) (lf 8043645190834743672856) (lf 10000416900) (lf 10000416900)) (node (lf 12953575583) (lf 1103489670241091596) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 855774099086491684) (lf 17114603743) (lf 17114603743)) (lf 3391797)) (node (node (lf 4228112411) (lf 126450682986536) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1103490771363348516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 972865486348484640) (lf 61030076604459) (lf 61030076604459)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 1008900883591462956) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783114616842) (lf 9150620994035402981440) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449862223) (lf 1071938084302340104) (lf 7449862223) (lf 7449862223)) (lf 1040507)) (node (node (lf 647199) (lf 1008926172627337306) (lf 647199) (lf 647199)) (node (lf 11215908654132681310224) (lf 1144042956669141076) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930329) (lf 6051225687487578062860) (lf 136904298930329) (lf 136904298930329)) (lf 3260687)) (node (node (lf 1253401) (lf 1008889885857841176) (lf 1253401) (lf 1253401)) (node (lf 1441187619047604256) (lf 134702926299198) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 972881983049498686) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 1318945) (lf 1144050653250650152) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 1103512761730449446) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 855785095276511268) (lf 7315742797) (lf 7315742797)) (lf 3539307))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 1144024264971288648) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 738665111048454152) (lf 6107603027) (lf 6107603027)) (lf 1810621)) (node (node (lf 7600842271574581133446) (lf 1053968763756265483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308695) (lf 9372063005305799114848) (lf 12819308695) (lf 12819308695)) (node (lf 999920078253867210) (lf 7969759128750899150860) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375389)) (node (node (lf 119307817394325) (lf 864785690750451752) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 1103490770423824406) (lf 5033746499) (lf 5033746499)) (node (lf 876643) (lf 8191093041535610290198) (lf 876643) (lf 876643)) (lf 3457357)) (node (node (lf 864779649745617040) (lf 8486421102795223040044) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 58829979639883) (lf 134702926594110) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 8191246171619522560036) (lf 69826438291535) (lf 69826438291535)) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 1035937872303685643) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 1008918473160163404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14967054535) (lf 891813890416492552) (lf 14967054535) (lf 14967054535)) (lf 17249067233)) (node (node (lf 11879456905) (lf 981868287690604568) (lf 11879456905) (lf 11879456905)) (node (lf 12752224426) (lf 1103478674856214536) (lf 12752224426) (lf 12752224426)) (node (lf 15101305051) (lf 882790199292624922) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 14698143899) (lf 1053947873035026472) (lf 14698143899) (lf 14698143899)) (node (lf 5704884293) (lf 134702523744288) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012121219142) (lf 765696604417376282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227993)) (node (node (lf 1017906985415508131) (lf 9150593961442522431532) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8634058124478159274122) (lf 1103492972534120516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 7969885243834116915238) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 83565568262155))))))
set_option maxRecDepth 524288 in
private def p35492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5547904fa3809239aa7d0c4bd0ab13e7e012801f1f3b0f3c03f4f099e12027203dc14d00f53e6e1db84548e8b022c34b46bd81861af43e787451ee93dde77d86a48d73030c7bb86b89f33016c046869d1ef13e5e02a811c9dc70a4c7714f958e861d463f087509f27024c14f80de87f702541fd4f9180b6030c35c87df0d4a01dc00382189f1f0b2c06f4f8d81861ae435e87df0f9e1a943a2807500120e621ffc09507fd1d063a087df1f171d9422c4f8980ce0a8406f4f87877a114a7c1c19f01123e0a7c2c5371cd93e0e08386969ee73dcc1ff4f81807202727bfc15103bd1b0606186c11efb1e5c3e485e69ef310b402d835f1ef13dee02d8f79876e0e6a7b8cf7101853dde3ef876508a93dd602d83b707393dce01380de9ee31af435480768d871b0c06145158cca14527b7c6650631049e02d8141024d3d3629e8f4c9edb1aa43b44f6b8d72030a7b4c24f05793d9e1e5848e843308641104f6580b608bc01d80729ec70b241aa4f618d521c627afc339057d3d7629e84589ddb19942f3412580b604943cb86f7043e00440038eec824b016c35686cd02493d6e02d814102551cb63e3872c9eb3093c1674f578d921b6277bc01701863bdc34947058f2e1c127aac1f505051d2e399874a9e133c240614f53809e3d461368f4f83ea083a35dc6bb0185395e0618e5708a53d3606184591caf395c35c4f4b9e6a0d027a4c0fb059d3d1e0ae82f49e8b1aa435a423b811608ea37ec6fd0fb11c7e3f3871e9e870ae41a046fd8f9a1bf411a4f4180a607cc164820e9e7f18ec17a4f3d8ede1ccc35b4f3b80a6045a79cc0fb04ea0b3a777c08f01f609d47774f3783b6156279ac7d50e6d1a6e34d876e9e671f4c76a4f318e0a005c34cc7970d313cbe31a8f2d8c961f4c3f387e49e573b1c16b4f2988be128c27686368f0b1f9c3c247d58fae1f52793c6c101851dce3f387728fe31fcc3f88ec89e4b112c29a46ef81ee1bba380c0c31dee1c0237fc7df0dfd3c8e1eb84909e4303dc03d4f1f80923a3a78ec1f10afa0892379c7cf0de51aa63e786a89dbf0174093469780ba1a5a763cec70c691c5e380871705793a0e0238e828e3f1c7c16a46b38fc21aca351cedf057919ae351866a9e371f843804f0f80be3c3a784c6b90fbe1ac2783c0e704ae0af2377c08f1e0d1a763a5869b81861a7436146918dde1bdc348869b0d4a1d247844f198d7a030a784cf0900ed3c5e1ad8f1581860e6c35e8f138f9e1d12788c6f70f2e1d22787c1f104410496039800502493c3635987178fc21c5a785cf0b01851b263e786c89e171b243e786bc8d2f030c35e86970d9204b238dc69b0e353c26004839a9db7023c76d46c58fbe1b12783c04501493bce02e8ef29e0b017401d80eb02823b7603980c31dba1a9236dc7c70db53c0e0aa84909dd33ba43774f01833a049277fc7df0ddd3bf6031807a8daf1f8436b4efb8fbe1d0277cc0c30d7a1a5c3a283989def1f8435d4ef581920b3a779c1071de3030c35e86970d92049a777c04f01493bb609280731dd71b14774c7df0d4939d604a8e749dcf1a6c37b4ee58fea1ede3f387b684331bdc061869b0d810846108801f04313b8e0f8821e9dc30aec76fc0c30e2a3b763ef86b89db70134052408180c60202761c62b1d8619a276cc6690d471fc435187e38fc6192a71dc62b1c753b5e223854e9dab18ac31a4eb189da3ac2769c67d0be219ca768c2ef1d9f04e417446a183f6189a31bc4730ef218dc35087da9d873b0c3f84ecd82720baa765c62d0c653b263158eb29d8f1f4c762c7e70e3d1a7e3ea869f0e6e0cea761c6a30fa218da75bc2b30675150e32585431d6e1f9231ec6290d0e0bc431e4ec18c5e3aca75fc62b0c6d3af673b80349d77072c19e4eb98ee63ade3f3879c9d6b072419e4eb38c7e19aa390c721067a1a7c39b4e7985ae192c73c87209d63117c2394eaf8b9e1982756c6e30eeb1f5c3ba47838f061fcc36f46d58d421b52755c7f30f053aa63c187f30fa13a9e08082ce9d4b1b8c751c7d70e413a8616682c501bd3a7e01780310ad93a760fe82ab04993a6e153824c9d33172c28083f1083d1e7e3ea87d70f3d3a5e0fa83049d2b0c04182809303ea0aa41264e938916121408a4e9180c603fc03d4e8f80c60f5c0404e5586d23952746c09508820da41ff4e8b8dde1f7c38a4e8986160c12394c7df0e513a1e18686609d0b033406d81e09d07018c07e815b00f900060048005000210bc1da8399024e3a063a386cb8f8e1b2a73fc3ab0b0a189a73ec093060915e62bc8e7b8c961eac73cc7d70fd139de0fb86269ceb110c1ff4e738896037a738c503084939be312848e9cdb10b422b4e6b81fa018c0b3807a9cd303f4031816907a601f2733c15d024139960af84c08f1f1f7c3c74e6382963986084811883d3140c21441e383d203240f14e5f8c5218f272ec0d903c9396e03180ff00fd396603183d500fd395e3ef87649cab025422083f69ca706bc0ef81e10d1a151c3304e518c960cec3f287e70e69393e277864307ba16fc726c4c71c97192c3c187f30fc5392631a85731c8f1f4c3d4c7e70f513916130864b0e1e1f343f54e438c46174c720c5030cc1133e321850d099e10e43334e3f8c8613bc1ee84cc9c7b13ac2644e3b8c6a19a43e88e398fe61fc271bc113030538d631b861305a9) (ReplayFast.packedGroup 6 0x192c3f186e90f6a16942ea8673064241b44305079a0de41e483f88612106198431488ab11c6126c83586e30dd21f54325860d0c65420e043808b20da0c2c3728847104b1c3c412507fa0fe230419090818a5219d283fc643011202343f188ab1d56418a83ec24705fd41e683c886120d61b94374875f20fa2304321864aa0fb023404385011156225c83dc37f082941e619085eb0ce541de2808896a0df16ec83790690b921ed446f86410fc541d60fa824ca0e7172c46f9071811a022c833506f8b760234043808b09ea225c2e985cb108e237c2af85a70f7e1c4c412c263040e2092796cf2d0c6541b627b906b8112021c0e4818ca0cb023404585d50bd64192834c08d0116172446f90678abe169a832c5a511bd418e22f84cca0c3017c3a48f131dce3c640068220a0bf023c07c80de841f0074107505d8a02139282dc051014d41661fd83ff06c607a282bc0530429339607780e301da339282ac39b1eee01da829c28f06720c52828c5630b61413e073840700820272826c03d07660e6c825cf7700e9412627f8503030600740535047808a029a293c527208b119426f50438ba6109a26cc4d91c6d155e25e85518aae19442a8504181fe39660258e58a07f068c76f4fc788ca13fc28b84de9eff03a4020840901391c5e12887169c6304047bf4e2d8ad63f1a715ce2d086210ec7154e2d9c6210bc716503d8202077a81dc51f0a9d40e61b6836b0c4d40de3a583988e03022c14a8700a06b3c6c12050338a06107a818c5f70ce140be1518101068e0b3a816c1ed1eca40ae774821ea0530f3403e5027878e0eaa812c4310f450d261a48660a04719fc28f8674a0430f0403a901f8d5e1dbc22c4f7f83560d347bf501d8b9616da80dc0ff1fe140662f685b4a02f172480ac5eb0b693fc60238ff0a0270a94167501188661ae27d9c0651f65403e2ae8576a01b1a04339500b863e037a804c1bb1ce5401e2b185b6a00b14fc229500386b60e62800c5ed01bd3ffe1b2838e9ce70ac47394ffd8b9216da7fdc3d301013fe601982149fab3f543524ff58f461b0c352874b1fe93fde1e080789feb01dc7f9c00907313fc60b08efc9fdf1e5c2f24fed8e0606740838f109fd700941074fe989fa0d9a7f3c6a900ed3f961b083aa9f3703b41e08f9a9fc706747c04fe180923bf27efc35b07350a0612780a484fb0a0432e827c9fbb0d841e3838e9fb71d942294fd98b9619827ebce7b0aed3f5636281269fa70d841c74fd18b9a0a0a7e7c71505791c5e14581ef0e2e08f21b3c64b0e760cf21b2c36706ca189a7e6c1a10f453ea60398f9d9dd63c027cdc43308a93e6633d8e5e9f0f19fc28f86709f0701cc7c0c6a50d8a3b7a7bdc0fd1ed7056c7afc0471df93d7637a86cb02593c760a08f009e231b240964f099e220e6a782c72d06293bb621f8eec9d87021c784421980be0862335c63f0cd539fe0348e7e9cfb03d47cd4e67886a3e62348c0610d2138f60cb8f049c7703bc7c347f388623d723f7c28f1ebd145621f85148fdb0a647c147e780c23c723f2c63f1c751f860488e7c8fbf018c7d447d780d23e72093c197024d1f3e2178f7a8f9b021c7c047cb8c7e3b0a3e4c0531ccd01de02d807680e7016c039407580b601d203cc05b00f116a632085a88b4b19042d245a78c82169a2d1c6410b45168632085a08997190c26544c78c86131a10fc05f043d0276043809c847b022c11e417d811205f21cdc06107350f8e04683e2873301841cc439f80c20e7a1cec0610739089602f82248443017c110422380be088a096c05d025904a602e81288257017409543e1811a0f82120c08b04810f9604683e48ccf18fc33344cd8c861332264c64309911f1e3218e3c8cd318fc334466d8c7e19b211fc08b047d01ee032807a8da71f5c36947ab8fae1eaa3e0c7e70fc91d6e3f3875a8e171f9c38546e18fce1b8200bc7cf002d1dfe3e7877e8f471f7c7b5468f8fbe1a3a3a7c7df0f811cf63ef874e8e771cf439d47278e7a1c9a389c73d0e251ba639e86e88f431e8c3d0478b8f461e2a3bcc7a30ef11d863d187608dcf1e8c37347bb8f9a1eea3d9c7cd0f651d7e3e6875e8f5b1f343d647b58fe61ed2399c7330f951e6639987988edf1ccc3b747978f2e1f223c9c7c70f251e063e387808ddb1f1c37646938fc21a4a39fc7e10e7d192e3f7864a8fd71fb432547e58fca192a3f4c7eb0c951a563f4864a802f1a5400b46938d26005a347c68f002d3b8e02f8ee29e03041c02e8f009f9703dc0228efc9d3b024c74e4e9b81263a6a1fbc09507ed02b604780ac8153023c05443f9812a0fe21fec09507f908ae033822a849b024c12643ab80d20eaa03ec06300f9020e0318082814f023c05340a5811e0292055c08f015501fe031807e9c6f024471b41838122060a7e4c0491cb539a60258e689f8f15a401a470f8f9a1c3a7e2c6890a9d3f0e186827e85770a3c078833905753c8602280651e413f0611682bc8e571b243954fbf8a6a3ef623284e48e5f1e5c39747578e661d5a37bc0491d2101ee023807a8d33005c34c86f69f7700c41c84fb983e63ede1578fb580ce162c1154fb38356037a7d8c14d09211afe1d284908187030c35f87c70f261442380c70104813ebe15585fe9f5b018c024807e9f5703e40ef4fa98b2e01fa7d3c48b05d93e9635f80c29e43)) (q (ReplayFast.packedGroup 6 0x157c2b85147827244b48a351158c22184c88a510d864a44328a3c46509be211c24a514586f615c28a1c1ad215945061be909ea27f13ac28484c6a27b1e9c3da85a09d5b064475684769f7700747dd513b80a202b2803c0950126401a89ccde71be6167c6fd50afa15e150289bc4b11cbd44a62819128a26b076c1ab50158b924052899c77908e144c62ea8668a25f1f043e98638a25b12dc247512b861e408a894c5cf222d449e16b87270fba18ca892cea305ad09f6047809321ee09f2891c57322431eb439150ff861a023c04982c921fd447e3cb8f26a23b341c0c28ca08eb31d64325511b89fe0782670c25504a2338288ccccb04a636d288bc095011e1092832c4f309361fac34a877920c94456239911385ae4446393877aa21f00e4039510d8d0219d2885c507099144262c18626a20f12e4882c6831cbd440e047801b012600ac880c215050943fe2e88282a1fb1fa43d68570a1f71eec2d150f9850a43de00d802b04291ff63fe85a2a02b02540499014a1eb142426450f3807201d47a287cca1e31f4c3b98472a1df0c341648356a107420c34a50ed8bd6182a875c6330fa61ea43e086150ae543a62e18f2ea1cf0a9c0fc822aa1cb0a8486d50e393260dec4c3425d9d8a1f0412e82daa1c319340fec1fd0c4d437e31381fd06094376045828b1e4d436e0f9822a8d1f017c0f6868ea04f0d8481350d982020d3416750d78afa0e7286ac3f907fe140437250d3811a10dc3d150d18532069c78c50cf81da03bc6dd50cd828a04aa865c5390a2543263178668a18f0404862c1ad01bd430e08081af01bd4306024807c8fe31fc43e84e479c8e18d285bc065216d42fe2af8576a17b10142018caca097412c1cc50bb996a051464d50b98b72172c1fb50b780d2124a85ac4490ce142ce07c8cb2a1630a8c16750af8f421faa120c59f048142b604982a901bd42ae7468e550b9616ca083c107193935be0778d6ea1331cd419e4ef180ba3bc2839c05704293c2e02b80349c1707bc12a823a99f719fc3384cf781fa05a403e4cef8aca189a661c2c7061a174c473c0a10505238e14581ef04a208f246fc0dd019a08ac00f807e908f110442348cd99f233ec23f8cf69183065c785812a9157168c187823905fd09ee13d80fb015121fe7518736901b0c6c17f47a58aba15ca090c6870cc1046e090801d023509c645587a504e2237c2cc88e28f4b237c47187a5096223323d2d0990112021c0c788df11c61e940e288c08f4b1ba43d286e30eea1b4c24b909911be238c2a284b9096a203443f8479077a0522460c4b91019225e2e48660908f0da41d547598dd2063a208c30b082116963d587b88a5f0b6430e85768823174433043938c7e1fa2138c52f04e210442e98389871200841c9441190fe22ac297830b0822225a138c87f11560df443f88ab0b4a2334297830b0932104446f88e30c52021c0458cef1c1609c43ac452f91561694466852f108d225e46f88e3104b18a43acc6830cc10e2e1b1838a8a5f171404580870a5e239c31f84f3104a1fa22d2c87f1156104446f88e30c521a143ac86610b4a0c2c2e288468b4b21fc455808d0112169483188c1198641cc44b50a98ef21faa839c4650a2e3f1c24683ed07d20eaa661c41109f6237c4718685011202340438379082a1d8c3748517031a06fc2a9475990fe22ac04684fb010e16ec839889706f210543ac87b5198541ce2dd852f11ce18fc3fe90728b4b22ac20884fb0f1a1ba446f88e30d0a0224043818d037e1562208c4e9082223342d2850309fe1e1c44b88c10eea0de4853c45f08ed10462748089011a021c24c90a720c62304280889708a20de4208875d0eea11e2853c4e9011a021c3c4875f214e2304280889708a20de420850a78f0e1dd424c84e908be42961be8470a14714242758540a14316f4838509f8ee61ea42b8861b08e141ee27c907aa13b04e424a509b8d1215622d3c7e90f76169a384c7b50e11237e46f909989f622aa84bc3f11f8d237e0448087031e237c4608089011a1b8c36f8eab1d46133483fc61f05ad237e46f907ea12b091c744507f8a5e239c31f87eb0dce41fa847c4970a9d237e232908f119a13fc28b84df0b7a170c44b83f111bd424e1878300a11f423c3e986e120fd424628083f109bd423e29788e71156126c75f508d8dce1faa845c79f0c65422628484caa10f117c842c78721071dd423950778fa618ca837c68b0cc141963ea84730c2218ca297c67d0a5d1b9623284e08a5f14bc466851f0dc93e3e1618f8e8dcb19c42f588df0dca1e243dd85bd20c941ae1858660a0c713b483150698bf2037a372c52f119a169428f88ab09f615540df852f119a147c04480870ce217ac0c688df0dca16f43dd90709ec73cd419e4d7d837e1552661c5bb20d1218638982628ffb1eec3f445a58112023427484ff1182418c455452f8b4a1924297886120d61b9c39c86df1d5607243fe830f06791ff683785a50c92022404686750ce6141c2f584cb11be23042df90768a5f41bc32f85a50c921ff4044808d010e022c19086750ce6141c22590830dbe3aac26588c10a02134c268852f112e35f466185c70556417c7b18846a107192483fc089010e063a837c5a520de16f42e288df108e17ac18582470cc218842d95079848e16ca2d2c4f720f2237c320808d0116) (ReplayFast.packedGroup 6 0xfe42228441109233446668cd7184a335465f8cc5076e0bf42be8677199609c433288898b2e2222637c57d0d2121860548cc110c203e407b80cb0ba220e42008c6e99bb186c2664c6f815e000c046808b227602b400f804f049a383c6d68e0918de38346c58209077a3f9c3f94cc19072100443080cd07f200842e880ac90c320e420085d1015521261048cc084f720e42dd808d010e022c13d471181960334126803307f102a641c85bb011a021c04580a904f7212410582630e221d8420a837f116102a62dd80870116190413d8ce301520804325886120e102a6303808b011a36b40438cdd107217442008e03015203dc6b940a9810e022c0468cdd015201146b9cc6f04663302671c27b0ba236dc6b980cb049a007c0fa8607011a021c6718839080202b26b9c5d11b6e09ec6b986070422021c0468ce3999e336c671822d198135de22582ab01bd35ce41c840101553306105881284f720e42e88641080219742dd80af001e000c05c8089011a021c045844307f20fec019802106c60da426d8217249233046b98d791af602a413d80f71afe35dc62483af046601dc3528efb0736492e2b085a6a49309341548300a0e320e42dd808d010e174483887bd0ec210541bf883c9093174442452478c7e190c46452458faa18d241cc5cf0ba216ec043808b10721724105889904c61c2483852438412204a920c51722c548fe1928672a47b12dc249523b840e17143d25239805e007410a4f8d9f1a000c007904aa46f0074018838ea46b0d340f252338f4648c60078398a17342e42d9522f81da1a4282aceeb00e90aee12882ba8d234154348522d889606ec3378534a2e307c48b8522b88ca14a424652298a521b92913c053023d48961bf90be9d2b0c141338e94a447122c1754e7380c603dc7395221878214fc22c521f83da0a6410f504781ee411a0a6c0470212053408c521d84ce3d3a90dc0e908663b0a90cc62706ca485e2b38034a42b1a2c305521386ba100c1f04e9b8b1246226dbc1f91d35368e6d182311b6d468607e91a0a423110c26d8534a41f1744167511ba236060a906c09500ca1a8431383710069482e0108116a413091c13f52078c421894902c6a11eaf0a84115473f9eae05f21c1c051014901061dd8409008203a4217835b23261d0c789873f0ed20e0c24e84528d3b022403081a10d3a464a901cf130731480602583d500f947fe07f91a0a3fb170c2b851578c5a15748ab8634a3f7170c724518f8afa463a238c4ed08be11c26a5c1ed1a9547e626d8182a3ef01a403291f58c4612528f9c19723e5336e043808d19b547ce0788ef0a3e3035406381dea3df069476f51e1834647827f5c501084936de1178db6804b01a400c8025042a2e7a61fc0191fd530c612b809c869f30c42be8c3e86930d3c1a451ed8d861dbc22b51eb83da087a8ecc72705b547560768231051a47263d18ef10d4a0014039519b877a2ff2826c57d232140b60f882189e1f0a4c7874d95845e40b26c9c7f11da9352e116919a9a83364c1db8d949877475461d4d0f8c260b5a61dcc3b00d2352c8e48d409a0334046878185195d30ee1d68c3b07660edc8ec4c3b80c60eb461d904d1a8147a63a38f130d963c640058edea3cf157c2de8572a3cb1894248506f861a41ba8f1c55d0ae1478614c81249c03378c1178e00a3bf15f470051dd8d16454a8edcec505b547668268d44a3af0ecc70a51d58046006408f48cd828223328e9c62b0ccd47461f885b0a39f13dc2a051cd853223028e3c0d7004e471a8e5c35f07c13bce0ce8ef2a393009c00c83ad071d30ae6168c23030a30aa8e3c5cf0b920fe263fce1118fd415600a800720a947162b986150d29350603491c5076e0ef46a051c580d2018c61c83af186d38461db83bd1c21470e3528efb073141360138019071d37ae1ad904c9b47368c1198deaa38301a40328490a37f448416a51bd9ec20af26c4c0d701aa01a403291bc9ac7019c032806318d2358c0a08d88a37b14d42328490a37730d4685814119e93d767ae8224a373008c00c811ca36f0cec8dac73b0ff146ce0f08354a363099c16751af864246b61848354a357019c032832f05d946a6118822f1b65469e00a839ea34b009410a4c7b98f615f463c51a380ce019419282e4a203196488051a187ae020a8cfc6ab0e8e0edc1cc919d801201d2829c19920a5466e14682188d231a4411051998c4a07fa8cbc24d232b0c2c180519386b60ec41cc519183da463e14d8220a31b114c7f3cfe70ed1462e02280f700f93fee0258ffaa31311241d551878b1a436a818c67d2061461606d80cd02a6079a8c1c0cd019619bc2ff518186c60fda8bfc29101ce3c623aac3e30bc61e5c3aa517d898a05f27b7c1a7053a3dba8bdc05d034a3c9a8bcc0f9014945de23383710c4d45d600f8116a2e7136c72a5171852608928b7c1a3025945b607b807ea2d308848b486f8a2d708f438391698e66178a88fd11f0bc5459e7b18638a2cb457c3135163895e153a8b0c1dd0aa9457e22285ab06e20fe28aec7e90f7616828add0591ce12036184880ca2b3019c115802b01bd455e3e987a90ae145563c1818ca2a70c2433051518be219c28a2c5c322893a1e3468e86a29f0df429784750c36187c2bb912105ad14be3bb877b0f5a1c9c297514d8c3a0b628a5c37d2293))) (q (q (ReplayFast.packedGroup 6 0x330c311827f0506138417f80a302fe0c748d280dea2bb19042af85bd22b9239e7c788e701bd1e0e0448087118622c43c19062a55b032495652b184d2182a957d0f10c651e6e5208acf15ce2b6c0e4928b0a1215043ce879b0f0a38e489f86111d65422e8458540a55b060c066803107fd4aae0c180db07fd4aa61868120a54f1ee43d59148a54b042c08b52a38cf619d2443cc3b110d213661d884ca41700c490552a18c521a14330529f85660d02833c5bd20cd4a76159929b9e9618ca947c497093a4a3c4ad529985ea2e5294bc61f05a94a567c7860aa52712c424652918ef21eba66ec7e30b4e3aac66e5211a4221fda947c13909254a3624d849f14d94a2e1879196a51306c40878182a50f18cc3e991019d8a1dcc88052858c3e11ca941c63f1e65392e5738acf0c7e392a940d27308be126c842527f8c56491692287b89a1f1f0434a87d31d46343c31a525f888a497a93ec1c9032149ee8468190a4f31de423b50878932421c93952638972046a91fd0a908ed392e7259272a28712d42464ea9865a0ba26c2cea305b528ce187919484df09bc11c83db244a450c06680db07ce111491f86510cae140c20d84170c160794159826724c640c44778a331b0a3aa456d89b115ba49de76a820921e3476c3e94ea99d5243c422f913f0f1a1cec93ac1c9068143c656781c91e963b52754cae715a2126c31c845f21e128ce51c8a411452290c7548a32a4e7117c89f4ea988be44fc3158ea8a4c7099c06d80cd01ae091474680950b2a16642b692630972046c041805924e300d4937c4690c4d498e72f8493091a38dc16f9194a47f11141f380db01ae48fc746926724c549b68888476a4c709ac21482451d1a025401a8183070e498a935d07f08ed498e304830b104a198431186210b3646542c982e3092948fe18582451d1a025491f84290146498c01a5269861e364a933c46902761252931d26324ce04340848494a4cf04ec932c4690229498e71b810f092936165588abf155226840e485090412361291fc41920e60a1a8a1c26f012a0ffc013923f22863e3c930c32d2329496e92d8adaa4bf45dc1ff525d86de189a8a1c24504de0ffc01082152285496e2848acea4ab0ccc915514384de0ffc013923f06160a1c04a82430142037c1858287014249548a19194a4ab495419681bca4b303d435c52578a12364a92ac245048606dc8cb5253847223ba928c3ff249f0dc41b7924d8c52189a925c021042948fe13783ff0062060c0d8836f1d1a125291ac6890aa93aa675486348f071e0c0c7522b8cfa19d2912c30b04861a2c164922107fe009c0188021244a48ac1438245042948ae1649221012a028406f831f2329489617e818303520d52910c445242948761d2922aa427126c23c41218c5204823cfc79f0c7109be280826f0dc91fc63f886328b5315842eb85a8897712ec2a751a1870e10a2137d1a104dd48463ea8ed4a413125c23c51a18d1246828a3c0c70142451a903c1a901bd47de1649214a343137428083e907da02541858181048a446489d803501421554214810100ae0a1a799c7c11e65230602e88c08b4f19042d3519f8932126c53b518d8c5639228bfcd391a1614f469e517d88f2444688882daa2db07240c55151839234528a5c10b023d09be13784dd0a020fa41f680950616060412291192276451e01a842900ae0b2c143426f82f614041f483ed012a025c20c80a3014209bc89d88d10c8216f43ac513b848605fc06f4b89971214e429f8b8a91df19042de913a84df09bc1368097030223ba880d07f08e523be08f88ef220144ee2af85a691df0254345867d02f6090c0bf80df03ca451c89d88ef0c7e1d628a3c5bd10c60724683856f1a19440604a91010cc144ee3208758a26f18fc88dc62b1e59446603280690929440612291f70069354e6a985390a7e345a5c4cb890a7a307a6a9cd530a76344a466c14711993ab627d8eaca1df03bc8c6475588721d5286bc05707211c060cf8700a1a3013408f50cb81de488234ec43b0d39431e32a9100a17f03bc8cf4ce199c24462844c465228d41c6043917e9d3b017c8684e7d8862432a739c2950631399e2198e7c9c1f03bc7334e0d820248d2704c5bd2449380e0478e729b5b06a488d4c318b9a482201fc03f1861362e0d0917c9aff16f48a54d7b887a435a6bcc2a3218d35ce275908884770a5411d47f381e61fca3f7c0f10fdd14560d385148fcf0a5c3f34ce380ae487266bc42d242533460b491a0999b06d49084ccb836a47e2664c68b21dd33162de90be998303fc3eb47cd81c61f3265fc681247d21862c3920690931a1489b48398cfa45423efc04522d913660da84d88d2316b474e427b8cf619ca05cc0a909fa20e2056c5d10b9e02b406680aa815b17442e485cf07f2008405640a98b9221840548087011a174405c8211199d02e62e888488153174443088390802021c04580a9019a1c441fc8033004209ea054c0a910c2021c04585d1042202e213dc2170173212466340a98ba220e420080a9015f007c010824d01ba0fe2054c27b015216ec320808d01161f7c9258270815302a42e88db710c220e420080af017202dc043824d042e0374155829f07f20da44248cd1199a335c6128cc519920edc2be82310d2102a605485d11b6e218441c84010c9e0224043803303ea) (ReplayFast.packedGroup 6 0x171c20784fb20ce1a2427e8a8713b63cb427492c92526495454252938416157c324918ca4ab18a48a9876307f20dbc94945c7881e495497f89ed1506026c55f83db0b8e18fc3f58761082a0dec52d92830b322af297fd255081e4bfa989c5d50c154bfe97f930d07b616f432087e90f764acc98289ef262316544f552ffa5fe4c3698289f0a4ab103c92a92c926194c3e04d820b06fe4b7420a82d90ebe18643f4530da28e2784986820b06fe4b7416d530da28e2a84105930b8c7e4c268ec864a93c3451c4f08a0906fe18fc3f5877908f211dc24b845d09194c1e50592b314054bf63f487bb256549562079254a0df0c240904763819a41ba3aec4150eba1d8c3ba86e908ee063c22e817b09c1495697e9255260b19042de9304a4ab16f492a86410b7a1fa43dd83db13ca278c959859513bd4bf62de92fd0c824c1632587272607082c16d52fda5fa4bfe320930093bb27740e489c2a5fb27942de9254a56715842eb85a0a4c30dfc8fe525586fe157c320922b8d2a1eac8fe520986120c6c18051478b8a170c4f0513b853e0aac305506f8d0603742bcc2cf25cd103e970857907d2103c274830b104a192404a913b060a05fc83792b309f613dc1858095156a229c5588ab30c563e3c13f855f0402392289dc40f09ee48242bc8095081e13a418592e507da09148a383e9245649543448e4323ee153c25786e51d3644ec0328494a4ab48242bc8095081e13a418592e507da09148a383e924561a24721854f246a138417e817f2276077c032816b05d148ae12183e9012a229c06f913b24c1482627d840e8af3103c274830b0af219f4915925520d60cc431184e105fa482497dc4fb20cf13dc27e8a7e8af30c2c20784e9104a0f6c2bc92fb09f63cb493f90670616192427b84fd14fe2a1c17f830f0abe3b5434487d30fba1edc39d85a10676175497cc2b30c154b6602780a68af3103c1ed8239061613a441284fb1e5a15e493fc4fd1509419e27e8a1c9e5b13f4541457989fa2a1c93f9066881f0c2c2078579104a13541824579a5c215e26bec1c906cd15e62bc826f081e4be49648d7d157e2af4541863f0c564b642e18f2c9afb09bc2bc830b081e4bec6be92bd134535f632092f9259235f450e85bf0f821f4c516862b25fd35f6320830b25fa1a2427f82ff061e4c0c2df864b0e7635f419e53038c822a1c980c5bd1e654bf632092f925924bf45438a7f0c564bdc3ee92ffa5b218ca97ec5bf0c961f0497b87d31daa2ad2947c7af0f621c9c3bc929b05b115e69708578a413025427f903107f2009c7c7828320be48d2832c49b250d15e6207826f20ca4a3c2bc826f0616103c97d8a43143e28e431f868909fe170c1bf87eb0ef248242a7457986164be496483db05fe0c3c97e8ae7153e170c1bf863f0c9615e439d8eb6a51f1904185840f251e1a2427f830502f616f432586e91afa062a97ed2d9250d4a3e185826f081e4bec94750658616103c137906525f71a2c16492e704fe0a0c1fc804f1ff14be626e8e88a5ef1ba439d81c906164bda947c40f04de41949478add1526170c31f92ed86fe4b4a94dc61f08ed4a3e2de86410616192c39382db04020a147448097242705ec3ac5065881e09bc964830b20ca484c5738a9f0b8618fc1bf87eb0ef24a3c23c5213a536290c50f85c30c7e0dfc3f5877924254a6e24d929aa0cb103c13783db20ca16f4320830b25f24bb451052f98b7a190418581c90c961cec37492f7a2da06440bd809706060a0c18792faa5db1fac3f4837f0ec21eb420a92f919894a6e94d82b325ee4bb297dc2b3067d419632085bd20c94be6100809705094bde100827ea5eb123424a81390b2e1302979c5d722b94bc63168634a5df0c3c19d529b8936445494d52eda22a4aba975c6e922da4ba60bd86e4a537126c0e4929aa5cf111430552e588da060427050e984121e92574c63f0c5643a2207c30b04de090c122840f05920f6c11c868b11de4b942e1824504860c2c18d919706aa0d440bd84d5037e0bbc835818b02361ba4574864aa5cb1a2c18d919706aa05ec0df818b132a1b8c1048d84a5c7025c14345798b861fac3b08415012e0a1c1008578881f103c970c67d16854b7e10489a0a5bb1c9439387790c96185c23b52db8b86455a5a1c32f0ce9103e11c826f25920f6c2328b4311de2a0c55f85c30c7e1fac3b09283157a450c9498a5b15620dec2074b4388ca08e413792c907b62d0c96cc49709194b5e1bf92d58b864b4e32587eb25a31c9c3bc926aa59b2a7c24d8a92968723bc9679143252612341c484b90236078c966837f0b862d0c85452cd943e293c549837d25994b3e47792cf06fe170c23c87790fd618fc9438ae6a59f4a1c54f52cd83923432965c63b1a1542a68548478a50f4454943440f88a2103a964c36908820fe2963c1830609469651691a51455239e19682fe84df239c185826f258b4b0c0d98304a5870c2c17f48e7861609bc18288e71d1a499e9338182a5830c2c164922107fe00c474492bf85fe44660d9818291cf09bc185830509ba446447352bd84124ae2473c09504de0fa4185830502fe239c95dc32b05fd4ae6320855f0b7a4ade73d8572a5670c2c34492350a9e0bfc959806500ce031c0ef92b582d60baa959cf8f11ce0ac430551a58b7a44da837c50107d20c2c04a906f0592)) (q (ReplayFast.packedGroup 6 0x28243218ae98416287e2e293088f37026418584fb04de0ff401883fb01ba036c22291f7258e1184010811f030600cc06683db1c16287c3cd868925ce0acc927863f153e29042e1928b1ca11e6e28281e5104a1e6c6a98ada943f0f6c04c846109f609bc1fd844523ee382c31f830b07fa00c406d92c7047218c4574868925ce0acc96784970aa206fc76a87d30fba1f0439d85c30682287a574c631259e2ba49664e0b89f62b44550864308be170c1bf923e93c3140c4f092349a33026c0c84cd59a3234b42be8d2288c33354230441386121a2c2818413246a037406d9221068e0c046bfc2ff030600bc1264cd587b613ec47789dd84722032421c49b2105118698a84fb08c209bc320809907b6210c4ee8503246a27842de86950fc61eac3da932f260d27863b1840f87fe103c82c49dd8c8213ec1ed85bd22ba1a543f185d71d461eac3da930307b64c1c2cc859513a627ec84389f490874c5427d846104de13ec32085bd0d2a1eac95c8d7f041627642cc8a0a8af3190497f44638a06423a230c09907f60ff406e80db006600c40c18461049a118c184830488c7036c06680dd258e194c2bc446181320f6c27d83fb07fa00c406d830b24a64b1a209c3ff0042140c82c91610149103e0109178815b140c2a74099881e193c5a18099081e173c05685d10cba196c2dd83db08c22afc5418f2d0c7e27b404d820b0fd21fac387875f0dce098c2098239060a05ec0c681bf246a2ac429e821119a91186230840f0132210c23148afa2460b5a421c55f041616ec3aed1d90f6215ca231c5cf0ba20f6c4f889db13de13f498844618132103c2e785bb08c2082c23184fd2571118e9938a8688c316ec2e885cf0c8227c44ed84fd1e65026620785cf0caa193c04c90310ce20fe48af925c8133103c2e792c907b602642e785d10b7613ec05cc0b90416080c9858aa0840713ec98740b989f62782057d11308f1026604c84fb2609026604c840f0b760dfc27c864125a5026620785d10b9e02648e3865d0cb6195432785bb13ca13ec32092e507b623bc3f5869504721b9c3ea830502f6062c05781bf1386277476a81c30aa6278c25f890c813302e41ed88af06fe13e42e8865b0b760f6c3ae80991d6e0dfc27c864122ba1fa447787eb0bba175c3d687791086382423b82031c1611842318f309d6f17442dd8eb69f8b203418d82f126413ade27c86410fd21eb470489df841225c2457c5cf0ba2277c4f285d7115d02be04a9209101a137405781fd19de00d25cbc2f105cd22de24f9286881f4b8420748b38c5a3922457c4fb22b920ee33e86708b8f3d0c4d144bb861e3ada207cb970b8e14041f4840f012a0f6c88d86890a9e48d44578629097612fc8ee88b3116e20ec51485c50416479c3d385950f6a4acc51348b3837e22cc7e2820b20ce0b6c76287352655419e10585c123ce1e9c3d885950f6a1cec9598f43133d3f1608d89cd121e08444b28cd1041201c461748b3957e27c4105925523cd22be344854f092e48d404a83db262e22dc41d820b116622bc9498a2891671a2404a83db0b82157c8f387a70f5a1ed43ec85a10baa182c75f88b31f8a28aa41dd2350d1220ec94989c4916f1a2404a83db157e22dc4f88a2d1f8a1704105855f0c16419c8f353179c6a4c5c4f68abd0b8a082c315863326331f4c76282d50c3a392298bc1bf262e1704105855f23ce1e9c3d887b5253f1cec2d085d5253e182a98bc9ef0b7a157c31586330fa61ea42b992e98412259271acabf13e22b0410591e70f621eb439387d91c69446e5cb85c70a02103c1ed9319223618a48ee92e91452271498b8a24a5d34ba4994532f8416479a996d2f313d54ba632484f7156227a4105855f0b2a15cc9748aaea65318fc99489ed156217140e4864b0e764cae7a189a0a6534c14988d15d0bae4c4288dc3db081e2e5c98c93292235495689082daa237446c24b925515622af4254931d1285495688d9305092e27b44f789e922ba12942eb89cd24aa27aa88dd11b2653192427b8ab1156627a4993c20b0abe463288dc63f264e4ca455e85c522354ca698293278c7e27b44f785bd223549562329254a6332afc4f88ab5262f082c27b92b8a5d71cec7a152e98f4e1ed49594fc583aa3a825cbc5c7081e4c5c7e284fb0a024ba4975820b0b8a2e5c9858ae6a5d7281c83789c6a5d3140497486890a9e48d424b81bf25d625b41059318a5d7082498c52e989f64ba410585c525d62e5e10882db0e4e192c5cb8b3505e6046a975c4fb15ce2b6c31f92eaa5d313ec4fe81c912da082416d87250dce4ba40c55325840a3d0c43f82daa64718fc32553219b6e0b9a98fc11b16653f1627d850120ca4a1c24b84a31f8a254c98ec465263704e4247529386124584949531989f60b6c8be872506e61b9c214809703214a4e0ea8ea101be485418e9292a62f103c98a864109f60f6c2de88ef0d2a08e475187ab101a4c5c98189c90b3235fc4e053178c8213ec2de87e90f761a543ba87ab1d464c5c983859905b60b5c104861f12c20df423b53078b7a4c1c2cb8d7f13ad4c5e32084fb0b82192c37486951d460b6c16b861d0b4e08e412a8251031e39440bd830f060d4bae975864aa62b190427d92ff8b7a343a949c2ab05fd49561d2848ca27b44f439182d4a27b157c3d68572a0cf175489e45c7a5c2) (q (ReplayFast.packedGroup 6 0x40ea990cf3d08ad132626487e2a62f4b3c13253158ea21d9a988c7f50cd14c3e98784ed09de2a12987caab09f22a3a2fcc37d14a10cc619885f90ce519de2918676a2670cc489982fea61b1a2c1aa4ec99d9215ca90bc6270acb159490b47f18c561fc2985c5cf085133be2338ceea60f17142de8a06a60b03d422a53038cfa19ca953d2a70b454bfe07a82910d454bf62e285bd13d91c3e387823904c13abe33e8eaea5eb0df452952f386fe0df45254f73812a3dca4efc20b13bd118e1048462a5d7082c15c82608f8f18443e352858d2a39e43ba9284a5cb1aec3a88cd68cd7173c41245a38abe168a207c40f0cd54b86105870d04c5437e86f8762a5a718bc33549d58c822752967c7130f6143ee3f4855f21f54b3616d8ec50da14b0633d827b089619d2959c47725224522955c0fd010538263208e7b1c114a7e2478491088e14d294ec04d02394a5e2538a5ca5274bac325528b87b60dcc20f522182f64882264ceab09914a066db82dd05fd49763fa8666a4a70c8418052518c7e1904573524f88860fe2924c4a3250d49162838674a44b04e4176522188be38fa8fbca4709ea295a87ac45f21e9476630c82d4a36f46dc8a351c78936127c251892ea37f190c3208aa8a36f12742508a6ea34b2ad42528a5ea2db2ad42548946a2af455c512516185720cea8abc4a5141d451e4aa893509322512402cc3b1009450e0488093060544fe3218641159d44ce1558672a24f0bfc3488626a0ff41fc26448ab8ac2175c45590c8a24b46dc3344d85840a0b52386cd850e19448e0bd911b865e0c02889c32f05fd438e3e090a58e6a0d02849c1c9153a0642847c30f1ca1421e406831b2641419e12b82da9f8b19ec3384f31a25e183430c91269dcb4c6476a4ec98c2646fa71ac1c503152a7637186e91d46192c540c61905ad278627b916c92d317148ab483b841608244b447f7841608244b7479b89ee13c4563478780e205223b1d2490609118e1058966882713dc51d440f8d2a184c89243fd8c5618b454e426f8fa61b840c5412189fa13dc54a40b98a121e1c3fb8d731d9205ec849409987fa173c05c812101322aa420784f104de3f143b19250881f02e409083fd0b9e0264554864307b6118c4f6820b0b8a103c8868413157e2ac427586950fd63a8c3c59297227d103e05c812108c62af41fe80991452103c9708abe881f27b42e285cf1552190c3158f3309d213ac5588689246a153c20781bf092e11143cd44638172048404c8aa909e2118a3cdd29d0c15118e4f083fd813202e40908aa9150613bc1fe837106de190c2e18463249a2af2231c6950faa4bc455b88391daa2afa090c79b1dca2a0405c8463221a165418485cf024213a41ed8f312619118e3cd8ee5150202e404c85950b9e118c71a83db107617548ae4f4b8572394241dc83b0b9e3d2c1ed84631c6a3cc699685c11e613d2e55689f1041613c495c479b9dca173c54086830c521e6c8354f318c824c3497e930513d53b9604c8a81249e0ff275bcaad09de2a1a540ca811dca02647988f4b088a0ffc01980311d6e0c2406c831d0556060c1814f4b8132173c7989215058a2034904824d005e00cc9554f318b9e48949604ee5950202641fd83fd01ba11140198e4b1d6f09344064e4b8ba247da540d2e1150138d627884f715491a7e34f86349aa718b47974a81817202645408a2309e2354c344809901722a045168e350a06153c24b91a49c6b288c1ed8a1d09de4bcc75b8a269503026405c8a81155638d427885bd0c8202e43f489e10f5a4cbc4f74e3595822aac1ed8a8509de45742eb8ee49503157c2de80991aa61a2405c83db1502173c28192350a9e06fc24b8e350c5618cc3e987dd0f6e4a7a71acd530d12026405c8a810a06153c24b8aad1c9638d2540c5bd0d120f6c1fd83fd06de3cc43158f4b15023adc27492350a9e06fc24b86330fba1cec1a082b325ce19546774a81954e2a0427792829e9718ac2de924525653cc62de8641155a2a1c27786951d6e1f549788aba9aa702e404c85bd0c823a341ed8f3115562b04559850909d6354c3f58ab90f1644fc22e92f49e633cc427885789e6316f43208aa5155a13dc7994e478b7a391c8a44ee595723ade2de86410fd21eb42cb92b9229208248714e4b89e22782705cf4b1d7d354e9598ee5042d02e697080b895bb17143e04a91a2661eba4fec65f258d257e105820912bd27862e7826e93ab39ec8a440b9813202e432e85d10b9e0fec1fe80dd0066093406d8031258d210e24c90a48f3713a4137478389da13e454844618f561cda1c0c057071d085e2eb862f0ccd080e1038e4881731e6c230809904063f1427d8e8d07b6085c1c0841301710e068338a0715b61714725421789f62b447058a0915ce190c22f84130b8a210c56e420388c213ec1ed80990f061e6c6a982030ec60ffc01980310042085c08f876307fe0d8c1b783590c7e13ec74683db08c627542e2820b0d2a349c6918d211a563a8c3ba843100c20e0416c861f05a60b4423986930e86464a4eac4fb13ee27f4843914313a9118e3b189e107f5080e27d8d530c7e0f6c75b8a07159e1714101845f0d2a392c54f877515b6118c2394eb789f60f6c75b8d531e62419e31f8ae913ee4a044fe4f31a50e118e34484629d6f13ec74683db0173451c05c4d5395a2) (ReplayFast.packedGroup 6 0xe2458253cf8cae19340ec8558a79b0ea424953cb8b9a158c2d953c9835e4432893c4d9224d4f1e0858ccaa78b13ec73c53c3840e479a1b7c36f09ae0ffa9e0c1fd0499427e1058ec8a0ef427c83b53bf848a3a229decc5f0772376a9ddc2091d910ca62258328a77314cc33a4cdf836a337a9dbc46526914ed628084de85a30b4416b4ee58c56171477253b3827212428e9c50923a54ec627f8182a75f196c32f82829c0f158c70344e18216043427053ad8bd24142111c299044531be21e8c6e8f8f038c03b46678a1238e475587c70ccd4eae34083270ce94ea627d87c0a74f32d468281851a2933fe67f81851a19220e2cf8882a72b00ec9ca53a5807601d29d1c6a104554e8622184db23014e7e2219180a73b07e47da539b8a2204149ccc4c303054e5e2c38626a72b08cc039539385321e8a9c8c03900e9103e31f840e99e310cc21e8cf09dc3022c14582511dc14e3e34285589cc3011c730538d808e047251ec00f002a0862493d38d147a0714493538d8392070c4ab5005876a40129c5c363249d3f0e2e88fc2a7130fc482e53878a32153a98cc13902ed3b2698c860f1d914c6698c8634a70b13ec943538381da46f403b50eb885a1152857c4f7215d1396875860f0c1a4ada1b8c62509c213941b8924ea6ff110c1fb4913a6fe244c24d890ea70327bc4ff849d12314dfe25484a313d14df627e9282a61b0c34164930ca6f7015c6d852ef8ba24772917c28d245d49162e18a9e85030a0411d4f7180b63dc28d9c58d204d468e21d9192a11710bc8c9507d81fa1562833c093054e037a794c43506be0e62752c10f199531ee0d2812c91b717ac2d948d7861e4912468c0ed00ed232e2b19078917713cc83248a79d4a062a448c4f50f8121e607a8340907f10f40f690668f2b16bc1fc472f8e5e1e52410c11f02e1202e279849b21151a7e033806505d5080e410820311ae30ec2cc887884074dec46582031176216c185880b05661824302862d0c6a1f7439d87d30f6e229c46d883f1e521a7a41fc7e5061e0bfc11c82470b462342405c20326f6232c31686350fa61ea42e8855d01ae035441f907d18f6479c2ba91fb11a20dcc4488e990c1619f429a880a98f701a4031822d045e31ea83ec20326f6232c316863506161f4471c87d90f6615742c08f292356236c759850710153ca618791ab11b60bfc2eb824711a120fe101937b119618b431a87d3061617542e8883f11a217ac46d87e5061e41f245dc20301aa031c34582c9061a22ec2ea91a311b61f941878f2906a1468e101830d05921a2c06a80c723460c94794c2ef236520fe2de87a90f6e1e9441f85a29177392c101483f840208e413f4203a6f6232c2ae862d107e171410148a7a5de19ca405cc3b10f2229c0328069247a202c24a84651e5222ea9bdcc3b0b2e21e29bcc2390b454dde185907ca0f3173483c537586e60f628f4c591252d1a660f68699243d42fe21790be9ce7067c7394e2b8a0e38aa703c5c91c0d0cc633e83308b4316f42d045a38b7a168a8a4c5bd2291380e0dd8e0298630c2c618403f81ce00fa8e6c67b26e91b9627f86e4897f1a1417984be9ddb0a7477650a580be4732211c05d23d11086211865b0841419e2be8f09231d412e1de803d00e9049e0a090bf076e1b2c0938013000a412a163c0891de50976163825b8c8a096c12e90a4858f1f0434a87351d46419c1a042c1858e0b0406f53758ce20ac433a44bf897e397a7b1cf630c6941a62fb9068a6e7148c8184329854a430a193c329064e037a9b8c1dd06a9473e0e491cea6df4a3452d84a515614db6406831b04ce0d529b5c04b01014da60478095084d4d9e048809509c94d9625991e4a3ef47dc27984f914954d6e8d2860aa6af17bc9ad860a8dcb145c3724e078bd216ca6d8c09526ad339e29a8ccd19bf06ec1804cd399a6381c67382551b79334e669825104ae337a669ccd304a636c29b1c4f30a89034606280d1059d4d86173922505e94d7e2328626a6bb3efc271535981ba4d629adc29f054a16ca77ac0d91de94d6606682ce841f00bc107535786c600d29aac3f70886124a67ccd15187a050467c53538bca1ccc39853519dbe002c3d1534f85920a1a9a6d2e707fd38ae21b8e2aa697167c11e534986de0fda390c72105a94d1e09c8ecd05d24d16156822aa6870ac42ff5341888e0eaa99fc3ed083d46a697383fa8eab167c3aa4c7598ea31648d48da084bf081415c825e846b081411a533d93ae27fc24c89ee88fb11f431351a5819603342ff4c75a34a31d299dcc3b10314a5e157822aa3ab475449584a914ad4756251849b125d46de02f91d4a28f46dc8a3929715654cd651c85d7146d4696119822d18c929c699a8a7123494ce609c931b0926119c1d55337826a05c2864c66d21922b2c2848ad6a13b42742605157a2ae286451584991475455e8ab849f0936284a99aca7b1582126456f4a71893e126c5384c759bd246a463a4f8d80c23e32999c10d0c4d484606680db03cd41660f887008f074c3c3c1900ba422474a75bc31d20151e0e3c18eb6804f0064013806300d20e441ec475d84161d721f3ce7120b20f9c73a533188be13b42644ee584163b922d0c55f0b414cbe1978ed2a65b0cbc811532b8c7e190455f45f986fe17e2994c51f10714ba610592e8a64f12bc84d503b8cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c099837716de2d7478086cb0d564fbc9d2468f81de03ac5c34377859218a409882f5027e04bc0ae8109256a041409983bf274a1a9435786c50ede04a45a8860516c62da421990ca82670b24314813105ea04fc09781650216042495a8b7728e62d947ce93a482634ad49fe812f023604bc0848b59256a0b241659239172a00ec099802300523e3c3478b7f028201ac0828031003a05dc5f38377071e2f847ea81308d1f10ac08d813f02be07945f4853720422f9a099c12f02660f1609f811a8267036c097810916b24ad4035802300520ba40dd8d7917d62dfc08d8177078a04cc5f043c581d600c400e838f078a2f8ca2c8be682674ad40118029025e04240858b6d05d235e45bf80eb16b204147f18131a0962f9a097c2c928c20b0c01781330c4604bc08a81b30c5206a4176822b036a04c432b864d0aaa163484e82c3005e04cc311812f022a06cc17681758b2e08aa099c13324722ccc3118115020a4ad4098802300523e3c0ba813f27aa00c400e868f06ee0e3c21586290c0a166c3498b550d4a4e947b2904b076e2ecc2c68bfc96ab18a42cd857b08561b143a78b55177e0ea42bd8edf017a06940d185e70fe22fec1db919a97f718a4104898e977f15ec6038bbf1bd616346084b559dfe1b14117903f23223c3c5fd82fd17991a4e2bd8b6916ba503c825858d0d4a2d5477f822f23210dde95a803b08560414018801d005e0b0c1d683cb00ea1a9435386af0d8a3bfc3b7845508020e44302859704560ddc5b48b5f16aa15f4a07437786ee2ecc8f78403177a110c5db43778076016c11781ed182e2ff41bf8377103e1a4a60bd1ef231e301c61084030886305a347d2b50076041409882c3004600a47c78175027e00c400e802f16c651d435286c528f20f2c60591ef1836110c2cb8c13045602341af868f177151e6215805b0c520e3c60086050b3630742bd8deb18161104223858d1826306c5dc81a50536434aa3ad2b50062007431493a51eca0eb45dc838f0b36163460094118766302a0bac0ef01d62e1c0b58be6826304fc9ea92b500d648e40828ba5007604c40ba8b6528223b7c36586ab28e601d40778c18a8e74ad4018801d075a0e3c60183bd1831504605e80b1034636545fb82dd17754f5695a806b004600a431182c9092e51849ea813328223e3aa30c62928c140860779020a56b007416582c928e64ad403f8cc107ae04cc9fc52b596160b24165801d28e604c4018802f058651d495a947d071d4ad695a947505920b2c1618b05003a51cc098802f0c0a2c44219947928fb165c11582eb28f705745785479803a51cc0988af3027e0414314859b0af651e4583835b07361d1c3658128a8f304c401180290b1a0bb41d48d78a56b51d416482cb003a51cc09880310c520eb41c7859b160a0ebc1dd8b07161a163495a547585920b2c00e947302622bcc91c8af9027e0414018862915ee51d41d6838f0b3618140cb8edf160a15ec58886cd075e3b9c583858d15f60a6ca3bc1ed044951d657b82c905960074a39813f020a2bc4084810b15e62bd40ce8edf0d9e1dbc00e947328ea03cc22d853f161a05945805475806200742008391160a10240538aeea8e73bf4a3554719e7a1152a37c659050a431c1c0546da1ce4394142546b8c520bd458050c780660084863546980a23f4aa33c6570712015c2128363071d51962148b1f17fa4b243e6840517fd518e09f811b28c30bd459e545f81de4e948258b9ca8bb3bc4211945b80260e62a2cc431024d515e0e98550a8a75154a29508588be42142635455838a070c4bd54539202072447b54518a6a034c06f544f8b86272aa26ca470b861f02a25c0ff289305b4041529b809601fa268c0ff0105105e20b84d1273d39e694d8e78a88f024c0488306a6bb070c3f586e70315034e06980cf012a02449ae544586121f826bec4f71af9447688e8cfca887070c68350e38392438aa20c6b518af3c4c7944c27812602447444c2598ae30941288c2698af094c12a8c56a87f02540498ffca87b3c4c1cd4303812602441848302a563194c32e85eb2562236aa1dc5d1104950e632085bf286f13f43e0543589ee289242dc4f710b550ce185826b05460c140d980dea86319249dd542f89ee13c4517542d806a0604180542b87d2146426f5429848e0c2c618828501f6029aa13c5290ce1509616982d6a847439c43085b2a84313dc3e0541f8cae19342598558a83b0dfc8a4541b9e8a1f32a0cc0fd2181505e1db8b9ea82b12bc81d541387d616c2a08c48f088e1242a07cb6316be2d740778deaa81b0f3c248540b8f521c7e38f861d0ae950261d18490a80f170c7645405a1ce0bfaa01c0ef01da2f62a00cd791f120bb29ffc48b07b14ff60778be69ff3015c7fc838ea7f7012410a81f50422196432a87df1f920a0a9fcc62309214fde32c8655079e33043ef8282a7eb195c326854e9eef3ddc794509f8b8a427a9f9c24710194fc60dd90aca7df0efc1e08c00a7db005411053eb81420a1a9f4c41907214f9e2ae90fca7cb0f1c5f053e381de412a9f0c4011f754f7e0fa937aa7a700b49e953dd8132137a4eac5bd13a94f6e2989030a7b3188c0d781ab091d458e28e916292832abc2548940a7af126c2518950a7ab188c09b848f035e05c28e0c62323814f4e32b8655003602542128390a7a3) (ReplayFast.packedGroup 6 0x38340c981ad219a2cfc3638f1b0475057e099812f21a22cf2099c02500760b24099815f01de113c03a86a50d8a1a3c58e8b130c5242740a78f47162a1bc458b468f82be03bc09980250076113c03a86a70d66174432c8201050a093c8798f7f0802101434782c9089e04cc127827502be03bc012803b00ea1a9c3598f7f0d4a1b1409786290d26047c0a78f4700aa2e0c5ae86f1832e04aa349c44f0266093c0af80ef21e610142008025007601d435386b31efe1a9477f85d10cb208041428b41168e0e241b18c070b5e2d3c1e38597168a51b459b822f20991a3e5f08be506c6091c603444f859218a4a314275823651820afc629059243e431482c921d604cc2e88659004a0804142812f05960b241278b4902be047c0108055164a038c87993910d4a09d417e8b87030a2dd213ac40101c6021c02d8bf5170e3f8c0cc8185180e2dd42d78ccb183a306c14e843f0f45057e0af815d02960ba408f801900aa195c32681ad215a0794592854f01c643cc2218fe28267174432c802504020a1409786570c52093c1d686050b3615ec0998b25183a09d45dc80670b1a07e460583b318020e242128db100aa2d2213ac0e3075a08bc8c886f11dfe1acc35287cd1eca10041bd813f0712046c5a041338c520eb42cd8605004a04bc16480ef077a0f041db813304ea113c09f919b1fa9113e314859b1eca113c2c68c0d17c60bd40b28b44889f18a45d78bbb05ea059459b4275876e0f041de83ad049e1a94353878f0d661f342008451089e10141c48bff18062ff42208e5500d211fc09884c3180a064c28841338af642745948b21027e163458d822f1eca3ba48c840258c52174413a8755026600941d683bd0c0a2f0c2cd4025826603bc13a875504ce431c87b869305860b242e8868f213a04fc5b6919d163e412c357876f08aa10ac218842f164e0094861519d8ba209d43aa8267218e04cc34782c9213a2db409f80ef00ae08540f98b1b0c0a2ca42198fdd08aa2c843b4857d1e261aa48ce87ce96db100486b8401027e03bc58f840320962c8c35286051df618842d98b29259210cc8018b208d1f04cc13a875504ce431c09786570c420b242e8824f253210a4347840508122ffc5b68c069fab18a47ea468f81de1a3c879529981de015c1c8840121e604fc8cdcf9728c104ce13a875504ce431c16485d1049e466c099946f00ae0eb41c88401164a3ce607190f282673ce43aa826704ea195c31485d1075a166c302857b1c0e2f0c5928bc9085230741d982970266302a79cc275164a0b248cd824f01c63ce4879519b8c5243e609f90eb85ea2f9a79cc2751e722c9284ec62905ea2c7279cc40104ea1d5413390c71e72301c7f1cc13080e30027eac2f517c13ce613386210ba22db2603d24f01311d565d1827516321d5407182c916aa04fc12790f3080210142048ba1173a0d8c1c8805516652d5631492988eab09d458c80e3010e174432c828500b6195c31482cb049e0eb42cd860517462ea41de83b708662e745cf8025071216342008425171e1f34220829b0d623e4c0c987a284eb09d4603875516aa0eb41de946917392d563aa8c0716aa09d413585d11e72028c0288b9d0c0a2e4431085b317524b242198ba1182f0d7460b4f398eaa01a46038b5504ea09ac5c8808b0d26016c32b82cb0586174405384010c0a3f745d4841f08660a5c22086b90326417a3aac605180e09d45cf83b7085e2d541358b9105962ea43aa8b6f1742167c1af905b08023086608845496df01445b7475584ea09ac5c88ba9052e174431085b3180e2e7c1db842f16aa022c04786930c520b0c1648b9d007a0d6c60b8ba10eaa019c5c7857d28c637aa3aac7550886430a60bc4030d6a167c608c7670ea20f8a3aacba70eaa2e646bc809908991d5602d8629034e1e8c3528754980f09d45d14b5584ea03bc5d1469385860b2434980eb01c62de479c8b168d2718a42e8869316aa0eb4302859b180e09d45ce8ba328d2505a603c3ad00b6093c5e18b9d17462ea41c483c1076e10045d28b9f08fe16347ee8ba7171e0a6c58c80372436066c5bc4bc3875a195c310824f04ce519c2d98c0108522f0c60383b7052e2ff4a32858d25921ac45d98bff0dfe07c49a54b558d2604bc5aa8c11182e489c5a04c1780ae099c8638391080204bc164824f0d1e489c8798b1298232e745998bfb80aa047a5b7c36327d12d563498275173a01440978b6e8d272d543494bbf8d6a2e825aac275025e2d525b7c11f16652db630285b296ab4344599469386e604bc32b85d108521a4c58c922716251ad620190ea8d2704bc31482c9049e1a4c1d683bd0766166c3028ba3183a302c2bd82671792381c14b8133a59204cc6094693807a18a43498ba31efe1ad4354875580ea04fc94c4693807a1a3c03a86a70d66489c7bf8b488d1f04fc79d946086ef101c761413386ba101c3aa41318cb20b2c2e88f8f1f26023c87c412f8c520b2491c92b5025e0424085813105ea05740b2813f02662e945a98b6b16f23c0436786cb0ede1aac5d180eb078214fca2f93e108b504ce0978629059204c417a815d256a1a3c1bb8fbb003a00c41c7812f0c520b2409882f502ba0eb4200813f02124ad40828133274a1a9435786c50ede04a45a88b630a7e116a1bbd2b5059218a4098812f05ea04fc0ae810b0212)) (q (ReplayFast.packedGroup 6 0x4668a391d5238e12ac252893e808b04640228591055e112442383ab06da3ff419a85fe823301140dd81b7035a0324067806707420b74381847b08d206f401a81f302321c5c77e811d2376347461a8d391a7a45fc01d813282330b7408c8717823e05ca08cc1191a751c1e334862b21911c0e02281bb07961d52380c5c50b862792363c5c312190116301804484ab11ec313423b890a1a820dec01f23d102ce0a2814719e502965d18b9d08122c62022c1bd008a164442383cb016601142c882af027a47a400f82e903e600bc4238599019202941e78b14814b093c86c80a519a506f60598591055e04f48f481eb037a06d423f848527462f2c5fb8b7716ca3fb411d41bd816601142c882af027a47a400f82e903e607ac01784490d4e17fc2d5859d108e166412a81bd1cd61b1c313847b0e0605743028d511a6630f46aa8d3f1a6a341407a843100b61c02381ce6b01920bd408e834d1f86029438b8c3d1a5208cc69a46c787964f6212ac0450b2204f48f4801f05d200bc4238599079e06a458a880d096e0bd211ec30b258904ce21890208167125c57a8045089216441578755276e02b44238401027a47a400f82e903e607ac01786a70bfe16742cc83ad0326032430291b3079e2c540d480b305ea04747e180a5122604cc11e8c25028a095211ecc33028a08f2059c193019204fc059824f014a04ce0998c25164104ce0998ce10d8e433412ac70304aa094465e47039976094c6ac46c7852a40d4363413399ca08f409586cb0d564e949c88cc681671c1c099823d02561b2c05986ab219e36bc8258daa847b016c58e8d671aae35a46b58d65051e022421886b8826704cc05990cd163a4e9435286ff047a238c14a8d6c826704cc867823d16361c0a383cb210e0e2c7c099823c8e0f1c0c38386c90ede04ac6218c45188e03d429c845a964331c46368c4118d6312463980f5051e10c41634b1f847a238c14a8c76963b03b46b740b38d8e1b2c78d86ab274a02cc07680ef047a381258dc6a90d9201d4866803d1ab52c5608f9337101a0bd257ac0450b220abc8f4801f03e6112435385ff0b92032429584851caa4e8c32c86570c0a46cc13f80a50851244e48993808eab04f424747179a6630f46948d35196a038c38b46a78cfa4ee2227d0bd1a890a061408d4d080e32ca140c409080632c2135cadb093a2af2022c591055e1124022864f0b924ee42ff40458b220abc22480450cfa17fc2db81fb23d104ce0998da7051e36a2099c28b052a36d2097c0ef1fce1ad2022c2af0b2211248f493b903f616dc2ff402585920094022812f28d62bdca3d8025160204be09780450c520b2409982f502ce2cba099cb3d025f011409782cb1fe24e340ad8b7e826314ac72a4045804a09ac578813105920094135804528d605941748133025e19642e890d128da089c82b802504d6174432c8aef050a0bf40c28af484d70114097875505921a9c0224131808a009416582c9026201ec2274131963a51aa022c12f05920114098826b271a5182135c04502620b2c135807b167909ae0df8045026204bc0b9815f808e047a098c1bf004a0b24a358b1b02ed011609981bf025e196431486230592174417a82e1008a05c4868946d0b1a1242022d01b02660b2431482e11656065c16e8b3f05ea04fc033812f0c460b2c2e8848f092204ac22386c702623c6c0da8b2d030a2c4c135804502be2ce40f58280826700940998afb175e406c59b413382662c5458d4b1d82b22c0258dc2c9004a2c5e09c946a962b04cc16582c900f651840aa8b3c889f055ca304133825e0b24099844f0d4e1d560b1938c8d4f51840b68b3c889f113c9fc4133889e04cc01282c928d62bcc5838aef027e0bac0cb80e515e20594586812b0d9e1dbc585868f885e14fc1da8458889f04cc012862905920bac17a813f089e2bcc577808701ca2c2c3028b1105361a3a227c13305d6406c5a48b2b00be093c0cb8b130c0a41046608b4f168200dc14d84092435057e034808f0cae01143ef83c9006a0da420f904682670bac099826b0c0a1d54012862905960b2417a86a72082113c0af46a7827e2bcc57e8b0b011603cc347c4331181113e02293f682bf188431486230b26166c0af8f2315e1057e7f8816507b104ce302826b004a188c58880450fbe4fdc7914025825e18a41648025026609ac0af82f5027e1a3c16e844f01d618143538d950eab0a4c14d8bcc8d4f434459b444f82be0b24314868f05ba113c17a813f026609ac0128b7d16f60a4c6ca80ef170d1a3e227815f0c520b2417a868f0d4e059459746a78d4e022c0af862905920bd43478159027e04cc012803b00b603ac3aa8b5b03320a543028b6316d210cc78c86a900ea412c1d683b716ba51a45af475581d6009435381ef059218a40af82f50d1e059409f8133049e065c59f82950116016c3028b49169e10cc35d8f191e361aa411e904b0b3e2d045b78b468d4f0b24314815f05ea1a3c0b2813304d62ce2347c44f059218a40af82f5026609ac012806b025e1a3c86881708d1f04fc0a782e1165e2ce459f8b3701d60a546ca444f859218a40af82f5026609ac047812f059605ac0a8844f03a61a3c744469388664082347c6570c9a060c9c391c12801113e0af862905920bd40a8816b02ba04cc1358025049e2d2c59c8b2b03de) (q (ReplayFast.packedGroup 6 0x32ca7d1cc2301d632ac06c8b131eea32841198ca70c0a32e414e8f9f195e163411590e7194a08ec0458cb7087e23027cfc193053a10f421188c101163dfe0078ca5073e15ec8734f75984603ac06c81f3230e436c657857b0b1632e421e8deb20e632b278ecf1d19393d9626b90b906dd3d762bd8f749eb71a3c3b786ce9e9b43946b28ca09e8f04047d94f23885a0d741f14f0b82ea327c07983d707aa32d4656868f1e1310bc3b48f13232532ee00f822a991f0a347354175997632bc0ba8cb9191e39aa774c42f196532ee1e78cba9d1740e41d54e6b8c0a329a65dc0fd19751f161588e9b089200b406f473f997210cc07a857b051203741d287c5193601740d18e3119460a9c2c78ca521ba1e5c2f185e70b3e19946588cb7215611fc39f4e31834601747148f190d2e1bcc00882249c53002c0068f5c9c1b03d414482ad0552328c6528717178632847878e8b18e11f161d387c48e7f122c28b8c9b09b632740ce8107098632d42ca8119027e1cfc76f4e0594ee2b6c24c8abc9b6b03745898491074e39fa6d7c23312c10af6145825105792d1e659842f08622d1c6574d9581fe308c0808c9f196603840658d95194636bc6d5822a9b633bac7ad4daf81c203fc6118101193e365465180cb1b6232bc6d7822a9b63040464f80ff184632cc07081269b5f038407f8c230202327c0198141032e03341d583ad274a1a94362812a9b572c4c2178431195e08ec65b4d9582820a4c6ca4da988623d326d3c47f196936161dd898492270124650822d194e244c65480ff0106059c64f944b00be012c65680211d3632e414d8cb31936065c041813f196a03cc6b683bb0a7e10cc6588441058e32746b78453080245cc9db848e9adf1da43b286c926a135b6216808d01e60f3c72c80831f5a01fc65690bd1942008474d8cb911be328c02f829b045a32a4653944b02aa32d464d853f0776065c72b48df879e163446f83aa9ad7006c04a80c5196201fc65983cf0bb232ba6b4c06301fe037a6b3c199051e1e8a14ac08b052a3c626b2c22f1ab732a46acc2e11945355e1b28f0a8bb334cc2ec4d4d832e2f322ecc0f300c210b404685d9194e34e462b87691e32066c0cb8cb719361a3c69fc48119691766079842d208242f46a685d9032e326c0ab8d3e8bb3410465680f306be10b42ec839b1e261da435a45d9a08242f42ec8cb507ae512c65445d981e60d7c030842d011a40143b387650ea21e8c1f185d91aab181465c4d4da08242f4079842d23fe34fe65a900518ae1da269ecb6d1e3d34e6144828b051a0a446528ca3273a32e2699c3af195a012c1da8cb5075a2db40404cd3845a07b4146842f00c203d4066844b088a32dc658808d19a6327c0cd8f191e263ca41d783b5195a32d45b6920099a731cc6698f2899e731cc65380f5046600ec03b86a51df633cc6518b691a6533ce6398ca701ea08cc01d80770d5a1c6c3528efb19e615ec6828d33997211147948cb09a0b329c11980f50522439c15e8251194933ce7bc8cb1088a311c65c4cf181fa42cc6118c73046600ec65e4ce5868632a2670c433197133467cf80cd079e00cc2c683aa991f323c651828d01fa334472c8cb5195a32a47d18ca103da08b4659908b19a71d24773821e992b0bf46524c8f82ea32e4157858b0456007c647417582ea329c64a8cd282eb32548208cad087a334465a91930e923b9c07e86f701063bf4650801f19c20a840ba4ce199460a6c2be947699a703f477e80fd240232b421e8063004201246508cd3194633440418cb5075a464c65987431e2603d478d876908aa116420082810a7232dc0d78443249e419c2ce88e31949334e11687550afa1d247739190998f0d3465449e580c63e247c98ca313ca329265ec0ef00ed32ee0418c9582ce32a2647ce6b195131de07a845898e70edc1da83af184632d47348cac98e309447e047c38e2e328c07a87c31e261e5c21e8061188e15ec87390db194a0ab486e8cab18db068c635cc9b18930b846544c47876e311621e839c98870a5c8b54c41853e0b3c12380991867110c1b74c2585ba32a260ec08b20592f9665282fd19392f362408c9a978708b458acca119661c5e2be843d01ea2da46118ca90e2e3e8c65a8c9f0d1e0ed458a876896ef15f421e8f130de60e6c00a918e96eb32d45b6c16d19512da607a829b04622d961db8c6e9653065c5944b5b8bc610042ce83f8969f326c5a3c48b196d2ce616f8ca8965b327c0818199201232aa594c48b19352c9e64d90bb02492c862008b211956067c0d18c9d1d4a326a590c443016202f433793430b3a16bc22a8ca5206a1d9a58ec42f16421f0c3a78f130eca0e6c9828359002a0d6c2008b1d19592c8614880f5085e178c2f3859d0cc62c9c1cd8f130ed2116429b8ccd16412c9e1ac8e7509b62c8664e819f033a2c7e65582e319352c76148842f273e493c26d859d193a435c0cf819d194232ac64d82e3194615f4116916896370ce46554b159e260e723f3c43d0afa1f9a57ace31193d279648983ad208232b41e78caf19e215f41ad87e79e121f9a489c0ff10ff21fc04147c5853a10cc1d5848b090615ec65b8cb50cca069c2f38e7d0f261f1243fc15519511d562be835b087a0e7a38bc16d1e3d1c0e1e38e9a837b458443f8d84826704cc64783b71c5104ce1d783b31929) (ReplayFast.packedGroup 6 0x512c65a929b077632b2163cc9d196610c410e82c6836f04c41d68cb3043a1a74657806f1946036c1e083bd196a32b4813847f0af616242418cb71972326c7ba8fd5053638c41638cab0366327209bd04b195904c66598137086232dc34e8caf1b4e32cc09b8431196e06ec65581b9193606bc64f81b5020e1a74657842d1962087429f8143207e1b3c3b7845b080204c209bccb3043a064c09b86f1193e323c6118d65195606dc0d981bb1936041c65b8e591dbe1b3c3b787f29cb306c4659821d0d3a32bc0378ca30326032409f8143195232d41e690c1289632846a58ca69acb32cc10e813703621bc464f806f1946017c0c982991aaa326c0dc8da9196d35560378ca31966087414c8e30836332cc10e806f1946022405b8c9d036206cc64d8e311955323e3788c9f1966087464780890006002c64e81b10366326c655814120aa40fa647c06f1946355465c8c8f1aaa32e4659821d026e01bc65181931f2208c47354d559966087434e8caf00de328c02f81931faa0a6c78c86a9209601d465680371fb91bc6659821d026e01bc651819302ea06ac0d481ad1846326c64e81071956022414c8f911de208c47ea836b9aaa329a10ec0ef01e6396209bc57b0d3a32bc10e8c23079e05d464f869d195e32cc0378ca301b603241d5884700420d841b58cb1084201f404690bd027e04dc64d90a5195606cc0dd8c9d09ce32dc2628a48843b15ec34e8caf196601bc651805f0326036c10e86f10756211c1b08cb1011a42f435c421d80de328c14c821d19563bb47758d648de315ec34e8caf01b61bc47ad8fa3a04e32b27adcfe3196601bc651805f0326412c35286c50f4602240058c9d1dbe06c464d46f18d3a0f2c657469d80de328c3788c9b036e32ac14c8193036232740448cb30356327c07981b9196e017c34e8c23076e36a234ec6f119363e8c34e81571eb53ea61d790028d3b32cc3788c9b0356327c0dc8cb70a7a32d42a8869d076a04dc4974fa399661bc464d81b1193a02240c9806f1946017c0d58c9f01e606dc6558299037232dc1d68da88d3b1bc464d81b9196e06dc34e8caa9eb7032404147ed8e820e72378ccb30fda327c21780f3024e308c3788cb501920f5ca248ca88fdb32cc217806f0fda328a378ccb3085e01bc65186f1193e1fb60ba81a9035a308c64e8cab01de1fb2378ccb301e63d6c0a186f09f3f04fc0414f7588763dd46574f8382aa020a7bac43f086e32e465883691d353bae77580789e3b120c64d4eed835a06dc64f814119353b7607880ed1cb3327c0ba8c229b5703b49ca4d65835a06dc0d98c9f1e3a326a668c431196501be624806f193603240ba8c9f1f3e36ac65c8c9b019203646688caf1cb215ec115801f0066359403f4cd181b2334415dc58d045501be6d58cb9193601bc0c980d918463f5477680eb057632d486686cb0d5601e403983b9007632bc8c38ca09b573fc4064801f1dba3bf45b68daa9dbb3b746118c9b02823e0a776cc9f035a32ac0d78cb70352327406c8edd04563fc42bd8cb91e021b343cb8eec9dbb327c0d681a903f20c1a15dcc2300de03ac0a08edd19723fc40f981f91942329401d80730d4a1ab4362871b1eea0aec6554f7583263e8a76ecc2302823fb476e803b1eea328276ec14100de03ac0c98edd00e6002c7c04edd9faa016c037819301d63ea476e8c9d053a06cc6554dab962636ac7f3d03911bd36ae0ba8173027e326c2498caf05ba36ac0fc90e71fe215ec72c8cb89b5706d41834d59996a47fc653406f98d603646d58c2300de3f540a080711972327c7f381a9035e07cc86d8107196e47a42bd8caf18f610ec6ac4fa39dbe06cc0834dab9b5615ec0ba8c9f0192162c2c68cb9195e39647cfc13f0286020c1eb8cb49cb3032472c8cad02ea327c659843d06b603cc1d78f9f073632ac3a381b303761b2c0838c7b196d36ae06480d90456007c0198efd00fe04fc6b2c175193e0f5c72c88df196a32b46578cb30de23a04845406f83260364611806f21b608ac8738ca11fce32946b28cb901160a5c64d8ca905ba3e8c6598c9f1b5603bc0d481071de101be611805b032615ec2c5858d197232bc21e806f193606dc0d881b9035632ac64e8cb7193e0a74332808901d61b02037c58b19721634657843d184632bc65c857b032604ac367874b073a0e7c037800f00263bc4816c29d203730946554ff181b23ed27c1cc23032607cc650803b1fce3fc465581ad036e06cc64f8c9b020e03ac7c14ff183f20c3c7f88c9f03520c1a7f8c1f9194a308c0f98fe7194200ec07580730d5a1c6c15dc2bb1cd53f9e65082331cd53566367874b07391a7665a8fe3184605d464f8143193632a46ac8cb51fc6308c0ba8c9f0286326c0d88c9d01920a640a38c23027e48046568083079e32bc65980f30d393f567ea8fe3996a42ec0a381ab193d3f567f18fd5193d3f8e0a08c9b195235647f881411936120c65780eb0326016c0db8cab053a06c464e80891e321bcc7898fe31af60e7c03893ec9fc715f47f34fd59fe206ac0d481ad193632746558fd519463f8c3f64ff1887e3fb465b81b921753fb621e843f195e11fc65b4fe7890632ba7eac141193e01747ea8fe381de32ca7eac1ad19560a740d78cb70cca10fc0d48c9d0112064c7d286c30e5a1ccc2f3857b21ce39cc6524fc1876e)))) (q (q (ReplayFast.packedGroup 6 0x43c64e8089002e3c9c38d8ee7032a32ac0d08c2302ea1fbc64f41a18162017c0878c9d0112005c78c848b195e1b6c5bb4195855232940f8918f0f2502c605d80dd0196043c64e8017004600a405881a1032a067c65b8c9f195640240ba8d79055a32e46118ca7194608c42458caf18de1b6e1dc8d3e8b5b31cc6378c22886f110c65840bb8d42043c64e81050dba362c36d84370896111405d8cb6886f1b740888b13221200c436e8757021e32746248ca3022210dc6c5872d061e00bc2d691970bfe32943318e728b5b017c589859d0c4e16b482c8ca4886f2c4c6998cb7086e32c473586269b171d5c0878c9d033e3124651805f0112005c5a38fa49a6732cc2178793891632ba36ec6dd0eaf087465946dd9972043c64e819f1892328c02f8089002e1b647938fa51e323b9c3c98f130dba32bc2be839f002a089236ec10f193a067c2458483196e32d43328e7d19651b66087843f087a32dc7498cae8b1f163c31340bb9b1632c200bc017017640b465c40c1876e34cc61140bb802e0a240178fb4816f46546db8306802f0a240118029005e01bc651828d0526329c6528017016e3e3c12640b799460a4c65280310052008c00e829b197200bc58985ad24e1005e651829b197211146588449195e0d7c2258cb719660a4c652828d194e0a6465580c1017602dc08282fd05ee32742628d8b0db21b743ab83e519ae16746568e95194207b400b803b2082308a735c4450b56435272cc1a705be32aa6f5c3ad0a7210c43b78c769b2b3db463b4d65834a069c64d86a1967232aa14bc05b0a7210c410e87a30eca38ec43784011caa130c06141fb962608ec65b81fb04aa32d429c8cb903f23294019801f052e0eac8d983ad195a304485584650d4130462198cb1050221bc2cf835d18210a5e65c8ca5052e022c10e80cd08820e8c65885b90b3e1a6c03f8c228d3714e4219805b078229b47c38fc714f2299422c850f0d3535660cd8da89aab167c6524d4d886632ca69ecca30b16439a65dc1a3028232ec6d8821d162601d41db83c1195e32d443082549977068c02e821d00060024002803b1dbe328436786c921ca1d2c2bd87cf195e164465c8c8f88660a7478c4bcd80be329404586a50f4632a457accab0346326c0cc8af4965b08c44684b29995e0eb41eb8cb51e121fca58dccad195e0d6c2178061012a0eb410e806f0886181465c8b29193e2c6c03180ff1ad23e247c982a319463294655857d033250f414a4b1b812a110c3028cb91652327c6578cad00de2c4c61183d9163615ec2be8ca321ca0a847c4886119420164873822b194a00bc0198d951eca483464d4b1b885e087458d4b29995e10bc656821d00de05d40808c2307b23e242a48ca30afa37ac09f8cc703cd2c6e6f5814117991a4e3cc874b195a1a4c8458cae8d270eb429f821d0d2632dc218819b1183114c200887f8d7a3952349ccad0a7e0f3c43f8c23197200f40a3869290ff0eb429f81bf043a112403482b3079e16248138c23020632b40a3904b0d561abc376876f10de025459690091636073a437c21d19620a0421684528fdb112403782a51ad2006c66047c5811a10c410e8175193e018c0378143214a32ac3aa8ca701fe1f123aac14300be02340cd84310a7e0874037828d0d863bcc77887992736327235ec4c30a2106c610e805f02ea327c1eb8ffb195a06c41d78cb7103636a21cecca303da32bc8c786f90de63b9c3a5843d053615f402f8175193e1d541cf839d195a003c02586bd196e32cc10e83b51e4e353465a46bd82ea327c0cd8f1901c201fa34ec0eb028e01d20a9c69d034e06940cd8cab1936327c67283b7087a1af410e806f207a054c65a85390fd91af62be82e319451a761db821d087a018414b808b1f4a1e8c36186cb0d4a1d2c34e86bd0afa328c8728ca1007601dc7a68c9b28b631ea35ec08b052e10f4030821d0d791a76030821d0d861d2c7ae4423875e3c5a1b7c297269506c60ba8c9f0bb232c4221809500de06c465380ff1f121814651857d197106c62bd81b11a7a32841168ca9194605b40418081019632ea0d8c175193e35340d88d39056615ec0ba8c9f0bb232c4217821d00c2018c58982010d3a108c652836f197215f48738ca286df032c22186010b5e0dbc0fe824d0de30c2c143469d88860254217821d00c201bc06f869d194615f465c9009055632ac65283391dc11a760379067055e329465c808b04a24bfa211c08b04a21a8a163c423073104c609881b7804233046538d3902ea327c0788369196202341b08cad19661084140842d08fe32d429f83bb08a621bc3b28b290f4506c669e8ca080fb01bc144829100f904c62238485162639fa03ecd69194d01be0c9806f194632cc34e8caf043a04c41d6807d196e06e40dd81b5193632ac64e8107053202240d88ef1086610b465c8cb106d2211c2f4852b1ce906c603e8cb70372326c0db8c2302ea327c34e8caf0286369a03ec1b7184604c41d68cb3043a1a74657806f1946064c06d80c908620b1c09f90c100fa3284010804b075632b42bd83bb0362352c6ac42c7836e308c09883ad01920b1c43f8c9a858f32cc21881b7184605d464f8131075a087434e8caf00de328c16381b319560a646aa857b108e32c404688c0858f06dc6118131075a32cc0378ca301920b1c1468ca71952) (ReplayFast.packedGroup 6 0x1e4c6578ca9079e05547c18081019a12240108e7e8f271e4c656804b07aa32a40aa80808f2f05d464f853d0a7e34fc65b479386b60ebc2178ca902ea327c16f8cab07321d1c39690528eaf065c163439d96da0e7238bc42f075e3f7a1cec3d702ea327c2ec8cb1085e47fc0418ffb01020e6c65380cb019a32b400f80210e923c4c14883af04561e5c3b493050af62d6a154ccaf07ae0aa46518717073a3282154c3d705521c647898b6d073710bc0418ffb0102032c656801f075e0d6c115857b07350aa60ba8c9f0fde406a060ccaf19460304650875719722da46118f0b073903061468061043a10ac38b8cb9088a112c6588cb7011a0d7c0608ef90336327c0ba8c231e521d243a58ee70d5e0aa23abc28d05661114658844b196e0304046821d0856334c611803b19e63dc40cd8c9e8e5732e42228cb1089632dc060835f011a018410e842b03f232941458ef9034a069c58f423b847611240fdc1fb057508ee36d806f22b106560378447032a0a8436d9158832b11fc2238b13194e122c11d8c9b2176065435286c50e551d1610e82ad054e0abc6558ca51972068c0458c8e8e5708ac156812b034632aa36ec14118d51b6e0808c9f0d9b32cc34bcca90b5b0b8416e8c9b197632aa2c7c03b01c21a7403b8c9f0466040465343cd892e2ce485d4329851a1aa437986d882533b7422c4107995a00f41e08231025e32c4357876f0d4a1b141e084970462005c2208847204e32b46f58cb70916326c85d81291dbe332c0834129817e06740948c9c852b326c0d18b26844b32d41dc82dd19560b8464d90bb0346517209bc2af0b16456205dc3610e0502d66638c9e8163066c8694017816a32bc7748cb3002e0f3464f40178b1e32e414a8cb70176328c05a8caf002e008c0148175065231cc6118ca701621d243a58ee70d5e1b62058c0b5195e02ec6518c730052008c2c78cb9052a32dc1948ca70b5a05d4611922f0af602c464d801700ba1d5c1128ff5089604dc64e80311e520e64658801509b62c841fb45ad8b1e32e405d8ca3052a32dc0118029079a327c0ba8329184608c465343cd8b1e32e41128757016a32bc0588c9b002e041400e8197024e3bc41e68c228b1f0a5465b858f0eae02d465780b11936005c082801d005201bc34b8ca7196616b464f8197024e308c6b480ff08863bf4658813f011a3bc22d6c5ad0b1e0a5465b80230d2e329c65980b1193602ec6518757002e02d4657857d1c6232ac014817521860d1c6398c2308864d646bd822f19621d24650879704ce35542f145ad996602d465780bb194615f43ab80b11936005c0d08197193e05d42d64697816a32bc05d8ca30afa1d5c0588c9b002e2f0c0d08197193e05d46118b691965163e05d8ca3016a32bc0588c9b002e1d5c2c78cb90afa38c465582a3194e3834659458f8162326c00b810505620aac6558ca503461d1205dc58f0542329c76e80b119360ab465581a3054e329404580ba8b1f04dc64e8113005e2c4c9cb822a852b0a540588c9b034a04dc64e8017020a1d5c34b808b19290a5665580b5195e04140588c9b18f61b3c3a586c90b1e328c0d2805d002e1d5c34b82951efd163e05a8caf0b1e32e42be80b11936069400b81050eae38a434b46939c620bf4655458f8162326c0d28017020a1d5c34b8225826e32740188224879b04fc0a18e8f19690e7e3959052844b022c0468ca5196211142d7818107fd06868308a3d073d04de058817b24c904b66598431196d04a601e821d025e1154658840122e502d60588c9b002e041405a842b088e110465b8cb119660694046821d0d2d02d66598031016a0eac2bd80b1002e08740968cb708fe32d40988c23034204a485d83c1194e1b3436581371dce1aac6518075000e08920d0c12d196e11fc65a80b1002e04a436686cb21763b9c1e086ab032a1b64651412d843a00c405a83ab0af611a40588c9b002e041458981a508621a5c714858f194502d6058812d0d961aac1e68c23016a328c09b8ca7196606541e590ba832b3b7482591b3195904de01781a10542065205ac3cd184604b436586ab0d9a3b9c1d680170db204dc65380b503410f3609686cf0ede0eb40ba83c9079a327c6598cad196a14fc4378693194e06843f68ce0826f02c41e583c7217604dc65942a9855201da36cc231165a0aa6003821e825b02c464d812d034a065c65b8c9f02ea308c094c0b11936041423f90bb025104b60588c9b020a04b20d0c0b11936017400b810503420a8c14f8cab194a068c0458f110eae3c620d0c0b11936005c0828031004600a40378b1301be35a407081011846327c0a081971dbe3bc4365808900061aac64e807502261b620cacd4d197216441154111888e110465b84c5196102ee00b81050d2d02c605d80b119720aac08782b1060d02c605d80b1194e043c151829f060d02c66ad80bb0196007405882311786308c3eb8cae81633b7405880bb01ba043c64e8089002e00c40ca8cb7087e044461181a1195e0aa42bd83cf07550aa60ba8c9f00be3b74793871b183a329415487ef1955068676e857d1a962c52088c0b100be043c64e8089002e3c647898f271dce0444657857d234e463a088c0b1021e327404480170176037408880311626068436cc3ad1cfd06867c88f710af600f47d141958db2017c76e80b10176)) (q (ReplayFast.packedGroup 6 0x54e0078c2302a632a41178ca119660874653813700d2016c0378f9303de338c223844108920d341a18cad196e32c465c8c9f19560ef4046829b033236a20a9ccb3043a329c09b8069016a01bc65481751f26054c2158447088211246508cb7196232e40f6808d23220a6c773829f043105d66548cb3043a329c09b8069016a003c611805b00de329404582931e1e1bcc773827302ea037c21584471e4e32dc14fce5922f6326a0bacca5012a209c0ba8cb084e73294045821d001e308c02d82a5054632e46558af5191d05d62c285890b7232e42cf882a82a732cc653813700d2003c611806f1f26338c2208cad196204be01e83bd025d04de0ba8caf016a003c611806f196608741db842f02a632c47bc8f130ed204dc65280931f12328c3028455197242f414d835d19c608bc650413793ba08e40a98cb1195e003c6118cb3076e05d40378273194621841509159026e3e242dc8597110632e2139c0b5001e308c7bc87431e3607c41498e0f0c0a32a465c8af506de0a8c7ac415382ea01bc04a8f89194632cc657800f1846181465c829b06ba08bc6508153059230fc7504153801e308c3028cb919660a6c1ae822f1942181c3048b1302a61984139821082a7003c611829b06ba08bc65081ef194a054c65b83b7082e32b41ad87e683df0a7c8d84175995e02d40078c23162610ac0ba865b0cbe07bc1a48605197232cc1548ca310c251b42cb839b1962110c65b8153194a3104313439b801e308c1db821d1ef23c4c3b486b508aa32b420083888553093c215800f18460a6c1ae822f1942099c652815303e20aa21aec00f184608745b24349859207ba18bc697193d07be05a86051972003c6118cb326b207bc6518ca9069a16b464f41ef801e308c1db842b053632a41a68343193e32ac0cc8e0f1962110c65b87f30cca3df43b64175995e2c4c0f793590c0e05d20f7c607049e02d4215800f18462c4c3028cb919661824330826904e6329465081ef02a60aa66218cb70b3e10da0bac349195104c61db8cbc816b32cc05a8605197204c4651857d195e15ec0ba8847196210e404680690536003c611805b00de2c4c10e82a9053e3e4c90782cf088e099c1348609196e3284330822f03da00ec1638cb5062e3c64379821e862f066c0d28c9f193615348c242c7878214e480f8cbc8553087405a8605197204c4651857d195e15ec0ba8847196210e4046829b001e308c65281f10b3e0a5c6568361204e4d0406e9359196e483c12785b506de1a6c3828cb522f63c7214bc439077a305a0bac3ad0262328c05a860519720a6c037806907960f1c6598cad052e3e4c0ba8ca5196e022c0db417580de01a47c98ca5001e308c01e8cb3043a32d40988ca3086605d404a80df09160a8c85d8bcd00e905d66598433043a003c611806f19620a04608835d0b3e14dc29f83e3193e1d4c0f386a9027e412a05ac131194615ec0078c2300de18141628cb919660a6c2be8caf00d205d41d683cb078e32d4656803d052e3e4c06f8ca5016a025460883470a7e327a14bc447088232dc658808d036d05d610e806f1a9a0cdc0078c2300b605d44238447196232dc0468ce5195619940d38fa50e5a0c5a05ac00f18460eb41e58cb3196a08742198bcd0d3a02d20dbc3c7195a0f2c65a83ad001e308c6b2829683633ddc03b417580d2037c01683aa826315ec03782a122b2181c0989359061651b2098d0e7101901f61488f18801f32cc3c98c9b026232e40078caf079e162474d8847006600840db8cb123d2020465b8ca30f8a2dd2007c131197201f46538d39196608740ba8c9f0f26326c0cb805d085e0aa465a83d7001e04fc9b58f1f195a32841d782c71e323c4c1cd8717194608b40d842c78116206c652822d1a79003e0ba8c9f0f26326c659821d00fa329c69c82a9196a0f5c2178197001e0e74a2e400f80fa329c69c8793193632cc2178175193e065c10e82a9196a0f5c00782c7073b0ebc6568b6d26d50aa6217819702860ed42ec800f28b904c603e8ca71a7232cc10e8175193e1e4c64d819700ba10cc0988caf055232d40a18d6f0d1d0aa66578cb3073a328c5e182a88bb3050c1da8756826332cc219807d194e34e410e879319360f3c2ec8ca30262022c0468089194a32c464e88470af61a4a098c3cf0eaa04c465b47559966087421987931936017403e8ca71a7205d464f81970d861e6465485d919460f3c29e91ed08021d5443f8cb08eab01f46538cb30f26326c0ba8c9f217a1d549b5816d196917665898fe680fb05d464f8d6b0bb232e403e8ca88bb332cc0ba8c9f00de1fb44378caf0bb232c203ed041195a03fc0ba8c9f1ad632cc3cb807f1f3e512c0108cb50a7e0eec03e8caf0262237c2a8891280fb32cc65a83bb086608740ba8c9f0f26326c0cb83950bb20d6c163807d09251e5e8208cad196605d464f83cf195e2ca42ec8cb7163632c203eccb1088601f23c9ccb302ea327c0378793194e03fc6b587d710de1e5c65c8cb7088627923ebc175193e32c42ec8caf09061f5c65a47978a0e1e4c6539041195a05d43cb8a3d079e120c6608369196a154446f83bb1227262c4898ca2947b10c43c98ca7208232b43cb821d195e0ebc1ad8741073121be22282a51ad11f5e65883cf02ea327c3c98ca7208203fc6568421217a35b46c247939626) (q (ReplayFast.packedGroup 6 0x86c1764011801a03840078c2300b600540808cb3193e02d477d8b470022051c36e8ca9196a328c16f8483195632bc0cc8299076e48ca008cc4919462d1c05a800d002a040464f80e1001e308c02d8ca905be32ac0cc82990f46022c6528c491946003c6118011045e328400680150202327c65980e119c632b482586050d5e32e43b78d4d00de432c65a40119892328c09c80b51dfe1ca400680150202327c65980e1001e308c02d80110ffe3b8c3548ca5167232ac0cc82230532323c18c857b0f4632e433191a5085a16bc65841078a7a144a05ac00d001e308c00a80b50db6328a060c1f31aad02d63b286a5001a00540808c9f196603840078c23002208bc6508ca900de32d41e081470d3a412c01b8cad19c632947ee8293195e10bc7c682df15e901be00680150202327c659800f1846120c2408caf196e0edc3f94011801a00540808c9f196603840078c2300de32d42418481195e32dc217819b00220a64350406f8782051c03c4015802a32bc2418cb5001e308c03783c1196501be00a8caf091632dc2418cb5001e308c6538c491946003407083290ed232cc218853908b1005603786a51df602d46538c4919460a340078c2304623bfc659842f0732005410f40b5801e3f04611406f801e308c6538c49194608c400680e1018e031400b8b1300de32dc2438481196a0ee42c78077194200f473b8d57195901be146800f184608c4006843b0022066c64f90b318e604c436c8009206e1be2008c00d01c2003c611805b19660edc7fa8003026100360608caf001a00442238d65196d004665980c1195e01a40078c23016a04dc65182311dba01bc0088cab215a3294083857b1e1e3bfc3528111090632d41e68ff6822301bc0608caf00d2041c1d2800d193606740d28c9d196e0244242847f1b6a037a083c00d19660304657800f184602d409b8ca304623b740888c9b034a32dc23f8cb521760f0403c9027020d0446659812d018232bc09b8ca3016a003c6118483091632d465b83c10a720ca43b48128802300340608153195d0036659812d016a04dc651828d001e308c1188edd002232b401e83bd036e3dc4352800d1dfe087a008c1f1194a024c659812d018232bc03480b5026e328c146800f18463b7402d806f06c2004478c808d1962110485680df19560aac39f80c1195e02346588441204d00460f88ca5012632cc0608caf00d202d403781ef00220eac85680df19560aac39f40118de6003c611805b016a3b74096813719460a340608caf088232c404686bb0dae08c40f88ca503f632ac17e821f193a0044088817c83f702d409b8ca3051a3b740078c2300b604b40608caf088232c404686c30f3208c42238cb721a61c54659844919720afc19b86650fde39f42898ca9193e32d429b816b242107c6659812d018232bc05a813719460a340078c2304623b7402d808b03e2307486e8f190af61c1435481b7195a0d840f78847231232c41208cb883df003c61180b5026e328c1d68328836f00f41de8cbc82a7068c0d38b4e825b32cc6688cb7016a04dc651828d1dba003c611823102a604b414a8cab018232bc0348433085a32e46588095201104b609680c108fe32ba0a9c0c1195e122c09640c199660e5405a813719460a340078c2304623b740378b6901820edc2178cb902a6329404982ab01be019464d81b70ff605d20dbc1a31956005c0378b13033a069464e8cb70c06180417c866109a6060a0bac05b1fe9054e09b8ca303e210bc0078c23076e02d409b8ca3051a08c410f86f91dfe1a945968009206d04de05a8edd001e308c02d813705120abc15382ad19723294655808b196610cc0ba8caf076e07bc65081f30f86054c2bd85e70bc619942cf8cb7196241cc58e84231959054e0078c23016a3b7409b8289055e32e41538ca5196605d465781530866022c65482250c76166a0bac153196604dc1538ca5055e32e406e80b51dba003c61191b30b1a32b442382971961054e09b82af197202d465982a7194a022c1568cab05123b740078c23075a07bc6508175075a10cc76e800f1846054c0f98037042905d605a813705120a9c6528cb3011606dc657817503f506de0078c230b1a06dc0ca8cb683f732b40078c23195204dc1578cb9075a32cc219805b06b60b8464d92030e8907be01d823300ee1ab438d82bc82eb003c6118233194207cc839415398da3dc209bccb3016a003c611806f162604dc657842f02a615ec2c5858719720a440ba81ef0466328465487c305ba0b842f385e31956326c2ce86650c4e068c65b8e0f1962110c26b8f7283df3b740078c23026200dc004803b0f9e32843a481f30e363da41094175801e308c3528efb188d054e09b8caf016a0acc0078c2300de436c650803b046604c4356871b1a0a08ac3959158826f16340fd858d00de11248ac40b5801e308c6538137196602d465182a10b1a08ea05accb3194e04dc034806f02ea02d4219842d197232c4152809501bd02d665380b502a632941498cb3043a003c611805b03de022c78c86f322e107be0ba8153194a07c46548ca7026e01a405a806f017e2bd4151834301be181416780951972093c658859f188505d60a98ca50526003c6118ca9196608746538137016a016c21584470882112465b8cb1197205d472c81a5193505d62cf808b223d) (ReplayFast.packedGroup 6 0x16f489e49418b8638223acc4fb0eb1244e186936c91bf171497048cb89fe27f2441c501267d21fe2e4935690df0c349a748618a063e82415c5bd254d209e1849252903713b487a47ff813e46823fdc211042a07d49d747f981f2416a053c0f9014d1fc60298ebc8fdb136c73a46c1855616bc83a4153834e1994360413382a604cc1dc83b5076232320a9c1530fda0efc1dd8c908fdb38941e08c8a82a7054c71347e798fe385a056c68901591f5e0e281c912451f3e27a837f093641da3e2c3cb1d351f0e2f88cbe8a5b14b481847998ba20b24300934e8f2f48ec2308f4283ff089c0ff4793a36a3aca3abc5d320d51d562ae85c31cf645123a9c4b309251d2634485030aa91d1605083e682a7054c7174195861a1a2c0ca474389f6062a39fc389071e0144738472d8b7a17144e3472b833606643f8472980aa0e3a38bc11b0e0b0bcc88347038c7a0bc4886832509020ba236ec43324b10ab617482eb055a4e8a36dcd871ac2050463246d786363b3a366c52926391b0e10493088d7f140484446a18a521a6e232909088ab10bc22a46978b8a082c3d48ec5229a15ca349c1250c4a4e22343c7f91d65194617984b91cbd180610882150ba23d522f7ce2d1ff9179e1e983888bb311dc1bf92f4824f10bc09345b9a41615b474f91748b5b0c9c35390688b3f0154905838e8b2303e4055458f89f645f22c3c0511ffd144e214850107fe108226ec68d22a511f62f58cbe887304c421791c2819f031406781e4886f1a5430a857088570dfc95944239f5e4d0c17f4417821606a40c143cd81f20e9e02680a6873f1a2444b439d924e078c6c7439b896e1afa1b7c5eb26050dae2e591d08483082412082da86bb0fc480b43538ad604921a4c04901010ca698b857286331734123830b05090c5e2e786891c810be62e185bd15190aa62de90fa854f0c8496042a5a412203418d810f21ce0bb209ac1351d510a7e2f488ca852f17bc80042958c2a3922112c651085107ee14982250c5a2b0c7698293134e4eec2dd8293044a0cd445f820303f617144f9867d27b64a52149c22503f63e1a139c1c31fd10896316862b0c26183c56689ad04120b5439187ad0aea08942cb8a68848344842ba423b88ce0e9c24841fb83f618ac3168acd0bd22b4431589ad0b7a184c104913c844b0df455641fb8be207ea111c5d30de1087e214842506c60ffa10ec1d90aad086627d9082842736dc17641fb8c5a4cb456141f9a7ae25020f8c30906a507be69d8cf5028a30d20f5d2970b650656164835082fb325c64c86651911054e09983bd192504de31486870c7a2e5c174835110c211f2096c5cd048e16da094c56b049604961f8901c822313ec27b8ab281831944327841e817f190c99840b58862069c3d1407d85624312037c10b0305005e078807c802b011c814401181e64092007c4210ba63a342808428801b0fac005c5cb20a1001e003800b19460a3414d836a8017002c64f8007001e308c6128cab051e1b34653400b800e00340808d39194d001e0038ee9195e02fc0088c9b001a03840078c23196610cc2168cb919620da40058101193e05043818cad1b62412a005c0070016328c6598431196e3ba465780bf0022326c00680e1001e308c6538231024a11fc85d400b99663ba4657800f184610c42198cb7197216440ca40078016001c6128ca2800f001c65081ed002a40ac0038ca1001e308c01d80150022326c00680e1019a2c4c0398077217605041d68c9f216606dc0988cad195e0d8423d8e7e800f00540088c9b001a031c0078c23002e02d40a08c9f216601bc35281b7195a001c37c8ee70e960304045808d194a4f7c65840c1801e308c00680111936050464f90b3217603848bd8cb708fe32bc1db8ff30261001e00a800d0022326c0078c23016a050464f90b300de1a940db8cad00ae087c0078c23036e32b400680c7018a005c0f58007006a04c41b08cae80df002c0078c230022326c00a800d01c2016c77f806f0f4606747718be4816b00540058011193601bc05a819d193a03043528eff1dc63252060c00d0022326c0cb8c9f2166069465b80e1001e308c03c8c730782369c65740b5816a329c0088c9b001e46dc61140b5802a002c0378011193600340808c9f032e03840078c2300b6472200ac00b0022326c00680e1001e308c02d8231045e329c65081011966327c0a0819700de1e8c3528015000a3bc2037c08b01122f9200ac00d01c2003c611904b00ea32b41db80571fba32ba005ccab002a328c0608111195a32cc00b808b194a07e40468cb1001a031c9bd8ca10016004464d800f00de329c08180b50d4a1b148b740b5801a033405a41118182002c00180111936068c00680e1001e308c0888ca7020232cc64f83bd02823e0403a41118182022464e808d1962022c652800b0022326c0d1800d001e308c08890b3193e05041cf8ede822304a477d81f9001a032c87382bb022104a60078c23077a00340668b130eca439c2c38627260a137420093488183004464d81a3001a0384065800f1846016c3d18f190d4a3c4c659806f0182329c65681b7046632848c390db022332bc2bd87168183004464d81a3001e308c02d800d01c21e8c35280cd018e031400b8b1300de329c08180c1194202d667891b3195d01be006800f1846040418b40158022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e41c180211ce9217e2f58f8690a74a1c53b484d8b9e19f42f5860b004a166c18b85632561212e9dd8986908b1f4c978483f8b2a2932417c0190cfa4dcc94a46378b2a2962319d0170c6e236a2ecc6330c7e190c53484650c7e18cc3208a790c8629a42ec888b2712060440c93771d3226441088bfb04122cd240cc0192712060484883f10b920bf42f785b52012027c7f545d98c6618fc52f8a530c8e185c30a92610f5e1de42ec43e599360f92319c633103212f619784bc905b14043ab48198c6619044168a771032125c9b784ff2075206640c882d8c6620a633e8b468bf317e452e4823839224ba40ec0191c59206632386410c8a3cc453b48058a3633ea3ecc5011fb11cde1bf8a0e8d3f3ae48e746338c86190453285c90cfa1a7c3ec873725f218ca3ecc6430d3e18343ea863514ce0cbc13d46338c8619045328633142230a419d469f8c8619042f58a648c6f15a49bf46338c861324320847d14c91326294910c897b14a495142038a3619fc2a941e7896240ea06bc4f1099103562e781e8818f190c726406986b620fa033c60d0c2e18da032c4a32709006600c806700ca0c6c1764063845a2bea013c14115e1008e1d98d9880331a7c0348f3f00d247c401180192136140c01340238c6601a406b80d5018e080c0f381cb004646e43ec402381ae18cc10181cb01aa01a406381e7097a01940318c5319f2358c011822f1b05008e03480231e7518ce31980690b322012408ceff0d4a2cb2401c25906cd18ce03482f50d3d12f631984bd10591f660328063186912f62cc933a803301a440280d701aa031c03280630046006425e46338d3e18c403482f4897b077c08b8c3f19f101a603484b70c6501a6319884d108a1a7c179882d1032208c06b909f1022174497887dd0e761f643d987d30f521574316863300d2018c25e8689037e0f641a08373056647f4723860b103a20a42ea85eb015a15fc2c0882f0a0e200a422c8450c661a7c17980d710be470443084bd10a606fc18587971095217e42f8845903218cc34f82f311c24eec8e085c50b86211444a830b062e2132430c633109b46ac426485f8c6601a403183d906e64bc43e987a9195520662cb863398762064104869f05e6221c61d881900d2019c42f9431257222042f4863290bf30ec443887d21e24bc242dc55d048112f634488610979214e18b84bc909f174c143484d80d2019425b8d89247920ce7ce8af4897b12f401347cf8b861f3a405c5c30aba48aa401c57d201518ce2b1859288bb370c6d0857d1b990dae344860a81af035c8d5886a81af20cc42d884d0b32219c41982030c5601a403280d7092e12dc319880310a61f4c0e28773101611cc283845d0929035e426859910ce20cc315866301ae0354034806500c60f6485b91e50b2e0dcc283853510be402c72392db0baa218c1b5884e906721342cc886700d2018c25783d92382165c1b9885f25b625a4427883306160c5a69fc24b060934f66d9863b1b7934e696e82d70c32187c91f4d338c9245f2353c3350d4d16b62d683272605344e20287cc9a0b011c03f4cf58966515a679c007030a344a678c091240d0d5e326865906ad339e653933c99cb11049db44d789ae110c9a440b18a7a02c2671c42d080a114c79e809c887b0d6c030843d1e29338602481f3042911b6313846b88da11ac01a4cdd88661162086c10d244d334e27f86850a2e153a668c559035e153a663c41d20b532ee096844520f132e60278214996f0c2c1238fd0996b13ec9844cb383060c1a3cac4450f2904560c0846d022932c60498d76995f02247e640b1885a03cc0588fda995b0edc9174cab8aba08242ba4ca986120bfa611cc231cdd329e24f849b13a13296232848e994713ec93f4ac19582127456f4883870a220a650ce811e01327e045828b1e31327658f8c9b9f2a3ca24f0c9e109ee4232194c5c50572081c1944383884a0e0c20f4c998b8a170c4f14c97888a460264ac55d2289002e1f8800a992318bc2848eb2991f4b2c68a421f8cbe197410f4787894e1e1a646c36116720eaa612c4b702723094017846907364d1a645c191051e31fe01f8f0d1e0d31ee33a8c738f42141c8e74c6f89363ac2636c0fd1f59235e3ce873503963aec46b854098530c3c1b74143828630a2635c28d01ea4f8c11891bc9893197c3298ed6988f0cf479a8ed49887170c3614c4186d2211c74d93ca987f070c61ac0b3185900c60188021023d309609c817302be4c62611d34123c9038e071910e983b13c40c586e30dbe3a8c755907e982f16148134149829201c44d54c1189f62a743a14be58c7e35f25e6c4fb25092f0e27d9434972f16f47024a39a07239fa3ebc1e3023628e42de811b0fae345251cc1e314722e5c0e18d14972f16f44a94b778b7a24ca5bac5bd15612db60998a4e952f2a5c45d8a86948716f45214a398b7a28e25b4c51701592d963eb8a390386254a5adcf6709292d3e1e38492968f17aca134b398a6242d2347c0f30d1d210e2798842965313b48424b2788664c12590c4fb031d2c7e21a91ca963b100c7914b1b885e3ea2149c537052500560b18014962b13fca154b138b9e40ca57ac0e327212b461648fc28f8f00e43e34acd897a4f3a46dc5c911b521be2e8886e951b17249d64a3d811e4f4a4fec64319b927962218ce693bb) (ReplayFast.packedGroup 6 0x10c40834cf581e63932093c0eb024d19fe2908cf4866b19fc19a4e7989f639e273dc2fd224d1ff632087fc826f0bc409b4e7381d23f3a34cc05f0d3139ae27b92f68857170c21542c781de0b1a36ec2910db935be0478d6e88730edc21c42a98c820aa214ac64505291b6614686d89acf03c46b3401183360042083c19b020d31c61458c709cbb13f468c4d6da88e35b272cc5cd2851393621790049c931714975494189f22502723c1a9194d39062de8b649c631a242084067a25e019c8df4e2d86fa0dec49c4e29893e12ac4a34e27806a037c0e98e129c4b193c329827e9c331a3479b4e1789e229f270ac4fb1e5926f631f89bc9c2705e408481769c1b0a349c14e0982fe337c2714e059956099c11e49599576128c4ac4ad99576126c56c4a8789f613f45434153887e054a6f5c053006936c627d8db09b9b13ec27b899c9b7b13ec0574327864e4d0a6dcc0f9050536d618585d11b1f363c13f475382721d4a6d9c529208936c627e8992937b19044de4da989e213f454541eba1ce07aa6d3c4b7281125460e181c912a1363e96c82829b17033406d81e4866b0cd429286749533170c2de8a989b133a7c93748918b8622426c2c4ff0cc133b6a02922499d7439c86d827e99d3189426f4ce78192033429a4799861a1e62109c31b241220349448212999f0cac19680de997314047f584df013e11aa2c3c41f0b0e1092652c0251de931ce39f8b1285ef0bdc06f41f1863607c2620c63f1db130ee27e89ca986b13ec27e8a46939f13c44e74b77837e4c325a3c1db14a92a4628b8ca494c3170c9be4a558d12292e2818558942f1a3489a48db850639dc65c4873837206d405b82ec90c74a2417648538c0a3f12426c5eb06de3f140dd85d10bd640544174745859a182a291c5230e8919c633e86709097455426648058f4e1ed42d147ab8196397233bc0cd01b6077a31bc53101bd0cfe19f85ad8b5a10142018ce88b5b384c2048cea867f33b470c84071c290a9e1058960815702ac18483210b5a09ec9518629054e449c41342a786120c84181827b25460cfc153836f066218a42e892ef261a06bc653886f0f32008402b85130a52141219fc6810a4a0cfc9b88d628b5b02ac1908ed30b350cfe1668681067d0fee9ed85ac867f30fc6b1867685ef07742ac40ab85ee283c19f849707f6165452c89870156295c10484f703924ae43cb8a5b139a17ac1238fc520f2405c6208e890c4a15167528490815702ac1fdc2f714ba212c17b8a5d07f617142de89cd10c6296a1fdca470b86212a19fc2f7141e15141fd8a570c6e13dc4c3820925720cfc52d463785ee0fec2a285d923ee291c2e186950f56261c874863687f71514055cc350cfa236c17b880514b6291c4c38209141e4dcc52a83fb07ba21344e6821101360ae46678db901f602aa426c2f71522291c185859514b2261c10490e913ba1e9c30f8eab224638fa402ca47141e20145258595139a29644c3855d0c67026c194454585ee283c439887514ba18cc3e987db0fba1e8439d884d14ae214c20084f70392473c75a83410a8a10c40d3828f24b1214e2ec91f72899213617b8a5d0c661f4c2ec885313a229542788add0f8227342de884d14b5274633e88db8a362d0a429c5d9148e2a44a1b46339d964cbc52c42f7a65a0bdc50984f312e6082495c8969142d0bde996885305ee125c7cc8633093a13ec2ec88db0d8625a41798b7691b70bcc47c463389f617644c586c3110e16f446d42f785ee4cb433e86330a5214045a3846527b918ce31985bd12d229944c6820922223ac24b4c32f06dd236e4e88a6d112f0c2c12391128c6719f427d85d90d2a1dd44b48eb114c10bde99691f710a6236c314867d0bd62d1c1b788971f8a0bdc31948db8bb221f434a87ab0d86236a525c5eb048e18cc7e2433f839217ac19f8fc518e61ce244bc67d168e141444b4853a65a17644298a4b14de30ec4438ce71b06218c5cb4d8393c232c66be8a3382f628ca00cc019196133c600c8cf088db0064236446b803211aa3f8c0190fe117be00c85ee8acb00642b24d798032485a14bc019052d16b600c85ac9aef00649bd407d803201f26b7c019286535b600c942c9ad70064a284d6580324eaa160c01905810c9e00c83269ac700648344d5b80323ada6abc0192431355600c90c29a9b00648564cfb803235e2655c0191f1d329e00c905e993700648044c3f80323a8206fc01901bd00d600c80349877292c53784f30bb229442fc92d49497176452584fb110e329c61d85bd10c64a3261dc5d91a1d292e24d8a4b25e64b6c61d4853a65a19f49c28a6f09e630fc4b485c50b7a275c431885292d307244b44c3f8bb229442fc85c3215119c62f582470ce10cfe2e7867d0bd60dbc18792f9067d30ee9978a6a986b00642e793db0a3e408c7c383310e920ccc2f5905f013239c2338c6330ce1221e2e288869523217c43e49698bb242bc2838b4283cf140c0f348e183860d0246dc985283a263244ac37f1251222e2809228910f082c65a48818b8a513a43ec5c30b7a293a402c5eb100921ae2e992a88f9f13e41bf87cf0c1e184454891fc8e8b006489485cf0cfa14947c7860b0bd61d1483448638b9e19f42f588630c15219e546859a90c70064165859b10723b4c5468e0708864fc2430c5030b9e02b42ac83e701f2)) (q (ReplayFast.packedGroup 6 0x941348316997714248e745a18baa1682550c50101a6294a54bc5971c512a1e39e8fda94a70fc409693770c4a20624b1c4f109ee27ca44dc11b167911c61be84708e03091c73544e58b86019c1008f26866b19f419a447789fe38c219ac5c921d908761bf847680cf139403392fb043a15e454188bb1525087603384e5043a25a454b421d80ce4bec4b140678e02294c10e8649150e27447c0849700cd0876272870114a6343c2de8aa11506226c1988335249222dc9b9893b12ea037c28f821c94a71c042728a530c9236c2529ced50fa61dcc76292830b7a354c54147018e02427c28c8e848e03258c28c87011a1d146618c8e59212a4ddc6188d6f003a06cc0c193b1197614641f98ce88e0325a438049758156294a4b1c4e5054a4a0c76a87dd0e7625d425d927712c512ee9bb84bb1861354e16d856f24d525d693b897484c7081c13144e589fa170c84f93bb1dae0cbc33182a509ca0dfc7c98965232a4b0c9bb817b04724cb44d0864111de192c6a984070dd2063470c8e8107ba07245524ed789fa170c94193bb09ca0dfc4d24e19a25e125c90e912f092e1b340fc4a178af6166a272ced70c1e183487e4173a26e277c2724047896605cc0238e190cbe285a771d04720b60f6244ace2d11293a1627d8ee29a1f343c30686191e5539ee84f8f229b47140c7754cad846232b22b3c6891b4507fe2b381fe8e8b1a2c3a243ef8ad20fba06bc64301ad218632988609b6b03246da4cb9818a32e2425c4f11095054e14e81529ab303cc6ac425b8c92096a656c42f195935be07d8d6e92e34814176471189923dfa152c971054a17de568886f0642090c98693c9194e17dc72542a592e21f0c23e910d197e0c243f0880d24121f3c1528d631cf61c440c186571b6517ee2fd8f869c8f2c345ed8233174925c67ca897115a221bc7d08243063648249868e851c8d3e864b88f9f85de0c6c0ca4f9592e22b447ca886e9b634eec6d892829f2b0b242e8868d04860c6c904930d014e06a40ee8ca7003a412497381831c62146431184de83e30bbc0f84f77a626474a4b8cf770e02427c9dd89709e4f0a547938f2e9eef49dc6d88f769f270dfc1bd8e4c89c7024404a84e29c2b276c25186c78b8a1b1a6d1c4ff248111a609d8469253d0ab609d82ac99c703a467140678c7238540334c67a78a2aea612cda318ce31720b9c2ef03b63092023c1db027205cc259804702ed1b5e17786d69f230bbc50b417383b612cc09c81729c270f442ac48638636218c904417987aa0f440bc8e1317f53e3e07f82869f1b1a3490a855919a2077414b40e3a836038a7c4c4fd08293e0e0e981d9052d3e06274903a92af126c4ab4f7f90c646527bec6891b0938767538e1c9c5338a452f84a3126d3de63468d8488e3127c23849638b8617144b14f778c5618fc76a8f2f0fa62b742e189629c2f0b9c70b82ec9eeb14047574f7389fa4ada37bcfcb0dee0a0a7b6c847231216d263cce372512123a04dc997013625ba633cda318ce08b463c4f6987d6037a7b3d3751055201640291e6905f1744337882e847b08f40c14f658b7a49127b0c207256d202e1bf880a9ebb13c427d899a9eb72acc1bf8a949eb313ec55e4f4d89ee27fa788c2b325c517e678885f893fb0f744fe4cff99fe001a79fc9d5140d385e24382df0ce9385670a84fb1c2e1f4a098c03b02613cd628f8f349e6f13f43aa4f3589664ce2798c2970b653cb604a80c507053c7678e943e8bdf00d41fa85ee9e4f183c95b4ee989f63ba2791c4fb09e2279a78ec62526cd3c6e0e1818a9e17170c3254e1da34a0daa6a0c63f0c862b4a4e1c5c30b8a270a011cd41077a008a70dc0d9049a239a44ac8951255077e66881df0ab1320e6418f1b1e15320e70d8c830772387278dc3bf0762321278bc63f0c862ab24edc5c30b8a276a78ac4fb09e22aaa788c37b06fa2a12787c1c5038628ea786c95503922492544c4f109ee2a22411c823123524864a889209e1732241d98e208857117c21543ef87de407272dc4430b69255e251895695832b044ae4047808e396a783d03909213be61bd837d14fd350e1d98dda889f148428e8c3e84ab161412a42818502113c6a14eed9dda31921c6c05707193bce6fb81451ac13bc6703859a9ddb37c41db8df499530b141a1824d195138466308de3076e3772700ce01045e0ef46ec4dc79b860edc6e34073857e3d840394c81819603640f04c5f98ba317c1d78c5a98fb00e400341cf81d6073a3f3c7e718fa475c6404c7d9c220ebc63e42378df608da548c4b302722a42775c51b2469385ea1c8e169dd313c45564ee389fa276a770c5030d1229541f38edd99a23eaa2d0c7a90f6e452494585a084cb19247a182b904c90f9e1f380ac858f10c41634ed9893e4e1276bc6350fa61f543d48436840713fc1014ecb8fbe0a1a75ec61b08ed3ade04c846527693aa618585cf1d523ace049808f05093aa618585cf27b61a9c1988cab27d6037a752c4b30d122da44304ea18ba2440a39bc37b0e6d3a56077807490e719044394e9386e62752747c507015909960c3820504c93a2673a80989c1b08c47064e81943a0f745114e7d8cfa104231bc5330c6d39360558a5e90e71704a1047458b9e1d123e7c32d10e5148e24d87ce8a37146c2914cdd81ea3372669c4b119a50a563068294820f) (q (ReplayFast.packedGroup 6 0x17645288a5d0b860fce1048cb483df006c344854f09fe197c9fa81d51cbe124c94482df0601075681c8e9a803710fc0f780ad0d12153c27f801b192e15443fc81d5027e1104033865f0cb614dc1f982871f76166405d83d517f61fdc6318de11bbe379463e843520410fce2a881d503b2076c1f99012887f1544344854f015a006c3fc84410cbe196c3028067050e3eec2cc8bfb0fee34a20f7c0ad0d12153c27f801b192e15443fc81d5027e1104033865f0cb607bc1f980670a6e3eec2cc80bb07aa2fec3fb8e2b18ba10fc6ed43f38aa21a242a780ad00361fe4220865f0cb60fca0f7c13f075a14dc256877d1df633e479481ef07e7181414341ef8b321fdc6e281511ab9006e2a881d503b2515c09f86890a9e02b4220806709fe197c32d8537003616641ec8ee302ce181414387f71b86372c6e083f31b91006e0ec80670892006c7598cab01be0aac6dc401b9caa11240ec85910b32006c06f82ab2575006e00d80291142047c14041d58aa202b4344854f08821454397811b00ce13fc32f865b0d221cc47598605050e36e42cc8597079e03e415590e7194e3ecc0ea82f503de3fc2398c6890a9e13fc0568551088214543488e550c0a164408d80670a6e16641e787f7000e0a0468e8d1b1a4e34ac6178d251a42021c04d889d13c60bd41a280ed1fb60ad468f80b50ec91a46397811b00ce197c32d859907b203f48238efd0c0a007401082871b5a0fdc3fb8cfd050234ac3488d248e5f046c03385d5019a112422285ed0cee1664771886f0c0a0a0400387f713c62a7c68d825310091a462628a8e8a2b02b4344854f09fe325c2a887f90236110403383ad0cbe196c29b8605050e166451b80bb0fee348c68d8d271a5630bc692843b01da1d0479444418c0a1a242a7865f0cb602b42a88e450422165c86b8db903ea3d4c10a804907b2112465b932d1f5d10fe63e902087e70ec48d187470f0212b218ac4db26fd092631d8d7083e307c41248c51076a314a124c3b70772367a0f8cd99189e0f046cd40b9a4122034124824b288a4fcc18d8309066e1a2c2e4847d042214541ed85af07e6110490a82cd187e33c40bf81f1087e0a943a483151076277c76a87d50172118a18ac11b042234b418a8d1e887f1a2c1f9880d04924824184831b0b9214542d79215059a33c40f8847d08824fcc108824b047204dc19b87f7087e0c5408d8d2c887f0acc3458b991b7e2e6c33084e909aa4a241a6843f062e1a4221fd3491caa125218ac59d087e0c52220d4450612337c6668c3f06d510fe14e843f1ede19949a94315853a16745d3866109aa4a246af81a3062a1cc4399844108663792220c29d0bc615ec7e082ec87e7145490480db0882110c1f992668d2336046e88dcf0a7a35bc4ff4515861220341258a8d1f824fcc10885c90d16482418d813710c6188434882e70cc20bb4177928909861f64269811b054a1fdc68f8d2d1a563dbc397851490c70c2440693f3042217243458249288a482418d81370b6217b4431817f187e037c1aa9009194e046c7f582a50fee2ccc9af4863861220341258a8d1f82218a807c1c50a123072804c1d703e139c67f58e7119cd40167fe9098a003078c68548d7893a3ae2279c4f3093a440446b4ffd8ee63b149d48d5389f6354a7fdc30f26ed38467088ff7a77a0f041da8c5c9feb18d476a862d14e93fce1858247258d3fc663a89069583255c5604fed81f24b627f4c28d045a47aa79ecf3d08a9193e08483650fe1089632782249fcf1244249846519cd28de1ea936a92a304fc4a881c5146d3f8e3f08d789fbf17a42cd4709890a39fa2d1c7090b4539e684b8aa099930dfc73c45a18d12140c2e785a10c15312e105900e8953312c25484a31339312e47e849b1201311e7ed931519ad26367ef859b1fbe263c05589911daa1f4c3d48fe3131a479c8a48043188e25cc66482a6988f08047ef898f1daa1f7439d82a7213e0d042e8830b0566311c143828f0fbe4e0c6254fe39fbe263c0558991053e3b944b04fdfa20e046c6854fdb885a100c71d4455875e115267cc6c51df610eca2d91ee828706b40d792a2816733e4059814318593f66488890d07ba245a7eac5d11c353f4604180fd271d3e3e27d88fc9c373f2c7c780829a0341f40414cf39c36060c3b14a13838a070c5094c2b985633cc1db8d009f9f082c48c4fcd8b5e17fa681c0a3261533ce6798d0284f74d1494b827a9f87329c1434fc1a1ce4d1417f42ad855a00d26dccdb91b1d21ae280886a9d73428c75c8eb09f6b297427c8a509e47458c06f41f383e63c8a7d6c17b1f570c2c88d4fa989ee26ca7d2c0ab1435040e05081029f4713dc27d89e89f4325dc1be89729f2708247c94f95894e126448e4f93841625b2191c323027a0b927c0c8fb06fe23f27b4c20b041223d209bc31b061204da611c5c504164ada2b4c569184515c62ae857127ce1ebc30b92789e63374c6eb83b718bd3cae2e78f31052e09247b485b0951313f45444f2587d6333a13bc5d304ee019a791d29721ca182a775d239244d3b5e1be837b143900b600d802d071e4da206cc0d901b617fa742c32f05cd3a0611c882a92af255c8b645cb8b9614d479294129cb314f441d4e458066492a70cc211054936c62e28f609adf17141058e4499d30fac2da42698d12172c2f48e070c16) (ReplayFast.packedGroup 6 0x37d40668baf075a055c6fb83c107760ed46328def1be203fc07b80fd06c202ec6f48cd91b0e37ec29f82910b5a37e40cd8e7f07fe122402e8d608b5b37d40ab8df70782319407f8de9076a37c41dd8def017637ec148843301fa361c29f80f719b2021c07080c90916358402e819723da1014297cd2f0a2b185c6f943ff9bea10c404380e123da030c200840509860e2e72a8df282af055c1d68df5019a0e2c05d85891bde120c23f8515108e35846fc80ff01ee03f46f985ad19b601746f48cd91b0e19b4358873d0f1e004458e8107051616743318faf1bcd0e2e0ab80cd175e37ec1c58def182e34bc9998bfa87170e2c6fc8df5086603841de8c6501fe03dc07e8de919b2361c204866d0a7a4c821c5c47f02af0eb46fa80e11dda37c407f80f701fa018421783af1bd233646c38def010e1a4435886b302ae37ec14886bb002214ba0abc0ff1bd201846fa842f01fa361c07b8cd9010e1a443588d671bda1adc3b7873d0d66012c070838b0d9a37e40ab8df3163e130c7c2922c82af03fc6f480fd1b0e03dc66c80871ace37b40708baf06c61a846f3828b07fe1aec6d081971e3e055c6b046cd81fe37a407b8cd9009637d407e8d870d220e2c35b876f085e038429e84568d4316bc619910923050ffe37f80871bea033414588e3030a00442ce8d751bf2136c1ff438b871637d2348c04b0cda0e2e2008405071637ca336c03f1b4234bc0b18f1e8c8f0bf46ba461b891637c230bc1851aea042c8fc45ef8d82379a2c8c1851ae9027604e825305fa379a297c1971bf212046b0451598ca37d477683bd204e37ba239c1c9127d11ae3b290ca88c3118491d4445892e18c436681f9092e1b3490e8118846b0cc406f4111a5f613a411a866b022250c46e64441a4aa48ea11ac23506122f0a11ac23506163e8a11acdcd0c8e221c32493bb022213dc15c86970df61cd411a833b11c2086c187893f05e60b9a21fc95112410cfe82e919908d5080e8ca8fab212a0c3c9288d7c81bb072439d86e906823c4493e409b84060cfc56b843f15ca110454d80dd01362b82220c43f15ca18fc55c84fb25ad10fe101809b112e2b8204dc09b147e2b5c0e48ab9040619042de8d7d1466304206ec2030ba62ae404d8a3f11ca091c5298acb1cd642543c680dc8407080c27d8ab88407280c55c8887013628fc31f86430c8a185c30c864115ca2b2c54e82d715c21c943bc8473092e10fc0df81c904062b5a21fce5d0d422a6a1bcd22d13ca16d219fc379061e0cfc2ea830b157210fc9bb919515c2469406c82ff084608e400c84450052110454d84f9055111063448e43162a2c4c0c183d1246d10fe8958379867e0de4344843f0cde2d0a21fcab906f217544728ae5087e141c22581bb0cda4d0c65587f5196e4254370809702f62c8221fcae50baa10fc24b8028887f2ae431f84fb222a3ff49884379957210fc539833f06f22f7c59f8031023605840b287292312320a1bcc30b09f61a242e88d85062e2b2c54d8379214e1dc49bb91951d564884570443f957213ec4db809b147e0cfc344820923b60b6c39a87230f5a479c57085eb15ca18fc361833d0b8606fc2578a4b15350cfe34485d106162ae430582b3004a0c5c3308d85153613a4565845f0c86170c04d8a3f0fd61e2c847937715c238fc172c17b23290a060c085ee83df071446b41d585b24a3c3928577021b1de475e40dd82f6206a04dc80d047202e4570831b06121a2c4db820901364c341aa8a03056617043868260813748240bd81bf05b61c943738743157101f6699914e80a74fd49518f9903aa0b7c24940298d12153c27480ad0aa2006c04d80671fda07bc21f8029000e014c6a38d5108124a1c523405383de02b404d80670402006c02985eb0bd243c47fa405380520374302843f03de154405686890a9e026c0338fed003613fc32d91a90502291c43884a31252515c0ec80df0bea4ce2014c0dd0aa2006c056809b00ce31b408d8031244e1f240a5805303b200bc0148e2700fa0abc17240dd8c0a10fc0f78551015a026c0338fed0036037422484450be6436c086844105021f2419f4441948e128c3a98928821b1544056806718da04346a38d51187a353c6988d35046204ba086c0ad00ce0434246443f815a006c1c441ef803602b41c480ad0036154404d806718da4fd4220409b8036026c9fa85510d1202b42a7865b18da145432f843f03de291a28ac389088107be2a886890a9e196c00d809b0cbe02b40f7843f8c0a0e2491c8e45042236e49138f530f2a0a020f7c5510d12153c32d801b013610fc27f84e90cbe02b40f7444183aa04ca0f7c20103de0df42ec8cb5042221f430282471b7107be1c4859504024a3c66281ef18da43dc7228f8323122db20f7c201023650646a38d45186e0f040f78a48887f026c100801b0d12153c27f84e9015a17e421f8a8f03de2a1221fc689015a006c2fc809b0402153c27485c30a5e10fc10e861b251e15da21fca5d24aa331464a8abd0bd22ae20f7c45f24d9026e2a880ad0d12153c00d81ef087e17e41c484ff09d2197c32d81bf0baa110404d82091b82375c6ec859b05ea0ed41e0858902ce317204dc997134626ac22f8ead043a025c04d877706320a143dd9379137511062a881db03ba046c0418d211a9235146a38c3704120834163443f931e)))) (q (q (ReplayFast.packedGroup 6 0x4c607b8cd901fa361c04e8df7002237d40988def036e10042028df306c60c542c841b79bea03f46c3809d1bee004467a87670ea203dc66c80fd1b0e34bc064838b030a130c0378d74826303f46c380f719b237d42048f0919e90276008809d1be20ad466c81b707a637bc6fa840901fe37a40ab81311bf62c9c3b386b30cd904c60308df5085e10241ff8ded02ae03841fc922d0a6e04c422943ff81fa361c07f8de9010e055c6fa80e1051e066435c43f99bea10240ab84c307f235d426d8c9d1be50fe607e81851b0d0f4e0db8baf07a6012c7ff41b7856a33646fa809d1be200440ab80cd0192032c06283f91b0e15246aa81b7007e11546f783d107fe37cc05585350986327222acdf501c21154098c7691e262c6a01fcde91b4204c47a2803e87ff0d8c1e88380836f03140668011019602746f882b507f2361c6aa8cd91bea100420284091be637bc1b183ff0d5206dc09843ff8802004415a8cd91bea10146f984091bde0d8c18a8d752716135c06280cd019602746f883f91b0e35546f4842f00c22ebc24086271ac216ac0ce90711bf50fe6632810f1be90e369d08df28717032458f852e856b37d4008809d1be203dc63280f91b0e043e24081271ac1041e07b8c651be2055c070803d00ea1a946fa8efb1635027623f80119bea03345d78df9002214e46fb809d1be202c61e5847b1471027606480cb019a37d46fc853d1b0e329c66c80fd18ca00e40808de90a7237dc0ab809d1be602c42008409020e37bc6fd83630522043c9c18c75036f0f441c6410f9bea10246f78de9017b093c12b82531b42379c02b8f4e816302746f980c9019603346fa853d1b0e329c66c808701fa319402d81011bd210c40ab80b1049e095c1298da11bce1b0483a8dfb0b3a0a4436e8e670a163fbc3b640b18192032c0668df50a7a361c6538cd901fa3194218815701c251c43e6409d9bea14f46c381011bd2032406580cd194e336407e8c650862055c1af809d2882344a04ecdf5080a055c07080cb049e095c1298da11bce41d42ce8c20802337d46fc843102ae02f46f8801119b202c46c380fd020231946f48039013a37cc20283ff19c60ad4877409d81fa319401c81011bd202746fa843102ae0384083845321de1d9c63a86b30f9a093c12985ee820f37d40668baf080210248af8def26be4602058c08700c237d40ab8d590162319407f8de9051e0a2c6f68de705fa1642061c40108121e541b18dee8163066c6fa843102ae038406680b10ed21e442298401080a10246f98def0d7a4602058c06b037e055c6fa8f130d522bd409f86db1a5e042458d8f971bdd02766fd809d1bd204046c3806102ae37d405887f30ed21d94061878f0bc2041a061c1571e263112058cd87010e37d40ab8d58813b021c0308df50862055c07080cd175e0acc1488cdd1ab21da43b387651b0e1aa435987a3016a32bc07e8131034a37b46ba8c6507fe358401c8df3021e027420084091bde4edc73b8d76802302f46f880611bf2055c6fa80fb01f237a46c380111be602340588dfb05223562058cdf301f2361c07d8de901ee31940308df51bf2055c2ea80b1018637ba058c431007a3f6c20190ef0ece02c411987510516201458e40c39be60d7c07c8d87033603ec6f480611bea10c40ab80e10186379c9018c9e818701446f980fb01ee37d40618f510263319463a81311b41030e1af8df50862055c8e1401181f2361c0cd80fb1bd201846fa843102ae038400886a50d5e1aa477d876f193e030c2298cdd1bce0d6420087951bf500466fa843102ae038400884588187055c6fa84310731004607c8d8700c237d421881570ed21d9478980c324620042061c0fb1bd203345d78291051637ec6f385af018645dc1fc40c381f637a41458de7052237ec07b8c65036e37d205ecdf51bf210c406184c51be60da405e8cd901ee03ec6328de905220a2c1c58dfb1bce1da43ca86a9036f028420c86c11bde31d40db40bd9bf237d421880bd0d6e1dbc1c540bd9bf2030c2628df306d2031405e8c6501fe37a4148828b1bf6379c3ca85af08023a3401f85011b4234bc27081f51bd502f62628df31bea10c43238de9020202f2323c36902ae0a44145838b1bf6379c3b487950d5210043e382b50f9902f62628df3017a37d4218815701c2191c35286af0f1e1dbc46046479b0e00e403581570c8d13166fa843102ae1a843b487670d521d442628de901f6040407f8cd91b0e319401c864795ea1a7434844c59bea0a3c148828b1bda37ec6f385ad19ae131432346a182ae37d40708453080a336407d8c771bd1030e6fa8df90862030c66c80f701f20e2c6328d871bea055c0708489028e1a4636d84831bed122602d87690eca1aa4008800300e90e2e0ab8df501c21162061cdf51bf210c40ab80e1010e0e2c6b0805d034a030a1c5cdf51bf210c40ab80e1019a032c062838b1b0e03f47a38c651bd2016c01c83ff1be60da43488caf1aea12246ca80768913031463a810f175e12243f88d2e8d23055c6fa80e10eca114c66e84091bf616b605d8dee87ff319401c805b1bd2021c6fa843102ae03842028ce308a6094c3b28de7195e02d46ba82fd1bd90e2e6fc819b010e37d4218815701c20ffc061c7a301861d942618453080210141c543ff837e055c02d8c65079e21dc241855082af) (ReplayFast.packedGroup 6 0x37dc0618003085e0ed401f87690eca1aa40828df300aa336457a8c6500f63d7c0ad8d611b0e065c009405588320e9a01fc0c51be200fc04e8df7076a10bc02a80010a6e02f463280ef08a610041c840bd818a37c404e8df700063d7c0ad868f1b0d00fe04e8df7076a10bc0018363241637cc0828769007e319494d815b070a361c82d80bd19e900fe000853701de00fc05e8452820b02746fb83b518ad03165fd80c300060414084810b1ac235d40ce80c519b20f1c76f86cf0ede00fc94d8c64807f37d400183a7013a37dc000853701de0f0401f40c5821235840858d75018603141d683c910663192062c1091ac2042c6ba819d020a02746fb80c31dbe1b2c35581851b0e3a0c6328af5078237d204ec0010966046a020c0010a6e030c0db403f880210640cf84528023042486840019bea058c6fb80411bde0154000853f1b0e398c6b08df502c637dc000853f1b0e041c6fc80411bde00441d680c3013a37c41ea8c65022e42fc26186cb1e0235d426d8df3193a0314200810e8013112c06f4001808237bc6fa8011001200fc6b08001085e0f1c6f8403f80aa398a000c0411bde015404e8df10002067401f40bd880a336204ec0411bde0f1c008400182c637dc6fa8011075a030c00080130d4a027474a8c64813b3dec004c0411bde058c6fb8df500220eb406180031b0e00241e4807b1be23584217819700261d9434740139df61b141cc80131dbd00266fa8d8701e6041c6fc80411bde01540b18df700220eb40618c65001233640d58af502ee1abc0dc876f0c2e37cc216809c801303cc0618003011e3b6c1d38401083237cc046842d08a61da43b386a90ea21a749d280091b420f8c777826d227237a464d80bd1bd9041e6fa843102c637dc29c8507008237bc02a8011020e361c7318d61034a0ad41298c64856b0eb415a41a5834a030c362878f1e0214446ba84c3082d0ad607784310a723e2a083c1630a0e01046f78011020e2d3a129c3c9092506ae9528590820f37d40b18df70a7200441d6800300f631943f9819b01e6030c3b4876b09121aa43768af500f24e940e78cd9056e36847778de88083058c6fb8df500220eb40618003008237e429c8431020e361c0d58d6100f631940dbd3e30d5e1dbc00a8e3a8357066c07984310a72030c00a84530ed21b2409541079bea01046fc843102c637dc29c80c30006041c6b081ab034a35d420b81a909860784288815b0f22319435493e2835737d40838d610022030c78081310d9637c435593e3079e3192083c003029606ac0f04041836e361c7bd80030022058c1b981b71b0e094c6b08df5018631949f186a50d8a1cf40208106836f0dcc0b18011000606dc6b0825380f64ffa0dbcdf502c637dc29f80f300220eb400a82531aea042c0da8ccb036e060a129cdf5002a00440b18df70a7e03cc1d6823f81863c04367876f08b5058e00884b7023504c66508b1a802b000c2008409074e3362008c23f24c608fc0988def098239940b18d8718ca004411f81311bde00546fa4011807a03ac06180750d5e1dbc6fa80110fe637e211fd1051bee3b3408c41579a0a3192098d23717f5049e57a90d119b1045e06190bf024e1b2c6c38f01082e35d200ac003075e0ef46f8801518c9043e1e68cd881c7095c07141079e0235d2062c35f086a470c57a40c3878a34ba026c117009a061466c409d880a114a020c4170986136c66b8df2807f452c6ba401188fe043c6f840039bea004401f8cd9008237bc0018baf086610bc2168dfb1be237cc242841922c9000e01f8cd9013a37dc0988c6501f2361c0a38df50a7e40840208def007e336407c8d87026231940088df5018a2ebc01d8d2f1b42000c6fd80c31be2049c6b084870c9d030e02085ac800700140048003013a37dc0988c65007e336407c8d87028e37d429f80fb1bd200440ab829119ba47cc3b48d611e26122c1cc8df0817b016c6b3846a808302746fb813118ca00fc66c80f91b0e051c0089223020d00fe0988c65013a37dc0088df5007e37bc05e8ef30082186a05ec03f1bde030c06280cd0022032c15a8d871aaa37a40988c65013a37dc0ab8df515ea3ce435286af049e095c129873d0ede36846f38f9b20ea37ec2ce85af163a37ca01fc0c3018a033400880cb056a361c6aa8de9026231940ab803f017a3ce20cfc42d1be500fe06180c5019a004406582b51b0e35540988c65013a37d45d78ef31a5e0424245848706ca1fc401f8df081870314066801101960ad46c38d551bd204c4632808700b6141c0ab8df501c21004202840b081a10246f98def06c64e2c9cf83150b3a35d40618dfb08660a4411f8af50d4a1d3c3d185e50bc6067c969423f8262319404e80c5175e3bcc697805526be042440e40c3880200446fa84051be610246f783632716167406280cd01960ad46c38d551bd204c40618de70516094c11f86ff1ce6435c63a42b58262319401c809d1bee00440ab8df50a7e1a74357876f030a35d415a8def07161004202838c8717055c6fa80e10192114c697842d0a290ad60988c65013a37dc01c81570d3a1abc3b78df50a7e00440648fdb0a5d04c604e8df70022055c6fa80e1019203dc07e8cd91b0e14fc0988def081206146978d750c2e01bc0dbcdf3098610b45438cd6826304c46f88011019a2ebc1b083c90e11)) (q (ReplayFast.packedGroup 6 0x12a41ce4173802a049c28086530c9a173c377842502bf0fc40abc09f0131047e1148ccf26c1027e23283f107da1fb486f403fa60e3cfc92881571e9600fa00ac12704220052049c09d0392271200ac09302fe047c1f680990fda30cc0988015060e0cac9cb93a2802b0054280809302fe047c04c83ed0fda04c40938c330a0e0c1c04f830f065e4c2c4ef8d9302e61fda00ac501013e049c2e7809302fe061408f809907da1fb4183832b26160fa4667832f026247746198173033a165c3ff83d1078e460c0af8d8927662fec17a845d0029067628085cf012605fc093811f07da02643f68c3302620c1c04f930b02e6166c884860b205e1ca488e41738b3249342ca856d003e3ffa04fc11f0b9e024c0bf809907da1fb409883e9024e0614183832f199e05cc04f80fb03fe11b42c1860a823f049c08f81858b9e14047964177907607244af411f8a0236cc2e78501084a049c049817f070603ec30581770b16047c26f91991971047e2e78501084a107c0288093024e05fc1c180fb0c1605dc2c5833f0302165c2bd80bb01f2038437784d9030a19840ce811f16922cec0cf8bab176a2bec12883b71b5d067e11681ed051a08843798719057e0af45be8afd178a2f1c0e08e0e833b2e8c57c8b93173e32b45c741858cb2355a0bfc5cf0a020fc478e869306a60d7480e85b5050205fc312829709be027c73841778b9e10941c1817381f64d6a0abca4108262752098c6590609024e2e781310cb2024c1f880991866049c89d93c08263024c1f88501026248a428085cf01260fc409381310cc202641f4866b18660fb41ed86e502ad057e1c785971c3a384a0abc763003e00bc08f8cdf0602353418785cf0a0e055c3a2860b01f605349858d93071e3f741e8849127660b7c560839c82af17547d7859702221d8c00f802f023e0c04187814d0fca29c40b9915d0b8a28220a6c7f7166504c626d80988127173c28080930cc20bec7de40938b9e3fac311905d0302049c28084df0c52024c2e78383083e032c06680fb013e04c4546824b02ee00d2098c5cf0c160934019838f0b2e14a47d741278b9e1404185814d024e38240988661004a055c143827f014200643054157824e173c280830b026219840a6815704da3faa0abc02506163a842e782832586028464d860a8263140418586890cfa055c0938131014238240a6815f257635aa0bbc8830b35058e52281c915bd057e28081270a4d055e09385010cfa1a2406981310616382405082430a4e037a093c14d0616173c28084db07d2055c093815f0cc1049e185802519be46541828d4d0142049a0afc3e9029a02540af852b1955057e0ab83ed029a136c04a85010616173c0af8e97006a35dc681415f86160a1c71280a3048a00d20abc14d07da0fa426d80950616173c017801d1ada337c1828d4d1956028491c8286829b14042718a531d6d04c62e78fea824f0c2c2e78283050e4c2c1228d76822f0804402411389321a7c421410f839a21e49b1404785de011a085c5d51009041e0e491670c720c3c63d87da820b0f6c1b98b12818b0cbc65940c38a064a8204ec0c3133a082405e8629013a27a40888683020a041c55889dd23ce187c3d38eab08223eac5a1817b09a60312083c09d112e27a2082c0bd133a295c2ca8aaf013a27a42e8820902222ad431f92b90eaa2ac453f830b048e4ddc550909511ce0de47f983ef2512044c7b6849481d30d2470d40c38b3202f6559809d13d2044405e8ab10c820c2c0618ab5065e446c889817b04722dd4797912f0fd6183c308862d0f161ff42ea84450cf203168858aa4818702f4559811116ea4a0a05ecab3017a289404e89e90b9a22a40888897048e4ddc55a830f1daa4a0c3f287dd0baa1cec2da833b0566170c65b8a7f01423c9205ecab3241205ec406831b013a27a498681bf017a2ad43e190e70e2102f6088826f1da902764ce809d156225a455a863f040a044450f409d8c82170404e899d0222165455785611ec102760888ab31e662ad4797832f1da618b4557406f869230b202ec98b093a261a02ac3c11b750136281806680831864457403f937619046be89b2802b026c0fc8d3a8027112c337934280231fbc6b38714800300046974003811a10b42018e56800300040018d610212004c6f7809d1bee053463283bf008100060018d61002637bc04e8df7000214dc06186ab0f02053463283bf095a02740018d61000200446f8848b0212489c0568066800737d40018c65007e042c6ba80131bde030c7ce93e2800700fc001800100263d7c0ad8d871bea03cc6f78015009a042c6ba8537047d01360098def013a37dc1dd8df4807f004c6f7809d1bee000c01f83ad077e055a01fc123007e35d402a804d02be3192026cd87013a01ac0bb804c80ab00fc6ba80c300063c0436586ab00823dac63240418186049a01fc0131bde00fc6fc80550236056c6328df50862010202ac03f013a1544000403f812201740088df1002637bc0018447036a332c03780df1be6130c144808d023600fc6c381971bea10b407992e4807f004c6f780010a6e056c6fa8c4718c9004601f8cd900aa00446b04055813a048c1ca80131bde000406184930a2e14840378d75026237d201fcdf5013a37dc0098def0762000429b842f002a03a47848452802737d40628df1013a) (q (ReplayFast.packedGroup 6 0x46b222ec4c102322fa222dc5cf0c15115651081c91529114e46d827e82bf0c2c340910d064214cc298914322660b0431b81d702bd11167aa8286886720a4338441983064efc01a44178fc208f401a440d9e62317c1de8d42881700ec21c4409930226fc5f289b287ff3c3c78643f9865e19ca1f6c55d1b610fa659e8660801306bc004423d83ea08f474b43e7907607147b443d5a242478a1e9c389071e014442743c986fa04321e2c05f27250e9e164821086970d2c729439d838a1e1a0eac4f90412170c1bf81d483cf079c535849d14b10e662328ce526a90e567e58fe1050d0e3614380490ff50e2e91c8f3a870b38bc8ef8e32813f027c30543838b7a170c549437999520a021b8c6491d910dae6b180df0ce60a8c305436592fe07244d840e38466038a1aecb391d150d4e31d851f00523e1a19fc41d1d5d0cee239891c865318ec63a407d86fa01f218fc55d18450c569e18112846b4f6c353823485f711848b041ed83da0c542e480d30b9e24341bd82111ed20bec9648fc707123f646ea42fb83da034c7b4821105f612c47e88e10862b034c0f682fb0c5216541088f6909623f444128e1118923a2a17dc50309fe38b4486890f122209bc3bb87ad192a165448a41ed8226034c10481ed071238b408d8d371a4218ec1a48d47186e0f046a241ed8c52140c3428756821b082416d8241021a1c92069c1ed1236034c05c893283db0c540f689350bb20bec48585950b8a24c42ae81130f2e4c240c3c18706510bee18a81ed126a1a0c31480ab01a624cc2e485d9053e41ac49884e90aba0bec49485c3256d0bee49b80d312660c2c12383370b920054061811b125a24bc41181e30a12345c1bc937683db0c5405589370c560cdc06989331dca242c7649377061e07b44118f6281a7034c17d80ab126e175c19d40d381a624bc18f82fb0d0618a420884e9067e246c2e885bd0bb20aa432582391cd5034e18f82fb0d0618a420884e9061617442ce8f7d062e034c8ae433f826e0bea19dc59512610c7e48585d9110e24aa18ac20902250bee49a811305f602ac49b42fb8b7a157c104918c856f170c27a86c2856b1ea4104871e83cf129c250809c82273e3c0f381131f0223f447d85c30b2a15c448141e7920e044c27288fa8227079c329864d0226241c47e9385062e12a20f3c2b50226241c84f88f511fa046c9c2946102ae12a2089c6290226240428186850eae079c484863f11ea3da450f41e78226079c48041138226242431f82b711ea221c47e42b7856a14dca2989090c7e23dc15b85bd120a23f47fe82f78e6a0afe7fd833c856f18fc15a88f71afa0c3c8ca817b182223f2089c2b511ee166402e811311f90ad615a8137120d0ad615a89090c7e3b543e98ffd11f90ad623e85791209044e1be89d5120a20a42f588ff1f8a117c2838112854f4954153417f82fe301a153c5c518950a262b18568843b13e410e42818172421a137c4ed214d00362fe800c84a7086c70042518d1a0bda122c5cf1dc1090e292882e847f119c78342378b9e0f9a109c0b9042508b627b825704b2424a02ec23704420174179910480bb08b44c5823f12e623e40f1811b00ba454211bc237047e25cc116898b09ee125c8e7898722021e7211bc23f12e608b44c581c9044208dc25c81e30c76263211bc0ab132208b44c5850913121194283823f12e6072498d88f903c6046c02e8d14845b088411684bf11f108b64c38221047e212427d89730386176411b824306ce2a74608830f032205ec12e822c848708842dd82a70616030c122423f844208fc2588987047e125c0558991044217644c584b911f207bc4c48bcd048621ac122c5c31309090e2e28960847f18f4110423785b63b1439a87250dce13ec11085d905e60bc447c897303863c6c0c8833d196a05ec12d830f045b46544b04221931e02ac4c88ed50fa617647fe898683ff00ec4088fe883f348e40c141ed8b7618ac31a87dd0e760c3c3f2833b0baa0acc1b541cd822222dc04e41b986923f520dbcccf26ed06ae6e38c58834b196c2e98370833f462c9b58428833b082415c8697046d0616104890682ff005474441738cf649341978e1682bf1a048d741578a061d5a094c30b1155049e157915881a724b449983dd125103364a78aab0942299a060c31f2359027e2a68547005100fe1008066802b00fc00a400b8a02002c2e7841e807f002c74c40158016005406080150ca6193409381568017027c2809045001600542e7809f1fd60144329818505fe35b423290e08017049c00a85cf0d12140404f83831fd6014407c800b072a04441b9867d01a61a2c34184c308020c3c0668507030a119440c838f007e0eb41e88d93193a4ecc4938ac11b3903362809045013f005409386530c9a057a005c015024e1a0c32985cf0a02180c04f801f00420e1c028859b084a002c04c87ed0ec5027e04f869b01321404822809f82e6005430481270d12140433e80d30d161a0c329864d0b9e027c7048383019a3efc0c08185006a04a40bf4185802a19f434485010ca6049c326809f1c12173c1c180cd1f7e06042328683070a3f8c2cd417f8a02194c326809f1c120e0c0668fbf0302119428380d3006a35e40bf90e105fd05fe2808383019a409c23280cb02220dcc187935f274607dc2c38c2507a200fc9d98d9305ea) (ReplayFast.packedGroup 6 0x91615585af278106360e5809c830b2d2c57881451655042e04281110216256c32085bd0c961c9c0c282da810b0614042893d0216256c4a08944810b140c0c68085124a1a34131875702360912131c10b12b624647e782db0e461eb418a4245830a2cca0c6c10b12b616f41008641196a2512085c08501722492054c5d10142456a042c18d12b616f4085894f0c8613c434a8775010a02a449e4085810a042c4a78643031a256c2de84f10d2a1dd419b8245092e3ac44a240898c961ba41319308810b0cdc0c6895b0b7a042c4a7864309e2192c39d808907fe0d041478085080225543748945196a098e93e820918fd06360c6894484bf46d4648418d8216253c32188871ffa246439a81898616091c47384bb24723fca085c10b12ba274419b808d85ea0232085c015127a18fc2e184fd0d2a1dd4054ccc91289023608d81e307fe342a045d377048e0c3c7358686811324941ff833c810b24f44ad8945030a250201fc08b015202143e986350c5a09c401f85fb0112165c055408b815202143e986350c5a09c431c8ed51172127c4444089815202143e98639010f129424f8631017902160438085007e02a415f88971daa22e2042c03f010a062404382bf111a294c15f80870fba1cec45287851d8a02a4044808d0116080416a8ec90c3e1924266408b807e12ec08540878dc20224043818d0e16042c043808b057e097c40f41898eb6105401f80a9031222e484f88971079062653080a8807f098c01f889903121f4c3ad8415116106260c4803f08d602a20c4c263007e226405488d30a4622c201fc263015200fc0c4426381520224046826321421ee43de87d50f163b5431a863908da4cb445c906309460a4c548880e88db0234045811111dd098e45880a904c6234c23686390fa61e14044808d20c60054461446d8152126c45842638152098c3e9846b9daa4cb447842638f0a022404680150929042e054847308da098c08581891daa11ac47844738172042a235c7c308d511b61008209041602a41318ed5021620c42fb881288d74bc4138426382161f4c3db86e12142098a20ac08d010e170c83d42bf8dc211ea131c089010e02e459088b0831b2c8441e4189a3ce1694850410b8216005442c841510a9042e054818910ba21442e1868909fa019c100808b250621b419789690ce6042c432418990a213f4054906510a902a6235818908da205c0548835031a16541388263259e48ea0c6c18908da02a42e2883483130634054846b0312210483681c90dc61b4c15f880110261e1c2cc8836857f1c142354189831a02a42358189097e20020c4c18d0152022404381c303121b8c751924305b50636043808b11bd02a615f846b031a19ec054862908da0234045847303c6046c23b809d10aa07246848d11048e497c1fc4477882a22f442c84f3101111ce235818d0cf6194215fd32d031b02a4044808d010e063446484871171063615f80a9031a027445e841581120234242418d88e602a4923818d061602a42e6846b0186223c26988a4831b11cc054924708ee12a42788089011a021c2e184d31e161f8c3f586e91d561d840c684cb082a06fc0e1850706f6201c2ab887489530224046808709ae170c831837f09521e2223bc4bd0f1a1ba41858089010e2c8423b44bd81120234831830b08ef173423580c3111911ce23586850152491c046808b08e61ef43c584bd08ee13c447744d788da215223bc0a908d618a4046808b11de13a427e8757111d11ce23580a908ee11cc25ec089011a12564619063116111ce046808b08e511de235808d01161e2c23980a908d618a446184f10fd60c2c2e1831711310afe23680a90112023404382bf119221b40e4884b08be22e215fc4f701520224046808b08ee41b436f8eab1ae60afc47788c2857f11dc83686e70e72072415f4477815211b4044808d010e21646b9878d0dd22c8442a40a988d61a0c23b84bd08da21b404480a911ba41b40e486e311723a8c3ba8d53182102a623b830b08d618a427f84950eae02a427e88a2897b12f423544a98ebe3e2223bc4a908da11ac314847706161a0c3ec885110aa18fc269c089010e170c3ac44a9895211dc235906d0dbe38e426944c5848e173426244d38b9a18a4123868308220a7c138862f098b42549bb84d5061e44c42da44a988ee173431f846b010a0c2c52984951126170c27e808d010e1fa43af841506fe027224ac4ff254111de2548495061618fc2358477113213f4a1d84ff11a641b43748f0a88ef0c2c31f846b0c52131423b85bf09a511de23b889289a711ac0448087287613fc3ac809c898b42843df86e920d912a624a863f08da0224043886510a216fc3ac8854892b0c2c23585010cd511ae236886908d6236483686df1d5612a424a88c6895311b4434846b11b241b400a889f0dce13dc046808b11de170c47687eb0c7e20a4479446b916a12a446389d111e618fc23544a98112021c24a878d0dd22c8445a44958112023483188b4891312c431e447b811211ea131c0870116098a243d0630f1a1ba4590446d811a02242368137118e22d4242d0630f1a1ba423dc087164111b609b846c88e716a42ca827088db1324479863f116a11ae04480870eb200542e1889e87fb019c100860f07fa170c7b944619932265c22a8a212526278a18ec31d1902))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c08f4171938a082c0298a27088225da08fced718b5014e2ca8a2b00a6215c4bb8209023e27140b88a2d1daa1f4c14f87a923ce28a20b8ced3048620e208fc595213e28aa029d32f00a628a42ca8a2b053e032e84f89c480a728b431f81110b2a4c04515404180a61a0c328885712ee082408f8a1d0222157435380cb138a171491d87ad00821fa2065d3db0c520c2c7ba80ca823f283c04e8f95123a11444bb87370785011e00a846c803700343e987c12506190c138400d8c723b5411a801b001a047c0238a96823f003400d82350d1218e431a862d1daa077418682c91f222562006c01b046a18d431c8ed5023e00341a581710ace0eb4192862d11d2172434484970c1a183c4ac8abb09da0ff42818a551f0607643058f2313720b0c6d88a04801b172400d82350d1218e424b8ed50b2e2a342b185e9200e38a409c823706d20e640568a55001a0caa1b4ca910b92401c2f48563151a1a249d9931b1caa0ea452a832b88b621fc6aa423788ce0da49d9411f823e165c00d86350c5a184c3068ed515c616f46334171846a006c31c84970c6a18b476a8521027a19fc24983a512b1047e00d82350c72125c318834b023e006c1a586391daa08d471482290272125c33f8171279a08dc2a841718c72006c76a8235069638a433f82290272125c28e8689046e156432d865f009a1f8410892391c0a489c24a8170846f076403390f701bd08a619582292449047e3449129002a140c056823714aa334428e80f9023e329a1a5c6350c5a18e476a8a75093e2aea00dc2350c72125c31a862d0c1a183c9b989d12652006c42f851f1e6a02ac05684ab1b52225454c90fc846b08d41a5444fa13e28021a5c6390c6a18b476a863114e2165c56c42358c7218d431681110696027424f80ab0b2e233c84f823513f60b2c19a8ad5257a26ba1a5c1110d4e4f6c31c86350c5a3b5424d84a51c9a165c456834b19560cd44cf92bd156d0d2e84f89ea83bb125c243844f1c32277c10885cf015a29540ee931f0695113e24b8e1906a344a428185cf16d202b452a844f03ba116c7c68c9b10c20d42243c1db05de2d1c98c806719c23b3221ed0e71b6e162c725440d881a4cb4088809d1456072421e8abd18520cf439a88291556190c56e443d881a28ac996809d039221cc39a85c6881b11f412783c58d020c2488688270642132489985331afd00fe01f901086df00fc1e24011807e00421aec03f0879054e01f815286a700fc6b34017807e005a0bac03f02e902d601f80b4867f00fc36e42f9807e1a6213dc03f1ded09a601f8f7084c300fc6a54223807e47ca10ec03f236d075601f917a838b00fc74e41ab807e1ae20a1c03f1e3103ee01f86a2818b00fc71e40b184d2166a054c37f0412170c0ea861d0c3e15dc948821c811f119c2484055811e08442ca8463015226a404780a912ce171438180550cc6034477a9359064a0acc1d687a50f620cc43898d6904c208e404a80c5246e1032054c0550cc61c0c04780d11dea4d64192867b015202c4303836b01fe06aa058c67b0c0e18ec1b580ff1c2102a602a808f0e064d64331832501520eb433d8c8d075600cc010827b016218ec6608da504a63182058cf9908fe214a054c0550e06023c3318325075a19ec2ca86050c0e084406893591dea0dac07d80ff1fee32341d5884706da10842d8925505f10156047846300aa02a42e292550f4902a6331808f0152118c192807d13cd02a63318325092e3e641798911094e0d4c4f940958cf618a41ae40558b2a1c0c0478663064a28c44fa820b042226a40ce82b900aa34f2047c703016202a40478223012a17ac1b781bb1f89025605880950c52050c185833e836706cc0e281c3145d06ce48f81c91291050e33180b101520444047822302860c940d9837d090e04344d344878cc60c941be8499090e07240868978890f363431d8d968367044425440958cc602c4054808f044602540a180db064a06cc088848719fe0df4254caa9257a266a243c5d10062144a0d9c663016202a40478223012a050c0648595064a0eb433d8c8d246e2fec94d8c2a812b06cc0da92a2811f023c04a9015117e3a84462865f09ee3a4c82142238cc602c419283ad27b6032a10fc63b0fcd032e0548cab090e032c19a821e8197174433d80cb06d5087e65580df02060284111821f00921802243ccab0ba21eac6538335043e0a1c72283810a2502a69b98da30a36213405491290286473406f40b1890e0d4c05840e98c763f4432f80e8892b1f7c1c6448786161414a1d40b18cc60c941d6838927b63e641d6862909720c2c0dc80b10fcd0be617c87a5090e0dec5454487998a1e9456444858c76324a029c4b10a3e014c7c3447b894201f21e1c07107860ad43a640418c8a0102192c27112d209c419280ab0b322b3c4d5801b0f364af2239cac721c628d2192c47308f60c94198847d0f86121418682c91efe17446754485a13e258c4b392bd13ed11ee055801b9f0e12bc28f801a88ef427c4f3447388e602ac318846a88e725a42318371213e4ae44fb446d8422019a235c30b22260cbc2cb90e726c1105656288bb15510ffe0fc9208862b088c03342bf91760b6c0fd8ec684e309c455642938b5e1082138c2711dd226b42cc83c914d109c65568ee915a622ec0fd8d0f0c6a1914131cffd0fa5) (ReplayFast.packedGroup 6 0x17605581890116064417980d300ba0bc4088810514ea21ec5358a59142a079c0e5911522021cd43ce8ebb1e86043c2a0830f13a6054c9bb80c28323041404585d9032206245358a59142a3ff444381c90e6a274c19e830f08ca0c2c9bb924d19da16e480041918116165402e808b020a17645358a59110e0adc4e9886b14990416122862f020a08840c881bd0187022c02e815f0bb21b0c95e887d061600540618a6514da296c2848ffd24b906f6045805d0d06091408282210322057c2ec85d70d8621f418580150186299453681bd14b50916055810514f206442ec85bd04c9041611080ab0bb209140828a1b04d612ec39a8ffd14bd09ae110830b048e239c12281910bb2017491c92c70d8600542e1897484cb1fa43d690e900b90916122805d01161a0c110857b02be18a41358277041241ac101850304c909ae1358221032215ec2ec82771886283213bc08b02be18f4954830d05922b4424a90e7065109ae045822102be0174135830b01861462135c33701161a0c104865104cb034c0f1811b1426341a101c08b0d06080a122c24506160882122c55d0c5e08840c8808b0402176495b85c302be209491c8265048a17645238ffd0fea1312132c08b0d0618a43ec8245a12a44649bb41bd83de06f2110c1910442176402e855d066e022c36182090422220438b86830406034ca218d1d0482078c31d837301aa140c76e422184420174045863d0422082438b863b1a3908860c885d913820fb402e42038ca2022a0dec65101a506460c884e9011618a43418411139e005461d4187830e1e5a0c8c05d24761ec4389873b09d2057c045906f09fa09942788a0d002a28420c4c5950115057e0af8189020a3e9432e865b011619ac2e489750156276453c805d0abe18ca0c4c105031206442e78a0c8323062432d808b0cba19ac2e48a4f0322175c41f41918312196c045865d0cd61724527815f1396082c02e82b90322184c892830f05fe08e42d18e4883230ae432e85bb037a0b5418787230e1e0bfa0c4c18900ba16ec2ec86c28313100461a415f8cba022c32d943a820b04dc045c15f0116176400687d30faa041434a85bd1ffa296a082c1050115057e045909f001a1f4c0af829f0b35057e2ec8ffd13990416a188220818f13ec69c408b811648240af92890116203405c831b087a0bb2045c5d9011606444eb408b82be299c0458a5d09da117c50c85d91ffa1cd40638507031229dc2de82191a72125c05685f8818f02ac53d85d914ba3ff43fa80c714ee0a7c9bb809b061e3b02063c15f14ce13b422f808b0b7a393c69c80c7020a2942045ca1902be299c44285d914de13ac0e48245015629ec284808b14ee16f41018d7d0c961fac3f1854302f60c4c39d878b0cce35cc1a083dd067d022e2e8829f011618bc04d424593ae286453781c9264a01720afc15f13ae17640c8c88714b9057e0af8a77002a294452e8fb50bf250743d792d10f61057e00a8a510b860a7c04d85d909fa1fa43d690e9044102a60c88245015202ac0af863d092e0df42c782010bee3e4a0afc0ab06fa041c56d919f137608242c740a9832202a40af83c48153041c2cc8adb075a0914088810b04d626ec331820901520b6c54f87250dce1de471a8eb102f6222c19242458322041c3818abc8323041c0c88abd0cf619440c88107157a02744a189a104120b6c39286d5073a1664055419183221914083824515b6290498381c91ffa19f439a879d067a0c3c33a8507239e11ac5cb42458cf604442cc80ab06fa04344d8897f09e6194448241918222041c13b873505822b6c52081c9020e34e454e8c11067a0dcc1bf819102f60c3c54f809722363eac183865d0ca6196432f8427168619cc61982448583044416082c30412476436142c385ae0d9430c888718223eb44b642c18cf618a439187271d461eb432584370c8618541bf80550ae608247c9882d132909de7628a810f81041e9968111001a1f4c7628773020e354c687410783ba18c49968041013a25a400687d3022209dc3e0867d0b7a4bf4083846b26dd09de32092df04ed09f600687d302221f0413bc6451e4d090e19093c908fa1a041e2908107fe17da11bc79f0a8108d613e90f704ee3aca0eec1dd064240342f583c483bb44342988321060614cc16083090d020d5426491330c6e03e41ff831482e30e041e9411f86161eac6c58cf103ca0cb418040e985964faa065c4a509322aaa029c2ab25ce3f32020c9770412014c513855d019628a42de8041116628aa020c0cb145216f4074811100a6289c4bb90e90f5a01041c98a2c8083014c51385990081032e074811100a6289c4bb80cb138a171491d87ad072625a451640cb80a6289c0658a2b0d0618a42ae80e9013a047c50e85c30ae61e9c71c896926ee1044516830f0c5e32442628a22823f047c8ed87f48197014c513855d0c5a032c00691fb0fa2287471c811f81d202740298a2712d24ddc00a8a2d061e324451140e992ee08240748a2b001a1f4c3d48053144e05c42ae88570ae615d48f385c306e628a450e80d5162602841f581b681d312fc0b885d10b32212407484b1123a25dc507807100a6289c2ae820903ba047c11a83b1048108d662e838b1871047e42382351c8a0d8408f42358d120eac9a0918901b6182c81e855083bb31841c58c3c823f)) (q (ReplayFast.packedGroup 6 0x3aa077cc030906034a075c62316c62d6c8fa805d01760ef45ae40b58eca0a3c05a40d397fa30041db8b0481a3008c5ec8aff025e2f5a046c1230046193432a860b0c52188c5ad91f50b12166a03cc0231c8d00fe3118497007e048c247406b804601e201fc02300d600fc03cd40301ea2bfa035cb631692042403c8f9700d501e60a78be680d7008c32b86590c52195479d929d17ce2e8c985828705ea0a943fb403f807e2bcc0698af10236008c0a7814b06ad00fe03c83c100ba023429c80d10ed21dac35486f30dda00fc09f93e300d603ac077815d029e2d42077cb2f02a22caa075c19b039d01ae32b86590c9a19545ac83e917c2052c0bc403f8782017424b80230c46123c246803f179e2cf49f281091e7600f403f8b94807f008c1e0864d0cb218a417a82e105be0d54035803f16761b6459b406b80c601ac163408d80460f045ee8b67011a2fac170813b169a2ef479d81ff174d02365f5814f169901e60118629066e01e45ee8b6717d60bd40a882df17160ce45fc4079866e193432b84970a9e18a429c809d01a21da435480d3011a0f0404e811100f24f8c08640d3962e2bca068c5390862116422b83ad07820eec20093d0811b04fc251808c80d700ec0358b3280c703440318af904622e3a031c23300c503460118aff172608bc5d6407f8466234203dc023172603b45968075171e05145ca82e116a501ae0ae811a80d32c145838af900d22bea013c027160a010c57c403f829e0e2a013c03d00762e72012c15b1679008e01f86210046009c03d8023007e1884035807f004a008c06882e7069a009c09e8139007e195c326862907520e94245805d0592154c1088c3f02322e941058815147a094c5dd407f804a008c06882e7069a009c09c803f0cae1934314807f01a60e9424584d10aa6046458640d3804600fc310806a81a300941a180270272226a03fc027004600fc310807b890601ae3028592804f008c01282eb06860bb2011c025007e15ec311858b0b1a01ac09f807f092203cc8ff807b0686009c0688b85171a2d445c0829d03462cbc01183ad07a22e0c5c380ef06b9008e02e859f0045034609f814102362caa013c13f0c4612448ff8af315ee046c01340a5827e0504595838b16a501ee03d8b5880ff0094170807f074e2e5203fc2e100d604fc012803f0b1632fc3268629040201fc164845d0fee3864082835080ff165c01f406b84360094159862900d604e406880ea80d700fc2c680250c461244035807f014a034c58040a58cae18a482083d705921f7c3fb930b1c3101fe01f858d0436009415986290c4603ac177807f172a3f24580406b804a03cc10d82b30c5201ac05280eb05de05bc7a08b9481d7042c08986fd0019029601280f3014a03aa079c34d068e0ba2075c02501a62dfa052c025014a2d64069c2ef01a30b247b440a581d600ec01f858d23ea141c3118491004a162c65f83370c52065c09586c90d961bac35581cf00ea14dc1d682c909821fdc4ef92691da100966528629004a0a8c1509360804b00949ac82111d4e03446b480a5283e034c57c817715ed034e0128ea701a24d646b480a5283e188c01f81390736034c02e8211056618a40798b79170e1fdc4af83c1020e382c4ef40f38c4600fc1cd805d042203cc5d183c1174a059459940f39d4e507c0bb40d384222dfc0bb8b94814b084432b862905ea51ac5aa8b7f12be03cc7b4407f896e4eca03dcb0102822dfa01fc03f01fe01fc01286570c52188c82086050b3608441eb83cf092201ec59e81551e420bd49858e1901361fdc66a403f80fe029401f8629004a195c1088b5528d60bd47b4895f01a604045bf80f38282051c0e58b5917d220ec240923481a742c4173403f859a00fca2283fa807f18a40528025042200fc3fb931e807f009403f862904220b1470c8401007e2be45c78ba3172a016c302859b01de43641a18ba9075a2de45cc829b01a500fe01289df25d200940528f6900fe128c01f810f00020c8c079410f804a3da425182c500fe18a486c834305da04f40798b7b1776166c24084af177239645de40f3804a3da42518e19066e08bc079900b0f96069c14c921f1e0a1bd2079c22f00760a6c8f586f91dfe1d2c35286570c5219542cd9117075a30fc6bd8cbd0746302a01fc0251c321004162862915f62c0402f90d9068618142cd8af716062c2c58883ad01e61cac14c803e81a7066401f40c397ce0edc5f140a580fe009432b86290c463b34912821105de40bc1518f4926b2507c2cd84b72766409c985808b822218a403387f715d60294230407f804a01fc04590e5054208ac873801f005e02ac25b811d004a034c061410585c20b8c2408b9517da2f7c5f5866513bd034e32c88e7008e4b1a061c0250c520532055c6290b3501fe15086231eae03fc00f802b00fe3a4416781391da2369c6ad408ba1ca0a84012822b003e00bc04582e121b202ac08e80b31ed22cca055c2a101164364170882081172cf408e9319205e3b3a02ec08b00ba12240c4808b00ba1a14082815f0c52285452c80ab061e12fc06981c30186274c835919526ee140c0bd887d1821030e0828a590bb2221a055c105142a017404584bf01a6041452c85d90386401202ec18900ba080c069405d8156041453a805d14c62964535808b03ce3ae40e581371429) (q (ReplayFast.packedGroup 6 0xb8416e8b531732068c64f81ab1e2610041c88b1b1739001631480108007002c01f85070046196432686290caa00142cb860b0baa000c7dc90e715f209fc008c7f7020e01ca001c0230cb21934314803700060d549b04003800a002c1e58b0d161600dc57b853f0cae19342ac802315fe2bec146805f00d619543058597005a2c141d6803f002600449168af31d320e840cb8003161245cc01ec795026100de011864d0caa002c3058597005a00fc22386570c4206bc01b82b10026329ca1f8297261600f456681d7196e0844045403d800a51ac1a28b00806f3e9c01f402d878e002a002c00b075a00fc011864d0caa182ca01859707960f1c1d0800518062f6c60c803d005a2e9403c807f025e1ab460a871b00f60af40098e7517964204029402d80462f6c0058597075a193432a821103e6093c7068bba800b002c1e38005007a009c7758b40800b002c01183c70796165ca01864d0caa004401686a50d8a0014108923903e6093c01b92270046061459d8b4918d62cda002c00500160e84011864d0caa182c2ea8597007e141c32c8629008a01ec0098e752102014c03a407b8046193432a860b0baa00fc28386590c5217ac2d7807584fe1fdc039d00b13bd01160028011007e2ccc5a981451e024f1c5b5402d80160eb40118075027e05140c28b57071601fc03d40058046193432a860b0baa002c1e383cb0b2e500c008803f088e0eb432b86210cb218a420f8073000a3ee487382af008a009c2db827f0ed217fc35481070fee01ea002c0230016500c1d6802d0ed21aa4002807500ee04fc0c2838b00c50016002802680e7002c01f85070cae18a40888567282a1e0a022c00b00460f1c2cb864d0caa182c01f8447075a188432c86291f72439c15785b7008a09fc8ac91a5020e1fdc5d18bbf173900b6011800b28060eb40168211049e001401b807300160eb40118bd90d6a2f5a01bc00b075a008c05540058caa195c20f80230cb200dc002803d0c022f4c6008bb317fe2d745a083cd085a0a340a282231705023600583ad00460234055cbd31c1a2eca046c0232806002c1d680d100e738345db86b5177100b60119403004e018c03980d1005a002c1d6806300ee1ab438d86a51dfe1b145b08ba1176e05147808c71243e2dcc5e382fd17e501ce00583ad0046500c013806300ee1a9477f8bd315da30045d98b9d17fe2d74216828d1c1a487c0a280c5100601ca016c00b075a008ca01806300ee1abc3b780d10d6a2ee40ff8ba28023122c01f400b805a002c02e801107720f04605402d8016017400880230c9a195430580bb27dd0046005805d0046193432a860b16160ed41dd8b0701762c12005c00b161a00b4583805d00222c141d78b0a8023002c586803f00221204579401181560e24005808d00223fe4011864d00c6162c22d408d8af6008c57f803f0c9a19540288b6f0c162c2c1c78b09089617d42c5806b085a391457d8af904c2064c0cb8ca715ed00461c4840100163fe4577802315fe196432a8af9050e31fc146828b05222bec57e8b110bd236da005c00b002200b460183610e522d2a016c47f007d0046005805d077a00fc23f8c1880170174005802d00ba0e24069400b80ba002c008802d877a5042008c0d300b9002e0058c0d00462f5407686550cae00b401f864d0c52182c60580110982120409f8b5f011a10946048051085a0e3c0198fb7176a08c48f0821d17e2065c64d80f9170900460088c09011b0d8c3948b44802300fc2a48b850a6e302c011865517aa03b491b840100b6141c1ed842d1cda1cfc3b487670eca0d64364875106a60f845f884c30376060c2408bfb16e22d7c4668f008017195432b802d00ba00fc011864d076e3064005854908b62e1c046873f182600cc1ac84351c8a2e8c008814109022d8a008cb8700462f64a01840100b600fc1198dab00221a943568bf50e7a1c6c64d82b107c60af4081859d049a2f22046c3630e522d22005c05d076e3064200803f004618a42608481027e2f645b1800b18260d8c5b78381164a038c5d1400b80ba0edc0118bd90c9a1954305813f07b610d4055858b00162ee40c9821c801700fc22585f1001614d2039c0ed00e500fe05a8b01016a0234579803f161a120c583806116162c3c218806b01862c1458d8f1305be0b840828b02818700fc05a8b0d011a2bcc0ac8b0b161e10c4035862907a213041c4853708020b7c22b82e116061d9457d81a706dd02d6046803f0046193432a860b0c52188c02d940301d603cc07f8109075a0edc1de80ef071202ec200848d0186303c5ea84c105be10c429b8bf1016a115a084c02300ba04241e583c717b6307c5f48c0308620b8401e82df1776043c5fb410980ba008c311848d07a204245f18be1179e0d6c01e8439046608c45ca8fb90001042601182df05c204245fe8bd3180a2fbc5d9842f051e069c11881748213008c01e8109181e2f545f88bb50862043e0d3828f046209a2084c03d00b6008c2178b1b06b63c4c21c8109020a2f741188bbc8213008c5d8823117a1041601181a7038a050c1478bac81ff008ca018c1918362f9c2418c0b087603fc02e83d118020b7c170900317ea2ee478981c481ff306c21d8be700462f64a018629075a0b8416f8bb917ea08c414681a7142e0682079c0230c9a1954305808d0272) (ReplayFast.packedGroup 6 0x165c5618ffd10890066013879b0046006489f8acf0b7a1a542398d7d0eea0a3c5558cc901110066013879b155600c44fc88870c320062018c1c912d24ddc6a0830f2009009e013800d0fba1cec45d8eb51ff611da013c10709ee009a016c00109d21d5c5444023805a00c4000802306120c5a011c0390b3a00dc09b802300ce0c2440681f5041e33ca01cc037026e008c0ee827101723b944fb4037806e1a3401c803b8002055a01cc0370d1a482409b802300ce244c0d483fe806f00b4018c137004600340ee82710c7e1f4c7fe80bc805b02e429b8137004607740168111003500b629b8649026e008c0ee802784e218fc98084148047008c1094025800213a4987879b0ba61372011c001241205ec18d92ef261a13a44d581bf0412229c16d40198b8a082c16c872700324c8c192401981960df46de4013840215bc06e864a802316f4094400b865a07e2003c56b005e092c69f8125257d001645d804080070dfc7eb4001805a000c32a8659000200141088049042a07d437b80070c46008c2228f21225a000c00086550cb200141088049042a008c2228f2101ee43dc6708c9b05d9001600280010026002c001816d0021004e00380050002000c3118497079e3c0c005c0030046196431486551f96046c143814c800f000c01186590caa002c765800680174fec001400780061f7c0018001001605840aa816d000a004c0118b331676095c003401380ba000c314862313de0df45a0804b1fa61242005c0050002000c01186590c5219541a4918b050e002c0a640058002000c002816701fa008c32b86590c5219541ca8fcb24020bd42148e18800b000400186570c9a001402e801302da05845a58559010d004e00186570caa0d240cf8066800b001428381070002175432b864d0026002c5a58019201615644ab40198002000c0aa80130006188ca06401387ae000a008c16116950016002800307ae00140018623079e1232005c00302c2046a002c0050002017400580030c5205b4260400b810e30645c481cc800b195c3268554800300040018623079e0f5c00284911cc22cf2002c00307ae0f3c32b86590c9a19543118fb107d1000600080030cae18a432a805d08ba2f9c0028be3017616240058be1108e2fa423f841f02d22fac77c853d16fd00165f3805d000a0ebc5f040058006195c32a804b07120e3c1b187df0849000600186570c9a00041eb800517c61f1423f802119ee1552002c023000600041eb805d179e2f9c07a85370cae1954030842f075e2f842f38e6900960e3c200923516fe0d8c22b84250eca380c1a98bde80032f9c00186570c9a15646688be90a9e03f422580191782002c5f183b5000a01740008597024d002e00180bb079e2f841dd805c800b000c07e8023179e2f9c07a8537085e0ed422c876d004a1c6c7f08c711729000e01186570c9a195401f800b0006165c00881bb000a12bc993851d0c160f641588013147a09447c18274800b008c32686550c1600fc00881bb000a002c2cb86570c46112c3378013245a3efc1fa938900790046002865906010016002801116de00fc26d8443036a0244001800b0046193432a83d9095e333419a92ad06d5004601f800509b6110c01186570cb219540088287088a391491c83f71aee4c2a008c03f000a000c3118545007e001426d83db00160eb42838629092e12bc6668663020e0c940088b2913dd004600584af000a0f6c01f850709b60eb46668663064a18a4083849716521032002c03f0022000c00583ad0a0e008c3268655006200e401d8063004e182ca0185d500ee1abc3b7808d049e00dc02881b1000a2e7a01bc031001600dc01c80110076018c01383ad0046500c03b86af0ede023401f81b50c9a195430582ab0896175400183d9194e093c0088063001600fc2838481096e044c00280a516f100ee01c82110c4204b401f800b00060f6424080230c9a195430580110b2e004c1764039806e195c32a805f0022018c1b980370472002c2cb803f0046193432a860b0baa112c01c8053020e3eba01cc0230c9a1954005860b0baa00c4008806300060eb401f850700722f545da8b9f051a00ec9c1824f000900e6011800b066a00fc0da80370c9a195430582ab089600c4a0183d10cae188401c8ca7008a156400a85ca80730044031800b075a01440d8803900762c62028c01100c6002c1d6802317ae2edc5d08b23051a00ec12b9382808b008c00583350b3a00fc0da80370c9a1954305801907a200440318031075a195c02880a7072215641ac8ce709860114609840b1741011621a83e4806300dc01f81b50122000c00583ad0c4219545838b09086a0d7c022859d0b620a5c0708b0b18421004202840315de2c14028839100622bc2022c0110472002c2cb803f0046195c3268655008a0dcc30585d508963ebc083805300c6017e7228f53084a435a029c629105626ea022c00b0c52000c008859716120eb401f86570caa2c14022806300d22c442258faf083e2c2c0838403132d01160018b0700462bfc7a9821115de093c073904f080e3cf45854037807e002c31085970cb219542db802d00260bfa016c0230c9a195430540118006002c1d6803f0a0e008c32c864d0caa182c2cb8fb90baa4a5c873827f003e00cc0028af917462e4c5cf90cf17222e5402d842f0516)))) (q (q (ReplayFast.packedGroup 6 0xde003800f0c620c3443780c50836219a003c007001a1f4c8ed820904023b143ee873b001e0b5c30c80371eba1f042de8046806f00343e991db020e003c73c8107001a1f4c3d487d5001e174c10489bd00b216f48a4869506e604447ae803700f9001e36b800680b33ff44d0404d808249d405e404784c6010425d89a0800f011c05c800d0fa6003c31891db0402091c18c9095053e0fbc17a80a3184e0c2c0038a5311ce38dc0414047801e02ec083800f0ba6011c16492150b2e469406c81e106364c32023c63102220bd468781e302363904685403781aa09e42d04033852e33a2007c033001a1f4c0078f9323b5003e05c800e806700cc109800e8067003c00687d30f52479c10080150549003e0198047000a190c00687d30ee6003c01b84f10f82276c70a8eb0806f011c00284f10802190c00687d3001e2b74278800d0fba1cec3e98ec50dc20134020890f03860b6c1048037067901363218ffc808f003c02a86e50ab605ec00a800d0fa61b843d48067040215cc32489c31e361b1a01bc0b50681003e1088067006612cc0078a5480670074083821100ce00343ed87a10fa63b1484f80d10126005400280e10199007600687d300371dcc7628d5309f6343a007c00f0036151c2a5851d03b2074c09c801d2252173c06f80691d4a0a5c43f8ccf0452182c3128088803b019c02982108037003c54881d3096631e409c8e6f0ea607640ed800d0fba1cec0df801b0422019c0268ea50b9e3cb4795401b861608d48ca8ccf061e0e8c19e805d1db20102007c01b020e04e40df800f05d61b5c114813500e63b3c1138d8b019e079467d80fd006612dc02e801d061605c403b87e680670aec7f3400f85de033c00d813902d608ec0ae8107037e007408f800f019200cc08a84688067159402a8418803b011c002859700ba0384065400f85de006c09c816b047605740b38107037e0c2c08f80f902023f9c65b83a502e2016400785850b1a080402a9225000a0c3c00687dd0e760cf413e8a4324ae0e0a00dc111020e00343ee873b0fa238e409c81bf0c62034c18586d71b16007401b8ced01f204041878cb7067a4d1c0b580790ada0154002801b1486495c99a8706803b034c00f802f0066038c0fb80550039038e36b87ab1b16038c069830b00ce174c67681ad19f63f0a071c0d3061608d2069c10708da034c28386bf000a038600687d30ee6427c068850918de27c2068c111001a1f4c3b98ec50c620342069c111020e00343ed87a10fa61dcc76281bf0c620334068c0bd089e354c94140cd8222033497482da819b126c2a040cb8222021c11b81cc8187030c12e9092818b173c345803e8187192412d927d0dc61b9c751873905b608b41a040298a8e15340148e4a81770c2c03240b58672322a055c81b0081012e2e985030095029e6698004814b0d3c61c409182660f6402e408d9dba1562045c20b054d00060008452811300044b8408580023f8a041c001055901fe00093a280fb00047be407b80023de203cc001047d01de000825480eb000473e4073800233ba035c0011c6101a6000875680cb000418b406380021372030c001073d017e00092ee80ab00049af405380021042028c00120d5012e0008e86809300040fe4045800240e201fc0010cc100f60008626807317346139377048e06dc64d8e5a806f0c2c6138ccf19d9008e00f80210ad9006628080048027129c02e4005800a004c00c8023097e26aa011c0370032082401180390136495487440398072165c02e40398046006478a83c9155500de01b8005002612fc00c85c513f100de00286890032001401d80230b862a3a011c005097e004e0098019000a02140898023123e0154138863f0b3216540f6894b00632ba42ae8186804f0df402e4019804e003408382710fa618fc0028ffd15524c042748018804f009c00687dd0e7600c41b88e7b040212ea018c107003600c40338201057e170c53e4031800a140c00cc001001a1f4c08382710c7e3b947fe8018804f00343e9810704e218fc0118ffd00810076185841680270074009832500ca49dc4cd401d802601742cc8001000a00742818e31004d00b60e1836714664d72013c013064a18fc4fc888715550076547930f00260c940118a35038618fc78585c30dd209cc00e818b061e0b944fc401da61e34645474013827e004c1d68023003a28d40668f151556070c88086d10291007600080050a6e07ec255810704e218fc75f92af0fa608040268ffd0d2e006671889e6802704fc08d8013000a1a141d68023003a01c400c85950942010455380551e2e067479b89e7007629f200ec13f0236004c0028685075a266c250837d00fa351c231803b0711006661e918b0102020c9558d01274e007406493b0802712c4002c03104e2008c0138019036600144a4811309ee082431f930905b616f42e28ec5129a0bdc4884005804e008c0d9800500321a0c00989a704120b6c3928ec50dce1cd419e8f43061e27cc8ca802d02f63c6a009c019006209c401b805d0072129c27b863f15d2259c2e8830b007a080400980dd0ef611e44cd403d80fa266a01cc209259a0e7201bc599000900c602a8004804f1c140024019804601040118005285e166402e83c912f100160118019145e001451a401980322b1c083809d04e24e1431f849f00ba) (ReplayFast.packedGroup 6 0xe019801d061e080400184330016003c32080090051000e0198021003a0c3c025800904020134001804f8b86032406281092009013631f861900d2041c39040039c0e026c2ae82010222002402680c500060102026ce070136157410081110ba23f5c3258e6b01fd012e00e8009040200cc187800b01aa003c01440399ca20312014c111005225040164033806600e401ac30b1d42005491c8e45047a05fc01a80a300ae108201cc033001616f41858015000a190c00e80210ba20a1404b811124260c12019c02106161744750803901d20cb401981b680730084185801511ce07e4182402586161744074803880430094123801d001616f400a80d3004100b6016809c807f002432080d100521a54728877519920102010c009048e002c320801d061e0cbc010402d9afa0102014c10906ce0312012c247003a0c3c00480d1065e002c2de864100431b0c087401d86161744344803b00fa03f40028021048e0072010c021004a1744185806b04fe48e446540258042174418586890076036c1998db50472091c005860b0baa108c415859701e50086196802500410076005864300390096185833326e63a84655402186161744344803b00fa03f400280ef004a002c00ec02104120134215801c804b1744185807d0d1200ec7f992390a310086007930880371a242e8809f00a5002600d804b001203cc00d85d1061a01ec164802115a20a0c0278215247208f2010c2c90d16174430585d5001208e44158fdf0015006e004830d05921a2c2e8801b01e600fc282860b0baa166c2f4846500163a04000401b8036002418682c90ba205c40108e450f3203a4663805e8037002400d90ff05921a2c2e880250142182c2cd85f50be6037c0e880c0804b1a2c18685d1007e1404164828310de3914305842105264d3200dc00900ba0c3434585d1000e130408c81b9007e046c61e8071003a11ec1be82011a8e21bc20e8388801300249f9800a802f03dc1c64009861a0b2434585d1002e182c2ea80091986006c07440098d160b2400b85d10c16002406d844906360c3434585d1261a065401f804b03c205ac0b383d9083a0e1c3cc400985921a2c2e8860b0b2e167487f8327261a00941558faf00123592012c597061a0b2434585d10c1643fc2ce832705fd005e725831b002d006e11c8116802f16742cb930d002e090c8d24017832a4c3434585d1059216742cb85d5061a005c06d8449007e00a46c781e1047205ac0b38f66802f4c3416485d1061a363c1218fae801b0824044400b8016005c0028015001d002e04980770016035400680f9016a005c002801b005a2a44003401b812601dc00580d5001a03e432580b50616006c1008017000a02a44f080dd00aa05ec0d240178162005c07280cd0016009426180d90152117c00680b501aa32c406b40e581ce002c0128017015202c400680b5039207bc003830b01ca026c676830f04be0cf2072c0170152002c01280b1001a02d40e48eb90b2e467a066c077001a02d400b80a9016213b400580d5018707240614017802e039c00b80770127082c00d40178616005c032800e802f0c2c1278537016213b400680b5001603543f18eab1c72117c012809300364f1469c86130086005c187831306220c040bd90630eb2304426780e506ed005e9e2861309da192c39382d1284a34e422f82191ca20d9c2078c4101e20a440e081c30a1a005c13d877f06ea0332003c0070215043e00384088213001c22a4107800e058a04dc0070135041600387f68207001c7d440ff800e3d6a07ec007261d03e60038f5881eb001c7a640f3800e17e2077c0071a8103b6003841281d7001c78a40e7800e4c1a071c007194503860038c9881b3001c92d40d5800e4942069c0070f3503460038120819f001c46a40cd800e12b2065c007147503260038a84818b001c51040bd800e2a5205dc007113902d60038a408163001c55e40a9800e2b6a049c00711d5022600389be810f001c4f74083800e27fa03cc007139101de0038a0680e7001c5054069800e2912033c007154501660038ade809b001c4cb4037800e25ba012c00715cd007600389a2801f001c7b2400d801a0c6c5bb8007001a002c573800f000a48240bd86d70216403c56d804b1eca009454e818a8037001c55e800b24a232d2007c0071eb22af4006830d0016494434585d1007e140454f8f6525d900360038abd0016281c92888868017001c005932d15b5002e29b80a8800f007400d800d0fa61ea4026820123ce001ca038a83001e17441859377212a01f4005401b801a1f4c00d8631006e00343e987a9009a08048f38295001e17440038041017a224400687dd0e022a0a026c00700cd00de00382a5040243c40064007801e18c42e9800d0fa61f443ed87731c721b543d0800700ba00dc185804d020e019400a8087000a11c405e80591f3e0b24345831b261a3ddc0df89a50f0e251a02cc04100b216f465d8abe80b3450499587c0809b003c274806b022100de0078037001a1f4c100940b06e6174c026826d04ce0a4c112860a809b001c3188ef0808f0c2c00a8247257e425201bc037000e003c31880470162013201cc5d3184e0a7c12381b700720fbc7b683eb0bda1132026c00700ba18c408382b3001a1f7439d87d30ee6003c550800508e20132023cc31001d)) (q (ReplayFast.packedGroup 6 0xd04880873480b3093c108800f0036004408d82b9009a081c68d84d1185d010e00d80110236044401a805900ca093c1f3804280cb093c10882051a0d01661278211022201945988d07018620ea021c24f04222cd450f401b801e000408984fb0029004602080110226004e27d800f00290046020801b02220044102800f0026009c8be40118012006c01a811b00820194008804280370104127801b09f6003c025806700f245f200dc205001e0b6c39287790082012c75880228023127401c8d148017009c045400980fe002400880690236044400d80150015002602c800880d3046c01a80691a1500be4238fe5083d00ae017802b007e01c4642402f990e387c02b8e228057322402f8e20803f00bc015801f103a092c2d940219bc6015c6ed400b8042002a041c02101190206010843e80071214001407fa20e000a03ec1ed000501ee124800280f300847d040778042077a03ac02116c901ce010867680df00843eb406b80421cb2034c02128a5019e010895e80cb0084a2a406380424d62030c2f30005016625a800280931a0c001404180420102023c0211245010e010897a807b00844be40398c76000a01bc021138d004e0258013013900d601081e2805b000c0168705022500ce25880028063140c0f4841f0fbe211c048402d805a26644d285c306fe031a016c021000626944c1813f0236070c01689b503c61274647402d800616644d280270096000c342858f0076277a014c63f00610006000811109e2008a012c30b0371006e001802110924002000c001013a000c25f80210006008c32180410236009401482090d86476c2e189db0e6a24e42cc830b11c2070c02681b90566006c61640298006264c2cc8595000e267a012c0030046190c5748685004a00ec4b240258046190c36185bb000600841048503023612c4342859903da01340cf808d08523fe46174023814e000a000c0030042000402081c90a6e00343418599134a194410481e30236251c683804d00dd00060108041039214dc00080230412008400182110d0619440f1811b1a0d008e01080010c7e010406189648003008401180010c7e010401c89a0804700840008041039214dc011863f0b7a1b0a011c00300421a0c2cc830b0ca2078c08d81b90046250a000c00306163a842e888250b3214dc012803d00524ddc123832d212a000465580352031009602392390049008e0268c2c804304dc001401d8b2a000a00ac027021900464248002801f1664001400b8082063419d4009a20a000a003c5c3001e4f9a002c2d305f1000e0068021001200740148023001616f406a8015003a00b434a87750fc61ed471c803700060c2c002809d232a004466480c70066026c05e8373010a00646814005801616f40028d83002a4a140204005801616f400a802d0c961ba43f18e39092e010c0209157093a001c002821701360e949d940058a0e14ec04c874302f60012021c00b007316f46c14037803a00dc016c02d00d500de02c80690046002c2de80d51b050076011800b0b7a0354185803702f60074032803900d2278402c4039803a0054011800b0b7a00dc0bd830b00ca03543f18eab008600e400e8003258608e400a8023001616f401b817b0616019415485dd0abe169c1ef80d50fc63aac12780bf1036143c33280cf1ca20d9c07883f301f5010e05580ca803b000c9618239006e05ec011800b0b7a035400a824f003a019c062864b0d2a0aa437487750bb6177405d8015019209bc0c5818f2612010c0e081c71d8500762de801c807301044f0809c806f000c8ca402380064dda010c021061202e4904880d05020c6c94082ed027604f49cc802900c201240114021802a041416d87231d461eb495c800b238a172408282db0e4a1de4373871d1d56003400a85c501c2021c0398079006e04341b9803908be3ac424b802107b649cc2638e8f0105008658984210106025c0104039803200e420f40238d161b5c40680b900460c741264061805a0c2403180610015018e01680630c8200542dd81052611005e2ae8017063d01761cb805c80e30ed402e406d8766017202fc3b700b9015e1dc805c80ab01b402e404f877e0172026c07100b9012e250805c807f0f0402e403d89861412002c4e7000900e61f88004806b1354002403383020012016c4ff000900a62328004804702e41bc402189ee49f200ec4ef13f9005e324875c802b038c00a80ea801f0dec02e400d801e4cbc2cd867d16860cbc00e800f12d20034198932f265a025400b863b1d0a02dc26c807e803b19f41fc400f92d20034997932d0cfa166404d800b020a003c3398cbf25720c3c07a80ed05f6040a007c00d0b3204144b4800b265e19f42ea880504720cbc5a183070f9e4204007401780ba166c31e8e5f05e6078c00b8081003e008c7db8172802f08440f883e71c21003644b800d006a3aa2006c075265a19f4282908100ea4cb4282852d0662309c18585d1265e0ccc00180df1956166400b805d003a0e24006401d87560db402a400f830638dc74f803c801b087c0994003803a0c3c0048033001e10cc0018645009d000e00e830f0012000c31f800d0099000e00e80090042003c703809b00060c2c2e8827f056600cc088830f00720444405802c801f0c2c2e88021000609fc1598033003a0c3c005800f007d) (q (ReplayFast.packedGroup 5 0x25aa003c049015a14742818cd114aa44a42e781d900c24d9406f8491011e21fc6198c72800b01040098003003a00f2001c0010006003c038400380b2044c00380030c92003c01391e30f5e1de4004861f08e9000e02c8113001a00b400780030c5e1574013804b08f21ddc3b887ad0f6638e42ba857f0b02083402e80af000a19a2004c02708ea00240574007801e012a001c0390af6175402c80070016000c00785c9002e084401480191ed2007c0158050803f084401c803f004100662ea857b000e002c00780030052084402c804b25d2006402780571a46167c6e940198016001c001800f00964ba42ea857b005208442e4801700920144a11860a8007003c005800700b200e42bd85d5000617247b48211003200a46ee4019807215ec2ea857d00563692001c00b000e000c2ea85c9002e00e4026857b003e00a401240038baa001c2e48017001600e42bd80290032000c2be802b18d100a62e48049008a182c03183aa8033015400585d5000e172400b80590072177c2f0862f003200a40218033006e15f40368dfd0b3e34c201bc2111bba37fc034806723d60504773833d03aa1e4a00cc05b000e17242ea801f0016084401c85df0bc215ec01b8ddd00ce0c4c0a186f323d600646ff4037807215ec2ea805f070a00ae00f8018805300e40154025992615f4634801980ca0a240f54017801e016402484d10c15002e2ea8007001e00e42bd937720f200cc2b44007801e001c2eb863f002e002c2eb80070aba0064035875d006d0066026819d10b6009c4f6400b8bae001c02c8047022600a448b40078016175c02c8049007218fc1278025000e011c089807d12a60adc49d803b0cca01d40299195003205ec60e403b806a01d46c88c4d067a013c15a8734800f15ec00580250bae012401c8007009a00ec87392c2800f18fc003402580b2009201dc03900de15f401d8c6880df002c02c80390af6175401d817d19264d049058c3c8077012c000400b8bae175418780430066002c01d405198aa15f462e400b801e00e4028806f006e002c020406f8aba0bec03789ec80a30164028894300e3009c42d406f804e0902028c04d00b20c2c0dc80590af6046c05280b3008a01cc1d5403b809200e431f800f000e005e00b896c800f016408985d100a213a400389a1132a009c0258d39007601ba004c64908de0f5416b400380060022034c07b00110196170800880c30544004405980c20022021c2dd001100e601c800880670b7c004401b806600d2008c043265a006c008824f0236003c1088059000200b4025863f09f6070c032806904b2095c93d4069806634a2032c4fb0386) (ReplayFast.packedGroup 2 0x1e01640018389000a046c00084fb004e005408980010386012c686801b1a8d000e00e80070072016408880030002009c08d80350102043468a804b0225001e0248003003a000401385cf0a0600e452a80ad00623fe4011851d09da00bc00380770106004408681010de2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35492 : (runProg 6 (evenMask 217) (s35492,get4 s35492 0) p35492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h50 h64 h78 h84 h90 h91 h93 h104 h106 h107 h114 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5297,Z864,Z864⟩,⟨Z1924,(R Z6610 u104 104),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7623 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4498,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1125,(R Z5712 u106 106),Z1125,Z1125⟩,⟨(R u107 Z2222 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z368 71),(R Z4761 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z5990 u28 28),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R u126 Z2382 126),(R Z7061 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩,⟨⟨(R u93 Z644 93),(R Z5125 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u50 Z1732 50),Z6314,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R Z2635 u52 52),Z7402,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4162 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z5606,Z940,Z940⟩,⟨(R Z1972 u104 104),Z6706,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),Z7778,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,Z4548,Z289,Z289⟩,⟨(R u71 Z1161 71),Z5749,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,(R Z6887 u10 10),Z2257,Z2257⟩,Z3337⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4833,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u93 Z1583 93),Z6074,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2434 107),(R Z7087 u10 10),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),(R (R Z5153 u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1793 107),Z6378,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2740,(R Z7491 u28 28),Z2740,Z2740⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4227,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),Z5648,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2016 71),Z6752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z316 7),Z4631,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5788 u106 106),Z1210,Z1210⟩,⟨(R Z2294 u106 106),Z6920,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3388⟩,⟨⟨Z551,(R Z4863 u106 106),Z551,Z551⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6138 u10 10),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),(R Z7145 u10 10),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3642⟩,⟨⟨(R u14 Z761 14),Z5235,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1836,(R Z6454 u28 28),Z1836,Z1836⟩,⟨(R u62 Z2781 62),(R Z7523 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4451,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),Z5680,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2091 57),Z6802,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z334,Z4702,Z334,Z334⟩,⟨(R u91 Z1375 91),Z5864,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2344 u125 125),Z6983,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3452⟩,⟨⟨Z586,(R Z5061 u84 84),Z586,Z586⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z7217 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨(R Z806 u78 78),Z5264,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1893,(R Z6538 u28 28),Z1893,Z1893⟩,⟨Z2843,Z7554,Z2843,Z2843⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4019,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u50 (R u26 Z879 26) 50),Z5309,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1937,Z6630,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7661,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4511,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5725,Z1129,Z1129⟩,⟨(R u107 Z2230 107),Z6852,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z415 65),(R Z4767 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6006,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2404,(R Z7070 u10 10),Z2404,Z2404⟩,Z3527⟩,⟨⟨(R (R u14 (R Z673 u10 10) 14) u30 30),(R Z5130 u84 84),(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R u14 (R Z673 u10 10) 14) u30 30)⟩,⟨(R (R Z1759 u106 106) u114 114),Z6334,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u116 Z2645 116),Z7419,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4174 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z961 91),(R Z5613 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1976 u104 104),(R Z6731 u10 10),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7808 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,(R Z4564 u106 106),Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5764 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R (R Z6891 u10 10) u28 28),Z2261,Z2261⟩,Z3353⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4838,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1589,Z6098,Z1589,Z1589⟩,⟨(R u107 Z2439 107),(R Z7091 u10 10),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3606⟩,⟨⟨(R u71 Z733 71),(R Z5167 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1808 107),Z6398,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2745,Z7503,Z2745,Z2745⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),Z5655,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2022 71),Z6767,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z320 71),Z4647,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z5828,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2318,Z6948,Z2318,Z2318⟩,Z3425⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4876,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1643,(R (R Z6150 u10 10) u104 104),Z1643,Z1643⟩,⟨Z2487,(R Z7149 u10 10),Z2487,Z2487⟩,Z3649⟩,⟨⟨(R u14 Z774 14),Z5245,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1848,(R Z6474 u104 104),Z1848,Z1848⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7527 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4463,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,Z5686,Z1104,Z1104⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6814,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z338 7),Z4708,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5883 u10 10),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2348,(R Z6993 u28 28),Z2348,Z2348⟩,Z3458⟩,⟨⟨Z590,(R Z5066 u84 84),Z590,Z590⟩,⟨(R u65 Z1698 65),Z6230,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z7233 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3691⟩,⟨⟨(R Z810 u78 78),(R Z5270 u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1899,(R Z6554 u28 28),Z1899,Z1899⟩,⟨(R u120 Z2852 120),(R Z7578 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4122 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5590,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1946,Z6650,Z1946,Z1946⟩,⟨(R u57 Z2940 57),(R Z7741 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4526,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5731,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6864 u104 104),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3318⟩,⟨⟨(R u65 Z428 65),Z4776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1562,Z6026,Z1562,Z1562⟩,⟨(R Z2423 u43 43),(R Z7076 u10 10),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3533⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R Z5137 u84 84),(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6354,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2658,Z7457,Z2658,Z2658⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4187 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z5627,Z976,Z976⟩,⟨(R u7 Z1986 7),(R Z6735 u10 10),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7834 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),(R Z4575 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5770 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2274 107),(R Z6895 u10 10),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3372⟩,⟨⟨(R u91 Z522 91),Z4844,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u93 Z1594 93),(R Z6111 u10 10),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2444 107),(R Z7103 u10 10),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3612⟩,⟨⟨(R u71 Z742 71),(R Z5174 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6414,Z1820,Z1820⟩,⟨(R Z2766 u125 125),Z7508,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5661,Z1077,Z1077⟩,⟨Z2041,(R Z6788 u104 104),Z2041,Z2041⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z325 71),Z4658,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5834,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2323,(R Z6954 u104 104),Z2323,Z2323⟩,Z3433⟩,⟨⟨Z578,Z4884,Z578,Z578⟩,⟨Z1654,Z6174,Z1654,Z1654⟩,⟨(R Z2502 u104 104),(R (R Z7163 u10 10) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3663⟩,⟨⟨Z790,Z5251,Z790,Z790⟩,⟨(R u116 Z1858 116),Z6498,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7536,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3858⟩⟩,⟨⟨⟨Z161,Z4472,Z161,Z161⟩,⟨Z1112,Z5692,Z1112,Z1112⟩,⟨(R Z2157 u58 58),(R Z6824 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4719,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1427 91),(R Z5958 u10 10),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7017 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3500⟩,⟨⟨Z594,(R Z5072 u84 84),Z594,Z594⟩,⟨(R u65 Z1704 65),Z6266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u50 Z2581 50) u52 52) u58 58),Z7274,(R (R (R u50 Z2581 50) u52 52) u58 58),(R (R (R u50 Z2581 50) u52 52) u58 58)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),(R Z5276 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,Z6574,Z1905,Z1905⟩,⟨(R u120 Z2856 120),(R Z7590 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5596,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1957,(R Z6674 u104 104),Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u14 Z265 14),Z4539,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u7 Z1146 7),Z5743,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z6880,Z2253,Z2253⟩,Z3325⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4782,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1579 u27 27) u29 29),Z6046,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2429,(R Z7082 u10 10),Z2429,Z2429⟩,Z3547⟩,⟨⟨(R u7 Z713 7),(R Z5147 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),Z6366,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7469 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5634,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6741 u10 10),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z310 7),(R Z4587 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1193,(R Z5781 u106 106),Z1193,Z1193⟩,⟨(R u107 Z2278 107),(R Z6900 u10 10),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3382⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4849 u106 106),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1614,(R Z6122 u10 10),Z1614,Z1614⟩,⟨Z2459,(R (R (R Z7132 u10 10) u28 28) u104 104),Z2459,Z2459⟩,Z3618⟩,⟨⟨(R u71 Z749 71),(R Z5186 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,(R Z6430 u104 104),Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z7516,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨Z87,Z4439,Z87,Z87⟩,⟨Z1089,(R Z5667 u106 106),Z1089,Z1089⟩,⟨(R Z2055 u56 56),(R Z6796 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z330 71),Z4667,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5846,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,Z3445⟩,⟨⟨Z582,Z4897,Z582,Z582⟩,⟨Z1659,(R Z6194 u28 28),Z1659,Z1659⟩,⟨(R Z2506 u104 104),Z7204,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3671⟩,⟨⟨Z802,Z5257,Z802,Z802⟩,⟨(R Z1866 u104 104),(R Z6514 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2838,Z7542,Z2838,Z2838⟩,Z3862⟩⟩,⟨⟨⟨Z166,Z4486,Z166,Z166⟩,⟨Z1116,Z5704,Z1116,Z1116⟩,⟨(R (R Z2162 u10 10) u58 58),Z6832,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z362 71),(R Z4756 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1476 93),Z5974,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u62 Z2365 62),(R Z7049 u10 10),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3506⟩,⟨⟨Z598,(R Z5119 u84 84),Z598,Z598⟩,⟨Z1723,Z6294,Z1723,Z1723⟩,⟨(R (R (R u50 Z2586 50) u52 52) u58 58),Z7335,(R (R (R u50 Z2586 50) u52 52) u58 58),(R (R (R u50 Z2586 50) u52 52) u58 58)⟩,Z3713⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1920,Z6590,Z1920,Z1920⟩,⟨(R u120 Z2860 120),(R Z7594 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u50 (R u26 Z873 26) 50),Z5305,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1925,Z6614,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7637,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4500,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1126,(R Z5713 u106 106),Z1126,Z1126⟩,⟨(R u107 Z2224 107),Z6848,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z386 u104 104),(R Z4763 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5994,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u126 Z2388 126),(R (R Z7063 u10 10) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R Z647 u78 78),(R Z5126 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1734,Z6318,Z1734,Z1734⟩,⟨(R u116 Z2640 116),Z7407,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u27 27),(R Z5609 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1973 u104 104),(R Z6713 u10 10),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R Z7787 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,Z4551,Z292,Z292⟩,⟨(R u71 Z1163 71),Z5752,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R Z6888 u10 10),Z2258,Z2258⟩,Z3341⟩,⟨⟨Z493,Z4834,Z493,Z493⟩,⟨(R u91 Z1585 91),Z6078,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2435,(R Z7088 u10 10),Z2435,Z2435⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R (R Z5155 u84 84) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1796 107),(R Z6382 u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2741,Z7494,Z2741,Z2741⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4233,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),Z5649,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z317 7),Z4635,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),Z5818,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,Z3390⟩,⟨⟨Z553,(R Z4864 u106 106),Z553,Z553⟩,⟨Z1637,(R Z6139 u10 10),Z1637,Z1637⟩,⟨(R Z2478 u64 64),(R Z7146 u10 10),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3644⟩,⟨⟨(R u14 Z770 14),Z5236,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1844 u52 52),Z6462,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 (R u50 Z2789 50) 62),(R Z7524 u28 28),(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4454,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),Z5682,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),Z6803,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3211⟩,⟨⟨(R u7 Z335 7),Z4703,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1384 91),Z5865,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2345 u125 125),Z6986,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3454⟩,⟨⟨Z587,(R Z5062 u84 84),Z587,Z587⟩,⟨(R u65 Z1692 65),(R Z6214 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z7223,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3679⟩,⟨⟨(R Z807 u78 78),Z5266,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1894,(R Z6542 u28 28),Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R Z7557 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4022,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u50 (R u26 Z882 26) 50),Z5312,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1939,(R Z6634 u104 104),Z1939,Z1939⟩,⟨(R u120 (R Z2928 u104 104) 120),Z7663,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4512,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5727,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2233 107),Z6856,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u65 Z418 65),Z4772,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6010 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2411,(R (R Z7072 u10 10) u28 28),Z2411,Z2411⟩,Z3528⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R Z5131 u84 84),(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R Z1760 u106 106),Z6338,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2646 116),Z7428,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4176 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5615 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6732 u10 10),Z1977,Z1977⟩,⟨(R u57 Z3019 57),(R Z7818 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4571 u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5766 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,(R Z6892 u10 10),Z2262,Z2262⟩,Z3355⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4839 u106 106),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6102 u10 10),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u107 Z2440 107),(R Z7092 u10 10),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3609⟩,⟨⟨(R u71 Z736 71),(R Z5170 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1814,Z6402,Z1814,Z1814⟩,⟨Z2757,Z7504,Z2757,Z2757⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4246,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),Z5656,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2023 71),(R Z6783 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),Z5830,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2319,Z6950,Z2319,Z2319⟩,Z3427⟩,⟨⟨Z573,Z4878,Z573,Z573⟩,⟨Z1644,(R Z6154 u10 10),Z1644,Z1644⟩,⟨Z2490,(R (R Z7153 u10 10) u104 104),Z2490,Z2490⟩,Z3651⟩,⟨⟨Z777,Z5247,Z777,Z777⟩,⟨(R u116 Z1852 116),Z6478,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2806 126),(R Z7528 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4466,Z141,Z141⟩,⟨Z1105,Z5688,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z339 7),Z4713,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z5899,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R u62 Z2351 62),(R Z6995 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3471⟩,⟨⟨Z591,(R Z5068 u84 84),Z591,Z591⟩,⟨(R u65 Z1700 65),Z6238,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z7235,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3692⟩,⟨⟨Z811,(R Z5272 u106 106),Z811,Z811⟩,⟨Z1900,(R Z6558 u28 28),Z1900,Z1900⟩,⟨(R u120 Z2853 120),Z7581,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4123 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5591,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1948,(R Z6654 u104 104),Z1948,Z1948⟩,⟨(R u57 Z2941 57),(R Z7742 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4527,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5734,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u107 Z2240 107) u123 123),Z6865,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3319⟩,⟨⟨(R u65 Z431 65),Z4777,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,(R Z6030 u10 10),Z1563,Z1563⟩,⟨(R Z2426 u43 43),(R (R Z7077 u10 10) u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3534⟩,⟨⟨Z705,(R (R Z5138 u84 84) u106 106),Z705,Z705⟩,⟨(R (R Z1764 u106 106) u114 114),Z6358,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2665 u123 123),Z7461,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4202,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z5628,Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z6736 u10 10),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7845 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4582 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5772 u106 106),Z1182,Z1182⟩,⟨(R u107 Z2275 107),(R (R Z6896 u10 10) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3373⟩,⟨⟨(R u107 Z523 107),Z4845,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u93 Z1595 93),(R Z6114 u10 10),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2446 107),(R Z7114 u10 10),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R Z2767 u125 125),(R Z7512 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4430 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5662,Z1079,Z1079⟩,⟨Z2052,Z6789,Z2052,Z2052⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z326 71),Z4659,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5837,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2325,Z6955,Z2325,Z2325⟩,Z3434⟩,⟨⟨Z579,Z4885,Z579,Z579⟩,⟨Z1655,Z6178,Z1655,Z1655⟩,⟨Z2503,(R (R Z7164 u10 10) u104 104),Z2503,Z2503⟩,Z3665⟩,⟨⟨Z791,Z5253,Z791,Z791⟩,⟨Z1859,Z6502,Z1859,Z1859⟩,⟨(R u126 Z2818 126),Z7539,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3859⟩⟩,⟨⟨⟨Z162,(R Z4473 u106 106),Z162,Z162⟩,⟨Z1113,Z5700,Z1113,Z1113⟩,⟨(R (R Z2159 u10 10) u58 58),Z6826,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4731,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1430 91),Z5962,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u62 Z2360 62),(R Z7038 u10 10),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3501⟩,⟨⟨Z595,(R Z5115 u84 84),Z595,Z595⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨(R (R (R u50 Z2582 50) u52 52) u58 58),Z7308,(R (R (R u50 Z2582 50) u52 52) u58 58),(R (R (R u50 Z2582 50) u52 52) u58 58)⟩,Z3708⟩,⟨⟨(R u65 Z840 65),Z5285,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,Z6578,Z1911,Z1911⟩,⟨(R u120 Z2857 120),(R Z7591 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4143 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5597,Z917,Z917⟩,⟨Z1959,(R Z6678 u104 104),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7769,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4540,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1148 7),Z5745,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z6884 u10 10),Z2254,Z2254⟩,Z3326⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4826,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6050,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2430,(R Z7084 u10 10),Z2430,Z2430⟩,Z3550⟩,⟨⟨(R u7 Z714 7),(R (R Z5149 u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z6367,Z1788,Z1788⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z7470,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4214 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u29 29),Z5636,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R (R Z6743 u10 10) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z312 7),Z4622,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1203,(R Z5782 u106 106),Z1203,Z1203⟩,⟨Z2285,Z6903,Z2285,Z2285⟩,Z3384⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4855,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6126 u10 10),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R (R Z7133 u10 10) u28 28),Z2461,Z2461⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R Z5188 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,Z6434,Z1829,Z1829⟩,⟨Z2772,(R Z7517 u104 104),Z2772,Z2772⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4442,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R Z5668 u106 106),Z1092,Z1092⟩,⟨(R Z2056 u56 56),Z6798,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z331 71),Z4670,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z5848,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,Z3446⟩,⟨⟨Z583,Z4899,Z583,Z583⟩,⟨(R u1 Z1663 1),Z6198,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7207,Z2507,Z2507⟩,Z3672⟩,⟨⟨Z803,(R Z5258 u106 106),Z803,Z803⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨Z2839,(R Z7547 u104 104),Z2839,Z2839⟩,Z3863⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4493,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1118,Z5707,Z1118,Z1118⟩,⟨(R u107 Z2217 107),Z6838,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z363 71),(R Z4757 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1481 93),Z5978,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7050 u10 10),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3509⟩,⟨⟨Z599,(R Z5120 u84 84),Z599,Z599⟩,⟨(R u50 Z1724 50),Z6298,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2613,Z7336,Z2613,Z2613⟩,Z3715⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,Z6598,Z1921,Z1921⟩,⟨Z2862,(R Z7596 u28 28),Z2862,Z2862⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z875 26),Z5306,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1928,Z6618,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7638 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z194,Z4505,Z194,Z194⟩,⟨Z1127,(R Z5715 u106 106),Z1127,Z1127⟩,⟨(R u107 Z2226 107),Z6849,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3302 126)⟩,⟨⟨Z387,(R Z4764 u84 84),Z387,Z387⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z5998,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7064 u10 10),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3524⟩,⟨⟨(R u14 Z654 14),(R Z5127 u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1739,Z6322,Z1739,Z1739⟩,⟨(R u116 Z2642 116),Z7408,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4171 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u27 27),(R Z5610 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1974 u104 104),Z6717,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),(R Z7798 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4559 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5761 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z6889 u10 10),Z2259,Z2259⟩,Z3351⟩,⟨⟨(R Z514 u27 27),Z4836,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1586 91),(R Z6082 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2437,(R Z7089 u10 10),Z2437,Z2437⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R (R Z5156 u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),Z6386,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2743,Z7497,Z2743,Z2743⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4234,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),Z5652,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),(R Z6759 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z318 71),Z4636,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),Z5819,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,Z6946,Z2310,Z2310⟩,Z3422⟩,⟨⟨Z555,(R Z4866 u106 106),Z555,Z555⟩,⟨Z1638,(R Z6142 u10 10),Z1638,Z1638⟩,⟨(R Z2480 u64 64),(R (R Z7147 u10 10) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3645⟩,⟨⟨(R u14 Z771 14),(R Z5237 u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1846,Z6466,Z1846,Z1846⟩,⟨(R u62 (R u50 Z2790 50) 62),(R Z7525 u28 28),(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4455,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),Z5683,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3231⟩,⟨⟨(R u7 Z336 7),Z4704,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5868,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2346 u125 125),(R Z6987 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3455⟩,⟨⟨Z588,(R (R Z5063 u84 84) u106 106),Z588,Z588⟩,⟨(R u65 Z1694 65),Z6218,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z7227,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3689⟩,⟨⟨(R Z808 u78 78),Z5267,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1897,(R Z6546 u28 28),Z1897,Z1897⟩,⟨(R Z2849 u56 56),(R Z7558 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4031,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u50 (R u26 Z884 26) 50),Z5587,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1940,Z6638,Z1940,Z1940⟩,⟨(R u57 Z2938 57),(R Z7673 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4515 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5728,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z6858 u104 104),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z422 65),Z4773,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z6014,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,(R Z7074 u10 10),Z2415,Z2415⟩,Z3530⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5134 u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1761 u114 114),Z6346,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u116 Z2649 116),(R Z7445 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4182 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5616 u106 106),Z971,Z971⟩,⟨(R u7 Z1981 7),(R Z6733 u10 10),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7820,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4572 u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5767 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2267 u43 43),(R Z6893 u10 10),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3357⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4841,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6106 u10 10),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2441,(R Z7094 u10 10),Z2441,Z2441⟩,Z3610⟩,⟨⟨(R u71 Z739 71),(R Z5171 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨Z2758,Z7506,Z2758,Z2758⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,Z5658,Z1072,Z1072⟩,⟨(R Z2024 u104 104),Z6784,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z322 71),Z4655,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),Z5831,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2320,Z6952,Z2320,Z2320⟩,Z3428⟩,⟨⟨Z574,Z4879,Z574,Z574⟩,⟨Z1649,(R Z6158 u10 10),Z1649,Z1649⟩,⟨Z2493,(R (R Z7158 u10 10) u104 104),Z2493,Z2493⟩,Z3653⟩,⟨⟨Z778,(R Z5248 u106 106),Z778,Z778⟩,⟨Z1853,Z6490,Z1853,Z1853⟩,⟨(R u126 Z2807 126),(R Z7530 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩⟩,⟨⟨⟨Z159,Z4467,Z159,Z159⟩,⟨Z1108,Z5689,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4715,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5923,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u62 Z2354 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨Z592,(R Z5069 u84 84),Z592,Z592⟩,⟨(R u65 Z1701 65),(R Z6254 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u114 114),Z7239,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3694⟩,⟨⟨(R u1 Z814 1),(R Z5273 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z6566 u28 28),Z1902,Z1902⟩,⟨(R u120 Z2854 120),(R Z7588 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4124 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5593,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1949,Z6658,Z1949,Z1949⟩,⟨(R u57 Z2942 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4534,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5736,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6874 u104 104),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3321⟩,⟨⟨(R Z436 u89 89),Z4779,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6034,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2427 u43 43),(R Z7078 u10 10),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R Z5144 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z6362 u28 28),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7463 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4203,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5630,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R (R Z6738 u10 10) u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4583 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1183,(R Z5773 u106 106),Z1183,Z1183⟩,⟨(R u107 Z2276 107),(R Z6897 u10 10),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3375⟩,⟨⟨(R u91 Z525 91),Z4847,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1598 91),(R Z6115 u10 10),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2451,(R Z7124 u10 10),Z2451,Z2451⟩,Z3615⟩,⟨⟨(R u71 Z746 71),(R Z5177 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6422,Z1823,Z1823⟩,⟨(R Z2769 u125 125),Z7513,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4431 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5664 u106 106),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z6793,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z327 71),Z4665,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5843,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,Z6956,Z2330,Z2330⟩,Z3437⟩,⟨⟨Z580,Z4887,Z580,Z580⟩,⟨Z1656,Z6182,Z1656,Z1656⟩,⟨(R Z2504 u104 104),(R Z7167 u10 10),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3668⟩,⟨⟨Z794,Z5254,Z794,Z794⟩,⟨(R u116 Z1860 116),Z6506,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,Z7540,Z2825,Z2825⟩,Z3860⟩⟩,⟨⟨⟨Z163,(R Z4475 u106 106),Z163,Z163⟩,⟨Z1114,Z5701,Z1114,Z1114⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z6829 u28 28),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4751 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5966,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R (R Z7043 u10 10) u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3503⟩,⟨⟨Z596,(R Z5116 u84 84),Z596,Z596⟩,⟨Z1714,(R Z6274 u104 104),Z1714,Z1714⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),(R Z7322 u28 28),(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,Z3710⟩,⟨⟨(R u65 Z843 65),Z5287,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R Z6582 u104 104),Z1914,Z1914⟩,⟨(R u120 Z2858 120),(R (R Z7592 u28 28) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4146 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5598 u106 106),Z924,Z924⟩,⟨Z1968,(R Z6686 u104 104),Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z7772,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,Z4545,Z270,Z270⟩,⟨(R u7 Z1149 7),Z5746,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R Z6885 u10 10),Z2255,Z2255⟩,Z3328⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4828 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u93 Z1581 93),(R Z6062 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2432 107),(R (R Z7085 u10 10) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3563⟩,⟨⟨(R u7 Z716 7),(R (R Z5150 u84 84) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z6370,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2719,Z7475,Z2719,Z2719⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4215 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5637,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z6744 u10 10),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u123 123)⟩,⟨⟨(R u7 Z314 7),Z4623,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),(R Z5784 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2286,Z6906,Z2286,Z2286⟩,Z3385⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4857,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6130 u10 10) u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R Z7134 u10 10) u28 28),Z2463,Z2463⟩,Z3620⟩,⟨⟨Z754,(R Z5189 u84 84),Z754,Z754⟩,⟨Z1831,Z6438,Z1831,Z1831⟩,⟨(R u62 (R u50 Z2777 50) 62),Z7518,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R Z5670 u106 106),Z1095,Z1095⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z332 71),Z4671,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1372 91),Z5849,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2339,Z6976,Z2339,Z2339⟩,Z3449⟩,⟨⟨Z584,Z4903,Z584,Z584⟩,⟨(R u1 Z1666 1),Z6202,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7209,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3674⟩,⟨⟨Z804,Z5261,Z804,Z804⟩,⟨Z1879,Z6522,Z1879,Z1879⟩,⟨Z2840,Z7548,Z2840,Z2840⟩,Z3864⟩⟩,⟨⟨⟨Z189,Z4494,Z189,Z189⟩,⟨Z1123,(R Z5709 u106 106),Z1123,Z1123⟩,⟨(R u107 Z2219 107),(R Z6840 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z4758 u84 84) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1487 93),Z5982,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7054 u10 10),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3512⟩,⟨⟨(R Z625 u29 29),(R Z5122 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u50 Z1726 50),Z6302,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2632,Z7337,Z2632,Z2632⟩,Z3725⟩,⟨⟨(R u65 Z856 65),Z5294,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1922,Z6602,Z1922,Z1922⟩,⟨Z2863,Z7608,Z2863,Z2863⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4011 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z877 50),Z5308,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1931,Z6626,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7639,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4506,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5716 u106 106),Z1128,Z1128⟩,⟨(R u107 Z2228 107),(R Z6851 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),(R Z4766 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6002,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2401,(R Z7068 u10 10),Z2401,Z2401⟩,Z3525⟩,⟨⟨(R u14 Z667 14),(R (R Z5128 u84 84) u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1751,(R Z6330 u104 104),Z1751,Z1751⟩,⟨(R u116 Z2643 116),(R Z7413 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4172 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z958 91),(R Z5612 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1975,Z6720,Z1975,Z1975⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),Z7799,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4562 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5763 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z6890 u10 10),Z2260,Z2260⟩,Z3352⟩,⟨⟨(R Z515 u43 43),Z4837,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1588,Z6090,Z1588,Z1588⟩,⟨(R u107 Z2438 107),(R (R Z7090 u10 10) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3570⟩,⟨⟨(R u7 Z725 7),(R Z5165 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z6390,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2744,Z7501,Z2744,Z2744⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1058 93),(R Z5653 u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2021 71),Z6761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z319 71),Z4643,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z5821,Z1222,Z1222⟩,⟨Z2316,Z6947,Z2316,Z2316⟩,Z3424⟩,⟨⟨Z564,(R Z4867 u106 106),Z564,Z564⟩,⟨Z1640,(R Z6146 u10 10),Z1640,Z1640⟩,⟨Z2484,(R Z7148 u10 10),Z2484,Z2484⟩,Z3647⟩,⟨⟨(R u14 Z772 14),Z5243,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u116 Z1847 116),Z6470,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2792 62),(R (R Z7526 u28 28) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4462,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5685,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6811,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z337 7),Z4707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5871,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R Z2347 u125 125),Z6988,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩,⟨⟨Z589,(R Z5065 u84 84),Z589,Z589⟩,⟨(R u65 Z1695 65),Z6222,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z7229,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3690⟩,⟨⟨Z809,(R Z5269 u106 106),Z809,Z809⟩,⟨Z1898,(R (R Z6550 u28 28) u104 104),Z1898,Z1898⟩,⟨(R Z2850 u56 56),(R Z7568 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4047,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5588 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1945,Z6642,Z1945,Z1945⟩,⟨(R u57 Z2939 57),Z7675,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4523,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5730,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u107 Z2238 107) u123 123),Z6859,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3317⟩,⟨⟨(R u65 Z424 65),(R Z4774 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨Z2417,(R Z7075 u10 10),Z2417,Z2417⟩,Z3531⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),(R Z5136 u84 84),(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6350,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2655,(R Z7449 u28 28),Z2655,Z2655⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4186 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z5625,Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z6734 u10 10),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z7823 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4574 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5769 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2273 107),(R Z6894 u10 10),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3359⟩,⟨⟨Z520,Z4842,Z520,Z520⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z6110 u10 10),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2443,(R (R Z7097 u10 10) u28 28),Z2443,Z2443⟩,Z3611⟩,⟨⟨(R u71 Z740 71),(R Z5173 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨Z2761,(R Z7507 u104 104),Z2761,Z2761⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5659,Z1076,Z1076⟩,⟨Z2031,Z6786,Z2031,Z2031⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z324 71),Z4656,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5833,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2321,Z6953,Z2321,Z2321⟩,Z3430⟩,⟨⟨Z575,Z4881,Z575,Z575⟩,⟨Z1650,(R Z6166 u10 10),Z1650,Z1650⟩,⟨(R Z2501 u104 104),(R Z7159 u10 10),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3661⟩,⟨⟨Z783,Z5250,Z783,Z783⟩,⟨(R u116 Z1854 116),(R Z6494 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7534 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3854⟩⟩,⟨⟨⟨Z160,Z4469,Z160,Z160⟩,⟨Z1110,Z5691,Z1110,Z1110⟩,⟨Z2141,Z6823,Z2141,Z2141⟩,Z3257⟩,⟨⟨(R u7 Z341 7),Z4718,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1426 91),Z5954,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u62 Z2356 62),Z7012,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3498⟩,⟨⟨Z593,(R Z5071 u84 84),Z593,Z593⟩,⟨(R u65 Z1703 65),Z6262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u50 Z2579 50),(R Z7243 u104 104),(R u50 Z2579 50),(R u50 Z2579 50)⟩,Z3696⟩,⟨⟨(R u1 Z817 1),(R Z5275 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z6570,Z1903,Z1903⟩,⟨(R u120 Z2855 120),(R Z7589 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4139 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5594,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1955,Z6670,Z1955,Z1955⟩,⟨(R u57 Z2943 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5737,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,Z3322⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4780,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1577 u29 29),Z6042,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2428 107),(R Z7079 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3546⟩,⟨⟨(R u7 Z710 7),(R Z5146 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1768,(R Z6363 u28 28),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7464,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4207,Z35,Z35⟩,⟨(R (R Z996 u28 28) u52 52),Z5633,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6740 u10 10),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4586 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,(R Z5779 u106 106),Z1187,Z1187⟩,⟨(R u107 Z2277 107),(R Z6898 u10 10),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3380⟩,⟨⟨(R u107 Z526 107),Z4848,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1606,(R Z6118 u10 10),Z1606,Z1606⟩,⟨Z2454,(R (R Z7129 u10 10) u28 28),Z2454,Z2454⟩,Z3616⟩,⟨⟨(R u71 Z748 71),(R Z5185 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,⟨(R Z2770 u125 125),Z7515,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4432 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5665 u106 106),Z1088,Z1088⟩,⟨(R Z2054 u56 56),Z6795,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z329 71),Z4666,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5845,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6958,Z2332,Z2332⟩,Z3443⟩,⟨⟨Z581,Z4888,Z581,Z581⟩,⟨Z1658,Z6190,Z1658,Z1658⟩,⟨(R Z2505 u104 104),Z7176,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3670⟩,⟨⟨Z801,Z5256,Z801,Z801⟩,⟨(R u116 Z1864 116),Z6510,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2836,(R Z7541 u104 104),Z2836,Z2836⟩,Z3861⟩⟩,⟨⟨⟨Z164,Z4485,Z164,Z164⟩,⟨Z1115,Z5703,Z1115,Z1115⟩,⟨(R (R Z2161 u10 10) u58 58),Z6830,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z361 71),(R Z4755 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1475 93),Z5970,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7046 u10 10),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3505⟩,⟨⟨Z597,(R (R Z5117 u84 84) u106 106),Z597,Z597⟩,⟨(R u50 Z1718 50),Z6278,(R u50 Z1718 50),(R u50 Z1718 50)⟩,⟨(R (R u50 Z2585 50) u58 58),Z7332,(R (R u50 Z2585 50) u58 58),(R (R u50 Z2585 50) u58 58)⟩,Z3712⟩,⟨⟨(R u65 Z847 65),Z5288,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1919,Z6586,Z1919,Z1919⟩,⟨(R u120 Z2859 120),(R Z7593 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4151 u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u27 27),Z5604,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1971 u104 104),Z6690,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R Z7777 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z286,Z4547,Z286,Z286⟩,⟨(R u71 Z1158 71),Z5748,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R Z6886 u10 10),Z2256,Z2256⟩,Z3333⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4830,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u93 Z1582 93),Z6070,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2433 107),(R Z7086 u10 10),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R (R Z5152 u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),Z6374,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z7479 u104 104),Z2735,Z2735⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4226,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1047 u29 29),Z5645,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1997 7),(R Z6747 u10 10),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z315 7),Z4624,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R Z5785 u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2287,Z6918,Z2287,Z2287⟩,Z3386⟩,⟨⟨Z546,(R Z4861 u106 106),Z546,Z546⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6134 u10 10),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2472,(R Z7141 u10 10),Z2472,Z2472⟩,Z3633⟩,⟨⟨Z758,(R Z5192 u84 84),Z758,Z758⟩,⟨Z1833,Z6446,Z1833,Z1833⟩,⟨(R u62 Z2780 62),(R Z7522 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5671 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6801 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z333 71),Z4695,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1373 91),Z5852,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2342 u125 125),Z6978,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3451⟩,⟨⟨Z585,(R Z5060 u84 84),Z585,Z585⟩,⟨(R u1 Z1672 1),Z6206,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7212,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3675⟩,⟨⟨(R Z805 u78 78),Z5263,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1885,(R Z6534 u28 28),Z1885,Z1885⟩,⟨Z2842,Z7549,Z2842,Z2842⟩,Z3866⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4495,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,(R Z5710 u106 106),Z1124,Z1124⟩,⟨(R u107 Z2220 107),(R Z6841 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z366 71),(R Z4760 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5986,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R u126 Z2377 126),(R Z7060 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R u93 Z641 93),(R Z5123 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u50 Z1729 50),(R Z6310 u28 28),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2634 u52 52),(R Z7338 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3727⟩,⟨⟨(R Z859 u89 89),Z5296,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1923,Z6606,Z1923,Z1923⟩,⟨Z2877,Z7614,Z2877,Z2877⟩,(R Z3979 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35492 ok35492)
