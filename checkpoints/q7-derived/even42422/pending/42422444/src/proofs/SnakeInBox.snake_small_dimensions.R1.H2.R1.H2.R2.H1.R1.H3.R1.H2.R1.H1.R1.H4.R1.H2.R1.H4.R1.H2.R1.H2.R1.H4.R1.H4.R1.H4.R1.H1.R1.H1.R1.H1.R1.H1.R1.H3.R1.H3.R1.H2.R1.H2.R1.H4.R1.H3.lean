import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s40596 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3457387) (lf 882802289357127728) (lf 548871)) (node (lf 11068532859376786243596) (lf 15034122336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1663051) (lf 8634103167064992415834) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 6051207670890045292552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 8265123224305089069100) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 134699570298892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 8560081958509419560968) (lf 2023607) (lf 2023607))) (node (node (lf 270363) (lf 900825483422728203) (lf 270363) (lf 270363)) (node (lf 69823216672799) (lf 8633941019886220738618) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765))) (node (node (lf 827429) (lf 1144037459110920203) (lf 827429) (lf 827429)) (node (lf 1459221259681833026) (lf 981901280421822536) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1099005867797004484) (lf 134703463465030) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277119) (lf 7305793446681575456800) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1044943977549987910) (lf 1335443)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 14832722117) (lf 134704670924888) (lf 14832722117) (lf 14832722117)) (node (lf 140203773485231) (lf 6272586614173472079880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600842271574581133446) (lf 900814488306286603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 837769592020877366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1130511268676403222) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 7453367386077380771848) (lf 1007723) (lf 1007723))) (node (node (lf 4228112407) (lf 1144024264971190283) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 1144030866067931194) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612319) (lf 1103500666968145956) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162395) (lf 1044917583902015510) (lf 3162395) (lf 3162395))) (node (node (lf 819750800901554310) (lf 109962706092076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 9371927884122838220872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15235342503) (lf 1130525565012131902) (lf 15235342503) (lf 15235342503)) (node (lf 3342661) (lf 855785095276511268) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3441023) (lf 8560199085085080240196) (lf 1237127)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 13651140118577370775602) (lf 7453205256490795139080) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456905) (lf 864791188308672523) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909018) (lf 954873084379725878) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867454554312) (lf 138001058578458) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 137455329837244) (lf 999873890375827464) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 53330676293649) (lf 136353669906439) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421881) (lf 8043681241621995257920) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944727638820388896) (lf 134701315129382) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408169) (lf 7305703371390492999706) (lf 3408169) (lf 3408169))) (node (node (lf 58827026571307) (lf 125356540198966) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933703852103) (lf 1026940576035799130) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908965) (lf 1103500669249847366) (lf 1908965) (lf 1908965)) (node (lf 3293521) (lf 8781650068370359042084) (lf 3293521) (lf 3293521)))) (node (node (node (lf 352267) (lf 13422362631) (lf 1044946171204337738) (lf 352267)) (node (lf 12953460881) (lf 9371810775139363586092) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 1103512759717183496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 828753600028393480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86871553228934) (lf 102263910219834) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559227) (lf 9150566945342316298294) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 134702523744288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7010483400919983849484) (lf 3195139) (lf 3195139))) (node (node (lf 6644097059) (lf 1008926172627337306) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 1116998268757917760) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 138000118448170) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 8191093047033168429088) (lf 3391797) (lf 3391797))) (node (node (lf 8633859947400709554314) (lf 119859653066816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485861384) (lf 1053962166686400598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288176133265261609002) (lf 1103503968992739416) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3318163) (lf 8560181054193896308774) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 891817192172601406) (lf 1106053)) (node (lf 103915460059301) (lf 17047388286) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175328513094792527882) (lf 9371999951612480929882) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1648386740299874350) (lf 828744803935240200) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302673) (lf 15704342539) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 8412724198492798189612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269854716100) (lf 1130534357749841932) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 206716307161176) (lf 909828288926007304) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 761883) (lf 981890277923356683) (lf 761883) (lf 761883)) (node (lf 96114251522628260181950494) (lf 900822185827434554) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701855) (lf 134702523777060) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 720658409120333846) (lf 3326221) (lf 3326221))) (node (node (lf 94569074278532) (lf 1117018061242564708) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295802051) (lf 1117009269243183176) (lf 14295802051) (lf 14295802051)) (node (lf 1099005867796758692) (lf 16845832272) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375425) (lf 999887084515360800) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 999917876880851032) (lf 9463472261)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (node (lf 14765605060) (lf 1130485978969063432) (lf 14765605060) (lf 14765605060)) (node (lf 1949872) (lf 7305604282303086018568) (lf 1949872) (lf 1949872))) (node (node (lf 3288473613) (lf 94563771711499) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 8633913996089433210934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 134700241387542) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056427) (lf 8560172030501967134728) (lf 2056427) (lf 2056427))) (node (node (lf 10805829783) (lf 14228217942) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 1053944574500323386) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9371954918371161129118) (lf 1130531060825522212) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391773) (lf 828750302701420570) (lf 3391773) (lf 3391773))) (node (node (lf 3288653833) (lf 123156845821996) (lf 3288653833) (lf 3288653833)) (node (lf 98530627489893313900199942) (lf 9371954905720602493000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577519783) (lf 1130512371275055172) (lf 16577519783) (lf 16577519783)) (node (lf 3260743) (lf 1044936279626416164) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899086345) (lf 102263909990407) (lf 8191327254005001420868) (lf 4899086345)) (node (lf 16040583343) (lf 7379535393577343860780) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1130507969201946632) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 8560009900915381501960) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 100064886964278) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 981901279213862966) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 1130512368456482842) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529086) (lf 8781623031379431981064) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105563922088080) (lf 139652204912766) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691323553) (lf 9150485886046581620800) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961569) (lf 1130531060959739942) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244331) (lf 999900282681540634) (lf 3244331) (lf 3244331))) (node (node (lf 90067113590792198824411146) (lf 109963645616186) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 1026943874570682464) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908937) (lf 1103512763877933126) (lf 1908937) (lf 1908937)) (node (lf 3408215) (lf 855785095410728998) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1400971) (lf 1736839) (lf 8560289168072744091736) (lf 1400971)) (node (lf 483379) (lf 8633977040986658373676) (lf 483379) (lf 483379)) (node (lf 5839151171) (lf 1130491476795719692) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 7969741112153366380552) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130512368859136032) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 1053962166686400523) (lf 15235063971) (lf 15235063971)) (node (lf 97322144410151951708749891) (lf 8634058116775067467840) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442819) (lf 134702523875376) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 7305658338692754096160) (lf 3522869) (lf 3522869))) (node (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 1117015860944044118) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962059) (lf 5682227753418909384712) (lf 131407411962059) (lf 131407411962059)) (node (lf 3440993) (lf 8560289140584953397286) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 999903583229689918) (lf 1597573)) (node (lf 97318390243469) (lf 15704342614) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 9371972933313251541088) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 7453160220494521352200) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433739) (lf 16644137080) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470487) (lf 1103473178237517846) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775325369) (lf 1044936277747367944) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 1053947873035026443) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 8633977048683239768122) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424664121374) (lf 1130507971080994852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687))) (node (node (lf 1026915284114751620) (lf 1117021358502264843) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 1026930672914841672) (lf 15369576645) (lf 15369576645)) (node (lf 16577847529) (lf 138003608961118) (lf 16577847529) (lf 16577847529)) (node (lf 3506497) (lf 6494001601647080685604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7969876249829001691198) (lf 13221601413)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (node (lf 120959836651660) (lf 1103472077786349576) (lf 120959836651660) (lf 120959836651660)) (node (lf 974947) (lf 8191047997842755108872) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1026915279751708683) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 954868686333149238) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 1130531059885998102) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007709) (lf 8191246156226359771144) (lf 1007709) (lf 1007709))) (node (node (lf 12819095707) (lf 123159530496096) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 8634058113476532584506) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 8560009910810986151962) (lf 3178785) (lf 3178785))) (node (node (lf 7046832165) (lf 139649520484396) (lf 7046832165) (lf 7046832165)) (node (lf 13490512067) (lf 9371999941716876279880) (lf 13490512067) (lf 13490512067)) (node (lf 1108013066850189478) (lf 1103500669115629636) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3195211) (lf 882795692287361060) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900799099506311300) (lf 12214919222) (lf 972886377069412422) (lf 900799099506311300)) (node (lf 4362477613) (lf 8633913990591875072044) (lf 4362477613) (lf 4362477613)) (node (lf 14966972615) (lf 1130514566271811592) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 828752500516749320) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1026920779927552054) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1117009268035223606) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 1103509462390210586) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310257855) (lf 6051225687487578062860) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1008911880453079184) (lf 125353386082390) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115288670369) (lf 1008922877649223744) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958062240) (lf 134702523826218) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375405) (lf 8560181047596826542106) (lf 3375405) (lf 3375405))) (node (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 1053967671358210148) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1130531063375659082) (lf 1925227) (lf 1925227)) (node (lf 3227993) (lf 101166210482214) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1206988890464952330) (lf 704523) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12282388627) (lf 981901278542774316) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1130496974353940492) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 828755799051681800) (lf 8523800663) (lf 8523800663))) (node (node (lf 120407194820755) (lf 1053944574500093959) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956079) (lf 9371999931821271629878) (lf 69823350956079) (lf 69823350956079)) (node (lf 761947) (lf 1103500666699710496) (lf 761947) (lf 761947)) (node (lf 3449251) (lf 7453232280287582666764) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 1144034160575987723) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 8634085138372831739968) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971941) (lf 134701986218032) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522871) (lf 828759099197227040) (lf 3522871) (lf 3522871))) (node (node (lf 59926403964965) (lf 119860189937736) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 1144039658134208598) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498763946) (lf 7010393326728413020168) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3375461) (lf 8560199070791429079082) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 999906881764573252) (lf 1597575)) (node (lf 792728653582860428) (lf 125358956118106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772377291) (lf 9150639028225121796196) (lf 15772377291) (lf 15772377291)) (node (lf 17114718415) (lf 8559964864919107715080) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695879) (lf 837764092583575559) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 9372062976718496792620) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 134702523662358) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521802424) (lf 7453340364479616499720) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375612447) (lf 116561655423048) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117023) (lf 981901279482298426) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195679) (lf 1130512369127571492) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927))) (node (node (lf 3691372583) (lf 1144050653854679160) (lf 3691372583) (lf 3691372583)) (node (lf 15369674949) (lf 8265123239698251857992) (lf 15369674949) (lf 15369674949)) (node (lf 16577798311) (lf 1130511271360757822) (lf 16577798311) (lf 16577798311)) (node (lf 3178821) (lf 8191102056431446442020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3539325) (lf 7969885260326791331908) (lf 188423)) (node (lf 11879702695) (lf 7379517379178834346028) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 1130494775062216712) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 6493974564656153624584) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 8412580088802280210486) (lf 1531963) (lf 1531963)) (node (lf 123159866671304) (lf 1130494776270176282) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056381) (lf 7969903241739952013320) (lf 2056381) (lf 2056381))) (node (node (lf 14966841503) (lf 125358553784420) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 9371999934020294885434) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1103489671985922086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 7453232287984164061210) (lf 3227943) (lf 3227943))) (node (node (lf 1333122666856742920) (lf 14228570166) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 44535120453701) (lf 128657088397398) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 1130534361507938372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 972867685371740196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109960827576452) (lf 12482723851) (lf 8560262136579375169606) (lf 109960827576452)) (node (lf 12953460911) (lf 8043645201829859950636) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 1130522262853320712) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 8191093033839028895752) (lf 2056371) (lf 2056371))) (node (node (lf 1252047979033059334) (lf 864793387331960843) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 9224227824150620029082) (lf 1144014369366655030) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350171) (lf 1130493677161185312) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148555360443547838) (lf 7305604284502109274124) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2885984291) (lf 136348502523990) (lf 2885984291) (lf 2885984291)) (node (lf 869299194036617376) (lf 1144030866470584384) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806339) (lf 1103490771766001706) (lf 6778806339) (lf 6778806339)) (node (lf 3506477) (lf 6493992592248802672672) (lf 3506477) (lf 3506477))) (node (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333810761) (lf 1144042962440667242) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076801099) (lf 138003608223824) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440987) (lf 1071957877524906022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 774698310208405636) (lf 14630871130) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 20669939748) (lf 1117009267364134956) (lf 20669939748) (lf 20669939748)) (node (lf 981901281160872082) (lf 1130507969470382092) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2040055) (lf 7010555456314998652936) (lf 2040055) (lf 2040055))) (node (node (lf 981871590588432522) (lf 1116994971498381370) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705591) (lf 864793388808405050) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810651) (lf 1103509462792863776) (lf 1810651) (lf 1810651)) (node (lf 3211529) (lf 972878683977744396) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1053965465221333003) (lf 303139) (lf 303139)) (node (lf 14161633475) (lf 9371972915721065496640) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1130534360165761072) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473723) (lf 972878685319921696) (lf 3473723) (lf 3473723))) (node (node (lf 59926403915789) (lf 136352864600136) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 8412724223781565628506) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742765) (lf 8190984947447971807240) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 101166881570864) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548875) (lf 3539307) (lf 891809488611885104) (lf 548875)) (node (lf 97318390292645) (lf 15302557796) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 9150612001129799385178) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324271) (lf 6124994647185017716744) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161703) (lf 8412697176895033917484) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716114) (lf 137998105182220) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 2214813709) (lf 116561118552128) (lf 2214813709) (lf 2214813709)) (node (lf 96111964126363120197550110) (lf 9150449853951027707962) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 1130496975964553252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 6778363941) (lf 1053967664244621323) (lf 6778363941) (lf 6778363941)) (node (lf 178127595176005) (lf 1008922878186094664) (lf 178127595176005) (lf 178127595176005)) (node (lf 1099005867797004452) (lf 138001998348358) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309887) (lf 8191237162221244547104) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 3473785) (lf 118759604551760) (lf 1597587)) (node (lf 3288719403) (lf 128657893703776) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 1103458883646619656) (lf 13624713357) (lf 13624713357)) (node (lf 16040927409) (lf 828747002958528520) (lf 16040927409) (lf 16040927409))) (node (node (lf 1187857) (lf 116559775629319) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8043618185729653817398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1103490770423824406) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 882780299124572168) (lf 1007707) (lf 1007707))) (node (node (lf 6375596055) (lf 1144024265844047944) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 981886979388653626) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479630) (lf 1103503965503078436) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195163) (lf 8191327228716233981974) (lf 3195163) (lf 3195163))) (node (node (lf 3288653861) (lf 14228488236) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 8412724213885960978504) (lf 1630279) (lf 1630279)) (node (lf 16577847495) (lf 1130531062570352702) (lf 16577847495) (lf 16577847495)) (node (lf 3162439) (lf 891813892295540772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3506559) (lf 972885277557784644) (lf 1368199)) (node (lf 16040452267) (lf 8633895976193365557292) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 134702523547656) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 720650712538939400) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957843482) (lf 8412616117599299239990) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 1130507970409906202) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1044909887320621064) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225552) (lf 136353670029432) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421873) (lf 8265042170506912530496) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212121) (lf 137999850012710) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457321) (lf 891813891624452122) (lf 3457321) (lf 3457321))) (node (node (lf 58827831877675) (lf 128655075131446) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874311) (lf 1053962173800071258) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016101) (lf 1130525565549002822) (lf 16712016101) (lf 16712016101)) (node (lf 3342673) (lf 828755801064947750) (lf 3342673) (lf 3342673)))) (node (node (node (lf 614411) (lf 13422878792) (lf 999917870841004112) (lf 614411)) (node (lf 864788446912544912) (lf 954873083708637228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513262256791027728) (lf 1130534357481406472) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2040053) (lf 7010510420318724866056) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 981886979388424203) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107373) (lf 9371927874227233570870) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 138001058627616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 1026940568519524363) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 1144019866924793920) (lf 5570601027) (lf 5570601027)) (node (lf 1925347) (lf 1130525563669954602) (lf 1925347) (lf 1925347)) (node (lf 3424565) (lf 8560027928508030550048) (lf 3424565) (lf 3424565))) (node (node (lf 8633913991695816810634) (lf 123158187999296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502125765) (lf 1117012562409111638) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 1130531064717836382) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342687) (lf 972868784883367974) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 909831590682116158) (lf 1138821)) (node (lf 95119232770189) (lf 14630469718) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328519692063694858) (lf 9372063002007264231514) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1958123) (lf 7010438362724686807048) (lf 1958123) (lf 1958123))) (node (node (lf 1433745) (lf 15704612970) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 8634085127377715462188) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 1130488178931875862) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307046488) (lf 101164197216264) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 270349) (lf 1008911876090232843) (lf 270349) (lf 270349)) (node (lf 106115691405495) (lf 8043681238323460374586) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451415) (lf 138001058660388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 125355869642914) (lf 1144039658738401380) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369543875) (lf 1144030867007455304) (lf 15369543875) (lf 15369543875)) (node (lf 16040927459) (lf 134704671424600) (lf 16040927459) (lf 16040927459)) (node (lf 3408193) (lf 1044923081460154400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1071975470918910040) (lf 11074084997)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (node (lf 120959836651660) (lf 1130488177992351752) (lf 120959836651660) (lf 120959836651660)) (node (lf 15973810352) (lf 7453178234893030866952) (lf 15973810352) (lf 15973810352))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 9150422830154240180278) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054346977352) (lf 137998776270870) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056411) (lf 7453376393276635529224) (lf 2056411) (lf 2056411))) (node (node (lf 12819112095) (lf 119860995244039) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588751548590) (lf 1144016568389910586) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1144037465621381278) (lf 1130534359360454692) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3440925) (lf 7010483408616565243930) (lf 3440925) (lf 3440925))) (node (node (lf 7046832167) (lf 125355869110316) (lf 7046832167) (lf 7046832167)) (node (lf 12027628456416746422278) (lf 9150611991234194735176) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365787955398) (lf 1130514570298343492) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3342663) (lf 1071957877390688292) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989885118226438) (lf 11543830572) (lf 8781623064364780814404) (lf 1188989885118226438)) (node (lf 1450033) (lf 954865387127128108) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1130511267736879112) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 6125057697579801018376) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 1008922876978135094) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909840411) (lf 1130514567479771162) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 8560289124092278980616) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123156108132496) (lf 139652204838923) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115557171377) (lf 9371846814931498893376) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095064) (lf 1103512761730449446) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260715) (lf 7305793443383040573466) (lf 3260715) (lf 3260715))) (node (node (lf 90068884478223274941366282) (lf 14228602938) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1053965472334954592) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 1130534361642156102) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 882806693175001126) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1663115) (lf 1736715) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 9150485875051465343020) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 1103472078054785036) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 8191102041038283653128) (lf 8523817079) (lf 8523817079))) (node (node (lf 6107389979) (lf 1026922976333217799) (lf 6107389979) (lf 6107389979)) (node (lf 35738356244535) (lf 8634103147273783115830) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 1130514567882424352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 6272640659568023879692) (lf 3326211) (lf 3326211))) (node (node (lf 11476983971) (lf 1053962168901124186) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 1130507971886301232) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 747685504442744864) (lf 3359031) (lf 3359031))) (node (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 1144037459110920278) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 5903588682303826657288) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490145) (lf 828759099868315690) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1044939579503476798) (lf 1138823)) (node (lf 103915728511117) (lf 16643981398) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 9150639026026098540640) (lf 15772278987) (lf 15772278987)) (node (lf 2089199) (lf 675614716265152520) (lf 2089199) (lf 2089199))) (node (node (lf 1695883) (lf 17046757502) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 9371972904725949218860) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 1130494776001740822) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 1071957875511640072) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 1116998270033264704) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 9150485882748046737466) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658223678075989245982) (lf 1103489671851704356) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 747680006884605974) (lf 3293455) (lf 3293455))) (node (node (lf 125355869642884) (lf 1117021359777448042) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495621) (lf 1053952271081717832) (lf 13490495621) (lf 13490495621)) (node (lf 16040927431) (lf 134705745166440) (lf 16040927431) (lf 16040927431)) (node (lf 3522881) (lf 828753601907441700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 7969885257028256448574) (lf 13221798021)) (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (node (lf 14765555852) (lf 738665113934135304) (lf 14765555852) (lf 14765555852)) (node (lf 974931) (lf 8559982879317617229832) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1053936877918584839) (lf 3288604689) (lf 3288604689)) (node (lf 16644513974) (lf 864791189785149494) (lf 16644513974) (lf 16644513974)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 8560181037701221892104) (lf 893021) (lf 893021))) (node (node (lf 14966579355) (lf 123159530528864) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 9371927876426256826426) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690018337) (lf 134702523793446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 6272640667264605274138) (lf 3244321) (lf 3244321))) (node (node (lf 7046733833) (lf 102266795671606) (lf 7046733833) (lf 7046733833)) (node (lf 13893181639) (lf 119860995244118) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365787725990) (lf 1130525565414785092) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3244363) (lf 8560172045895129923620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 12214255627) (lf 999907975236288582) (lf 900799099506311300)) (node (lf 35737416605713) (lf 9371783753541599313964) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 134699301863432) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7010501413119470108680) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 1053942377691824182) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 1144030865799495734) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 1130531060154433562) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203773386943) (lf 6125012663782550487052) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123158188531856) (lf 125351037157387) (lf 123158188531856) (lf 123158188531856)) (node (lf 869299194305118384) (lf 1026937276158738496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709823844512) (lf 138001058709546) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391789) (lf 1044919782925271066) (lf 3391789) (lf 3391789))) (node (node (lf 129204361732267) (lf 125356808634426) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745221) (lf 1117018066141511780) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277145) (lf 972878685722574886) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9731940485) (lf 1138774) (lf 9731940485) (lf 9731940485)) (node (lf 12550824099) (lf 1008922876307046444) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 7305676339897124077576) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073901723) (lf 1053944574500093963) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956063) (lf 9372062982216054931510) (lf 69823350956063) (lf 69823350956063)) (node (lf 794717) (lf 1130522264463933472) (lf 794717) (lf 794717)) (node (lf 3547567) (lf 828755799320117260) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 1144034161448697946) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 9150593972437638709312) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 138000521101360) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 7305703374689027883040) (lf 3359035) (lf 3359035))) (node (node (lf 59926403964941) (lf 123158724870216) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 1117021358502264918) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764498567338) (lf 7305541231908302716936) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391845) (lf 855785096081817648) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1044942878038360132) (lf 1204363)) (node (lf 846773498580123788) (lf 128657491050586) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 129207314800843) (lf 9371999957110039068772) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114718383) (lf 5903651732698609958920) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 837764092583575563) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 7084387493895012302902) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 138001058545686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121530463204868280) (lf 7969849198544423469064) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2080595991) (lf 116561654906891) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1008922877246570554) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862863) (lf 1130514568150859812) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079))) (node (node (lf 10846928735012479320070) (lf 1144050653250650123) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295801989) (lf 8412697192288196706376) (lf 14295801989) (lf 14295801989)) (node (lf 15637995687) (lf 1130512370872401982) (lf 15637995687) (lf 15637995687)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3359103) (lf 8191246189211708604484) (lf 319495)) (node (lf 12819243183) (lf 954863188103839788) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1103475376321282056) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 828750301493461000) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 837769590141796359) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115739) (lf 8633941017687197483062) (lf 34638576115739) (lf 34638576115739)) (node (lf 136354476007636) (lf 1130496975293464602) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007261) (lf 8191264170624869285896) (lf 2007261) (lf 2007261))) (node (node (lf 8191210140627843104918) (lf 128657088634986) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028256) (lf 9372062984415078187066) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 1130511269750145062) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260711) (lf 7969741122048971030554) (lf 3260711) (lf 3260711))) (node (node (lf 1333122667527847944) (lf 12214517814) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 48933166964805) (lf 136353669906518) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 1130514570432561222) (lf 8121032805) (lf 8121032805)) (node (lf 3178833) (lf 999889283538616356) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 12483387450) (lf 8781623065464292442182) (lf 1138699)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 1130525561388253192) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 8560027915313891016712) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 116560715268107) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150619963546) (lf 8265123229802647207990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1130494776672829472) (lf 121510733373595) (lf 121510733373595)) (node (lf 1148555359906676926) (lf 8559982881516640485388) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6644080675) (lf 136348770959446) (lf 6644080675) (lf 6644080675)) (node (lf 869298094524989600) (lf 981890277923536960) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1876195) (lf 1130512369530224682) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 828752502127362080) (lf 3522861) (lf 3522861))) (node (node (lf 129205167055019) (lf 109964048269376) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852041) (lf 1144050659022061688) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801067) (lf 134705744511056) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 8191210143922015158310) (lf 3490139) (lf 3490139)))) (node (node (node (lf 139275) (lf 15033491552) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 1144030865128407084) (lf 1499191) (lf 1499191)) (node (lf 121510599237843) (lf 1103490769752735756) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743))) (node (node (lf 981886983952621706) (lf 1144016568994218042) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216705583) (lf 8043645209526441345082) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305045) (lf 1130531060557086752) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 891789697402585100) (lf 3227913) (lf 3227913))) (node (node (lf 6778298403) (lf 1117015860944044039) (lf 6778298403) (lf 6778298403)) (node (lf 15235375299) (lf 9371999937318829768768) (lf 15235375299) (lf 15235375299)) (node (lf 13134568224772871192612) (lf 134702926594110) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506491) (lf 999900283084193824) (lf 3506491) (lf 3506491))) (node (node (lf 11068262641749675245580) (lf 139651399532616) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1044945627757707400) (lf 8634085152666482901082) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 8559919828922833928200) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 972878686393663536) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548899) (lf 3178861) (lf 8560181059691454447664) (lf 548899)) (node (lf 103915728511147) (lf 15705210986) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979607107) (lf 9371972930014716657754) (lf 58829979607107) (lf 58829979607107)) (node (lf 1648378493627121710) (lf 6272568599774962565128) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1187979) (lf 15301959780) (lf 1187979) (lf 1187979)) (node (lf 65425170161687) (lf 8634058105779951190060) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098997070630109380) (lf 1130525561656688652) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693419988264484952) (lf 882806691161735176) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6241394715) (lf 116561117970443) (lf 6241394715) (lf 6241394715)) (node (lf 96114251527134608856825886) (lf 9371810782835944980538) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 1103478676735262756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 8559982887014198624278) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1053967666459263076) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495683) (lf 1026937276695609416) (lf 13490495683) (lf 13490495683)) (node (lf 9003056068993060733092) (lf 138002266783818) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326271) (lf 891800692518862880) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597603) (lf 3506553) (lf 122058139484240) (lf 1597603)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (node (lf 14832722061) (lf 1130480481410842632) (lf 14832722061) (lf 14832722061)) (node (lf 1949928) (lf 7010456377123196321800) (lf 1949928) (lf 1949928))) (node (node (lf 1140957193) (lf 116559776374828) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 8264979114614571089974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 1130512368188047382) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 7969876220142187741192) (lf 1007675) (lf 1007675))) (node (node (lf 6375858207) (lf 14228185174) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 1008908577555529786) (lf 140200551833775) (lf 140200551833775)) (node (lf 1008928926708908190) (lf 1130525563267301412) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 6051252716781923729434) (lf 3277083) (lf 3277083))) (node (node (lf 2617548809) (lf 11543429164) (lf 2617548809) (lf 2617548809)) (node (lf 47833655337027) (lf 8634085142770878251080) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577847463) (lf 1130534361105285182) (lf 16577847463) (lf 16577847463)) (node (lf 3211591) (lf 101166076264484) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3539327) (lf 999906875724660804) (lf 1630343)) (node (lf 12819226791) (lf 9371765739143089799212) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 138001058430984) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 7969714090555602108424) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 116560446799883) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 9150485880549023481910) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52233044189211) (lf 1130511268944838682) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826438225983) (lf 8191327221019652587528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123708011454623) (lf 136353669906443) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389105) (lf 8412616123096857378880) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212065) (lf 1130525563401519142) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162411) (lf 909828290133966874) (lf 3162411) (lf 3162411))) (node (node (lf 58827831894059) (lf 136351656640566) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120453641) (lf 1117012568583372890) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 1103509465343000646) (lf 15638241481) (lf 15638241481)) (node (lf 3277139) (lf 828759099599880230) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1155211) (lf 13422362635) (lf 1044953867785797712) (lf 1155211)) (node (lf 1466419) (lf 8043681230626878980140) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269))) (node (node (lf 100066162565254) (lf 981886982677020730) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559213) (lf 8412724203990356328502) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 1130507970812559392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 8560009903114404757516) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 1026940571136852058) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 8265123235300205346880) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 1130531061228175402) (lf 1859779) (lf 1859779)) (node (lf 3473717) (lf 6494001599448057430048) (lf 3473717) (lf 3473717))) (node (node (lf 8633913990596238000266) (lf 125357211287616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 1144034160575987798) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288167125515646877738) (lf 1130534363252768862) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 1044926379995037734) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 104465953325118) (lf 1204357)) (node (lf 103915460059277) (lf 15033172054) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385788735498) (lf 8634103170363527299168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718443) (lf 7231799291609604079624) (lf 17114718443) (lf 17114718443))) (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 9150593961442522431532) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 1130491477466808342) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 972878683709308936) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 761889) (lf 1026926274868150283) (lf 761889) (lf 761889)) (node (lf 106115691405487) (lf 8265042167208377647162) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 1103486373316771876) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 738672807629848598) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284114751620) (lf 1144039658134208523) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182403) (lf 981894675970048072) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638225095) (lf 138003206307928) (lf 15638225095) (lf 15638225095)) (node (lf 3440961) (lf 8191327234213792120864) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 1044957171689521246) (lf 13221568645)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (node (lf 13557596300) (lf 1103469878763061256) (lf 13557596300) (lf 13557596300)) (node (lf 1900720) (lf 693629114774667272) (lf 1900720) (lf 1900720))) (node (node (lf 2214731785) (lf 981879286095626284) (lf 2214731785) (lf 2214731785)) (node (lf 12886417590) (lf 9371783759039157452854) (lf 12886417590) (lf 12886417590)) (node (lf 1549304248956297288) (lf 1130525562327777302) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2056379) (lf 891787498379329544) (lf 2056379) (lf 2056379))) (node (node (lf 14966595743) (lf 119860995244043) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548574) (lf 8265123232001670463546) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1144036915530023070) (lf 1130496976098770982) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490077) (lf 7305631313796454940698) (lf 3490077) (lf 3490077))) (node (node (lf 7046750217) (lf 128654404042796) (lf 7046750217) (lf 7046750217)) (node (lf 12027664488512367419398) (lf 9371972920119112007752) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1108016365787955366) (lf 134703328395332) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3490121) (lf 855774094523088932) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110510650499205) (lf 11543085067) (lf 8560289157077627813956) (lf 110510650499205)) (node (lf 3288719405) (lf 837764094462738476) (lf 3288719405) (lf 3288719405)) (node (lf 14966972619) (lf 1103490769484300296) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 6272631650169745866760) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 1026937275487649846) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 137999044706330) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388959) (lf 8781650052977196253192) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 123158188531870) (lf 119856096297046) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557171361) (lf 116561118150720) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714764448) (lf 1130534359494672422) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309867) (lf 882790194729222170) (lf 3309867) (lf 3309867))) (node (node (lf 90068884532267570048622602) (lf 12482953274) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852101) (lf 1117015867118256224) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 138002265931850) (lf 15638241481) (lf 15638241481)) (node (lf 3490135) (lf 891813892429758502) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1155085) (lf 1736843) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 9371846803936382615596) (lf 12550856883) (lf 12550856883)) (node (lf 1522266157846519874) (lf 1130493675819008012) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 8121147479) (lf 8560036922513145774088) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1026922976333217803) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 9371972910223507357750) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 134700912476192) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 1117012563684425818) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9371927879724791709760) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8560036935707285307424) (lf 3408183) (lf 3408183))) (node (node (lf 26941055131661) (lf 14228717640) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 1053967664244621398) (lf 128106595147913) (lf 128106595147913)) (node (lf 129207851638955) (lf 6051162634893771505672) (lf 129207851638955) (lf 129207851638955)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 891820490707484740) (lf 1204359)) (node (lf 103915460010125) (lf 17046683734) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 9371999954911015813216) (lf 14698504387) (lf 14698504387)) (node (lf 1958095) (lf 7969669054559328321544) (lf 1958095) (lf 1958095))) (node (node (lf 1302663) (lf 17046683659) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1130496975025029142) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933528) (lf 7231979435594699227144) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846487) (lf 1144019866924613643) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117047) (lf 9371846811632964010042) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 1130511269615927332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 828755799991205910) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 1144042956669140999) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1117002666804428872) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927399) (lf 134706147819630) (lf 16040927399) (lf 16040927399)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473789) (lf 8560289153779092930622) (lf 1105927)) (node (lf 7449600047) (lf 6863008545114027376684) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 1130493675550572552) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 6051252706886319079432) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1053936877918584843) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 8043645207327418089526) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 1130491477735243802) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915397443676) (lf 8781541966586139164680) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12819095703) (lf 125358553751652) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 9371954898024021098554) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 138001058676774) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 7046832137) (lf 105565330604086) (lf 7046832137) (lf 7046832137)) (node (lf 927851487757353094) (lf 123159530176598) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108016365385072806) (lf 1103509465208782916) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3260747) (lf 891802891542118436) (lf 3260747) (lf 3260747)))) (node (node (node (lf 109960357789828) (lf 12214951990) (lf 1044943972181082182) (lf 109960357789828)) (node (lf 11215908654132681342992) (lf 7379562415175108132908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 137997836746760) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 7305649318299359805448) (lf 2056419) (lf 2056419))) (node (node (lf 1252030385236402182) (lf 1116992772475125814) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 102816351084699) (lf 981884780365398070) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 1130534358689366042) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443678942) (lf 828747003226963980) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1335331) (lf 125353654517846) (lf 1335331) (lf 1335331)) (node (lf 869299194305118368) (lf 1053958873923010624) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1859683) (lf 1130507971483648042) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 8191327230915257237530) (lf 3440941) (lf 3440941))) (node (node (lf 102815948431523) (lf 128655343566906) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 1144039663905783908) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 134704670638160) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 999900283486847014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11611021453) (lf 14630838362) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 1026937274816561196) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 134702523580428) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 8191120055436793167880) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868947) (lf 1053944576715079738) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 7379562422871689527354) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 1103503965234642976) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 828759097855049740) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9371954901322555981888) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206660) (lf 1130525564072607792) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391803) (lf 891813892027105312) (lf 3391803) (lf 3391803))) (node (node (lf 26941055082509) (lf 125357748158536) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 1144042956669141078) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126029114627145898) (lf 7453115184498247565320) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3424613) (lf 891813893100847152) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 108863999836230) (lf 1335435)) (node (lf 846771849111306380) (lf 136354072559706) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129207314768067) (lf 9372063007504822370404) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718443) (lf 6051225685288554807304) (lf 17114718443) (lf 17114718443))) (node (node (lf 1695903) (lf 837764098019508268) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 7379535399074901999670) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1130507970141470742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 8191210127429340741640) (lf 2056315) (lf 2056315))) (node (node (lf 4228112411) (lf 109960223178824) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1026937275756085306) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862815) (lf 134701180911652) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 882787995705966614) (lf 3293463) (lf 3293463))) (node (node (lf 12282290339) (lf 1144050654123114616) (lf 12282290339) (lf 12282290339)) (node (lf 15369543813) (lf 8634058121173113978952) (lf 15369543813) (lf 15369543813)) (node (lf 16040878279) (lf 1130514569895690302) (lf 16040878279) (lf 16040878279)) (node (lf 3227973) (lf 828759099465662500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3383707) (lf 8560181070686570725444) (lf 581639)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1130496974085505032) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 7010483398720960593928) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 837769590141796363) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 9150449851752004452406) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 1130500273828397082) (lf 136354006204616) (lf 136354006204616)) (node (lf 2007229) (lf 8560199052099731406856) (lf 2007229) (lf 2007229))) (node (node (lf 1318945) (lf 128657088397323) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 954873085050814528) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600452128) (lf 1130512369261789222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 8191102050933888303130) (lf 3309863) (lf 3309863))) (node (node (lf 1333122667527831560) (lf 119858981978166) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57729259987013) (lf 139652204838998) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 134703462613062) (lf 7047258185) (lf 7047258185)) (node (lf 3211601) (lf 1044925280483409956) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 12886007872) (lf 8560289158177139441734) (lf 106507)) (node (lf 12953460909) (lf 8633941012189639344172) (lf 12953460909) (lf 12953460909)) (node (lf 1513254010252492816) (lf 1103509461182251016) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859763) (lf 6272640657369000624136) (lf 1859763) (lf 1859763))) (node (node (lf 100615985488019) (lf 116560715931706) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224218816401005428890) (lf 8412697182392592056374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 1130496975696117792) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 6051252709085342334988) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 139646433148939) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1008911876090413120) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 1130514568553513002) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7010501426313609642016) (lf 3309873) (lf 3309873))) (node (node (lf 129205167022243) (lf 14228652096) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874249) (lf 1008926169741606998) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 138004279394384) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 882796791798988838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 139271) (lf 15033171979) (lf 139271) (lf 139271)) (node (lf 34638307680295) (lf 981879282807259180) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 1130512367516958732) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089207) (lf 7969786148149640167432) (lf 2089207) (lf 2089207))) (node (node (lf 981886983751221386) (lf 1144016568389681163) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705567) (lf 8265006138411358617658) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843421) (lf 1130534359092019232) (lf 1843421) (lf 1843421)) (node (lf 3260681) (lf 7969903243938975268876) (lf 3260681) (lf 3260681))) (node (node (lf 368677) (lf 1117015860944044043) (lf 368677) (lf 368677)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 13134568226422339960868) (lf 138001461477438) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522875) (lf 1044936279357980704) (lf 3522875) (lf 3522875))) (node (node (lf 11068532859376786292772) (lf 1736790) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1044953874296258696) (lf 9150593986731289870426) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639370194860933164) (lf 5682272789415183171592) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391851) (lf 999900284157935664) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 1161964990027087878) (lf 3162479) (lf 972874282441506864) (lf 1161964990027087878)) (node (lf 97318390292621) (lf 16644735096) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 9150639022727563657306) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538449985582) (lf 6493929528659879837704) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187975) (lf 15704342535) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 9150566939844758159404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364932) (lf 1103509461450686476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 206716307161192) (lf 891813890416492552) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 221197) (lf 105558888153099) (lf 221197) (lf 221197)) (node (lf 96114251527134608588390430) (lf 954873084648161338) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 1130500274499485732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 7305631311597431685142) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565637) (lf 1117018059967332363) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853827) (lf 1053958874459881544) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 16443179088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3350935) (lf 8560181050895361425440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 127555697705040) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 139653010145376) (lf 4228259887) (lf 4228259887)) (node (lf 14832672909) (lf 1103464381204840456) (lf 14832672909) (lf 14832672909)) (node (lf 15973810352) (lf 7231817306008113594376) (lf 15973810352) (lf 15973810352))) (node (node (lf 2214731789) (lf 116559775629323) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 8412553067204515938358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 1130514567211335702) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089211) (lf 8191237149027105013768) (lf 2089211) (lf 2089211))) (node (node (lf 10805829787) (lf 14227783691) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 1026922976333447226) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621479582) (lf 1103509463061299236) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375389) (lf 6125039693076896153626) (lf 3375389) (lf 3375389))) (node (node (lf 7046750245) (lf 119858310889516) (lf 7046750245) (lf 7046750245)) (node (lf 47834058006599) (lf 9150593976835685220424) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040648871) (lf 1103490773510832196) (lf 16040648871) (lf 16040648871)) (node (lf 3227975) (lf 972878685588357156) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 1105931) (lf 1044942872669454404) (lf 1122313)) (node (lf 16040452263) (lf 7084387488397454164012) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1103486371437723656) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 8191075019440519381000) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 116560447496246) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 9371846809433940754486) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398212635) (lf 1103490770692259866) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544902529118) (lf 8560262102494514708488) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454609) (lf 136353670062200) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 8633977051981774651456) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 1103509463195516966) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 972878684917268506) (lf 3195179) (lf 3195179))) (node (node (lf 58827831861283) (lf 105565599039546) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745223) (lf 1144034166347645018) (lf 57730333745223) (lf 57730333745223)) (node (lf 2040041) (lf 1130531063107223622) (lf 2040041) (lf 2040041)) (node (lf 3359063) (lf 7305703377987562766374) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1269899) (lf 13422911560) (lf 1044957166320730192) (lf 1269899)) (node (lf 450611) (lf 8265042159511796252716) (lf 450611) (lf 450611)) (node (lf 6107619411) (lf 1130488178260787212) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 747672310303211528) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 1008908577555300359) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801365676) (lf 8634085132875273601078) (lf 105565801365676) (lf 105565801365676)) (node (lf 9224371956933029609626) (lf 1103490771094913056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 828752500785184780) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 1053962166686400519) (lf 12013838499) (lf 12013838499)) (node (lf 6644392003) (lf 8412697187890150195264) (lf 6644392003) (lf 6644392003)) (node (lf 1859747) (lf 1130534359763107882) (lf 1859747) (lf 1859747)) (node (lf 3506485) (lf 828753601639006240) (lf 3506485) (lf 3506485))) (node (node (lf 8633913991695749628042) (lf 128655746220096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 110514274869385) (lf 1026943867054456918) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176132714901618730) (lf 5534653800828964536328) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408225) (lf 8191327237512327004198) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 972881985465417790) (lf 1335429)) (node (lf 103915728511141) (lf 15301640278) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 9150612004428334268512) (lf 13893198019) (lf 13893198019)) (node (lf 16040943823) (lf 7305586267904576503816) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302667) (lf 16643981323) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 9371954890327439704108) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 1130493676490096662) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 999900281473581064) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279072873855795212) (lf 1026926277485690944) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 106115691405471) (lf 8412616119798322495546) (lf 106115691405471) (lf 106115691405471)) (node (lf 105784551419033653416149022) (lf 855774097408770084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 8191093041535610290198) (lf 3244303) (lf 3244303))) (node (node (lf 125355399856260) (lf 1144039659006836836) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295834821) (lf 1008916274136924232) (lf 14295834821) (lf 14295834821)) (node (lf 15638225063) (lf 134705074077790) (lf 15638225063) (lf 15638225063)) (node (lf 3473729) (lf 8560289137286418513952) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 7305793463174249873470) (lf 11074117765)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (node (lf 14765605004) (lf 1130491476527284232) (lf 14765605004) (lf 14765605004)) (node (lf 1007735) (lf 7969687068957837836296) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 1008900880973791243) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 7379562420672666271798) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622493385) (lf 1103509462121775126) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007725) (lf 7969885227341442498568) (lf 1007725) (lf 1007725))) (node (node (lf 10671579287) (lf 119860995645530) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 8412697184591615311930) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 1103478676869480486) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7453205266386399789082) (lf 3522845) (lf 3522845))) (node (node (lf 3288637449) (lf 136350985551916) (lf 3288637449) (lf 3288637449)) (node (lf 12027664488512300269574) (lf 9150639012831959007304) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071984269831225510) (lf 138001863278660) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3162443) (lf 8191210142822503530532) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79174032212100) (lf 11543863340) (lf 8560199086184591867974) (lf 79174032212100)) (node (lf 4362477615) (lf 8043618180232095678508) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 1130512367248523272) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 945853788618670227) (lf 1026920777309929483) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916399583387) (lf 1053958873251921974) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 1130525562596212762) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388927) (lf 675616915288408076) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1008911880453079184) (lf 123151745466379) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557105825) (lf 981901279884951616) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958095008) (lf 1130500274902138922) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326251) (lf 8560172040397571784730) (lf 3326251) (lf 3326251))) (node (node (lf 90068884532267569981440010) (lf 119859250413626) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 1144037464882528352) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 1130525565817438282) (lf 16712016073) (lf 16712016073)) (node (lf 3178841) (lf 909828290939273254) (lf 3178841) (lf 3178841)))) (node (node (node (lf 3020038157) (lf 1106006) (lf 3020038157) (lf 3020038157)) (node (lf 12282388643) (lf 116559775973420) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 1130494775330652172) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404369013426501148682) (lf 1026922978950807610) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956087) (lf 9150639002936354357302) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321755) (lf 137999447359520) (lf 6510321755) (lf 6510321755)) (node (lf 3416479) (lf 7305658327697637818380) (lf 3416479) (lf 3416479))) (node (node (lf 15235080355) (lf 1144034161180262490) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 8412724209487914467392) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520101) (lf 1130514568956166192) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424567) (lf 7305676353091263610912) (lf 3424567) (lf 3424567))) (node (node (lf 24741897609229) (lf 13422477384) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 1117018059967332438) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498763978) (lf 6124949611188743929864) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3539297) (lf 972878685991010346) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 107764488208452) (lf 1335431)) (node (lf 846773498580123812) (lf 123159932829786) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15772246211) (lf 9372063005305799114848) (lf 15772246211) (lf 15772246211)) (node (lf 1958063) (lf 8191029983444245594120) (lf 1958063) (lf 1958063))) (node (node (lf 1433735) (lf 17046790270) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 9371999926323713490988) (lf 105015642841255) (lf 105015642841255)) (node (lf 65427317907479) (lf 1130500273559961622) (lf 65427317907479) (lf 65427317907479)) (node (lf 1121531563521933496) (lf 7305766411889671651336) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4228128799) (lf 116561654906887) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117039) (lf 116560715497530) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 1103490771363348516) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 792716003158392854) (lf 3162391) (lf 3162391))) (node (node (lf 3691307043) (lf 1144042956669141003) (lf 3691307043) (lf 3691307043)) (node (lf 117111478853765) (lf 1144024264971305032) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798343) (lf 138004682702958) (lf 16577798343) (lf 16577798343)) (node (lf 3457347) (lf 747687703466000420) (lf 3457347) (lf 3457347)))) (node (node (node (lf 73735) (lf 3506557) (lf 891820483728162884) (lf 73735)) (node (lf 11879702699) (lf 7084369473998944649260) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 6125039683181291503624) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 8265006136212335362102) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454554312) (lf 1130493676758532122) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056413) (lf 909801896888844296) (lf 2056413) (lf 2056413))) (node (node (lf 14966579351) (lf 125358553464843) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 9371972912422530613306) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130507971215212582) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 7305658335394219212826) (lf 3211559) (lf 3211559))) (node (node (lf 1333091880531165192) (lf 109963377180726) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 1646665) (lf 125358553464918) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1103512763743715396) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 8560181053094384680996) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109960827576454) (lf 12483354682) (lf 8191327255104513048646) (lf 109960827576454)) (node (lf 11879702701) (lf 954868685662060588) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770998051014) (lf 1103500665089097736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056403) (lf 738665111048454152) (lf 2056403) (lf 2056403))) (node (node (lf 1252047977422446598) (lf 1144014369366392843) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9224227824150620029098) (lf 1026920777310191670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350219) (lf 1103472079396962336) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148555360443678910) (lf 7010456379322219577356) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2617548835) (lf 128652189450326) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305052832) (lf 1117009268706312256) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181475939) (lf 1130511270018580522) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 6125057710773940551712) (lf 3457325) (lf 3457325))) (node (node (lf 129204227498147) (lf 136351925076026) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259970569) (lf 1117021364676395114) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 134705073340496) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391835) (lf 1044936279760633894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11610988677) (lf 14630469643) (lf 11610988677) (lf 11610988677)) (node (lf 837769598262853778) (lf 1053958872580833324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569875) (lf 138001058463756) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 828759097586614280) (lf 17114800375) (lf 17114800375))) (node (node (lf 837756402512576650) (lf 1116994970222805003) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 954868686601584698) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853205) (lf 1130525562998865952) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 7305703363693911605260) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1026943867054456843) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 8634103152771341254720) (lf 15235342531) (lf 15235342531)) (node (lf 13134568226422340206628) (lf 1130531061630828592) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3440955) (lf 909828290536620064) (lf 3440955) (lf 3440955))) (node (node (lf 59926672416781) (lf 128656283091016) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 1144050653250650198) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742821) (lf 7969624018563054534664) (lf 7315742821) (lf 7315742821)) (node (lf 3457381) (lf 909828291610361904) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 972886383511928902) (lf 1597579)) (node (lf 846773498580074636) (lf 139652607492186) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 9372063010803357253738) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485263) (lf 6125012661583527231496) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695919) (lf 864785690750451723) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 954865387798216758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 1103489670912180246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 7305793433487435923464) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 1053952273028038728) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 1053958873520357434) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612367) (lf 137999715794980) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 972859988790345750) (lf 3326231) (lf 3326231))) (node (node (lf 12282355879) (lf 102266124582956) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 9150566955237920948296) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878247) (lf 138001460625470) (lf 16040878247) (lf 16040878247)) (node (lf 3260741) (lf 7305703376888051138596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3408255) (lf 909834882237677636) (lf 1122439)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1103478674856214536) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 837769595577647158) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909034) (lf 9371810780636921724982) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354476007624) (lf 134702523695130) (lf 136354476007624) (lf 136354476007624)) (node (lf 1810621) (lf 972852292208951304) (lf 1810621) (lf 1810621))) (node (node (lf 6510092321) (lf 128657088667754) (lf 6510092321) (lf 6510092321)) (node (lf 175926222913568) (lf 900825484362317888) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738332016672) (lf 1130514568285077542) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326247) (lf 828755800259641370) (lf 3326247) (lf 3326247))) (node (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1008926177526284378) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 138001997496390) (lf 8121032777) (lf 8121032777)) (node (lf 3244369) (lf 8560289139485441769508) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 12885426187) (lf 999910174259544138) (lf 221195)) (node (lf 11879686289) (lf 9150449846254446313516) (lf 11879686289) (lf 11879686289)) (node (lf 1513262256791076880) (lf 1130531058946473992) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1728691) (lf 6494001586253917896712) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 102260353220619) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227823600260169882) (lf 8634058111277509328950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 1130500274231050272) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075))) (node (node (lf 3422871587) (lf 139647305891926) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 1026926274868330560) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 134701583564842) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 7305649331493499338784) (lf 3375413) (lf 3375413))) (node (node (lf 6862972516324592599178) (lf 12885606464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745161) (lf 1026940568519524438) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 138004682096720) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277151) (lf 891803991053746214) (lf 3277151) (lf 3277151)))) (node (node (node (lf 647185) (lf 15033524320) (lf 647185) (lf 647185)) (node (lf 34638307680279) (lf 1026915279752052780) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510599237829) (lf 1130514566540247052) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 8191147077034557440008) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043618172539877081226) (lf 1144016569262653498) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216672815) (lf 8412580091001303466042) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 1103473179177041956) (lf 1810645) (lf 1810645)) (node (lf 3326217) (lf 6051225692985136201750) (lf 3326217) (lf 3326217))) (node (node (lf 6778363941) (lf 1117015862219309152) (lf 6778363941) (lf 6778363941)) (node (lf 178125716103234) (lf 116561655021640) (lf 178125716103234) (lf 178125716103234)) (node (lf 128108474179749) (lf 134703329247300) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 7305766425083811184672) (lf 3244351) (lf 3244351))) (node (node (lf 11068532857727317475340) (lf 14631469146) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296242312) (lf 9371954915616207143002) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 5903633718300100444168) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 1044936280431722544) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p40596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c8d280daa3cf09e40b782c0a3cb20f43b951e386da10ca8f0c09d0665477e35586a923bb43646df51db816602bc61751d984f244868908686a3af14b46b151d5822a046c65a51d38d5a1a9c32c864d025645dc15283328e0720ac381508f8c821ad48478812a3a31bd436551cf8dea448a8e6cdbf1bb2472e22891b6a3931c2c4148700a38f01940148078a38b110c2238dbaa3871eac376c0830dda1c52372c6e523831c3c04151bf81060eac38791bd90321e9a8ddc03b007a34f28dcc365092a0eba8dbc6ab0d4e14b28dac02103cd46ce6b790d91ad946c62ee8365099610328abc06722ad46be86c8dc2a35b1c6406a4c73820631ca8d5c10319b9468e8d18082a353206438c51a7892a326a8d2c71910321c3a8d1c7112343431406a475d81061c4c12a86e98dd21d728cfd19d199e048c645519d8236047c656519b80be018465d5199816e02bc62a519790521c5a8cac5c90b55464e021804ea31f020c8aad1550ded45ae24a80daa2a70914895c04305220682392c80b0e49345668a8c35077e34626bcc6b90d5a1aa48a9916b00ca35e48958245231e085c0b581e6a31f44ac6cb91878d5a1a9c1a28291065544ae6bc8d2b22d6461c6a681a518c600a48514d79a2d6454c1088d79005e461c8958d4d0352463a895c043048a058c89581a0a31f428c631516b9912454c8c6917f19fa45ac098918ea2d7454c8c6823b0d5a1a9c8b5832ea32320ac391518f820633528c6c6b90d5a1aa410d821f00d209048c45187a2a61ae435686a90d4e0214044808b065e096c8c3821b2317087c8c4c16503cd461e03a91529b731aac35486a721b2108c6e58db91bbe0d7c1dc86df1bca4616226852ca30720a43d146df887200f408f80830e161c3c36f86e50f761e9c22d850307514606415870ca2ff04ac35686a704760d24197517da2aa1cc28bdc6590c9a010402182a5229545e60448262a2ef1ab4353812b068e0cba8bac0b9009d45ce0989130a2e300bc03c516f8e36202c39d516d8e2e20a437b5153a2de365c1a28d7922a644f435686a7031634ac0d18d4d22da0a44199516fa2a61ab4353832f22db44f4122823b1a9a35e40d1818b1a5545ae1a28d96a2d31ab4354916180d245828b3c0b51bbd42e603590b8a2cb1ba439e5153826204ac8a951638052013a3fec8310ff9455e35686ab22ad458612081e28317062c0078192a2bf1ab4355915d80ce03ea8adc3f1227d45660339157818a03fa8aac8290e15454e66a9151820233f28a7c6ab0d521114220914d9b9643646e9514b8d5a1a9c04a8097066545262db8626a28f1ab435391458112022c199514382c606828a0c1a91af144fe01f8054a27b1704312513b8caa1914015802d0b0d44e683c8684a26f004401281888deb20ec37a9135905a1ad2899c0bf009d44c635686ab225f019c07f512d88a214b283dc66b20f544ae1488d96a25319ac343832d8b6e1892195c32d01360caa893c09d065d442e30986d68ee3199c1c784ff09011bce37987708ddf0b043b987750dea1bbc3af881b0eda09e434381a7050d05be885877282db05b40b78660a1f7198c25990faa24b199c36051238cd6443a890c81d223f20c43b046f1903e1bc43c68338a23b092c19c511b8dbe1eec22e511989e614ea880c66322011e2637a8788a22f19cc36551158dea1e2419d476b907a1daa889c5cf0c49444609f833aa21f1a7c36547638ec60cec378878ca21b20ec885c83d0ebd42fe35a90bf0ec5442627c86c0902f205c32047d58faa20f439351078d4e19dc36b51058fb61fb43bd5103907a1f52880c5c70d2943fe0618262a1fb198c87dc5cf0d291f1e41e87c6a1f31ab416c82db04e6078287bc8210ec543d61308259014143ce12081dea1e308fc0f050ef89fe0e6421450ed86fe001c3cc88290db943ae27c8419085143a629c87e9903e20843f450e78cca1602872c67305de0a1a871c16702ca4352104c1650412077a870c4512159437e01f90dd8182013a86dc03f07ea015286cc06b08960dcc20f50d7a1ae3afc1e18eaea1af0f6476183c71d590b7635682e305b9435635682dca1a702240468524a1a31a9c867c2e50d814336046809d02950f661ec83c11d65432e02283b4a19300fc05f8050a18f1ea4862c80b0e3516362c685970cc1430e2be90c18d6a1fd485fc821106505a60b381690cc142f6022844b076942ee03586a918b642e6226841ea16f19e434a50b58d261302859c6250c5a08f4858c455014142be27e842ea15b04b429250ab886e117a854c5050a79429e05f81290295429605f90a3807e013a850c0bf007e0fc4028509f89fa10ca0a9c087012a053a0a6c1530112053234dc6630d35427633186770d31426e35386a90d5a2ce284cc03f0182014a84bc03f07e6014a84ac7a3212720a43dd452798a2132c62d45238a4e02742915091899a1ad43ea908f907a20b2846c24303c5422e0b581dea1131a1c2bb9087903a1fce41887f2a10b07f435a8757102220d2841c6570c92420627e86c0a0ff13bc267507d8cd61a7c2d885b50b6e17fc83dc6870d9241e640d9077907a20ea83ac0cd01f141ce2df84a90d1541c63378688a0df11c42398026a0db1a24835c63504f12d76352826b05d60afa5a1c4ef0d46140c23384cc967f2cfc25284a716852cfe59f84a916b9) (ReplayFast.packedGroup 6 0x36942ee8d9d23c7478c20f52a98262455c95881a925514ac68ab92afa55e4ac463252b383d2098a958d157024e042c64652afa2ae06944438c8ea55b1aac3548441088a329c86c8ca4a55749cc0f352a99ad60a0464b52a78456057490152a58d4e1ab411d9226a303001c04191810dc14a8e3f0874c9a0f1aa43568d071a9e4626034918885270a4c91f52a199ca0d1415b529f82ba4a741818307057a1b14669862319a94a763bf929b90321ce40cd5297a52e33520f2c16503c9038e02080e2a533010409b80e0a52f0af46b35295883e35ba3cec8190f394a4e020812901c11eae3c387aaa51f08849488d2d045e4a3a948c0650d521ab410381e2a3d747ac947c6231a994a368e48082a51705940c4528990564a1e3868082a50b0d4415b509381061184849870aa50708f43125281815a488c66d527f9a9e0af46b5527d80d21d8293dc6ed067d49e605e8262a4ef040c4438c7683cb1aa435680690406079293ac2470c4d49ce01080fca4e3097410d515382c6454a937c683056d49b60818c6ea4d71bec3825269857a0722933c4ef08ce140c26752658a063042930c6a70d5a4982931c04324894986098925f84760cba92ec0610391496e30a862481f7019c35586ad0472098c04480faa4b3094419f524b80ce1aac356924aa48f0bb419c42fd80aa488c17e523b8d721aa4356821f043a08dc0f347618d521ab43b042fd80aa48ec09981310222027417e833522ae1aac35386a91462286c92c925b248e32b292dc0ad0d561aa450d88890d5a27543538a31006e015403386ef04f6035438b871b1052202c39887110286141407e8da100460bec20f80831b9e10dc6ec52598d561aa450d86a7146233dc923c505248e288a91dd15f00a91d2641f86cb90621dd217ec6a905fa279c3658339035e1d22365c6a90d5a27543538a310d3a1e2c3c988310f2a1dd442282c10c6a48ec36552578f861e1c38442fd8d4e1aa435682fca4a70dac1da513b996e222e05e821104c5221e03280bd042245c2376c81f0f1905e637687c280ab01540bc87488e9732e40d68cd28e931a7435386a90d5a28c44ea89e705da482202ac1790d4e1aa43568cc1056e015461581af034a32f465c918719860bf651889d505da279a02ac6b70c8a1aa432b803f140a120c24384b3005a01520bcc2fd18561a7435486ad13aa05e465c874b196e482417487488e9700fc3548181034628a465e913b21b905e635488890d5a275444588870d4e28c417e8c2b19821bbc13d82950522322c661812101aa0bec38d880b0e961d2465b817902fa072c65d876182d608fc0f347498d72494c85290df06ad0bf63778cc105561a9c35486ad146227544448a2f05fa20c440e91e7036a06cc0d68cbd196e32e40ce825d24a6062217ec269006e1bbc13d869d0ec21dd413c82c1058a05e40be81a505f60bf40e58cb90e920a5440c91ad1915495665c81a91979494e35b86450d52195c0198487140949462978522a49f08e40d052498d0e490635a881d106220ba3a1c8110e854556041915500951bbe377924924814936027924b801a03f2924c6a70d52270c17c8a30a48f1adc2a752458472450a921c7e90a751bbe37792418d521ab44ea523f8d4e1ab41a2832a8ddf1aa437789c2a3cf19ac34346ef8d3a09ac377817723cd2fb612486288faf20fc3b9c8310fad1bbe921867304d61a7437782c10ee61df441e87950ebe211413c818117da48fc3654bed8d3a445c322865524821aac3548c010a162fb2377c6730d3a09ac37752438d4e1aa451852418b96160a91fc6a70d52307c3558c070a162fca91ec66f0d0e0a1c0d58338a4771aac35386a91462286c2858a10a22b44543b9481f9042207a91cc713010548de6619157193948d68ab8cc0a467107c6ce522f83ce355255dc3350d521ab455d922f21352aee35386a915760bac17c8b7a95771a9c3548af105da2aea918c3390f131e243b9522f85de2aa2916c6710a0e1b2a915c26904f148a66ce84431b49489603386a90d5a4892913c131066548960f281e30042026c8985223824e457a8abc12f22ad488613582f90581487e41e883b2245487613482c10ee620f440d8686a43332ec2ee8cca832748140c9824b243234d40d181a91a16311490dc02b241d149e2938c2aa433092c90bc5950c59485624a91e8a2e7088c1128d2ca2d700e46b18d5b024645aa0c9c24b032618a48b99214a3db111422091eca42b09248bb86a70d5a48540218291228e0ccc0d0808f001e01e48fa521599b6484e0808cb8a4231a9c356813505260cca8b9c24b0c52092435386ad026245cc1998021001a0a449078c390312482e0d78d00a38f02e48e351f5a3ea042c0808c668327064c125920f001a45cc0d1920aa41f00fc02a920d8b9218b2905c6ad133e1aac4d3802b01d632da0c9d205049245dc0c981a923ee30bc017810b1849064e0d481ab23ee317c2e08192a41309a48f351d5a3aa322c0898c8ca40f044466e8113022a32ec8ab8c94a40b092c31452038e76066a900c1cb23ff020c8c087468e8b20a43a250db8056436a8fec6ab0d52357486c8d5aa3f705740cd51f981aa32528fbc1a3035230d28facc69020e32d28f9c7330df7206437d51f1808203928f7c6ab0d52314486c8c4ea3db34fc86c8d3ca3d710f46a151e98072)) (q (ReplayFast.packedGroup 6 0x27404780370d561aa435687171a5a079c0f1802503d2107c69f84cb0efe097469880af044e1d723bfc6ab0d4e1ab455a8b6d05f22bea38bc19719b604b46a2809b01a2474c69b894f19721aac35386ad057a1c5c5828afb0e77142c57c4717813603440cb8cdb23a634dc116812d1a8a47b438b8d3106a234d238bc94f1972017c0888089011e00dc057875d03d207b40f58c6f22e234020cbd1eb0efe065c39d871704f648fc69a4717a3d61dfc0cb81391a8a02b4088803701aa1c5c4148731028614d46a1473b8efe04e48f581970c5218b46a2813d0d6e164c2e48d430a9e34f429a8495078a2e3a0cbc139015a253c088809d011e00dc35586a90e7631dc69d87330e6a206440586e30e2206a40cc8197197a35d402f8083000e11041ae92949a7731dc0568111028604e40d48d750a6a35ca63bc73b04f648fc63b81a51a1531de4a7927719811cee4a781a90e7632f466083451a751cee08881a9006e035438d8103101634ec39d81a522760d1463b88871a151dfe0568111006e480c3bf80d50e2e20a494786f700951dfe0889203242606a48f580ad027a026c04780370d721aa43568231034a06b495c81e32536035438c8103103234ec3bf835706060af463888871a054a6e4a786a90136023c35681e32336044401b8cbd19a632ec0ae8623199a335421e929aa573484c901813d0d7234ec95ac25d06ad484e4a79212a5570af41815203929e4aac90951eb8d4e1ab419a91eb04f60cac90192ab85024a3c91792a7929e330c02f813d01a204ec056809d012a023c01b86b70d561a9c354804b0dee20a436e800706ba107c2918d9d0aa60d841b28d991b360f8c1da522f8136023c35486ad02aa0574917528f9b3e0edc04e8095078a0f446cd92531b31480e19a86ad0d4e47ac13d832b1a6e0bac17789d8a3d70cd405680d1129e044401b8d3b1972017c06a871b10161c448f58083240634040d981af1a9234c4947926ca407253c65c824f1a62221c93651eb8d56196432a864d0d5247b46a28139055234dc96183371576100c6988d3f23d6478e86c85b09a77253c04e808f0d6e1aac3548d3b0352480c65e82fd034a32dc0f281ad19a6188c66a91e32431480e08881a9006e035438d880b0e76480c0d2913aa40700dc08880d50e36202c69d92b9006e06940d692a7240608cc8a786231aca079469452a78136023c35486ad02aa079c8d0c10318e1453e6b381e51a5534ee088809b006e035438d880b0e7606a40d2913b2522222c69d8d02a277026c6838d3b82ba08ac0cd4beb929e026c0d481a5227632f24a7c09b011e1aac35486ad026646844a78d3b1a89253e9638127026649f4953894f17d6112421d8445229e450e2d38dbe929f1adc030806319ba47f424a854f1ac214d44a74beba54e49f49638127026604c40888037256a355466e80ad17d6450c0414beba4fa337435b86a70d5a08d46b385a70a9e35846ad8535092a2fac17d8b24a2874b1c8a192aaa56b4ad49539143258e04c4088809d011e00dc35586a90d5a03f4011841f01aa1c6c40587110f52020c116822f1b3a36942d391b91b354b4611682231ad54ad609392bca54f49f48a192c7024e04cc0988111006e368467b8d63015a018411692a701064aae38788190e324ad2953c133013a023c35586a90d5a49cc9538dcea4e710fc2218dc30b4e37928a1d273026609ec8d08d452286349493e8d6301d20bf404e809b012a023c35586a9036606846f180250b2a107c6f292818bba373a939d1a10136023c35586a90d5a49cc69dcd3b255634b269dd1a123da4b1c0988d37250203a417e8111006e018411680830e161c3c41488190dee1e9c69d8d3f0bba35348dc8d3d0b26352402583dd1a854b3e01b83d7009534ee8d091ed258e027404780370d561aa486c841f1a7a0d741b6849507520efc69d51ed8d561aa48f652cd846a359a68ac09d011e00dc02386ab0d52346c86c841f1a320d741b684951a2a0ea2939c27b0136025404786ab0d5a49cc0d05143813602548a152cb8b4e165468c81b31b8d4b261df83aaa58f455c0998cad255a04c464e91a1192649f464a822d024e32340568111006e018404187130fc2203438588290f764aa465985950b4e32c46528cab07964abe29a8460a5531b1430452a7883e008c07e51a1a2ae46849579157234206a464b51a1a3424aa404d8037035206949538d06a57711248a751a181d20bf409881a5035a468495d8d112562368a95dc127034a06b49549157026219643268195055204cc01b92a725754b163118de2a56f4adc67d52c38d561a9c3568ae305da2a8a94dc08325361c3a960cceb21b233a295dc6b70d4e4afc96186b70d4e349469486231a564b0468f51a1824e06940d692a922ae04c432c864d032a0aa48d092bb257e4b14681825d24494b1609381330d6e1a9c961c1e51ac635943118d671ac24b062a786c50a6a2ba295fccdd03ca336295ec0ad016233ba95dd2a9257300dc953d2a710161c6c95a52b78c4633f295ac111006e03528d0d2a90262044401b8d1103ca35548d092a6a55303a417e8127026604c4088803725520a046728da1035206940d68199015a35ac6888da303ca355403092b1066a188c6d28d9f089214d48bec08322fa050a958c1e51aaa027404d808f0d6e1aac354888b0c46) (q (ReplayFast.packedGroup 6 0x34b42a78d4324db0af429a8afc860b2aec094817919b602b44a78cb900be065c08880370e2e35148f680830e1620a43dd83050c4635246a1922f8a6a0f74230417982f20c1438b81a9035a4b146ba4d778882373269dc6231bb933ce6bb85931ad905e669d83050bfe2aec0948717129e06a40d281ad24da4a6c91780ad02f210ec6b94179929e0c1494d805f157604a42ff926d032e044401b817919e54a6e65e862319a549b695b8cde99e70c1455d81290e2e48bc6bb85931ada33cc6b9522f8d521adc35586550c9a1ab431185b11a52153c6ee90d903ca14d46e88d65099645c615e8b2c9a770c1455d8135035206b46b586231b45065e04d8abb025204d40cb8d3b04620894115923719ca35549178d6a9a77026c55d8129026a253c65c8cdb1a6e08b41138d2d1a7634c2182cabb026a0c145f5cbeb046608d469b4beb9a9a08c46d24305957604a41828cfd129e040466a430597d62aec09a8717129e1aac35483051a8a368466791711ac60af49368443088e46be8d78dcea4db45c46b1815d129e333c02f8111013a023c01b86ab0d52020c386870f105620643a387a7039e17748e9cdcf21b2107c6e1835d06da4b246d951718136023c35486ad03ce32860b281a51a490c165f58abb025204d408880370d721aac353844922e20d5c18291d300be020c38788190f4e328494d8cdb1a6e34fc69886c524d94a6e04d81a91a0f0694683526d866e132c5b651d3929e4952182d171129e0c1492a517188922fac4a78111013a023c01b86ab0d5245c417e8cb923a6466c90c808321b2107c3878cc906ba0db440c8cc50f4e4b228e9c94f03ca069465b5171957604a4182917119b6069495f517188922fac088803700be020c38788190f4e0c14650871110161f7c55d8135013645c493686c523a6132c6ae9291020631fa936c09b1aaa48be9489213820631e28e9c1110a2214d46b0809b252207940818c6d834a31b28b8cd2d1a774a449364ca1813a026c04780370d561aa43568401083e00941ae836d03ce355c96491fc860b2fac047809d0d561aa455d813502521124088803700be020c386882b0f621c4440587811942107c1ae90d90e1e20643d3830519de33a4680c3c507550c1638b8abb02521adc2a786a90d5604d42248111006e017c041870d10561ec4388880b0f02328486c870b10521eec35386ad1a021b1415e8305027e2cd2680cd9f1b3633ce29a83c508b5328602f844902220a0c6ce84cb0817177420542838d561a7435386a90d5a1b1415e8b3306122ce426584c9098a176c2ea8d3f04fb0a0c13e908e991b17745984beb957604a495e4abb832e026c04786a90d5a324c55d8c9503ce05940d28c8e9577065c6498abb17d632ca645c0b119552fae0d481ad192e188c6584abb832e324c1158717195a4ab44a78c8b00be044404d80370d561a9c3548abb194e132c2ee8c090d8a32748e98c8d015a020c386882b0f62102a55dc09d011e00dc35586a921b2107c652835d06da32841df83ab0f4620a43cc837e8e2f065c09b8c930352325c0d68cb10c46253c6458139193a069464781e5192a0af438b805f046204b464680ad022200dc55d8cb30d56195432686a9039e1d1c2da882b21b21c34653844301052aee35586550c9a1aa465985b50bba436465347178136023c35486ad02aa05740f38c94832f196432680d1032e1c5c55d8beb05d20aa46794cfb8d561aa42218447258133ce1408231129e044401b81a9034a06b46798d01197a32dc0f2929f197533ce0d281a9050208c4088803719e6337c95f815d057a4a741814cf3834a06a4140812d19e6484c6c883511ae933ce04d8cf3057a341c67d835101d61dfa67dcd5303ca342a679c6ab0d5a34ec5514beb8e2e065c068894f01364a545f58cf319ca330c02f81a9034a06b46be8d6b06a245c2679c09b01a2065c94a8beb0e2e474c4a78cb500be04440d481a5035a338c66f92bf19f633cc91f4abb832e03444a7809b15764a549178cc323a632d294ac12d02723392917c05f15760cd438b819701a2044404d86a70d5a2fac0d481a5035a45c48e9832b19c6337c95f8cfb19e709ec95e822b256e11248f4848d19e61a4c95051718222022404d8037245e35ac6888da304c607944458623256207a46aa8c791b4a08ac05284492401205641888150c812fae6d091d319ed2aee19a8717032e03444a786590c9a0ba414082a925862aec5f58d0122e2484e02f82310222022404d8037035206940d68d751a4a378c13181e51116188c0f48d63190a37946ec815d057a029421e91ff039145c61408231025a017c8b88ce919de044401b86ab0d4e02c41e284392407020c38591eb9052148c3dd91ad8a5e11828b8c12d00be044401b86ab0d524364675840319de02c48d1513b903246b2680cccf025a32d25f5c28125860cd4356913b17d60bb46804beb929e1aac35386a922e212542818cc915d243645f590aea2e31a9c56c513ba58603ac69dc6a70d5a2ab4680c50b15411c5e0cb80d1129e027404d808f0d56196432686a70d521ab465c8cdb23a604b41548d371a8a1c5c63b84cb1a7e436420f8d3d004a12540f38d2d057a2a841778b2a98ef1aac35386ad25860bac1778b328e2f065c66d812d1a8a47b404d80d123a634dc32c864d0552253c65c805f0222) (ReplayFast.packedGroup 6 0x4041428cfca4e7345421b8ddea29b453409c817924fa46c49399295a54e4b1a939d14d236212444a7817924fa466c08880370d561aa4041870d10561c8c3a387b12342491486c810119fa4a54675908f99f6423a922c10119d146860bc927d09222aec6ad91a1110e340c0d9859b1ac946c62488abb02f2169c674810318fa221c965514da362253c0bc927d233612448f68111006e15cc8a6813b245e35e411780830e1e206438c86ab0d52132c92290d9020233aa922c0eb02221adc35386ad194a4b14281850b0a9e2cd2917cabb02f2253c09d91870922169c6c1514d82f212448a691ed8d561aa48f592bb1b8649cc94f51eb8b4e370c21d8dbea29b05e493e84910ae604d4632822d129e466c088803701061c2c41487bb198a45348d8c10119ed453663282bd099634546ccc6c50d4e1ab44ec4d158d561aa48a64cc5892205e42ca85a71b8633a46e3922f1b7d319635586a91b36368486c84cb1b3915ce8fe84cb1ac512464a7817924fa466c0888037092215cc6328cd5197633141178082991f17746ce4c6598ca491463291b10ae61244647813923da3452632d1b118ca12440bc927d0d561aa409e812b23d635546d28d99193a12546ce85dd09962f82963cd55045e36928f6c17924fa253c088809d011e00dc35586a9027635e41178c951ac6125426592c51aba1c6c20f880b06ba0db43d483a9077e355a8d8cc650ae612444a7817924fa466c088803701a204d48f68d551b4a08bc041870d10561ec46cc91b11b3936664a7817924fa466c2b98111006e31942488da51aaa08bc041809d011e1aac3548cb1883e32c41b68d98a48b323c09c8491191e35e409a817924fa1aac35386a91a2a08bc64a8d63092a2f843018be49a2b323c09a8abb02f2461c2b9894f24fa466c088803701061c3c40c871919364b1424a8d90991f31940808ce498cb15cc248894f02f249f48cd8111006e4a9c041870d0e2220ac40587230fbe33149638129025a31948cd80ef252e0af464a8d630d8a12542894c65929e05e493e919b0ae6044401b8491254e020c66292c7025a04a4388880b0f021c3c40c87a70e1a20ac3a38abb012a03ac9698107248a319496181e9039234540ac8c8ea5870274044808f0d6e1aac3548079002200c420f842898cb1a9c35692c31912125c6325245a4fa4a9c44392452586322413d92d58d8a0c2268ac94f02f249f48cd81c9039a05646958d250bba3452969c6a70d5a359c64a84971ac533162b98491129e027404786ab0d524ae420f8cb106da3312964d2c9259b0af407752c982023372963c94f02f249f48cd8573022200dc24892a701061c2c41486f7020233bc1e2804a84ff17542ed827ea58b00dc06b52c3820e3212960c6ab0d4e1ab45998b2b09964afe24a8ca6a57305e493e894f25630bf4956d21919a910362ee840ca34305e493e8cdd129e468465d52a7845a4b32658c70f10321e9c1ae80372591160613d81a08ae7124422384391bbd12461d18abb02f249f44a7809d011e011c35b86450d56195435486ad0b2a1244222843f087237646b08ccd1bba373409c83cb083e367c1b682bd07f616046d78433161e15cc4438d1e892302740bc8595129e49f48cd8111011e00dc65884911bba0f14950845c892332c404e86a9129e05e493e919b0222023c01b86ab07964a849538491255a0eb41d5849506ba0d9420f8ca7025233aa956d19b02221e9c40c870f010608b422e8d60892300dc047809d022205e493e894f233632c41e592a1255a04b46b184911bb14ab69538037011e0274088817924fa253c8cd8cb107964a8466e8cef092308b423080830a5e1c543d58490a54f00dc047809d022205e493e894f23361a9c65883cb25421aac95392ad08c214bc24887a710321c3c041822d0a46358a248c0370d561a9c1d583650a461242956cabb129e33340d98d1f0206221c64152a7827a00dc047809d022205e493e894f233632c41e592a105d22aec04a850102764abc0d98d1f1b120a5492252a18d561aa43df87c310321e1c3d387150756020c1ae8365045a107c6ae51d3a33632ec666822d19bf14d48494cb182f2165408891d31b46377409a8139078a32c466f8de2a3a700dc1e591d323d64a846728d9f0252327424a83ad0f47446c3d152a1957605e48c3812b19c547ae94a8da1025633da8e9c3cb0d4e00dc35591d30a0204e48f68d9f25420eac8f587a2a4a3494423052a1800a4a9a8e9cabb02f2474c6d09233a30e36428e9c3cb022200dc919813519be474a919c09d011e1aac3548d9f0a6a11843df88190f4e0eac1ae83652465474e09e8abb02f2253c09d91871935431e37d87be99bf00dc24a80d7218e0eb2639cc7319bd423e2ee840899f708b415e800501de10140e745d9804a068224bc4950d8a2caa142c4430509124604e808f006e1aac35491d2850b1aac3548cfb08924a8213fc28504fe423a15dc6c5099617642e980ef0a22144c15d84f3092e124484752a1888e04b48d7529fa1b2373a94ec00508112aee55d8628a38b47146e5843f1ba547b66d0813719392aee90b81788e2f1c2c0414305866e0af45234197a5a2089c6aa4179929e044404d808f006e1ae435b86a90d5a1c5c55d81350252065c0bc8cb919b634dc6a291ed00be02b418283571a620cdc3ae81e903c6)))) (q (q (ReplayFast.packedGroup 6 0xd741b68db3077e376421c80b108ba425496b4ca1892e328411e824725b1328624b8dd902f21a9c3568ca11ac64ae408e919d0226368467b833322fe0a6c96ccd750352351295cc6a7092e373c0bc86ad25b6368419992b925b2340621b803706ca340296dc4370162017c01b822d01061c34387882b10321c8c3a387a719f64b5c96ccdc30b4e164c6a281ad1bc54b5e01b8d0099431aa424b86ad00d23282960c3451b214ae613d8dcf086e02c402f80370f4e1ea440c880b0e1e1c6c041822b1a8a47b614d80d525a5446e041911b0e1536a635486ad19431d840f38ca11a89125e24b8247047a088404f809109961aac3548c8f21b2107c1ae836d1b5246866a18daf835235ca6d4c11f00be00dc058843b129e020c6d4870b07a2446a647d2b91add125e24b80eb02f21adc35586a923da323c960806b21b2107c012801900220db40508433017601d405e854f0c5a17042e4818d23424b5c1e283bf1b5d4b5e35386ad162a141458652c18d4e323c0758497099605e435b86ad1b3a373419792c122fe4a3c2a78ceb258f14d447452c18c5a35bc2ca92b9835234fa947d0f5068a45ea647c0eb092e47b4265811f00be05e435b86a70d5a10d4229844f1b7636746478dcd06664b4c96080b104f6125428291e9164a088c2a7917f1add47b626581790d561a9c35486ad23da4a3c0358abb083e35846aa91fd00320d7419790f5129e18b46a7859522e54a3e0bc86a70d521ab46ce8d5d065e01a43b081e31a7e09740d48d6ea3db1aa43568093089e09fc6ae449782f21adc35586a9092e08b48f6806b21b2113c20f8025003200441ae836d257202828f6c497045a4a3c265811f00be00dc9698dcd016210ec041870b0e1e20a440c87bb0f4e1ce49398dbb0b4e34fc14091fa892f132c35586a923da125c035844f0032107a63fcc7f04360c160f68304a51f01040bc86b70d561aa424b822d251e01ac86c844f083e0284012801106ba0db495cc43300ea02f431685950b82063495c8d3d257b06a46b652b9929e347c0d28d42a51f132c08f805f006e3734058843b01061c2c387882910321eec3d392731b76169c2c98d3f035a3742939c43b016248be01b83c508c2140c1d652298d6e10ba24bc4cb23da2aec24b91fca3db1aa43568d5d23bf01a413fc76104fd46c600c80a0a343319468c8d6d213707ac0c94c8f9b3a09249088d8495771ab403486a90486079c01286ab089e107a24bc4cb02f21adc35586a90d5a1244035844f083e00941ae836d0866125c4a78d610486079a4a7c05f01620f1436f44978d521ab411082270142079c05e8d4e89231aa43568d5d00d21d84121827f83ce34fc0b281a51a3505e64a7827f0162333413f80b102f21aac35486ad092204ac096849723be2aec8a1909b191e36846e78de5057a3232647d09b157609fc058849723be124409586ab0d4e1aa435691a116622ccc8d886c5191d46c60bc827f0162125c8a18ddea3431244095827f0162426c15e8d9ea13705e413f80b1191749f46b04abb892e09fc05891df1b9a1244265827f016204b46ec45d98d561a9c6aa8c951ac6359c24a86c517c9125e2ec8491025a04a4095827f016205e493e8d611956367c15e8ddf1bb21a9c35684968bb312440968129025609fc058817924fa322c6b085d90d561ab46cf8dd9057a125459145d982f249f413f80b11ac212440958d9f057a1244094827f191605e42ca812d074602c405280470d5a37646418ddd099612541e58dcd1612108c1fd4491a57a09fe0bc894f0d561aa4248827f199243642d392b884ff12444a7817924fa466c088803704fe1764094812b025a45348f680830e1a1c44415880b0e461ec43ef8abb0b4e1aa43558abb21b2426c8d080ef057a48ba8d0d2cd1b49426e355869d0d4e1aa46aa91fd192a358c6b386c50576302255dcd5b259a366a2ecd1b10bb204e413f84910d561a9c35486ad23422aec84d90d924520af45998b310c0249ca84dcdcb238a10f48ef4abba34205e424885d90272453413f894f24fa466c088803701061c2c386882910561bdc39180ef057a4a3c02545d982f249f484d85d9092245346bc822f15764a068c38d52a13717640bc8abb092247b413f894f24fa466c08880370106426c8c38d79258e4a0435486ab21b2253c0bc927d2336044401b80830e1a20ac3d8870b10521bdc13f92d7081a361296bc09d012a00dc1ae83b5076e012a963c4911b054a060bc9151a4fa354a84dc70d10561ec48cd86ab0d521c548a8909b1b36491686c922f8816367284dc6ab0d4e1aa435682bd248a2ccc59890d9198b1b1494047158d561a9c6aa8d631ace1b1450f45d982f212448f6894f24fa466c0888037198a48bc3e181350f0e4534142c715010509fe248894f02f249f48cd8111013a026c04a808f006e1aac3548285025204ac0968c65229a15cc8f680830e1a1c44415880b0e461d1c3d88781258e176486c92cb25a60af434e84f1211e373c26486c5213609fc18452d3995a132c65352cb9bca132c68a45d9a4fa15cc15e86ab0d52372c6e184cb0d8a36ec184841f04f61762963c94f02f249f48cd8491050a04ac8a68111006e04b48f680830e1620a43dd85950b4e371c6df83dd08b945368a6822d045e366c2d38da4a29b49f46aa8d5b0b4e4a9a142d14d2362) (q (ReplayFast.packedGroup 6 0xdb400c8239014202f484f476184fa05e435586a70ec210d429651f38caa19348e592a8a19b47cc0a147618ec208b408e827d00be05e401b86ab0d4e020c386882b0e461d1c3d890cd25ce423c96052e7a19a09f40bc86ab0d4e4b968d6852ca5c71aac35381790a5214bc90b8dc7a286169c311846107ba371a948c623035a37728d6c45108aa372a866c27d02f21aac353852d0ec208b402f811d006e020c386882b0e461d1c3d89291211e37341e2805f023a00dc041870b10521eec0808ceb235a4332970c3a325bf195432685b4a11f047402f908ea553188c2d852918ec208b402f811d006e020c38588290f7609f46d781790d561a9c29691ab88aa377a6d7c6ab0d4e4aa23b0c27d1b5e1d828a0d1ab18e136be35586a702f246123b0c27d02f2125c8a08761046a047413e805f02f200dc35586a701061c2c41487bb1b5e49f494892bda4fa1aac35392bca5bb05e48db52bd9ac24aa61e292509b5f1d8411a811d04fa4aa495c8daf25794b068968dbaa57b09f495e81790d561a9c8968d3ca57b05e435586a7225a4af26d7c235023a323c02f81790d561a9c6d78d312582027c29652c180d21aa435681e702ca482a6d7c03701061c3c40c87a71a0236ba95cc06900be00dc041827d02f21aa4356823703ca36640f181e703d2055495c91cb0e1620a4380805f00e231f295cc05f006e020c386882b0dc24b040d292b91a7d4b06386882b0dc2017c01b8d1b25730d9400352a9846a017c08e803701061c3c40c87a702f21aac3538d5d24e64a468968d5aa4e734046b0476184fa125c3b05141a39647123b0cd6700d21d846a69141229f359c03487611a9a06948a74db39b6636ec919c4371b7d36ce21f84391b99131611382311a61125e35586a702f20c2622a852c84fb125c13e8309098a36a46d08b29965236ca6d4d23300be047435486ab21b249cc6f28dc3088e08bc01b80830e1620a43dd845d1bb1131613e83091ac601ac3b08d451b521312939c6a90d5643649398dc29b5301ac11b8da8a4e70f146ec430984fa0c24919c0b11bb1366611b92908613125c13e8dcf061236846cc8db39a8a48cc3144d9984fa2ca626281790d4e1ab411d92c1065d0c2624b827d1bca110c02f8037023a08d4041870d10561c8c3a387b1061249f48478d628613125c13e8de50886017c08e8037046a020c386882b0e8e35141848d630bba0af40ae81ce861309f46a284971bca110c02f811d006e08d40418309098b06a46ba430980d21c2c414870104fa017c35486ad046e4a440f18c85050707a4038427d892e09f41418d99061202b40588d9f1b6618a2184c4970c52125c95d805f023e0a0c13e8b291b32253c117803701061c2c41487bb047203ac93986a90d56436435b86a70d5a13148f68308a4e7367c908d1871b1147b61e2845c9b33047c02f82bd23da02c46cc8ddea3db08b495d803701061c4c3f0880d25524aec35486ab21b2372c6ef91df806e020c38788190f4e1c2c41487bb24e546c611d86289b7302b405780b11b3e35cc6d9d17f19dd0c266cd917f19d2153c18444c58d521aac86c81790d4e1ab42628da59b360cbc1a28d829653125c32686a90d5609f486c86e58caa16d2301c36d017a10ca264d1b1083d13161e2850508b50a0e35484972576047c02f81790d4e1ab4141894f099249f42b98d55048a0ccc262827b0536325424a91e901d62ca43018b2a89930a0c37284c9048208dc644cd37035235aa264c6e5092e0a0c4a7827d02f21a9c35684c509922fac1148233065e34c41a28d3489931aa403586ad03ce05940f181e92576047c02f803701061c2c41487010991253e6bc8da48dcb0a0c35486ab04fa436424b92bb023e017c01b8d671a5a3554119894f098a1b94644494f892e359c69682330ae609f403586ab0d52027c20f835d129d322638c81790d4e1ab4199827b22d632549088d5285070a0c6448237092e18a2644c27d00d61aac3548283013e107c1ae82210ae6253e4a78d608507125c262828324fa15cc636d27d1ac20f1495d805f023e00dc953911a898b02bc05280b11ac235cc9488c828507125c1748beb04fa4aec08f805f006e020c38588290e02131414144c98c524a440388c6d18dd131636284972576017c08f82e917d600dc13f428380d6017c0bc86a90d5a359c0f181e91b7201c4644427f81061c4c3f0880d0c1109f624b84cb2576047c02f80371b9a02c413e822101061c44405878104fe35741418d9d048a08ec6474283850608e4314428389960a0c6e9427f846e18a213ec4cb1b9a02c424b8dd3098a132495d811f00be05e401b86a70d5a09fc6d98d5d045e020c386870f0e2220ac40c880b0e8e1c643c0827d0086477c6ce833304f647b28efcdd30d4e1ab415e86c511fe02842ed80c30c51176e6e686b70d4e1ab42a78ceb061314d459a427d82f21a9c3568d3f04fa367484a832e84fb34fc0ae822f023e017c34e82bd0d8a07240e783090bf2176c13e4db38d521ab48ef427f8996373405884971ba64aec08f805f02f200dc35386ad08ae0e8c13f8d5d045e020c388880b0f0236cc6328333065e425469f82911b0942560d48d85068a35ba6d9c4cb1ba60a0c650c59b0c490a0e08f822f050509fe04984cb0d521ab413f44978d561aa424b8ca100d64364227841f1b86) (ReplayFast.packedGroup 6 0x4a0464e8d0b057a2cc42ee86250b36370c2268dba9a17358c2288d5a993b49f435586a70d5a1b145998511057a14bc29a814b19b931b6002817918da047408d8d0b193931b6002927d0c2a4a54024805f006e020c636870d10561ec46bb8da1089a36748a7c365080d35de002927d0c2a4a5402f803701061c34415872318da01249668d3ba4fa358c38588290f764af2636c3c50c2a001402f8179006e020c38788190f4e31b469d8d0b9a1635f269dcc9d092a0eb2636c05f006e020c386882b0e4601249668c6d0009342e0218295249e00840734ce3823a047c6d04c6f8d6e04f429a854f18dd3316672822d19b931be35586a70d521ab45968bff17f6071417d8d5481db1c3c40c87a70e1a20ac3918d0125ae03b46ce496f82f21a9c11d86ad065e0d148bf8ce2800b0014356823b02f21a9c19783451a6a05e4353800504761ab4197834522fe069467192771a1500160028d9f000a01240bc86ab0d4e31bc21a852d086a1aac3548cc5257637942238443253e25ba662c6ab0d52461486c8d771bb131be6628c6f25b933160028d3b25222fac02486ab0d4e1aa435692df074643648a792fd057a2cc46628b32a5fb3764022804902f21aac35386c512e64bf405082371ac14bf606192a9020633ba8a7c11d00be00dc041870d10561ec43a387230092453c97d8d14a5234a446a14d3b800a012435586a70d5a34ec6ec8d431bbe1b1459982bd1ac207940d28d1ea5f733ec2034d3b823a001402f8037089e114c6e68d431b7e0d9411880830e1e20643d383ab079634ea97cc7bb08c14bde3d282bb90561ec2002c00502f21aac35382bb0a594bce034823701414ba615e88e4857731bc002d2e90506001469b92f31b350a0e35586a9087610dc8d74005800a4ba4024817905062fac15d896e876b030c05042bb8d521aac86c805f023a00dc04192f7076a0aec08e805f00921c34415872325990aee386882b0f62012402f82ba876b0edc022835d07694bde38588290dee012e01b804a92df1aac35386ad1b86372c3628b3312de0af46ad8d49846e34a2141c11d0092017c0bc80370d561a9c35486ad230a08f402290d90c4634a414192f71a8a352469683dd045a0af40418b330e1620a459187bb0a0e118297bc11d0092017c01b823101061c3441587b108160f742038dd0881700dc88d4283823a017c01b82831a8a35241ee8d2d081608b40414d298d521ab403481e319b7097c050440b82f21c2c41487bb08c24abc2978cdb0186052a141c11d00be00dc11880830e1a06b40d2882b1ba234a4391874719f607946b24005a5d2012402f80370d561aa4049809f086a00146d08d9b023e43642298d9d17d6253c041870b0e1a20a441587010f620a0c2058d5485071aa43568d9903c60a0c63c52f38d521aac86c86b7034a344463ec887085d001621a92e90092017c01b86ab0d4e1aa4356811d18fa2fac041870d10561ec497990d92502001415d82bd081a2ccc3628dce85771adc203927323f900169748037009231f421a805f023a2fac041928125e605e4386882b0e461c4440587df0d521aac86c82bb0e261f84406870f10321ce400280ef03360be430452818e1a20ac3a38723023a017c68a914f19f64bda15dc11d086a017c355869d0d4e1aa46a28d3f1a9a1b1460485110a5e14d415d8cdb2502324a97bc70d10561ec421a804900be101c68a52f586a20522979c0490d561a9c3568dc31a7a372c3628b33057a4bca63ec11d086a027c049805f0d521ab422784531b7634f411880830e161c34414882b0e021c8c3a387b1080e33ec6ad8d9903c60a0c63e52f39ab606940f28d18a2e31adc2a780490d561ab46f28cfd229e14d48b852f190561ec420352c98a5e4a0604680990cb21934072815106a20a82939cd99085d481e04c80e11b73047404f809300be1aa4356802103ce4b22076c11d0092017c1b280ef057a1242024c0491b7203b28e1c083234a035a679c62d0b6e164c679827d835234f2076c27d0d561a9c0bc80ed0a5946561ae83651b0a37326d7c0e90d4e1ab408991d519ca369614d83329b1345fc6cf4d858d561aa43b0c06b083d03b613e84550c5205e4353809f0d5a012413e84511b4a09f422a862902f21a9c04f86ad009203b46cf832f068a3622076c27d08aa18a4024827d089a470c0768d9d230e3612076c0ed009209f422a894f0ec211442ee86ad0d520f1458886550c9a4652076c43500be012413e8455129e1d84117803701da020c38588290f7636ba8e1c27d18df115432684510dc91d8613e84550c5201243b0927d250235523b0c04904fa11544a7844d086a027c049805f02f200dc63792f10ec236646aa8d2d22fe08cc939920723851d860248c790ec245fc0898c68a5e31adc95cc06d085d31be35386a90d5a35746ce81e304ba0cba3b0c04904fa11544a7844d086a31c463782332571012613e81790ec202c402492ef8a024732976c4511b7d01263b080a50162320c03280af1ae6028c0bc804925d24bae02182390141012613e844d00914ba61d1918525c14aa66418d991ac1461632a864d255101263b080b1014a02bc03f827d006e46ac6e68d7319060d946cc8d61211e20ac3d280490755423e39187470f62423a3b0c6ab04fa1a9c0bc91850ec14b9e1e8845aa58301ac35586a9083e))) (q (ReplayFast.packedGroup 6 0x18a40029217000a33cc0028629078a001402486ab0d3a1a9c2ff80ed05d218b42e485c70b6e2e8483d8b9e81db00140e2921702f21aac35383b5000a017c01b80ed25a2020c386882b0e460e1445682bd035234da456c0490923017c077438580be00dc00292d101061c344158723037e012493f80ee81db001424880ed098a089469b40ed8922017c01b8083070a2aec0764491800a35ac6a78abb092107160028629115a027c0bc86a70d5a11540e28ce31b4a46720e2c44f08aa22b493e809f078a00140248179006e1aac35386a90d5a3224199827b05220a6c6468d310446325c5f081c5164534c61e2805f006e020c38788190f4e1c648a88d911a764afa64bcd75092a325a646c3a31ac6357464a836522d6125438f87ab075132261e2800500be00dc646844f115a49f4002804900be00dc6aa8d4f1aba089c6a948ad800a18a40028455115a047c96c48ad800a22b40df8c8922e608ac6984c8982f21a9c04f86ad19120cbc2278d3b212a34fa69dc05f006e341e041870f10321e9c68048ad8d5a027c049800500be1aa445681e702ca34ec68382252415341e04f80051a0d34ee227803701061c3c40c87a71a7606a46808d3e9a77027c683cd071a61322622780051a763224248c0050092017c01b84c50922354e0418365075934ee1e2800500be00dc646d2d1223522b66a78385835234b2002c179000a49f41c28435115a34ec8a192bb1aa6253c2218c8c9aa74aec024817925de31b269dc8ad086a10fc2228c8d8d561a9c6ec8dcd258214a2456c4350d561a9c21c843d086e0a0c68a85290b4e4b046dd4385800a08e40bc8385115a04746c48dae915b0e14002823924fa017c0bc80370d4e1ab44568c8d066609ec14d91431af2358411780830e1e206438c803701aa32aa646c8ad070a001493e80491652450c6cf8c8d1ac232c46ef4b29a5da2ca46b08c9d1b3e31b4658c6ab0d4e1ab415e86c5166532766ef8b2988a636fa456c385000a48441c2800524fa017c01b88ad193a4a540418d9f1aa6017c002927d070a22b45948c9d806e188c6b08d9f232a377411683cb237d22b61c2800524fa017c01b88ad19164a540418d9f0e1a20ac3d883851916001493e804900be34ec658844d235610346e64c8b88aa3762456c385000a49f40248037115a367c1c28b2980921aac35386ad16520af459986c51bbd2ca61c28c8b000922b602f844f1b9a367c6b08365045a020c1d6d2f10e190e16002823902f21aac35383ad070a04746d7917f076b14b46714385870a00141d683b5230e4b746c843b5870a327400281790d4e08e4356832f22fe0eb402486b70d561aa4280854f25224a3c12e896b038622b21c2c3ad000a017c0bc8037070a4534041870b10521eec1da8b29191a36848e58d9a991b49f402481790d561a9c2968c6d8d561aa43568dc31ac6379486c82bd191a373a594c5a725c6370a1dac05f006e00141c2914d01061c3441587b10e1620a43dd927d00921aac35483b518da35da1dac3ad000a08e493e8043009205e435586ad0b4e371c6cd8d5b0a6a0af467488e507690e161d6800524fa012402f8179006e1aac3538b29070a4a54041870d10561ec46a98d55129e36842068529258236726a9c70d10561ec4002927d02f21aac353852d1963012402f8de51ac636a42068dce870b0f141d1800524fa188c96e8da10092011c35586a90d5a358c96d82bd070a373a594c3ad000a49f4024805f006e1aac3548b29252a020c386882b0f6231b46aa894f081a36740358cb098db0eb4002823924fa010c02480e902f21aac35386ad18da030c05088e512e61b1494b4c6d8e22202c3ef8501000a49f402486ab0d4e1ab48b886c51666144415e853519b92ca61e283ad000a08e493e80430092017c0bc80370d6e2ca46368ce50186028464dc06500d610ba636c50118de337a594c00504720eb4353862324fa010c024805f02f200dc35586ad1652030c050806b11ca25cc07682fb01052ca628083c50746012402f8037008e1adc35586a90d5a153c5948cc519ba020c15e80ed070b2394585841f070a0fea594c6ab0a6a4abc4b092a0875b001411c927d02f21a9c3568c6d05d245fc19991871b5e09ec14d83ad165235e402f80371aa608bc041870f10321c6406a8c9a9653114c6c143ad98da00140bc86a704721ab4199829b065e0cd4174917f1b5e461c93e804900be00dc35592451af20eb4594844d193a08bc041870b0e1a20a441587310f62148c297840d028633aa206c365081945461d4836501b6329a64ec005230e45421d6c3c50092017c01b8501193a08bc041870f10321e9c8d383aca48b31b4002918708aa3644636800502f21a9c11c86ad06660a6c22a917f0d6e153c1748daf24fa012402f80370d561aa464e924501064a440e2929f98122fec2838be0a5231aac35386ad16662cb42838b22a48b113c636800502f21a9c11c86ad06660a6c174917f1b5e00dc38788190e324914940cca724ef125406b52458e1a20ac3d8804900be453a64ec6b70a9e1aac66e8c950a6a12545ee4c6d98da327408e8ce308a2366a64ecc6d000a49f430a92950092017c01b86ab0d52020c386882b0f6232746bbcd551b3649144a74c9d800a49f430a929500be00dc041871110161f7c636808d009205e435586a90d5a) (q (ReplayFast.packedGroup 6 0x436420f8d9b086a113469d8d9f1b420f140919154880b03b464482371aa903b617d81790d6e1aac35480ed193a49f48af840500d6107c30192ea993b03b400281790d561aa43568cf3193a01ac86c841f1992008c07f4c9d99e60bec076817922be00140bc8cc9080a01146a44c8d82f2457a202c005256103b617d800505fa1aac35484051a0e25bc646927d254e32ac64e8d610bba03b2655c09924fa34a48ab86ab0d5a024c0bc80ff0042341c21a924f04f634ec6ec8cab1ac2125403091e89a5300146664c8d800a1014683896f013e024c17d81790d561aa43568beb19e633348ab80ff0042079c8ee8d3b1919341e04f8093000a0bf40bc86ab0d521ab48d5844d199a373407f85dd0042079c6b04cf38c9a0bec32a83a30b69101621a809901260bec0028179006e1aac35486ad01621014679896f1a5249f49538d0722ae03fc0108d31080243648fe8ca500c2020c927870f04f644ea698cca108ad34a6002840519e625bc17d8beb1a5133ce04f8093000a0bf40bc91ad2396113467985dd1b7534a60588435013e024c0bc80370d561aa43568d0722ae03fc01081e7191a100486c91fd1a7a329403082812345323621a800505fa00dc646806101061c3c40c87191a52177469f871b194d34a601b8cb30e363532646c435013e024c01b8c8d1a5a32540318281010646948fc4d07816210d404f8093000a0bf401b86ab0d521ab46648cd521b248646658d9903c6018c63381e90bb3020c8e48070880b027c04982fb000a0bf40bc86ab0d521ab4202915701fe00840f392a70bb211346838cad878a02c421a809f012600dc0248c8d00c245522ecc2fb080a455c97080990d561ab4049817901fe008404f924f04f61aa40f392a7078a02c421a8005006e25bc2ec800512de1ab404f86a901261aac0bc840501fe00840f392a722ae02c421a80371a520184041870b0e1e20a440c87bb0f4e1c6491780d5195934a6356809f0d52024c3558179080a03fc01081e7254e02c421a800512de455c3538d671ac63254362849512ba477a683c1211966329c3a5c5dd19291c6e14080d48bb31764030911a880b0f140588435000a0bf401b8cd5046a4b8493e919b243211346a142fb800a05e46ba800502f2341c17d8d010e36101400281790086169c97590f51992097c07d440585f6188c202800502f219643269185008a43d424b82a922ae1d2a38dc3a308720f148c292dd0e35340635b8c9a8e3700144b7927d008634ec0bc803725d643d4061825f01f6333c8e98cb485f7101469d80050d561a9c3568435089e11544b78d290e3633346458dcd22ae018c655849517ca2c8c17d8d009a53001422a896f08a610d404c80931a7608f401b8cf31992018411691570106329438788190e32035469882811a791c6e002845512de113c21a8093080a34ec11e86ab0d4e1ab438d8c8d1996373c030822d22ae329c24a8be51646340617c91e88e3734a493e800508aa25bc21a8d3b006e35dc8ab8d0100921ea4116880b1ac6325438d92769aef34a493e800508aa25bc21a8d3b197608b40244d29800a11544b7844f086a024c69d823d1aee34fc6468ccb1b9e08c40308d289aef001422a896f086a024c11e81790d561aa43568d7701fe00840f38d79045a360e1188d2c9af334ec0244d77800a11544b784351a7632e41188048880b00140bc84051aeb457c6614405800a05e4683800502f235d42028c978b4e457c66444058d521adc355918521b21014205c065085d101635486ab1a7610148c290d9008a35d411e8623192e08b4030800502f200dc8f980a112de0a0c06180830e1620a43dd8d771ba20f742054d778c4634ec2ff90ab08ba0f746f18535256d35d669d8405192e08b40308005006e10e41e292dd1a8725bc88d4d3b800a05e40588d07a2be3332202c00508aa25bc229844f086a02640498c97045a018401b80830e1e206438c84051a62341c6668c8b22ae49dc6554d31800a05e401b86ab0d5a33248ab80ff194a008406a827b249d341e00280370092332c6e791572501101664b8061045a001422a896f086a00dc041870d10561b84229844f080a34c46838dcc880b018400282fd006e34f46dd815d080a001a698c00508aa25bc22784350092332c6e78d3f1a53455c65382812429325e0028179192e49f48af8cba9a2b460c37b4c89800a05e435586a90d5a330c6aa80671911325e68a823d000a05e464b9185008a0e8c2c98d2923fa35846968d6500c610dc11883dd239625bc2054c979a2a08f40028093089e11542298c9719e632344b782311a0d345605280b12551341e0318435000a00dc041870f10321e9c0248ccd1916455c8dc8caa99e700140bc86ab0d521ab46648c891ab5325e00281790d561aa43568cb9191234b2646c00502f21aac35486ad19963574644d1b501fd25be0908125195a455c66741e59aba079468d4049806e018c6834005800a02bc0588d7300920014056896e98ef1e543c9833e915b46443d24049800a02c405280af1ae6367c95482bd00921aac35689ce8eff0cdc57d449798ee1dfa1dac6ab0d5246ba076cdbf21b23732002c3b501da001490b43b5800a18a2076c3b501da06a46a143b581da00146b940ed81da10e421e84370506125c68a4385857a0a0455141c58d561aa48d940ed800a) (ReplayFast.packedGroup 6 0x12632a864d0092039402a80ef19c503960728cc323e625ba072d1f319c501268cd80050d561a9c02480e500aa0ed420f82fb189236744a785dd1afa160422b852d0e970e8c632873688af114422b458181824bd217dc6590c9a0aa435586a70d5a0af417d8d3f194e374c1408aad0d8a44b46e745738fc21c7406d42fb857a0e8c32c864d05521aac35486ad0ae61d2c2c08b3105f617741408d4c8b030e8c2b986ab0d4e14b42c0474b8cb2193415483a308a2115c2c08c6d092e32c41a88d968b03132c96982811a8915ce15e86ab0d4e1aa43568aa31552132c2ee92e51bc9107e07292de876b039402a86590c9a012415486ab0d4e35546968c951ace0a0496f83a3225a0ed2205c42907ce014a1dac6ab0d4e358c2b986c515c50396002823d01ca30ac01f80c1230a114c2c040e580920ed48c2804508a6472c11e86b7070a030407243858cb2193415480050d561ab461c8c291892149c1c243b5847a001435b8c3d007e03048c2845301cb102c05040498092039402a841f0e2a0124072805525be472c1d180ff076a3674632894f0bba1cde6d08ce50d6e1aac354854f1b3e14d45fd43b5a3960e8c02a919b057a1cdc594874b07692ca615e91cb07461aac35486ad088617744788b310996423c67b882b0e1a020c05a91cc8e6f472c1d192cb0c07379435b854f0c06377a02ad2ad00a9115e22b83a30e6e36746e78dd3057a1d2e36285da8e6f1adc2a7843501fe1cdc6d08d451bca33dc6ec803b016a4a2484747378d561aa42658b290c0633944a785350bba2fea301c6ab0d5a0af46588b2d0a6a33f220fc0050d56195432686a90d5a31246288c63057a1774598852701df472c2da40e580920104002823d01de030c07291850142472c38a8c2b000a1aac356852725d23122072c0ef000a039438a8c2a81bf180c06f40e588aa03bc002841f01ca1c5462d441f800a1c5462840e581de012407f919b083e20ac39b80e50e2b01040708603801a44ca072c453237601040028c3902ba039413d819a883f132c22984350f62107c8a78d9a883f10d43d887470e46132c97d40ef847a010407f8005083e30ac6668cb5018202d407785819a02028220fc23d00920104002841f230a472c2c08c5b01820284005800518b6010402745818d6e472c2a783a3047a010400286ad0b02149c63284cb01820af46e68ceb258e02822c0c6b72396153c11e8041000a1aac94882bd1892367c67280c10a6a2584050441f809203fc22a80ef02f2144420f8cf7016a322a288cdcd016a33aa20fc2bd0d6e153c1d6c4cb252105e66cf80b519c901460028c2f016a3152024c04101fe466c0028c3d1aba32ec696803b02f2359c221804900a20eb435586a70e22202c3ef91d7000a30f46ae8d67088632ec6aa86c50996144429790a680a3001461e8d5d1ace110c696803b008203fc02883ad81060eb46b04051800a30f46b384431a5a00ec0608d5500821c3c388881910161e9c3ef841f1a160d941d583b700a20034070441f88861b1426592c90a2101266ae81791976466c02486ab0d4e14b46b184cb0e29012666e8d5d1ace110c696803b01fe01240418405816a3582024cd67088634b401d8005187a030438788190f4e012468583651ac20eac1db83b91aae0166016805880931c344158723009235520bcc005187a0304020823d02f2028400d80e082f335746b084371a5a00ec0028c3d01fe466c22a845302f2020c1d6c0ab18e20bf6014917482f335746ad83651976358c265843723360eb207fc0ff045a08ac69b40ff9b063552077c4532376115421a919b01061c2c386870f0e2220a4415881910161eec39187390f0203fc0bc80ef199a32d4667827d8a6a117a077c43508a646ec041870d10561d1c391870b10521eec22a808d047a098c31181e901de0af46cf8ce51b42366c6d183c3255d03be0e4815d01de34fc2658d4482f311540468041000a05e413d827d05fa30aa13ec08d0082001413e8c4905fb013c00680de84fb0234020800501be00346dc804f0a4d05e619a8453237605e495591fb197105e622991bb23f634da07fc70d10561c8c6aa8d5d1976358c024c4cb240d00160bc915f009203fc0bc86a70d5a09141998291000a33020e2d261254a0d1415240ff991a03fc024800502f2196432686a70d5a08ec1978333068a48d415240ed887e169c6cd4049800a01246468cc2809303b402492170c51012607686a90d56012486c840105fa09f40e242fd81da0124970800502f2113c6c280232262495217dc74b1965012602480ed0c51012600281790092325c0768c8d01ff001492a404982f2457c0248005199603b40028cbd02f21aac353852d000a10fc0318227015e00dc4b780830e1620a43dd91ed19990126076800502f200dc35586a90d5a024c04c809f086a11542298d3b12de01248ab80ff0042079c0cb82fb1ada36ec652806301061c3c40c8719035203542c08d3c85f703b4356809f0d52024c3558179009203fc01081e7032e001422a896f05f6165417e4197a5a2065c6a742fd995a37740da8d7285f703b48d08c8f086a03b4262800508aa25bc6bc4049800a11544b78d3b08a610d465e8ccb199a3324113804881db001417e8179006e1aac35486ad05f603b46619237129e019c07f8023080a018411785dd1b3a))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c95b45819a3e0844641441f8b4e11543568039007a2124652813725d503961168573023a0394041870b10521eec09f90aa881715cc93e8cdd08163582206c0490b4e15cc93e919b0c46047414180430c8a195419a825d03ca160c20682bd083e03942c085d719de02ac63445d7816a029c64145818182458a2b9c43f2465107e356803d11d622640bf8d1881cb08b4060811d0086020c388880b0f024aac13d80e5249d10362d3927d19ba35846d9840b9aca356c05a83ad878600f41b287a307550a0e0028c3d00a231546278c5f045a10dc01e8365039f0f0c8df41c9809249f48cd8043000a1aac3548ce3039231246ce8d5519ca368406084410996073c4a792950bba259c3a58d9b081a1ec4415870d0106029c8b18c78839f36842208ce524fa169c6cf81791b3631bc01e8d528393012493e81c91aba0af46e78ceb0d6e1aac356854f1b9a176c29a8b2d0a162c920e4c04903921c4c671927d233607941d6828319ee02d421b81ce875b37643018d60839f1adc2a792a70d521ab420582831bca358c15e85dd02b223c48ff81ce85071adc2a786ab0d4e132c3018d670ae633720e4c04924fa0a0c93e85d70b02169c20f83ad0391175e1168cc51ac635842658c6e8b0310fc8f543ad8d6e153c93e85811bb20eb46b04581a4fa02d466e83ad19ed107e35b854f0d5a00f46ad8dc31b7e33a415e853511cd07260f28ce324fa466c32286ab0caa1ab4041870d10561d1c3118583083e37646b08d1f0996072220fc6550c8a160c041870f10321e9c386882b0e8e1c8c38588290f761adc2a7927d0816107c93e8d631bc633ec2d38dc307860eaa20fc6ab0d5a132c20f81c9857a05640e4817f165d107e3558cdd1aca14d495785bd17f1102e35586ad1a06349466c82bd09961602141c005187a0af43724105826e472a07fc069211901260248005083e30aa024c04901fe041469b8d6b000a312414181a31a21041607f80491b3a18a469b840b0209149e01f802b00a5102e22a8ce5000a312401f91b7011218b42059212820b3394089805f1ad602cc01d82251b421104041871110161f7c26585ff0d6e1aac34e86a70d5a367c2a787370a6a2cb45ff850f0ce21b2441d883f107a20c44168775020a09a415f41058bae041435a44c581760522201c005187a149c6588c5a870b01a435c86a90d5a462c0f140ff809218a435c80490d5203fc03482430d5a078c0f38165043e005c007838522ea1ab412186a900d2079c0b28304870b00148ba8c40860b00148fb8c3881ff047402486590c9a03fc1828d3f1aba0e14094812d0552329c2018dce870b35bc0028c510112025435c835719d6131420581ab1ba10c1607f8089012a01241828129025a48a439d873d07091cee0448095000a30f46a78d2d081606ac6b2430581fe022404a80490d7219643268357060a04dc154922918ca0af439d873d881618b239dc0050d5a30e46208c2f18520cdc1408a9a881700a4184c5c900a503fe024800501fe31442058d5d057a35bc35c86ab0d4e0d5c675833706121aac3568afb0d4e2c1439d8dce898b35746b786b90d5a31fa22bc71101050c1635c804906ae115c1da86b90d5a086c8a082bd18e613142658cf7060a3212262c6ab0d5a2bec527833703da31a222bc0050d561ab461e8c41185e149c15e877e81ff012407f841f876a48a2205d229005242921dac029007e45d2141c02b214903fe262811d00be001461c8c55187a310401d80b7086e0af40ae80830e1a20ac3a381c903d207b40f58c25186a019401780ff017601e207fc2bd0d561a9c18486e480931aa43568049011e026c08880ff1986332c65c8063007608c4141805519aa36640f1844318ce07a42ec80ab19990a0e125929b1972001461581a7196e079601590de81ff03fc02480051892107c0838c790052022404a86b7081503fe20f80490136023c00286590c9a1aa4356828317d603fc6288d3f08ae0aa465382810e7a35740f383b503ca374239ecd3f0076374c02f81110d4e1aa435682bd02ba2ab455486c50c02373c0cd812d0e7a1f8428892388e270014631852718b630bc6588c3d1b32040c6124603899632c430145738d8a14d45ff4283883e017c02481110c4603fc69f8dd1007608c41418ca7050207940ae819b0e7a1f8438e80d483cb069c0f24403850208c401d86ab0d4e1ab415e815d15462ab40cd850b0ae61cf2141cdcd0746044404e8095025204dc67585111b9e0a0c041870b10521eec95783b7079e494c6d540ff8d6e49cc32c864d08ae0aa4024841f00be022404a80050d6e03fc594922918ca0af42018c390052102a201c12d0112025400284030502458c614440382ba00ec35481110d6e1aac3568aa91546066c21484030e7a00c43f08713010601441f3909898cb022404a800522c630f2594c6590c9a115c154841f0092027404a80050d6e48a459484970a4e10a41f3925296530974961445780921aa404d8089012a023c356812908ae36640f3800f009e00146128103185d1b9635b854f000a1aac356852718b6315461785818a6a2cb222bc049026e1adc094854f0112025422b9163085d0eb615e83ac88af00142938c5b187a0af4948441f8c9a461437243f387e610a21dac0c1002e003c17dc3ed00a5012602480ef9b3248a2072c00f009d) (q (ReplayFast.packedGroup 6 0x14e01f80528d2f198c34b46998cc61a6216fc6ad05bd0b6e35682da85af1ab416b475780ce41d207cc06701f103de03380f681fb019c07e44eb8d5613aa027c401009d1d3608e896e8e9700148f747478cf2440239ec37321791cee01590988e7300b48504737800a318a391c00518b51c860028c588e37001462a4719800a3142389c005189d1c460028c4a8e1f0014620470d800a30f2385c00518711b960028c348c8b00146174603800a30a22edc0051849175e0028c2a8b0300146244573800a317a183c041060d14460838df4892f15a4013441f90221d5a205c2e5042d101609491f081bf010409480de860f00a489942fd825a052217dcf39020e3bc2149c03b0e35095619b825485071eec22f41c5825a151c0a54105825a14b207dc693097d03be2a3812d0a5503b630686da814f1f843c1404f80921964326804f22ae0712027c04f01da012491f83ad0052452c8a38053014e195432685ad05f616d2076c0ed0091029e35b918507ce10a203fc50714f9013e03f8049009e029c076d17f23e9029e024917b05f9020e3c387b880ff0eb4027c0ef0d5a012411d86a7068a0cbc0448095083e09ec02780490d5a08ec3538345065e04e4044917f052647540538063000a30e462d8c3d088208ac0ae826303d2072c0768746809f03bc027405590521c82027c6ad009208ec3538345065e02248bf829323aa023c0278263012a458c35c81e50439013e0028c39187a08ac2ee805518c5012603f83ad009e012203fc04924460124002828300920014082807f01f649f40cb86b906ae0124027806322ae001462091db185230bc01c8121066e457c0998c5b0882020c385870f1052206439887190286035406b827b0a06125a141c04f189104160278c5081f701248ab86590c9a0aa435c807f06ae0ab2027d24b007e013c044915e80ff0124911807f009203ec0028c492496010c86e40fb809201fc02180fb249e008489880e90dde04140078089009d041603f927d000a314461e82830bba318a07dc07f0086012407d80c1020903ee03f8049000a31441418c63000a49f461e85dd088608b48ab8c29007230bc08b806300a2020c386882b0e8e1ec418380fb03d24a740e543078e22202c3c0822d000a30bc08b827b066a0c1c3628c5b0266457a141c005185e045c031927d0b4e188c141407f8092488c03f43ad800a311203fc04900fe00141d68c48880714dc22d407f8092455c32c864d05520eb403f43f3830242221d6c0c1007e041603386ab0d5a4932053c0390076324a03fc0e90dde455c0338005187231446178c29007608c403181170502015463184430bba30f49128d9903d2309405385d880ab018c01d80050d521ab411e8c5500a210dc041870f10321ce40cd815502ba079c61e4049809249f403f8055020a0014615921b197a32dc0d8859519a5041603f8049000a30ac02180c1083d01fe082804900fe001462480bf0086107a0e6c12d0a9504160828629242e0122082c07f009249f402186b90186101494a8105039a102c1d6916304390eb60618239008619643268263075a0d44007800b249e0a8c09492eb00ae172492d41cd857a49f48cd800518a2318c201812d2396313c1b2800518c6177422180c304720fcc13181e9039a1d343f087b70811101603f80c30092010c0028405083e3142202c04900fe030c0218105080a107e8b19228881b04a4050440b808600ac89944058b4e15cc0028c4f24520d942d38005189e31543118c5f078600f411680c3047249f48cd83f304c6222c0f48c3502b2176c93443f3800a0d446224105809201fc93e80050d6e30f4082800524fa30f41d6c0c3232507260b1818e81cb10dc2218dde80ff01fc072862882f30224046852c820b00a4016843081cb012490b807f80fe012407280051892030402186b72452189401483f300a501fe0e4807f020a001462880c1009203946e9927d1aba047494a919b1b9a1444312843d010605e41d64105807200f465381051b750eb606082390e1a1c44415880b0e8e1e04934840b256505e693e8d5d000a314402181591a3600ac184407f81ca01240bc83ad00fe49f494a84050bba423c41588090c0910168b38cfc875b49f42028cdc82f3012493e919b039203940bc811d252a0eb415e8625081a166c35486ad238a020c01e88f10bba372a206c2bd018208e4021870d0e2220ac40587470f02102c13181e9039a49a40ac830900561774695440b818204740218335255609ec184800f249d0eb693e92951ace358422183ad1942356a1d6c0c10d561a9c01e80830e1620a43dd925124fa010c1db83b900a600b46ab4179823a49f494a80050d521ab46318c3d0886177415e88f1211e03b6415870d00a2020a072c0490b4e188c0728d9d01da367c0bc8d9b075a368a072c0490d4e072431185a724fa466c355811d01ca35746e685111b763744116803d08720f0c90140e5823a012411c81c90c46169c2ff927d23360a0c0608573081a098c0f4840b045a0af420f80e50b0233bc67492b701560d941e18c690756222c3d28cd9105605643a392688b0308b40f485a70ae6030402180b5014e175c8a1858100520d940ac805324d20edc2edc74f0f560eaa072c22d03d215cc08e80830e161c34414882b0f761d1c93481590bb21604072845d19d2) (ReplayFast.packedGroup 6 0x4b40505099846e080c84bc16503bd4256095823b06920ca2847d21f1035421e8438686a11b155c2bd508b9bea028403390d48faf1f5c267507f8996101a83dc5dd081141d611d82629e73431c22e4ef18fd620126fac069048202826f2c2450341378e01c91c29bbf15fc0c74ddd8066009a6ecc15903de49726e9c6810cc1096e12d82e51ba301d410d4447844605640f581ca8757111c1d54dcfa1ee1e326e6c30b04da0b5a6e5c2f920e241e48874dc78fd6210a6e1c4fb0d8136fe27d84809b7711bc3b84db984820cc26d9c46f090136be2588d9c9b5715d46d4c7ed0ffd368e133876904f136862828d9f89de14ea6cec4f708de120a6cdc5f71a01366628584d49b2f11bc2434d9185da0b0a6c4c6a90d81360e2e690e69af311bc1cc84869aef141c252853a9aeb1e5c40085e48ea31fec3a84d738732161a6b7c1d905b935b62ae85ee9ad70ba416c4d6789f210642714d658fce14e26b1c561004d35863358689103641dc6aec6c71ab717fc3124d578a0a13426aac8250d11353e33586889a9b09041974d4988de138a66dc25719b5351617186c09a8713c42694d3f8c36028269ec6ed067534ee3ad81fe9a6f0b243604d3185d20cea696d1e50e4d34ae0ec85f09a531ad431786889a4b15742c14d1b8d4a017c0308d1a9a3f1a9468dd13504d247941624d19a4821a1268ac1d905ad344612e86289a17183436b4d0784d20b12681c16503c13406031806119c933f60bf81fe99f749043444cf7903a1ca4679c4f300be0174677c13f021d33ae3d887d919d3207c3444ce58aae1792671c24105a6489a66ec0650176028266cc00d0311335635f8428999f13e42744ccd86d60f8c8654cc98ec20db484f4cc58ac617ba661c3bf19830eac68a804a997b019c28d8517014232e600a80f8996f04bc06280f6996b137c3ab4cb3818200b484b4cb18cc205a4013855f03210a4e0908292995b049c07b4cab81ee457406684e2994f00ac1fa8052892f15ac24b4ca581860522650c67f0da90dde1bb83750cc1327627e8428869f0d3c3604c978c321b5264ac23b01860d241314c93a1c6063a647c545029d323621d87169917010409a80a099130d2c3604c8587b6320e02586ff0f86118263fc55d21cd31e630685f298e713bc3754c71847a098a206c041081931be04d81488e0f4a8c383807098db084c3604c69866209b486a4c67861e0282632c13918a9318e2b185f498bf0d7c1d44c5b8c1e028262cc36f0741315612490b098a315742fa4c4f86d611448654c4b84d20afa624c4ff0905311613c911f0f160ce2620d16f033530f610a86c09873479489a4c3586d6432a231d0c708c530be34984bc9857198c3604c298fc2181a612c4ff0d8120f605783db10792ca61af83aa964b1e4c35a4aa986d60f941d0496f805e02ec10a807892cf1b4c124833091e343042bd48eb8afe0e82473c36b074122663c9833a86df0dc41b786609093047c38b483d887a117241dc279050e1dac3af4839900a1fac29c42a7876e12fa14fc29f0ca60a9a36fc05f0dbd176602e85d8906f1a7c8e848358cde4872419c46b21d920c605b91ec905f02c4973482d88764aba415c441237120a634f91ce90431a7c83d48198cc642da40bc5b721ad035608a80d4861300fc1844813822a4b12408c6a52411203e3529220901b1a7c88b43d987b60f62405c6ab2175179e35085e68bc71a842f145e58d4217922f0c6a10bc1177e35085de89ab1a8c26a44d18d461342266c6a3099901c602e8070839701840e543ab807a0eaa204c06308110ea601e83a8875f00f41d7419b8076066a06dc03901b5035e01c80d681b300e406c480980720352203c063080d1b1e34f86c6857f1a9415f44d38d46134a267c6a3099d201e351907e858b1a9416242c38d4a0b0a160c6a505811b2634f86c881db1a9c07647f59042205a3e5c8210f951dbe410876e8fdb20843fa47c590621f123a9c8310ea51ca641887288dc7206437147d190321f4238bc8290e2d1b7641486dc8f5f20a4403479590521eba3c9c7950f251df63ca877c8ed31e543b4475b8f2a1d6a397c7950e5d1fae3f687ea8fb71fb43ed47cd8fda1f323d6c7ed0f591cb63f6872c86d320441b44801902220023fbc8110fed190641e86408ff720f43fd47878f0e203a3f1c7870fc51f0e3c387c28f431e1c3d047e18fc22032236c80b08d91f7e40587de8fa7202c3e9473590161cd2370c82b0dc11e6e415879a8d6b20e435a4805906e1ad23e2c82f0d691e5e41a86b48dd720cc35a4641902619022fec8050bf911b63e2846c86d31e5c1b440078dd6001a373c6e7000d1b8e37180068dc31b8400346dd8dba001a3dcc043249d1ec635192668f4f1a7c91647a38cf243ea3c1c6a722151e0603490f08eff01a4879420980d208222c1c6650b05068602181a08be31aa42f841e780d2079a0efc06903bd078603481e083c701a40f1477580d2422a36dc6a70db51b5e35386d685b31ab416c46d58d4e1b5236cc6a70db11a5633186948907199c24144e58d5613922fac6a90be9139e35584e689d31aac27444e38d56138a073c04101cd015e01f805680f3019403c40e1808203822c4c6650b11161633285848b0f19942c344898cce1222242c667090912063338480890f199c24345f38d5217ca2f7c6a90bdd))) (q (ReplayFast.packedGroup 6 0x330a7cac045008600fc7328f95035e3f1a8dcd16304f1409604c80950a55404643d8863094621ba7cbc099012a3e5a1aac3550e8d3e5e33b852a91971aac8844843812a021c0a5435586aa232c04a80990a561a4c81243559196128404c809510f6224c7cb91b910a246fc295835505d2210c4064355812a021c80882f910ae0b840a58354a37f214446588930132025c04a885d06620bbc2959010a37319ec34b4f978012005c3488f969087210c3f584f30a7146de177880d236b0ce48d9c7931089466e8cd83a09197232c34986770012005c7cbcf972336063a8d7c13f10f546b60228043079606b47ef51ab85c20d5a8d3d22b10ad3e5e021803f234e46ac72bcf97035a395a8d5c043007e069c0d98e66a34f010c01f8ec31fca06947de48cb8cee232a8d2c1a9034a3e728d0c0450086184c2d9519d834a3b0a8cdc045008646562ad85b0a32700248c5c017031d461e1fa80568dfb1bf41e2804a8bdb17ac2f685aaa30b196c32f8174a2f7079c0f0826d22eb0b8c16c5173825e03828adc35f07760ea26e6c0291b994556016915a8f6710dc203837f0f3a1eca6d2c2451b4943ce33f86d689bf137c897416d82da06823dbc4090c0a1f843db4fed899612427a4c125046a4b5206dc11b01b53cfe01c812324713c5605d80789e070dec3304ed78456066a6e6c0b900a536ae0e5874f0f0e181261ccd3d0d1526160a3854e92e71e5c40085de92d7332485749658ff61d7a4b0c0e10551257e17082d892af0b846e649558802177a3eac7d5021d253635682e10d8124fe309867d0da924e625987709267155c2ba492f8cfe0c5436c4929825637d247ac66b0d0923be2ad8d8283a715740e985f091d336ac2ef48e589de141426648e18fe21fec2ef48bf85de0cea44ec06b00d2318a40ccfc31f9e17747ec406fa26201bc40c88f9117e227447782f711d22384472881d0f8a1a7c35088ff1dc223d2472c4ef11ba453c47248d1895213cc67d48199032233633c88cb8b8e1a5a037c2f700de10ae035806509fe10ba037c06f0856251a464c2e90f0719f43c148c783ea3bca43fc17f0af910ae215887290f319e434b442b8126023c21585251032231c43c850310fd231e0338f4901d621e2427c3a108591a6600e81a0885720648a7884f0d2e1a6427c806b00ca231c1f7842a918f01ac032801f0016172c1d08430909f024c047806b00ce194433b852b09d507ce778853a80df01bc0f988cd05ef13f464d41f3a2962064427806f05ee453c0f9915512c107ce048806500d2007403384f101d609ac3528f3f1daa3c0c0f986b50efa0b0414081a11e690bde64d806f09fa24ca037c84f0d4a13cc03788d1118e44d48a79103119603ac3d888c880df13cc42786a51032452c03785fb0f8a207417b9071094a24a217bd14b1032213c27986a500de17ec3e2881d0d6a1df4135914f05ee0b040759071094a253217bd14f2296206442782f705d224bc0758938925f0ba48a7914b1032213c17b892f127325cc2978093011e1494076492f85f20ba48a7914b1032213c17b84f30d4a01bc2fd9135220614bc049808f00d601a43d8895f0a4a1b6432785f485ef13cc352806f0bf644d4881826b0cde14bc17b914f125e25ac87987b112ad24be35285fb226a1fec1358093011e070c2ab8ed71872178417480eb0bfe25cc29286da85ef1a942fd913500d6019c49f81c30aae30e432080eb08ca333c497406f8cde13cc352806b00ca016c0348067127220143e287eb103a1a24252806f12ae31444aa406f84d613cc0e18ed71e7e3c547798fed05ee0bd403781031bc610dc220853c927301ac03280690bf224e4628893f09fe0e6421849398a5e024c0478067127226148a78ee112ca14a44c780eb0a0a3d228b8c60b0c4d215627a8854a2df01940058069003a45ae0c7821ca2cf12bc24051638fee1d92898c2e52261238683884a511c123be03580690bf217ec47a8c5111dd457e27a86c0a2ab13ec64d5151888609fa883d0f724553cf617c88209e4f42fc9154f058cca1b0240cc81905653c0640e911f24553bfe2ab857690ab01ac033851709cd2066048801d0342452c4368855229e002c04290a3011e216c43c80eb10e63bfc8a8881922aa12c40a58f269dff021400590a3003a019c7808dfd034a06b477f8f051e77170c0c74819810a002c8518093011e019c8a891551e763c9c246848f068e3cf479b852d1032164c883515585020694408515180ca019c70f8de90502042c71283471c35453e035806709ee11bc274514d801600740c4514b811e006c07351438b161982793c06500ce3c9c0858ed298731a9461c82c4a2831e5c3fb8574a27720042f0497392e60be44655133843a002c00e818ea26301940349270a1e703ac4b54f2b8d4a1f12770c06b00d231e276bc6a521e5234e76b88d28de719bc3794ed78202041c77048d39dae3caa379c2890d121bcc41348d180d601a42fc85fb11a2234a896c04b24d601c2468cc5111a10d6e35f835aa22f1834314510b8d0a20743f987c50c6e15da76bc10b1dad4406967916d101143ce2fc81c3226a479415f50f182e205cc33047e79686129428187730fce14ea876c061044648e236ec03b02ae1b7286ec0c306a2098a86bc1b51fad42f609882d301ed42ee06190b782560282858c0c32143) (q (ReplayFast.packedGroup 6 0xb8c1534cb9816e47a20a9c199014e00fc75f8439068e054a39ac043007e39a411282331cfa188c7644347808600fc734803506a20d1c73e8e9b044a02dc1408121108e468a22bc6510cbe0aa2153c03f246d066601f8cb90082382405387e3033232e401f80a71d16488c7478547054d0a4e32e85b4833332e401f8e8b014e10e40208e090086398404b8095010e00d471d8847022a02d46aa887b1dc646a414980d501ae3a0c13d84951d1e066422b873502860cd40808331197a388a0ccc03f008606647304ee3807e010470481150086398401a8015238208c411581011d0649847384cb9814e0f2c1e28045008647f47e89027034a3cb47d2471d8246125406b40a7808a4044053871d202a407238ed011008a029c38e902107ba407238ec045014e40440218fcd0012005c0d28ddf1f45029e80880a70e3a32e47718f2d1f293b8e38e804500863b8c7f081a920093b8e1ee91ac997340440228ce720220edc0228cb90d2612fc8088045014e32e4919803f0e2615249104ce799ce0f441eb905499cf40dc1ee903c997332e41ed83d5206d32e681c83d120a11c761a89288814f40440228cb91eea3bdc7b980a7008a339c01f871318da109c7c083d11f09029e0228ee300823c1c0218f69012e025404380151db203dc15c8f411efe0484118828105261c740d280a71ebe0c0c19a826303d2080c77d8f6e9e83005404a80f70572025c0438045068a42f47b792b31df7010c0228f6902ba08ac052870724b93bde8088cb9008a010c0d48f689aab14bc7e34cb9a0220114021810b19723f7c77d8d55110e06947da4d55808a010c7ef81a92005331e21386c09973025400a901107a2331c07c810b1972011401f87131aaa31ec8844ee989f210ba6aaccb92022355404a801501f213e4022803f0e26108c91986c09aab025400a80f909f2011401f8713076e10a490986c0998f0404022803f0e26010c6638ed91e6e3d0c7a5842718da06a47a04cb9a022011401f8713010e002435e86bf1dd2153c0808cb91db201e410a8f4318da3e5265cccb923ea138485747cd8cda126c3e68d549dd3487c77480451db21afc35e9011008a00fc38992771f2a32247cf4ee9a022011402191f502163bbc77481a91ded48a604b809505920ca2774c043008a3bbc35f86bd007e1c4c04b80871912098c0d2820f1dd1487e022901d1f8e21ea8fac095010e0054004921f00f13e7e04b808723e93e5691480451f2a06947cf4fc78a6a3f1a944c0952503021c0a4527f812a005416480f6a4430254043834d0d81404601f804520223a1c04a8087244249fc1a6c34d0291488601f8045202238fc910927f807e0114626871321014886022803f021637cc04a8087008a00fc00a80090202488403c52778012005c61e8188a4e7196c24352718bf233ea935c39924a1404601f8045076e404475784bf06aa3ab493588431c7d49ae29a887aa4d3482475483b91d85499e112909aa4c342f47114e6f844a39ba706c041007e38341dc8e12a4130f0c9044e6f845639ba92ac1f500e1494e2db85b9110249462ad90e6a49f208c34547e3892a21ba287c50f0fc61c7a636c097010e32246368262a49b209c345524b88fe1b02922c66d0d1148de3908c570d8145de04c8097003236148bb8048a44701149119237079248fe1e29022a46f407c91ac3db203948b6022803f20ca205c91683c11d8548ce6de922f87a2369a832c3c920c948b6022803f102e3b1a832c3c5079641922bed1630af936c69098db0a453092c0d48f94a44f423c8f35223808a00fc7438e8d07823a2a910ce29243f0b8c07b521d8cee1a5290dc6ab0a590f7e01f83df0e1d4866021803f044a088c72e52138032002433386650741459608a8439006a426e38b8282a0b3426c38643df8132010c01f80191b0a013e02787188337066c1ed83dd20b1066e82883df20a9058608a845724721cd48b28115033609ec15a83350285057e0b0815f0c814846247886ea4171ea486280d6a4130ef475152078aae17dc2bb47ad8ab6160a1f0c68b07c21eb441252038d820d2c15b51ff9f7206947f145b3877e411a2d7c5b30c9e16ba8fed01d23a30efc80b48eb803200244754f2d8afe464a76cced91e5a041c7714ed98216040476c4fc7a3a20f6c1db83550132025425f8fc70a4a47ee6ce8868a3f319ac36351f7883217ba8fac21304c547461aa91d10952128c4ac51d589c232e28e8c045054e00fc8ea8eae854f0d548e8803f07860f141e082a71d8d468633e91a0a3e74bdc20351eb85da448a8e8c3b9078a0f041db803f23d6474475251ef86ca101a65cc095197147ae00c8009076e47ac8f6c5c1074147ae1e08099012a47547e38d9d0a4947a6021803f1cd200d4764823304fd477e40e91dda23e09e28ebc1812455386e8eb8deb020e386a8ebc10b020237a28eac3b723a312fc1aac5c706a9470e80a8e86a04b0114020803f1c320f0c7074f97808a00fc72483c31c7d0d56812835523a2470c7cb91a0a04b0d548e890252385474e33b8696a3a31d1c8e7c863096621a28e6c18104f1472e02583810f361be243fc5fb10fd47262778836a02b0f141e89014a38b19ec1558696a387011401f91c320ba0f7475851c3878a0f0c76551bf8b9e218a7e3c045007e3b141e29056988b099c6224cc386be) (ReplayFast.packedGroup 6 0x1cbc0874e038ca60b5a700c4af0a9537fe0b181a09a7734ec4014d0183fe1d446804dfb84da0a826f7c31521e537b6010800d031d37ae34082a51b5b19742d84d558cbe0a92663d16d009532e622a81390da614a2650c15d1dad31b627d848298ab0f1467348178d02156c2d5419b8336205a1ecc19b1d860f64763419ba0ca066a26fc0cd09bd30ce01f80b918a930be1ed8402831b05940c64c2788de1392492c0ab087a1762445c66106de159c013487f8cd644e4363484386c2101a3f1c33306620b8486a478182d61e0236ec32f19420ca22a1c44d09c214a21f0c569082e17ba1efc1d9042d0d361038199806201e20b0d0cf0291055e060918682a7015c89f808d0022432a053c931094a249204bc041014e025c0a9815707920f1478f4157808200fc70a83c11c25054e020803f012e180c0cc80a7076e055c0b0834d07be309c0a98e13204a492c85a43df878a0254043804102963c221a6c161012e029c2a183c5069a01041f0434d869a109c0a9434d876e0efc1a683de8a87025c020803f0dba00fc04b8041184e058430180a7198e054a0b0c1571086010401f8097014e150c0b08dfe8dbb042c6f34161807e025c020810b02c2379a2a1c04100860f141e581531e423c4c79681a51e190f860858ece87bf010401f86030d810d360209213193d05868fa81011bf9055e04b8157008200fc7099025014e054c0b08f2d1c0105860208097007e055c70983b70332180c0538153242613f481286932406381c02181a31c05055e053809709fa01040cc83c507963c843498097014e01041e283b702a6484c01f86030332055c9018f1682af025c02080a7078a010c0d48f1282a7010470683bf078a3c7204bc16102a606640538157077e0f141e58097208e1a4c1db8cb900863f7400281a9069a40048228543240505860a980a7076e05821d3c4ff090d0d363f180a682af054c05383b702ae05860b084be82af025c0a98199014e00fc0ab888d0d2649a20abc09702a6128405383b7008a010c341925310de12f424a849909f6121c34286510cb6206c2da90770bfe1b1c3098892812f054c250819906fa025c0ab85b70d2622341f081530332055c34983b7097e054c0cc81570d2622342db84a1014e21bc24c8685103a1fcc1db84fd000a1a4c2db921306fa1704440887f1096433c15b4347876e12f20dcc3450c59055e0a983b702ae14bc25f81570a5e029c0b0c7e306a9055e0a98199076e0064004887b02ae1a44258919a82af0edc0a9888d097a054c25080a7008a010c4378399092a126444085af0b7217fc342881b20ee1b1c8d0889281f71b1c83c8688812f0edc07d8d5510f613f442380a707860f149098043007e042c0ab8dfb1cda108c75e8097044a38ba04bc0a706ca00fc1e283c3008639b405a8d55021637ec2b988470872066404b8e811912222c72d86dd0505055e07d815303321a4c44683b71aaa21ec27e8847016a045405383c308720f1490984a1006a21bc1d2849909261a14411881b104e1d0c3c9815702c206e41a386dd1c121cc4118833902850d1e1ef8043007e387c6f741b9876e13f49098097008600fc00b81a30e1637bc1d386c1243236b410681de82c3010c01f80351c9637b461986e518da057c727822502c1055e423803502ee06f493381b881f7029c1e283b702a606640ab884301f63e5a0abc347014e0edc0a9819909fa055c90991772441055e01f83c51bd6108c7208365076e484c7cb84fd0d2610e40ab90ef0979055e031803f0c8a31b471c80b70a5e117c36087bd2326055a1a3c0a702a60664617834708fe4ae21a3c153014e0664617847f078a0edc9098099008600fc00c8d85068e0e644218e371f2e1a4c90191931c72068c71a434783320edc909834d02a6029c0cc83c5185e11fc036854f23aa0d1a617c3b7185e39721a6c0190132361404a8087069939761db9213078a006404c806d1cba361472f8095010e3e5c1a6c34d2101397e1db84c10d26210c7cb4e5d876e025404390af0982052c3498f969c3f31b472f43a7822a0edc9098043007e00d41d391a3028609ec19a83370202398c70f92290d8138be05a91649c471bc43454e09816a045421c83a72346050c14083389bef3bc42a04db189c203e2104c2c70411055e021803f006a0aec37084090ba236c40ab815d02b2392a0abc043007e39740ab8e4c9b63025c00b820d03c136b6043800905c601e265ec1890b0d1cce92e92a321d90e9e399873123521c5c1d380d69973484c6d6473588f219820a9c3b70e6a029c0a983c507920efc27e80431b6200140cc80970aa632e480386c121ba083c8ff4cb9808606a47f148eb86aa223239ac0a702a60f141e483bf2086010c7f1922d076e026404a886f092a418c2928d9d11d606947dc415382a648440534347807e386a0a9c153007e391475f8d5510f60a9e27e855282a70664053803f245a3afc1dc84391d4a1cd40a984fd068e32e465e8121054e3a6a65ec03f006a468c02e80631bee108c75c4cb9807e315c39080ab016e37dc6368e7c854f00fc0a984fd023638bc93f82a6868f00fc0538ebf02a613f40cc8439068e010c7348097012a021c13d82811d360ca419886c30a96259c65e8e2f00be382408d8cb91cf9382601f80a71d7e054c27e819908720d1c04b808704c6)))) (q (q (ReplayFast.packedGroup 6 0x3fe47b885351ff90c2628285071765053e58d81bf08024044184808d013a113c1ec84fd084218a4312814f0496080c2db85c7081e170479d8f131d9e2f4c5ea8f2117913cee79d8b549e4304fc93d91e6881f06fc64b86db0c9e0ba42c391650f190f66227840f013a023404c901107b205242a743d98c521ab41718c2b202206fc200908d1e423c148b2419b83360f62854d13917813c860a7820708661ab41718f05001a080c35682e318560e842e48bcb1e422d52846c207086640440ea81bf00d6100401380f9073a1ab41718c2b0d82192c8ba82e90f1a3b3c5015021a04a325a7f1c79322213d8628292269e772f2c5ec8bc317a204fc28281811ec10c2658d9011037e01ac200876100320dec1b683091e76092c103820319b633242c390210d763f8c85482e906460c748469166a15307540e881bf080245d48bd86530db242340ea81d122f642d45aa4fe38ec20db41bd82030b0e092c1bc86ad1fc645cc16890a8a2e707540e881bf080245ec8bb908d9d9e42345e48bc117aa45cc566517796aa2f2c5ec8acf178645ce28291b69fc719dc7f150218ec20db410384329e773c2479d4fe38d5a3f8a79dc1d516361d84008818f1e753f8e33082d10db13dee356832320c53cee2008b1b20221d8400c801106121ab417181d51e76087c212806b03a201d40508f7b12530b8c356854f0d8224a48104f7b85c6087c03a81d503a21ab40df8f7b027a24a48bd9063211a42d47f18ecf17922f043f38bd2a16b2f6456782ef0f193dee0df90b502760ba4191831d055e42347bd916797b22f5c5e18bcb22ce2f428b6c0b72235459e28290ed8b76489a85ac1d505c6074435681bf026a45ec83182af211a42d47bdcecf17922f045ea813f0a0a3dea85acbd9159e2f2c5e882ef027e06047ae4f3b9856109410f8f3b0c590c2658d876106da0dec1bc90110d5a100416a8309040e080c66490b50b0e06fc21986bb0cc243b48b2d08d1d9e2f245e08bd3227304fc3f38bb687e716ec1f950ed8cd2092c5eb8b5517962f4409f85bb21770cfc3768686a16b1d841bd83790cc642a633c8660a11b2d54789cecf16a50c2658d81d505c60c2410f8f091a821d823f2d1030fc93506008818e86132c6c3b0802301f2049c044801106da0dec17186ad0802082c21285870a9e42342a781bf0c5218b4360920d0cc60c242ca8d41096e33c4789508d802218a431686c1241a198c18485951a8212dc6788bcaa0c71b64812c6430d81404617181d104ba401c3b0801900460044808902520c6087a832c5910cc1418e12e81d51e12063a812c25d200e1ab40358075084a0284867830f2043192c8ba501185a603e40938356a00f113c3145005964a0cf23f4c7e90d15400e683816f24553fb684786889fc73b3c5db4fe18c5208143604fc78b96160a7dac5070a752c6e58d8fb509f2139432484f90d561b04102820d09f210547e34fdf81a212727e3cf09086618a490682430742003c0f34fb98b9612f27dac4f909ca19243558d448f1b2f2c5aa8bd71772444433684a519d21e327cfcd3d20e13e5e1ce8f95830e161a7b7c5cd07220fea58dcf6f16353dfe40f91e69edf3dfc27c84111edd3dfe7bf84f905c6075407a841500d6153c7c08ef7810e01d477b4f8181e605227bfc6ab09f20b8c36086631ee53dd63fa87fe9ee709742a5920d09793dbe78b854f024e03dc010801503ce4bcc6f04f69824e02827afc7c5103a479a789cecf17912c6e58d84f90d563c4c27c840108660df40df8a05140617dc2ab85e50ffe1fb47a5c1811c8135d63508d749e870bb44084f418d3e1f1440e88f49e5b19ac8444f2197a22f5c09f81810b763d8a48cc0971231347e5a98b551a3e2bda78fc2430c4d3c760b5823f03cd3c5e045808903ce008407b4f138cca1b041028f089e1b19dc36c4f098b8218b2783c4a513f93bee33e86d89def009c219803304be087a67ac66b0bee33ea58dc4f908221054106807700ea33d403580e90d5606fc360866512623b8c58d8bc91796347e2fb8d1e9dc7074407980a099eb083410386ab1dc633d2778c7490d9133d603586c10cc618a4316824303ce16542e48309002e028425b81271a8233c667885310a6e33d2771c6ab037e01ac20080f503aa009c49d8ecf1e0a24d2767c6a10bee3b3a76bc81f0e553b3e2ab8d749d8f1a7c75cc66b19f535c6920868a9a8335046b881a918a53786121862899e333c429a8de09d030abc6c54e7d894a33ea736c13f1bed1ede22187b69b9719cc6e548358d4a20d2617c0b1185d1bf605886fc9cd302fc02b47b386c21eca418c43d106130ce0328c329cc70f2c9044e5f823e3fb2647c12d191d397611d90ba9b33119c6cc4d5789de355a416c0b5105920ae01e882a9c9f13bc8544e4b89f6459a421c4371085150e09985429b6304cc6d8434d817a0d32720c5f72119369609a8da49c5f03148b94ccb85de20324b3c13912cd035601c80d499770294038480b800a202a55dc05f0d521aac0318ccb21b2018465d927d15764b7a07ec6ab0d5a03f401186a922ba02743b081310091137e09984de841309041044cb5826632d23bac23f0ee93406717805d00c224f44538d01126d38be4538183126d387e1b684869c2b139432f90d49c27017c0308d069c1b115412180a09c1311446664e078d6a) (q (ReplayFast.packedGroup 6 0x4a562ab85f71c8215dc1be85b708661894316806d0bfe092c2ef875104014a26170894d130a192c0a290f5014218a41869288a51f16e47a0528984860b5a940c663129949fe87a8628a4fb171c312527b8cee1b52470c5ff11c149de25a90fca4d317fc2ef4c7798ee177a933c37d0d3e1f1440e8cfb2482479c1e98b86a48319ac34f87c5103a33ec8f384a10b6e0fda919c5ff0c51462e125862aa29317243124f8183063dd613382789e070de47814f738b96189277bc5c1245a16bc315881724c53b8e0bb922c8f1b0094008878c98d3027c0468c689c0f19243604da39b461ad269dc24b0c593396170826d06160b6265ecd3b19c931a613190068f1b0dec1b68cbc8d6324fc2088415001213b48fa86ad05c630ac359806b0d6238540798c69248213cc171806b179e24c45e58bcd0cd648cc7038cdb04e61e345e44c698d5a462c494c665219d1e3610b82d70aae05dc634914921111ac600484f300d6002427682e323ea10540ea8ef708221ab461586b112521e347b98f7492531ab41718c2b12862f3477189289eeb01ac00484ed05c647d420a81d51dee1ac47c0878d83aa07440df8411082a47d40358401179e24c45e5866b0142009c771878d09ca0c74232865b15963e5c1338bc90aae3dd46724f818a9e420c7c084e4a1c7438c5dc433d8e5e1e4c09f82e305ba0b5c07482e919de0cf4036824b043549862e485aea46f05dc13c4c7798ee200a916c55b0b82160a8fac47701ea13928dbc31f22d719fc36c50e3894212945e584f50a95103e2e3840e9daf141c0f9478d89ca197c8ba414f87ee00b41fe400980121e3476b8421029e02743b0837b1fc5053e0a782e300121e3476b842121c60064634913ca1c70b5c32e8fe38b82439a76bced70f1931a6035844f049237423c6c14f001230f400c82e300d61e34212821b043a095c6f68fe322d631a404e81310ec2438c6a04c6981f231a28b5c2d705b609cc8db818e9fc70b8c7018323246e03e464b865321a9380e70186d88f1b053c0048c3d05c61e342a78d451fc6192c16e91f5029142a62fb87c49fc7049c09582da906f2db45a18b62905309b418e82d68f1b1e34171814f105204c441b482985c620a416b478d85c6053c3c68837a1aa20a63258d448f1b1ab41718c2b029e002461e840101f2008c13a876105ae4084174878d106e2efc5e48bcd179e2ed42fb850b105120de350916b106e3f8c2fb90a89fc73f8c35a4837978a2f6c5e98bbb0a0a20da8b5cb4f16a62d645ab85050bee20a241bc6710bee20da61ec2e30d5a097410b821b200e109461e87610c96008c16e82d7026203e2004c4f900123b5e3328d449c0f336c9198185042d00260a782e309f2385407980f501d21ab46158411082a01ac916918b248200244988bcb17922f3466d821702ee005e2dd925280130b8c03580170d423b5c4818009126a04fc03685f71c0d3b5e171806b19b6374491982170436059c0bb806d05ae0ba4124862b0b6e494c5a9911119de1ca43c5401792762f5c5aa8bd117b2336c10d806d19de16ec76b40098012005c8b5525d8302494e35085570bee494686085769daf3b5c8f3524b84ce477a920c2e30a9e351432582d7250248de66d8bed1ba148ce66d802700ee086a8c5c4f908220b8c356806b219e097412d86490c96085c10d84e505ae01dc079830d23160282916c6ad05c613e4208814f00d610047bd90630642351432186d50bfe374449d893512e71a842ab85f712e5374666d8dd1014134b67098d2d19e548a63df92238f3a0dfa8fac08923e9488640e87731685487e09f8a20a4330814314521389fe199c6a2c6ad1a8948466e38538a41301ac70f8026a407288425489f4a3ff02741984bf389462fca8fec20b086547d607c808d00461d828f4c50717bd47565f887e7180946de0068011235b03e404e876099d319ac67451a185ca30aa8cdc6ab09fe199c6a25193827e0bbc7cf491f812e247a8c3c4ff22f70e3c243517781ea075427f8ee3004e01d48b9c39b0865459e0758d069cfb0b8c0e886ad0032325c36c876105a20c8c1bc837b06da198484586bb00ea10ca6b2c66d1cf91b763b98d648033006436e516584960cfa5dbc4a5176d33962fb8ce49fc316dc125927b0d09347e15b8d08963b18fc13c4b1b8ce60bbc364474d8cde1a1a36ec0990ec118ee66d8628829f2c6c0a7863a82df05bc625463b97d606fc200874d0dba3f847678bc1163a2f540758d070ef21dec36588010fb61e2c2688d5709a62f2431d84fd0a9e179c688813d0d8a0cec68f4fe18dba06fc2008bc3163e2f640758d070ef61f6c8b246dd97d61b6c12081e7004a1d8404e8d110db92fae227824322cd1d363a682371e111d368b985cd1fc2199478e90d903d2079c007802502e605943b08587011a027422784210846014c314820504ba1b04197871b0e6e46ec5f585810bb61d344925173a2e6079c04f876106f60db48734fe19fc2079c12082430db53f863538665004a05cc0b287610b0e113c2108fe09e3f08dc78f517382e605942c14de1846e37828b3c1e7004a1d828b2cd9917713dfe7bf88408bb30bc42ec510da21a1b2289cc39111dd42d609780c501f142368ef868a9ffb1a7c7af4f71903a1a1a79dc7ff103e1a2a790c5c30ab6103a789c5c324a1103e33c85aa87b3) (ReplayFast.packedGroup 6 0x2f045ea8bd3179213bc5db90638bf2002453a4bb78cd62edc67d5021a52e31c2803c4f100113dee2fd87c49cfb194c16f4dd1802e401c00b80190d5a01ac17192a11a8a40848318f7b0c860c8473e8dd0a00f0b8418886db1c06113c30d90070ec148869108684a183430449952a9834216d2953c76920d54a8e3318d45254313b4004529d89fa253294bc665252b13f46a24d018aae3402944c50b17cd49c62ff9148a00f00940f0498585c201ac27e8985129a153c04f809d200e192c1a490f905ae03e401081e0a4d3153c6348d638ec2358c66452538306494a8b2c5f914b526163b0801109fa33244c28078a23b190c32385aaa1c71d8470ac44f0c49358e0088f14996313f42a54c718f1a31a43b04bb984da255c185867b05561e041504b258a0e1b1a00bc93f002d24d625e854a926343dc481c17d1ee923462fc85570306177c6d49294914b094462246b18d5a1b6c36a86510c8634dc27242538a96153c250813d1c29005e27c91f50d6201ac00b86651962253463884f9002e19944a6806b0d6247d465884150802094c2e588a516a22d645aa8a57120613cc34f85f917b61ad43cb81770ed220047b985ff04f218f42ef48a5882a01ac4528bcb027e172c48c8bdb02ee18b4125833f0f16447c7ba8f6f159d229620088a511a21a7c03584150b9624645ed81770bf224c427985cb12322f6c0bb8f730c5a17fc1258c77108a2c6c7b78aca926317e435a87970ed231dc4008279049618f4934862691a32f645e786a111a12296035841514e604fc2e588a517b605dc316824b067e1e2c88f8f751ede28ea468c5f909e604fc2e5862d04962c9419f425389f2005c332894d00d61ac48fa8cb104a62d445ab8b5916aa295c59e866b0d3e17e4468425389f2005c03586b123ea32c420089310d3e24d45dc8bd7179a17e4279825297731ac427c806b23ea32c449a866b1ac62f2c5c384f3027e12a434488250fd614ec2838bb89ac701ac35884f923ea32c420a85f90b8224645ed81770d3e18b41258c77104e1ad48f384f30b7e2e0a63bc7930eb6080619f810b04012f6e2c48583073a358a49dc2e9223924d653c8a7314c619ac279813f09521a2441287eb0a76141c537493197b229ec5e78bdb17161a842fc84f3027e12a435a87970dd623443c987691002207c318833f0bca07ac83648e18cd6234200bc4f908221ac40358401002e153c4708663129a24ec871893516aa17ec498493b827a268c501893b1409250e3c592589277060c94a92a30ff123862a584a10a9e01ac2008c7711c2438c49a8183128624ec9448b54928701ac20085f90aae4a543f887f70ff6208c2ef85ff0c4a18a42db88f512864a5c5ab49358a9e24d49448b52a1c7153c452928914ad2386035840117b2252453d8bd516b24a5c2fc81830aae18a4470929498ef04f40e08c7714ee2f445eb85fb030619ac344881d104e447c3c98279067e18f41259089211b16dc3164c77827a31dc2fc8e1517a6060c2ab92950fe21fe43fd90058f26177c2ff8f41a2ca18a270ac5f90cd61a2440e88270ffa1e4c19f824b0c5218b42ff85b70bbe178c31e81eb211931de53a8a790bee155c3358689103a31dc3f985b71a0306042bb41c197b229ec5ea8bdb03064a543fc87f70ed2208c836401789f21ac420092a90d3e005c331894d03822d545a98a57254e2d420e0c1c10d6613cc5e58bc914e624c60c185c70aae4a54470862483831a7c0e08a7717a22f2c2fd8253827e4a8c35a41c18d3e07042fc87970fee094c300c1832529094e35a87931792171c09f8d3b067d070653a89730bfe49f200bc4010d6213e4954841100d6070400b86b309e62f2c5e48bcd16a224c453981830aae19ac4a6864909ca03cc87a920d1a02422200bc4f9082201ac200860104a6005c70a8bd6802f438c67a8183002d33d65db8bc884a733d45e88bd70bf6094a67ac4f9082201ac2008cf51c2b2f4c4a18b5703063b3c4b982e124a606fc2ff929d1c2933d634f92708c0329d453b8a790c0225062fb82538b763d020e0c4f90382128467a86b309e62f2c5e48bcd14e6060c2ab866b211216dc680894104a639041be92a084a71fc43fc87fb0f26094c2ef4df78bfe462a67ac1c119ea438c5eb4cf583821804250869f09f217e43cb87f719ea2f4c0c192531c8216dc1be83d325422e22680cbc90b722e0a67ac69f0bf21bac40f866b0d0e1ad43c99259128304fc2dd8bc88c0329e453984a514dd07060e086b309e62f2c5e48bcd14e6060c2ab866b0d12422440e88270b6e1ff43c985df021a094e2ff91650c55070634f8cf503822f445eb85fb1d71070667a869f0bf2340440287970fd61fdc7638bd312822f340c18ecf12e604fc29d92531c8207043008df70a121b141e7911b04a6401267ac69f14ea29dc67a8a78a5532f6453d8bd5179e1a84953c5f7030613cc3cb87f725294a0e941862c98e3152c2a792a718e132c627c86ad196131c625e85cb1ee631c431652a781863c22952c26d0d020a92951c79324b13dbe2e5867b09721a52658c3910b9a10cc87391c70cba3dbc0228cb0a54310cc8e383fe996319941c885cd0866439c2c4865b0c9e00bc658529d8b6e03cc87a8626a537060c925d24b20e1477e8ef8688a4e319ac9385297828a43d263bc13d0c4a18b42ff824b18ed))) (q (ReplayFast.packedGroup 6 0x249098b609753142c2828be896e713cc2788bfc96c3002458e8253021e1a842008c711806303c54884ef0bf244d48818b4317dd2d2686a82d904820782129c00904a62c7633384ff12992a3e335866d17c90fce27f866707e520de2fc8a8284a7043c004866709fe094c1f9cd451691094e0048253021e24fc27f86671a8a0fcc41b840112e617fc35085f70dd6207c89448378d4217dc40287db08022a3c41b840112e617fc2fb86a10d6a1e4c09f8f40951f10044b985ff151e0cb492943f38aae17dc27884f317fe19ac1f94253821e094a470c13f2175094e004866709fe351412947e78cba0b5a129c93f00122d2412990d9080231c458e88e10bf229b45418a89027e1f9c53f48e191c20e3c92048e18d4220143ed8a2111c22e6c5a18b90963b2de458e8c10969313fc9344b1d827e4752129c00909fe100427884f3127e2c746388b671506094c5fc4b1d980a40845ff410f8012199c27b894d021e0024474c3990d611c1e3568d370db11ac62ad8fe2821f002458e810f08de13dc27280f30d6228ac359840109e623a4546870716e5297e39e85ae8e0f060c5e5810d8f16043492c46b180122c74237810f1752461c20084f708de139407985f711d21a843838b7314be2d240c186eb100a25cc92987ed0fd617fc72086b107a60f3c5be85390a0e2d82383c40109ee11bc27280f30bee23a407482b90e0e2a340c185f709ee11bc35086eb0fda2eea383c5f70d421bac40289731d9e1fb4396822f19de120c24384a106fa39b472080ab03061c1c6ec4ba9821e28aa474c55711d1043e08784f317722ea44f24bb9821e13cc5e78ba9963a043c004846f09ee100427280f30d66461c6ce855709ee12845d4854f0292030c314862d0bfe16dc79d85de97532ee40c18bcb103a1a2c344866b0b7224fc5d44bcb89ee11bc5e54bb98aae13dc2378a670b721a2c40e87f3177215d25e7c00909ee2c740878bcf0a96043c5ebc4f314412f3e359846f09ee139407986670d5a10042508bcf0a9e1b040a482cd018618b431485b70bfe1a2c40e87fd0bbe15548324bcf894213cc544817d179e18c431e91de979f13cc3598401179e16dc49f8c110cd61a2440e88270ffa31dc6fb85de979f1acc345882704a231da5e5c7f317772ee472048e98a9e052406180bb0c5218b484f85ff0b6e0df4474410f963a00242379187021e29b44f284f708de1a8420086eb12e61fb42ff86b1177612041be89331c8216e40c18a5497771a842508bbb24a616e475c8b4a977729849478a5494db17dc8b2410f89ee1a842008bbb0dd643dc40f810f12e617fc3588b551d8e41b434581830b7229b2087c6a10f8a1e2c402872d0dd6207c87b846f09ee13940748bcb0a9e152c09e84a1021e0cfc83681f513552f2e23784f709ca03a424184a1127e1a843e2878b100a1cb47638cfb15263044318813f19de35d40f6833e977717dc2fc89aa8bb304fc3358689103a209441387290fd61e4c677853b0a82444421d8509015617625dcc37d090d2d562508d9c963b466c0044985827e22fa300c4f708de005e01984868013005c3008008861f14143ec88411aae070689180e91ad500260e0801717861a8c5e8898509e2002453b81830bf62c745dc830e963b2f0c3518c690ec20de41bd8bb7061d26160e08bd1002e2f0c3518401179e29dc0c185fb16aa37444c28bd9179613bc375880521ee1f6c58e88e496ab07045e88bcf17ae005c5aa8bbb127e2f625ddca770bf6060c5e186a321b219ac61e84ed09de2f2c2a7854b1ac604f4250844f177530f633586eb21ee1fb413c863d24ce15ea5e7c1c1002e401c5e14bbb8c4a3f84314430f9b462b3a0e0cbbb0382005c00c90d900d62f3c2e386252506113c3b0802506f60c3a5e7cbbb0382005c86c8c690ec200941bc837b176e171c33c840f0b62185c0d04bbba54607025dbc6630d5a09b433d86608383005c30081c10d42005c2008bcf130a2edc5e28bd3179a17dc5dd4bb7802e2f3c4c2801921b201ac61e844f0ec20094011837b176e0b8404d830d048603e416d4bb783c2255c1878b57176d0c3e0f089570c5a09843dc830f0ca616c25dbc6a10b6e2eda187c2e10142078418782d6987b005c5e789850c52189412c85b716ae1a8461e8bb7976e19bc343881d0fe63bdc2fc87c49def29d4680c5f71a0130f64ab8ce503c2008401291ac979f404461e4bb7959a494c51d41c1927e07025abc4f109e62efa53cc625049616dc378c6f10d0d070600b81c10c0343642ad85c11dee439c227838b0ec107062008bb7179e17dc2ab81c116b22d5c33584fd0a961284344881d0ffa177c2ff9149097907065e78017176e07045e284fd09e217dc35084010f2e00243fb860114f107065e785570bee2edc20084fd0a9e152c09e84a1038219ac344881d104e1ff480250638bfe48120e0cbb7002e13f42a584a108022f1c80381c0979f005c5db8bc117aa2f4c5e784fd0a9612842788ec6979f1acc8314bb7802e2edc2fb86a108022f3c5e28bcd177713bc40287db16862eea94bc26d05bd2f3e94b840109e22f3a622c2ef18892f3e2fb86a112e61bac40f92a1179e4aae2dd91e6a5431bac40f85ff225220143ed8b4317794a5e2fb86a1177e2f1c2799296a10f17dc8438932a52f19ac375881f0b761a1a5dbc0170d42) (q (ReplayFast.packedGroup 6 0x3ea55ecb0305f22af2184c30917694afe0d781a31cc14aee7488fff9ffe06a47eb46c98d924aec36352bd8a023dfa95dcb1b05da2a942828aa2a57348ac5904ef18cbe0a82161c2ed1de20b0a550c2ed05de2a8295bd00f1ff60cdc7bc4bbf85da0afa5dacbb50a162efa7f0cfe1142e142c50652b3943e46962818a149cef3f148d28e7695ef2bdc17c8ab095570bbc1768aaaa5632c5c2858b18a55f09c415052ad82560cba947d28f1f8a06b473b416fa4560bb40b752a384d2099c55252a19e02479a36ec5050db92f3e15b8bcea51f06ac0da8e609eff3dfc8fc46cf8d9e1982633c30d18cd332666490aea4ef269425389a094df29bc2538a62969b2cf42538b4c8afb15f413c457b830615ec3aa81fca4d30ff40a790a282ab060c0aa5267856e0a7a927c08b01120cc22efc5570bbd132622784c8a48339447c981a91f39481618f8782a3eb1a042d651e98d3e1a845ec51df855a1a5a8ead25708bd46e61ee8c30a36b19ec93b4da39b4644d2664c44d199146b633c92768faf19c428584670fae1b1a8cdc32122ef186c36b51658a361b6a8b1c4a5141d006600c8576a2770e3c21441c18a160702894c389090d43e625289a4a0db18fc26741c1903a206c3b990770382133a7f6c0b5223539063358fec99d341b42bb48418f4e33a442047ed86fa46e4720457b8fda43dc13c863d0af6121a675c4a519d543a620084cc848b0cc412482450b5d430612581fc952b17ec2fb8a94a177141450e50798c261892836c7f7249d41960ae873384461cca810c613229140462fd85f714ed3ae62338eb9099d401e33884670a161f5c88750058a16332a264c06b09913f8e15691d28feb099c33a87f48af70df42bd407f8a0a01fa7f0c5051e97141c5054f418aae178277fc1811dfd3cee35090c09dff3dd48b18efe9e0746e477f4ef78f2e155c89d4eb986d21272736c44d0a49387e2278f030ec134c62808d311e1937de123816c9bb3439c01981889af335e44f64dd38d1241e43644ceb8cda33aa6e8c7c51abb20fc6ae46dd89de1b742664db988020df42144da3a206133a6bcc4a313f9357633885071ab92ede5db84e89aeb43546dc82d89ad702342954d638f8a20fc3634ae786222b9a6adc69f0d42307a69bc6190c4934a60b28aee99df140449f4c77a1d21a22638c6650ab6374a2ecc6a10bb12d565aa876904f218e431a8cfa98d31a8c3508bc2987b099c337828697e7094419c4bef882210a25f4c09710c52f9613982d6979b2f345bd8a06979b2ed45e684a717052f2e2778bca979f038414f4bcb8f62140c36e4bb7889a14aa5d2c2d905b601a41394b9380ce01a416d4b7b894a12a44f74b7193e6129c506427384e609d40134ae785b60b64034865315cd2d8635186a116d12d564138d2895df08dc0f04ae7862243e416d82430dad2a2e18886d894cf1284244499588ca121a4b0c66d094e33ea49cc26504f1247e328847d0d2922ce8da86c8914b0c2c136896090ff05f413c47d98a1647e23e5c5b10b5a1c1e22990ca8dc3141c252887e8bb31a7c3518c088ab309b418f82d888d309b418f82d686d31f2c3ec41f78cd619bc5784155a3ce043e844881d0c7a477200cc63523710026004801900122c74004866709ee055423784e501e647d408786ad00d6461c360854f123e0b340a480bb0186427c316862907361644445415582aa00240878253163a13dc23784e50d5a30ac1648f0d0cce351449c81f706d228a42fd89ac86d328c44f38b5509e61a7c09f81f30a0e28420fbcb71182a30345458ba5030607dc57382ef114907de0c185fb176e155412885bd18ee1fe42bb4155927e043c0048b1d08de13dc2729187123e104420a91f50d5a01ac1298bcb14ce0e6c211802704e611a40aa837d09ee11bc27280e90cce10041b481f70ab22fcc5d74559894a12a45c941f78d3e25cc0fb8c19152a2bbc27985fb16c107de27987070cd604fc7638689103a209c394879319de0cfc0fb88b30bb111a607982e319b645dc10d436996f6307c60d8997132a2ec409f84f30b7212a4345881d1046209441387290fd61e4c677853b0a82444419f80ab024a10ec11392870dc22fd42ac8469074a0da25e5c46f09ee461c48f8c15182630345d285b9090e19ac343881d223e105423786670d5a01ac1cd802704e625cc5738bbb83023dd2383cb7714ba2d1c2fd928e821f00240878707177313ec258854a8e0f0024383801892a3119c26648d18a0a47a200cc0190cce13fc4a88761004a008c008837924111c1e08780090cce11bc27b84e511a219dc3834951929a351463448d1801213dc087846f09ca387c8fa86670d5a01ac36082cd04a623442fb89510cf219842b380270736121a533c3f300112346004846f09ee1394333810f0d5a1b0416686a1080223443cb88010b8e19e433085551ab6177a4bac2ef0f4d2346004810f08de13dc27282530cce1ab436082cd1a8a24e48fa806b08020fcc1cd89750b8e19e4312888b0bfe234404b84f314cd25d6237866700d6254433c888a92a30d544c589750a0e25421f9c4f71b2d094e27b8d78821f00240878253163a0fca5b0c1831b4525ce34085670cc1094e0048253021e2d849098b73163a10044b985ff177211c43b0809f011a098c3144bb996e617dc35086eb0fda0e9c1be8f4a96c3) (ReplayFast.packedGroup 6 0xdfa04bc55d0be102564a4878a810f18342f8404189ee309a01ac86f02be026401a921d012e46fa01ac03510f60a4c053809904f6025404381510562217409f8f78806b21ec0538041111a02648fd803481a73f4c140900e814f1294446404181320a4c13d804105663c6204cc85109420a4c33a827b097612fc4469245103a447c05382b110ba3dd406984ff10f6491440d87c7103a1dcc04c8095007e2654243846f0a4a21d42818b430282406424d8e8f087e330a069c39503022202053c4a1111a12fc25d829302be1bcc01a84f706aa124a01ac29301a6057c43d9245104a1fac40d87c70ed620743b986cb223e099c4238675014e026404a80350a4a4cfc43a86d915161a8c277846716860ba442b91a70a7214ec40a849b087e0d9c61e8c4b02b602d4115918086ab12841aa46f382be1284446924510361f1c1498267097612fc33a80a70132025437982e90db21404292849d09ee26541aac667072a220494d90d110950a4e1498095013214948fd809501320a4c292850106aa12ec3b8c46f09ee45ec25f429390f60a4c281887523f621ec149850310ea214425d84f70ee1214604b91ce8ee3025c431888d09760e3c249c6831b2e12ea149c15f10f60d544468851094a49144978825123221720afc0a702be124c4378771094221ec922881b20ee207488f8683012a01140218041002a12ec25f82b70566229446185070f4e03ec17485ff05260aa2461c8fb24560604477898a912702b466380d48ee3128443d9245103641dc04c80950a56230c3b888929187128443d8893248a206c83b8097008a010c02085070f4e03ec17485ff053e498446147718086141c3b887a691d7158c695449390f6223499b835482bf026404a852b10f60114021804111261a7c475866b123a353c40d907710de141c3d390571fce3c8c9a4823109260484404815f188124764cc88eb9126029c4758959012e43f448e48eb90f6141c47547719e363f52053c0a70cee4ce41aa40a790f6029c3b8888c93334d0443d495fa3664b52053c0a711d6257c053887b0cfa26624afc87b0cee4cda053c0a710ba46bc4af887b09e619a443d8689104e1e4c19f88250fd6150405b80350676089c092843b103a1ca46798097223514fe0808d068283209c3c988250fd6050429f80b7067d257e43d80a70cd22174344882512331fac84740a78cfa224c48c80a7267621ec99a886f0ca621d4340895ea68710042f7495f90a2390467582e905f203a44af885692334d0c99a40a790f64cd448c84a1094a12a40538db3071e24729a4c04300823f9c1408f229233194448c84f7266a1a0c2419187097d2526365933c923319f499d933512920114021891901f617fc930534789f213929a2c0eb0f614d0e43d8771894a025c48e86510ee14d06252886ea67f140c43a533d84d20b0299dc67d26734cdc43d477189421dc40534f1b80820a0478d53379126141c43753358cf222324ccc9990a0e2562999c04500863f3424a8fd4a6631a941348640a65f1a9413486410f8a13b44ca532d84d60bac143532b9e8205dc0df8216a65309743164d1585c63452939d2730b0d23be1ca88ee8bbf17dc2ef4f418bee3d0289dc4ff227549563538f0497d717ac5f549338bee24ca619c13918650f7e17183de815302a492a4c8f8176323a97dc69f25f54bf634f92fc9b6713dc6d9515180c645428d1c0392345204e1e8804a8dfb1bf48628812a64f14e46e3910ea64b13f42a745658aca432a991c6770daa092478651778cfa45da990c5b720f14c7e28e854e9a7b34f4343531d89fa34fe35386c08c33186469f4bed84762fb298dc41109c5370e3538dc2a633146c64b5317847a42c288cc319062e0282847c13f223123d684788f4a62b141440653138be21dd42da531180ca01ac218530f80ce01ac274530d8c2e18aa985d17f00914c2632e864f05454c1e2d28660a60b04e41974ad18d0216c2565cacb15a14c0e2b081850b054c0678e85ad0c162df630b81e695e72bcc5be48398a0e20e2886c2ed221a48aa4b2c61125ce18a20fec1c303f917860e192c512ca17820c9c70f0326176a976c26925d94bfe296854ea5fb1a943508b38a5f71a8c3528b32a5ef0e342388486a5eb182c2f8504980ce01a486a4feba09240c2463cfeb118e3e6a96dc06b25b54bc609c82d8a5df0bbc1768a34a5db0bb41604be38e1e01245f186e4a09702140488262a0934124362904aa5d314ac27352e1813e4b82973c237047a17c284cc55d245a182c84c85f0a5cb00b489f52e38066439a8b8c5c122e145e604d9178a5c302341314193a2d2064c0f6870c9bb319740b38dd8a5bf070c84252dd826244ba66cc02119b14b6e1b680268c0f181c3c38784a5b3097410f52d784ea039a82cc24103cd2f8e354916120b1072e2ee81ca975336140244b3b97522f8c2838bfc95972b2c2548ac08ec71d8c13c4af396760bac57952d585da0cea969cdcf245539de2ae8d6d0bea059473b52d1956a141455b52cfa01e40a4362902aa59b19443e54abd8d022ed43304aab95562af2965c2ed1539374e05e862c96f7374c9204b7196f62dc2964c17d258f09440fd52c582fa48aa961c2a52583032433052bf811602241974e778bea18440ef4bb584de2ed26e9d2bf1ced2ed61388026960719ac6e940fb8cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4033899d12da264c4ad848f0932125475d8df91c6239d421f83650bba046c2638ecd0b3e0bdc735897f0456073c99347b581b6024400e85b70b6245f42db85b101b637cc9bd86971be61c94289899d12da0bdc4bf85051d1d1c9606d8df300d6019c2db914f0e4a13ac328865b0cbe16c49bd8697128d1c966f982f7131d144e6f993788a231444047801b01c1144603280671bfa041c6f340db9be6309c035806900ce262442d914b194a213c06d8dfd1c0a385c70884cb088a0d9420382bd0f6a1c9472f41cf807a02ac0e740db90b6452c652806500ce036c6fc81071c61036e06d806700d638ac032851081b70194033882b0f4a464406d88ff1bd20af472f40db90561ea43ef90c5092a1114090806900ce388426580db115a0be428948ff905646f42228121007a016c033822d11fe47040558e2c994b01ac0338e991c4a213c70588ff1d39213e03580650cf2007c00585b7131e46b476f884e931f024c047852a91ff0d9421f84cb23e620aa42dc06700d24a5c2db91c5194a23fc42d800b003a063c034806705da387448748ff801600740c7806900ce263c47f8e1d83023872652c00b003a063c0328df11ca6023c0d88e79194a042c71e49899ce6019c034929711f22624005801d1c9939ce73982af1caa01ba739cdf3133a26240058069003a019c739929711f239360c781811ca6387670e82bd1c9939ce4c4800b003a235473889131caa23e40c782f90302394a738c2ef1d05395603480671ca937ce6f987829ccb01a403382e305b5395617082da9be716dc6f98e5523a6264c03580691ce23a2430985dd1d2522b603480671c42381473a882b115a397a72ac5b70c26024400e912b0b5d37ce33e85632301309e035806900ce16dc7558e731c5237cc7438e650d7e22749ba89930bba395475a86d3184e13e44b64e659cf619f43098e649cf74ddc73d930f26f3024c047852c9cf70244047806900ce194432d865f1cca16c473d86d326f139ee0338e2900d239cc74b82df1cf54dee048808f00d2019c9bcc2910fc54dde0338e2900d64dda9bac0671c5201a47398013003e002c74b8ba51cf70af447c4e6580d239cc0358eab1d6a16ac2ee85631325395617b93789be7019c71480651be6023c0058069003a16dc73291c5031e395473d8219194a040c71f4e7ba09606c473d4e65812200740d08e6500164dd29bcc99d0126023c4bf852b1d62141c4ad537789ce309c4b65375834e063c72a53738d7e0e442e684330b124dc6443862ca433183490c808684ef00940118276a3f7156c8fd527389fe0e649394eff8bee3bfa48ecccf123a138a9b7c2e3040e08ec86a813101414db6359936b8b76456a596c4f109e62cb29b4c4f317fd4d9e27984f116c94d9601380f517494d8e208851509c53146034806b18a13e561cf8f94a6c315840c28d72a6bf13cc3e24ca998ba32a46ed535d8cce26e29adc6630cce12f2654c3c51b89328e1e28dc0993f32a46518c9f0162330a9acc7f326af477431e8578a6ab138485653538d7610ca9a8c43908b92f4e0c08bd2a24319bc8908f74a69f06040be8a88a69b18f413c534b82fa1994333818114e94d26332866703022f228d3c5fb234d4d060ec89569baf01d410f4ced894233c46eb8ceca307460c3cc4dd78a6614dc6eb533f8242035a99dc0b110254ce6331866717113cee2fb8f3aa66f19bc69e48e7805a239a99ac6650cce239a995c09d21654c5e0c18a2aa5eb446c31252b38cce27f27f0cfe12566289a978c68105514ad613481c3058949862b185f0a4a30604950521d8c1a18928fdc16b0b6913760bf920686f30de426e8760a39f199c8dfc2a1054a04d496180e0a35f0c441a951a7830600628c0c61d0b5545f614b81a0a2f7171c83c515b8302006289ec4ff07321202892c6132279446e22a9316a21711542268cc4a20b04cc97850fd8cfa18742d64e0f806e383a057c0af21f92f8e35c821717c543f605980b71c85383e01c803d1c1d055633585fb02a9406633386ab09ee1b027ffc50523f13f9e27a80f89f8f2ea41b680489e6319ac84342bf85f209ac15f4f2383b20b6c16b865d019636c42fa4e018ac64bd26cfcf231b3e3802794c60b19893c8e0858e009de319447784285822e02d41424b5d96ba0bac9184f1b89fe122245fd1b3117d3b7e25886949c033b7c0808ed49b3f041c7944d978216041c7984d07830205f452046998d320282663c4fb2249310687881de984f3ac42658eaa9517130c07c477fa1e21dfa4ccc3430d81262e113917c92b303f42eb494984d60b0248ec13301ed23ee0198027071a0642461c02b21ce063a11fc55b1f8d05ae0b5823f0341229609f89de911b27ac09f8a2688070f042014539889210f429c428b807200ec14548818832333a087c4f50a2e139200cc10f0c620062087c10f0d0d21ee2818d9e90eb10dc22e419180660642437c19d031107ce27981f290831294420486389f6380242ed10b0c6218bc928485789fe10ca428c5630b59212e2ff8d10908f13c43e246f38aae1fdc400932b0aed19d617292b4892700cc96d4367896a1a521afd105099d0d56023928f1ffd0a4e0a5814909fa0d3a0f1c12701ee005466e415f8246123406b415b888a456a0a8c43f06ca0ea20a0c1e303be05cc2f740a7818a36c204cc35f0776) (q (ReplayFast.packedGroup 6 0x100c4ad401b84ba198c00a82af0466338406f8c99007e4acc247848d1b02363c096801a802b198c12e82b704661aec67080151b16100e39c8347876a10ca00ac23319c200fc00a92b3252608cc67086430c963264151848f091a04ac6c08d8f0037114400d4257805a10ca119c233008a097412b88be846704f412e82330d76198c15b81e51b16154c47f8d0884af1aec1da9155086508ce022825d117d08ae21c840282df08cc49240458cc6097415b8044810301840b740458c12081c0328081002a198c3338257068e35449498c99008a23fc25d8d8a808b118c29786bb1b0e02c41158d8b0a96251c8588439008a3602231c52f086a361c05889470456362a141cca31ba908ae01b852f0a8e363c21d82831b1e048c03091970e2e035c38e822d045608bc9998d811af636542298e5c868f202435d85530cce198c67088090a5e361c1a380ad08c6012a404c08111fe362c331866709751826331825f04ba0adc63a810b020e338465f81270291020630480811012182412e88ad11f207a4058912c91f3097447c4913814a44b247cc663056e361a456c663056e31d2409c45d0f7a0aec2044809876e1aec45684328103097404047af886e3ce2304c25d042202063318d1e8037199435e825f19b64bcc0329132802b005400d80210c86192c331864904be095c12e82b70c12033c64c8081014204c41518d7b03424d741408d328103182447c825d0cc60adc3328ded1a12244c6c380b100460034010866704ae25fc1d080810366364a304c66304ba0adc06287af025218223d7ccbf02023382304c25d04be0522040c4350c46262404086f70096069440983c51a72166c6d340818b6e10d435d91970f5e06944c78081089610a2040c6470c864aa413d88090102048c090860911ea264c1e2922e9327199433181811755263e6db8d4b1986166c6e44989993e166c0d28c9092ff23e421a83b71e72012a4adc6631d01244e12f825d09421aec48982fd8aa60bf42a549478162321247fc8ff2565244e3328ded0cc64acc47f8d1e91f3003412f825d11f123fe9a486650cc6199c2528bd291f3428c45f48d5a4ae117245fc663056e310a45cc031266922b635d86650cce00cc217836d0741221633c88518c162142439c8731f523f5c0d28e9090e721cc0d681a71ca121ce7c981b31cc1216e0b58e0085bb0b7409882d690ab4a3c95d484f9bb2062a41dcf57035a38d2415c1b3034e38da3f1c2ed05de2a923efc2ef25951ed65698b2105d62d623c7cb2b15b20bac5b14755878a0ee475446978d2e18b234cc0c100b11a5e060805683230e8401281908ce713f4615442b8c16189216dc06b00d2019c16d82df0d7e197c274400b801601ac4368329227622142dc886686ab12bc2a9432989fe0e6498842fb917e332a005c42b0016251a047c093011e01ac03392e882df08b48d1400b8016024c03580650e8e333421640db85c24122048c6530cba16aa009c5b70796339a005c0db02de004c005867b011e02140a48090838f3b740838f24812316dc34a806500ce3b641e58867096621b2009c01300160ab2009c5b710f1002e2db91c500de004c0478093010a02442db91c50d32002c034801d00ce395418887e30ca61a5c1a287b5031206b40da81b31f2105be06d81b3036a06b40488085001601a400e806702de23e40e382fb252e06dc13181891f220a447ce42fb81b606b40d9816f11f2071c0498091011e004c042800b003a16dc34c82af06aa3e4c131818f0fbe39920e3c06719ca395418888d505d226741338673107505be44e899301b606cc0da81ad012200740e381a10d020bec0b79131117217e40fe91070ea905be489922b0ebe447c88191e50f1605bc194933d1e860ba44ce88550db2256c4b6850109e21d0623384ce86530af419c416f82de400c4ce80eb10aa25b217dc97f05f6244c09f92d3067d0bee279889d13260bec2fc913111710bee44e89930d4a44c496f88b8838f0ca417d81c700ca01a40338f33020e3baa17dc06b00ca019c17d432980ca019c77781071e6d071e06d806500ce071c76980eb12da453c4a341c786ca071c0e1803700b6029403886e30e0906de034806704da0b7206dc0db00160074916818901b648b40bb83290b6e205c2ad8ad11056092c0ca806900ce44c44278913036e1d043a1911f0f1e48ac19c88f905d24a5a427c5b70d62156c56886810126007c34b8291051e2ea442d482b90561a0403280690b6e1ac4916861302ee45343da913104361ae44278697051e216e638891f10d9213e048808f065e019447c899d122609a41768f431be2040c3b1432981b616dc846832910570214005913900a50ca60498091011e004c04283291056399434c87de90570ca4825801d1caa1ee43ef432980de024c048808f002602141948699232a1e0c33c88d5055e244c738899c8f6b019403487b48fbf0244047806900ce4654392867d0fc51ed6171821a8e4b194c6d645138a56144627a84e881b7036c042800b2145131e0348067063e4a5a24cc06b00d217d206dc091011e01a40338df301b6126432986810fc5126639285130a22036c1748df3184e02440478085001601a400e80670b6e1ed432e87e30932471434b818f065e4dec16e8263098e125443944c79cb239ac0d18e7e8933158c035806500b6) (ReplayFast.packedGroup 6 0x388635f8e20900f1b2c3b982c10c7e201a8f7c13322b94456175911523dd48be2788b98962b1f7c58a4ee58db21fac280908e9db702fc2934d979b2e3b940808edaa417155440a46098a0a182204ac095067548062828e7e97db2fb419746ed86761bb48f351f3837e49821afc35f129139fe07584f11cfd2aa6019857f155147be1758948a38704fc96a51b384d246be0c08f02a33b27d42fb89f6a323280c8c6c5f714093e466e692e50865371e7c88d4e9997371c6654f1785ca0ada118c231045a3f0a10ccf17043142de85b8a229c83040496a460985da3902231c4630c112bb6329864b0cb2197c57651818cba194c32c865f21e24c0224dc4670a16126a8bec2f90f4d2b66337866b15b1456659d8c0a845702d41154b258ce22c923aac3c30ea93c8e1718f2283fb17e40fe514d8b7649425f1c6ad17c542fe32d90bea29706a486b5143887e47ba7d4c4fb1f512bce21c8af2807f01ac01f48858b8e2212894c4ff2251064e8c68192a26713d49b150fd8ac643f2896c0a50095102e12e840a82b7122c0ad4d4989ee3522895c12f22b1441e13892c29e0717dc78150bf88ea4b3267ec5fb19f93cce17292d897df3ccc5034ae785c22b9a5c6c4f917dd25ce137897286eb0dac1ba84868a1f2e345d085071731035e28780d6a0731cf42174ba585c22e92705c4e11c15046e08d80d69be7138485c4243848617ac6814d558ca2355213fc1250d8a09fa47ccdf311f20f241e083bb1d4537ce6f9903907aa0f347565039a06e0f6c74f4df39be640e280ed1c3203942de09f89e69b8f371c84750a184c21734316507f8c2637ba83dd243248941b633c8f21232a41463d682471bfd3f7e2328fdf1bf9410e0ce81749fcb19c417692472366443a7d4c4b10905368e27880eb1b453e7e174916a9f330bac4a481011f3d1f863f086049f231bb496a4f6d80ea33226f9cdf320a10d4e17283529ecb170c8e24f63806606427acc26d019632b252ec5f70bf629727abc119022e23d25e9c52117a53cde050851f0c3e2f4a6c1c3911b053cce4f684a713f93c9697a862c9af335e45004f0780c24802780c5c723893bde21e916c9ddf03ac4a44eeb8cde492276ec1811d893b4e17091ae9d9b1a9413588149d8b1e5c35a87f70ed23b12764c5fb03061fcc88f8ec5a69a15da75fcd950cb6220275dcf011a9d3ad6422910e9d5f12a46a74ea59b1e16b274cc2ed0f4d3a4e24b85f485033e4c7d082811e153a3e01287ca8afb09a42be429381860a4a744c67d26313a061c885889cff448c41f86cb0ee641b41604e1d889a38726a5c4431a9539ee03681ed118d39e61bb90ca98df022c6374e75804200945ed83a09ce700c462c4e71886613e43b0842c9cdb18346f74e678b9a34925a5c2eb05f22d2a732c44120fd18de37586370ae9397e1729018975b16ec5d64ab395422aca2bdc5fb0af51f9629d87e50999305e59d8c169c73106463c4e378ad6365271ace351c6e38e40d28f649c6f06bc0d18e369c6b3d6471a81a91ead137e16984de9cb300ac89f4e578d4a33ea72ac52302721e0a729c1d905c60872726c18104d24762712c4ff185520ee2fb8ef690573894415883b1c7a14d472b4e3d9f3206b472c482b905606cc0d38e6b0a6a399a712ce251ec63efc29a8fbc9c4b389471881a51eda14d47f44e319c9214d47654e25a33a3f9262dc60b11d52f863088c5a97670e6c1d34ad58c164522547c66d17ba2a3c3368ad5224a2f7a56acbb309f6199c5478e250cda19bc56a86690dae0c545ad82e90c6a21fc9b58a7d0bee34fc5f08e2b8ac648625d9c66d176538963098a8e9c4310cc2178e1d86da1d8270bc78125e13846035844d214138167028a069c1704cc7364e059e0e28026fec6510cbe0a8a1a9c25d06a537e67628ec90d8a3a6a6f9c8f907a23aba6f8c67b19cf38bc15140438086339a6f4c5f7256a070c0838cfc9bcf0e3c78d4ddd8cb6360a0e0c4670381376685f890285130a24246880c9b9f070c15f4bf385de2fca6dbc5bb182136b609c852a9b5707642fa4da7804e15ac0ee8d95883217d26c7c65d0c9e0a826a9c43b024a1c5a6a8c249216d330e0598cc2991b02d46464d4b86c241ea69cc03125b5347e2a38ca499cf058c4c94cdf805a428a661c229238100fe227823d007d2ca621c83b9165132fe2ae8586994b11349aa4ca38bd62df264fc08d219532662f48c849923047c2658d52990b4d1c3b045a98b4216a43304c758b3e4c1a613d1750f020b7a5e9c6d50c9e17ba552c11915492d8e21e823523812d6621b845a966f02b402541cb845e072a57ed20b07512bce1dc8c5e95db43c40f34ab98186103255bc43706c21022555c0c725812a9621d8cde8a2704e436985eb0a2614b201fc03f01820282530c117044e1c5a4cec061045a47024c9c36f1bb9263e05b8460931308bc6d54379889a0de24bfc3e700b1256e27090d8924b16448a1487f97e6373c43f48ff8c3218a247cc8f91d4a0f1482148f987720efc75f401b8d42006a456c9ed101312a4500460995da2de41758b3688c7118c55c82f915fd118e17782ed154d100e2018a37148e0be45304403a5de29141758a5285bb2aac5794233a0e22bb206fcab705f22bf2022c2e305b9006e35186a51661005612e8045117e08cc35d866304ba00541578ce10036))) (q (ReplayFast.packedGroup 6 0x2954092810f0f06199c27d90d105d22042534ca5514d20b846774a6993ea2d146ca8a690c1a19f42b18bb11e513656353812514aa0b946124a5593f229545a28cef05c627d42fd89a099df48140924b4789e649225a2d36b13e929566778b4526d617ec2fb8a55168e36540a08e55927e39548854633894a18ca7b6c51b1ed933be4fa8cef13424dac359919d1b2a05044f989f1027e4b0431989ee99df33bc4fa52058d4e30923eac7d509a5043e07480eb021e2e7a533c37d14cd043e237810ea2db13cc586516589e22c2a897c4ff0cce198470f847d085141c6046809d02912e2696e912f126b147436c481196260904408491b953a4a6c524427784ee39e248bc65b0cbe4982120c18314d5049612092e9024907261308d650c324592092c12509421d1c5f78125a2f62cf448b891b04822e240e48825104e1fac3c98935170613cc09f908f22220cfc2a0843b024a089c8b6493584822e145c481c9103a0dc449a8b8109e23dec3e28a630bee36545c341c9a0e248145604035806a0722706c0351c193b4601a8ed0918700d44614475806a11d25d2c03517493c9601a8f249d2700d47494e11806a384273ac0351ce92f8601a8be09a7300d469c4993806a264a249c0350925354601a8d5091ff00d447f52db806a4dba55ec035157949fe01a9364a41300d499548fb806a23ea5f2c03517c9446601a9118a23700d493f4619806a186287ac035223542ce01a92da98cf00d46334bb5806a2ed2139c03504e52f6e01a8bdaa16300d4904488b806a222a845c03525e541ee01a90b09beb00d46fa506f806a422a72ec0351cb9336e01a8cda99bb00d466e4c65806a31926b2c03521e92f4e01a90b2814300d40504027806a009a31dc03520dd18ce281907a883743dc8eb4241a2f618cc5c28141170e17dc49a8b8309e635920a0c0350c1a3b8420c841b02822f4c31d41418c1a106471c91f70282193c1208d0a9acb2e0c5c483711aca2dfa989c73d0b69106e01a809f011a027420d4633a2f618ca7b6c03505ee147466d86290c1a3db430c46338c662e045838b8514c603ac0c188c910214bbe2fd936a8c6718cc12e91358c2618a2884c25d222d18ce5c28b890c66298c677d321234d18ce59e8b0717de2e040758b890c662e0c6758b7e8c672e042788b89170a0dc46ca8b870bee33bc31941e783ce2df412086d69c5738ac03c50418a023d3e25e8cb09c57004485c4a698bf617dc5344da78ac64c4a6cac6a70c1a18a400a8e2b21012ec639e931294f300d498c863a9247413482084cb1e9d1b6e33289230ca21b6a491c035083215742fa81dd11021f9c87582cf073a0e2c9b243718d421a7c1b88bb10d462e84491913514f211bc8758389173b0e6c6d34a7986e21a7c5c547e7806a220407a8d6708320b4c74985f318ca01cc774469d83b21f9c6d545e989f235121b8c3710d422e1c89a85e90cee198c53c869d0c1a2e7236dc03518a2157488486db21d517a635085e906e22e1a36dcd95073a077416588c28bd317a41b88bcd0bd20dc425b86da9e6f1e0c1638e008db744d43068c2114f21a7436d864f173b3cdc68546db8c1a47dc53c45e994f21b6c27a85170cb6193c27185e925dd1b6e53c913509ea145c30686db010e4bbc16386431a7d24d627a851712690dc653c84f708de121c1cd83710d4227da1b8c69d226a29e4333846f229e13dc2438d9d1a8a369c1b683711a9213a428b84bf0cee2e7416a8c789b4f00d444080f51b4d125e24b8660a60f444484782e90a0203b2980c55d010d4bd609f89f2892f00d424b4b4d894236745a652ef8a2e1b5279bc4f9083217cc16386c08837106c79b4a798cfa29e25cec3210c421b5a53cc6a314f245ec5cf4a798d464bbc5a086a1173a18bc3068d0b05d229e431445ef9c1617ba977d13525d30c443c1521d8b6e487223bc4a5161103de27c84191ace139c23b80f6a3eb098431451358d4a2722848c6a3212137de169915c97d306748fa4aab95560382434c17724950ea621c83a8806b2fa4434803525be2fa41c7886881a7034c78c4c5589f6152a3fcd1f70cb6359a1aac4fb06a91d563f887f923ca1d6c6f442d58cc20b5462045b38eaa3b0c2d990548123197432986590cbe16c46fb809095db0904576475598aa1d5475945618ac2058c2c1505f926636a42ef4f699b9a10b2768c0671ed1071e0e3810b02023b42221c43d0892110c82f41eb83d63b9a64fc36b07ce327a57ec0eb168100ae0158e5880e301c422f40039bc6000c57e4b63816a2d8a402c2e305ad18ce67d9135100a18cc88187eb099e423c5474ad98cda2b6292bc43708b601c692b8070a5bf12bc969c4fb091107268378486805707249698163005507262e681c891871aac330847588ee11d4013402b8056063c2ad88c2a5b310f4230408182420202969c16300560e440c741c9805607220e6c1cd0aa54b366d5844f1a5515ae017818e83af15ac0eb85f0a5970b8c0ec821a9c1b01a4706484980be2122944d28918212e5e2828503172d30963338c24a587018411191c0a5832dc44fc4c1989fa18b421780bd1529025e0ec8096952b10bc0cc842895232a5454885f9183144360c0867122194aee28b893ea56748b42e0820f0c59442e8858524a553106466252619cf216d2928d13d0cb635ca921c60d0da9) (q (ReplayFast.packedGroup 6 0x1aac2378d4909ee198413890b1072e0d1c1fd413580161a0453580d50d060cb430a81050c160adc1508ac50b4e06743098b0d0bfe16dc2d5863b029e1284344813510361f1c7f08fde8b5729ac8c380d48b43199c00585b707ee053c1c38abc85431a0c53580d5065a182c30a82b70d0216dc150829f1de21c9471783b10b4112161cb84848b43321489d449f8cce18ec55e4105927e041214cc5630c1647da116c5bb19e9035653586810d0616dc58a80d50c2a0ecc4c485ab0976168206ac0d5162a29ac34185b7045a381425d849f051e0a5c3c1852b011204b40998f4700be408c934828f1ef202d414b900f05323c64090827b0b4e40ac21e82352345127e58a86830976381411680d514d616dc2d082b71b160a6c3408783155508b606a8b150d0616dc116829ba0f236b2116c7830a5604dc93341cf864a028206acb1514d61a0434185b70976035430a83b3131216842d5419f87fe0ed4738413596162c4458182ed0b762c9a06ac93f161a2c5434184bb1c0a29ac34085b7056e362c3448d8d1036209c3e38793026a380430588510c5640ac0cf80d50cbe09b414c829718823c648078207007208d477c805d053504d649f8b0d162a1a0c7028689104e1e4c40d87c709760adc81490230876362c535800b0b6e04d406a826d23020a6414b8fef1e32403c030822d0072048414d85a707fa053c80f83b5176a3be41ae81ce8537403c8149023087616dc315902b259e092c13f8b0f016a0cfa06ac5b701aa169c1fe814f076a428c77c80bf02163de206ac6811b1a362c2db85a10cc211948119029076e09ec00585ab0c560e8c24f829b1cba3c647bc882d0f7e46a406a45a18b42167c1fe814f21be18aa09acb150d0612ec15b8e05204636346c59029127e29ac1db868104f616dc7e981350b5a441c30b91bf04da46047f78ca10e7e1f0c4168f79255a0a7c0948bce826b3f4c340865d1b1e0a9409a80e11bda069c7d3431b86362d0224fc93f161a1a0415192cf01a2127c5854b41863a028259fc2a1054a0c6c6454b15865a184c2ff8b150a02295425080fb14112c56196860b0c2e185458a84fd0c96196432f854f1eb2139484686c121fe084c7104b0d8cd62c3258ac4fd00160cb430a86170d060adc34085b70a9e2c541518ab90c592c5600585b7162a153a562c26d15892c5672e862c962316ec5af4b0f8b762de2586c66d161716ec5f84b0986d61c1a57ec52b026613a2555c2b7054604dc90d8aaa8a1f29a42df850e95eb13e477484e300e611d2563c26d1bf62b166738c268acb16bc2d684510ac915ae10b856b04352b0e2148e73085d2abe008913e94d716ec2df89f494d316fc5d64a65802a45e2149c62d05264c9252fc5bf0b762e1252ac00b0b6e32c479282a6949319ac277850518ed04164318355108204124c4c615076616ba4a4ca15094a289a4a0c4012275246e1748ba891ff24bc22a8dee8c6713bc319480d8d022032420c4af1b75203611d823d1d49201e17488408fbf1a7c3508c1a8bdf141c25280fa88ef319c5f2428985f24c5428280eb100e20fa143c9f904d70a245358b0904d617bc1438477229a0be42508ba3240236745cd447788ee2c322b8c50504ce19bc98a8a5f244e20fc2b891dc850f0a245358b0904d617bc25089c9050e36744f845ef9a9e207440d86cb0bde0be44a4880d01d629943ef45ef9a9e20943f5881b20ee20741b88b0f0bde2c348b68f7b1492397c585876fa62a3684174813d0ce917be2f78e5f123517be27d8d4f103a199c1b891651ef629241728d8912822c42135cbef04d50a1e17c8ac51cfd09ae5848a6b0cde353c40e881b0d9641dc3b58b0705f209ac6e58b03050e0afc2f78aaf0ede13cc5c1476f82ba112433783711cae3dec2fb89888bdf353c40e86cb101e03ac074826b10361dac33782f9050e06546e58501170213d427384e50e7a194432d907c8a9b13fc17dc2e51b110a2608785ef13da26dc58482fb0a9a29a459f84a111fe2bd409f82890a0239fc6ce8b9885132bd409f826b0cde295440787770efa1dbc4228289171d295607480eb00822e6247fcba3027e29522a6cd4f1586207440d88270d9620343c9894901d62d048e18b9885f726dc08785ef11fe128417d854d1962140473f8b4d1681153625084fb158e2bd409e854d0a0243b2563cac714ab445452a87de91ff353c40e881b0d962724406894911fe2bf2584c10f13f52bd62dd86ec85f72bd417d8ac7827a0a9a17dc2fb158b14046584ac395ea464c5864a6585f2353c40e86cb1d764a6c6258177153a2992557cba322fa2e42379c5f70de52a760df840a94d7043c5638ac3229a2a72287c50f0a0a142c5c748ff9b9623fc6e34a69961a210458448ff827a1404992480d85f241dc8f2880d0a0223fc4a44a5f8a0a472252ac2fb222a140447fc0e9008120460b58a5e8fbf03ac5cd45ef8bde2abc2f78b4b15e917be58a82eb0fbe2b1a2bbd31319890c6668583190c1a199c35384ff23ea266447f435f84da04dc0998c27055107ce28181f2821f45ec08742418c1a3db493d41258c1a342c07686530c9e17bc16c410f94aa049458e8a6917562954589810f174e365453585fb04820d7c5d785570eaa4c842bb435f89e62c4c7368141158a2e7c0758b950a06119c3c182e906bd043e5348b131756) (ReplayFast.packedGroup 6 0x5344688f7d1ef20cfc25f83f5035e38ea56ec4f31ae12b5e4f28ac5845a19bc342881d0fe63402560c4c11b1526f66d989bc90c7392c66a837910c52aae2fc935e901b05dc939435f8472203218ec31d06bd09ae341826a9513145c7b64989816e4b6224dc6710935007600e898886f7196c1bd42978b9a0a5a53ac56717d124660988df68d3b0b8c34e455f811a24621fec55f07f929b61688aec94d711c48944a69855637c219ec4f30679298e2dd8e4c8fcb13bc3f2451388aa144a530c2291ded297e03292da94bb170c836483b8d4220ea520c24b1cf526260078e74816702cc5304955823232321bdc37b19310b6e16d927e8eff45a43bf49358d4a3c9a48cc0932411245e5c98be491a3487c4f246598bee24cc32c837d09da122244cc651122d21462538a1090832e2c2538bbc8e7f13c49b4472189e22d9a190c323064241ba32cd2490cda19bc4dd45aba2c628822c4c4670a16368a231c66d0cde2b5a14bc3950b1108b62d5822d052e16dc23186bf0c5a084c1c7843288c7013411685b726524c8432c832b0b560a5c47784630d060abc6be8c248cb308b417186ad184a16aa06ec8d101b9195e079865709ce197c882465781e613a22d5c5ab22720a5a2d5c5bb1405169e66d82030089168600484e68123192c048459f9d020e446c1862d110e157c738427f889209fa2ceca5d14da2dda242c5f91835118e02685bb08c511de17084768763404453a85f917a108b614b9139052e08b41d885bb09e629d454484af14a90ec614b85bb0b3a0ec42508484876316dc1d88a5509e62f222cec04d09e613c42cf8ae510822b72116c22d0b3a16ec4d5459d852e16dc2fc85fb0b3a05f492584a107622f42116c5a70b5619bc14b85b720f2168467d84a114aa0ec411645ab809a16ec52045a7852e16dc83c85a10dd643dc2d384a10762240c2cf43b1871e44ec6dd83b08b4f33ec337804d1a0e2d522d0c5bb0fbd167e02685bb1599167602685bb15d514a607582c4852f16dc14b926b14d5143e30a862a8027004c7318e9f079e3ab224fc5b724d50a5e52f804d224a48b40bb82970b7e2cf45c58ac10a1e099c62281ab0ebe1dac872429794be48b40bb91250cca01342df829717162b045c38a63093e143e7ba8ac0893f17e41b8875f0ed2479435a8dcf09da2534583448582fa492a1fec38b21cd0e7e03a842e833b156c8ca836b0f950136026912503390c96192861b21e50e361c6839e87ef0e6487343b1a1b20fda1a0c3410d810e7e2ad839f093d0e5e838854e833b013489c819c869713d41a5419d809a23a40ce4387869e153a1a5c5190a9d0846316825d0c4a1994358922d0c2a4acc1c5908104222ea20cec19d0d0612f452a432f9e3e07820cec19d22720132196ce5925ca1622152ce1508590a862c4838b17b50a5e2db93288527141c84741e5971a14aa0cec683009a0794358922d0066156c3408665001616dc1cc838b096e2f343e58bb5033a00ac46180270e42148c63880cd029a3f847c681011ea9084635686b71b0a2fb4316842f042245e20f2c6b1245a00cc2ad86810b6e0e2c3e5819d265206220cfc67f064e24d20a7c625183217fc4aa413582ea2a52082c34b0c5903769448bf8809b013400585b7265210ac941862d0c4a098430a80a101ba13f40a2854f0a3233247158c1881bb01342db92830c5a098400586250c2a0284215932901ba3394079814e81bb041452f804d0b6e4a0c31682610016189430a80a106264ca40c5842b020a1a0c340800b0b6e12ec93483b10b4e067c1c98bb5026a0aa406e802683270224046852882eb02246b541058d0216dc08283f31e360e9c31286570cb6197c215912e826b159c09a414f84da0c2c0a74105809a16dc994842b02ea041470e84ff0c5a098454a410582ea0414972804d0cce41fc2db819318aa143c5b88723205213fc644862c832705d42db804d08564ca423f83890c5a189413086150ec22a520bac5b7009a041483f8a691b3a12840ba85011ac105d627b86ab0b6e013433381750a9e051414941758d0612fa0a7cce512ae42d470b4135833a2fa407f8174820b379c09a8105009a16dc994818b0cce1a040a783130cce002c2db8387072e11f48aa8abd24b636148b48d6517c504d66f381050cce1a0409a814f87e644ec1d391490cae197c3058e1e826b199c340800b0b6e0e1c1cb847d176a198492d8fc6820b196c8c340fb8cce1aac237866081ab013c0c9404d94d6035419686130c2a0134082813901aa0cb4309868314d6013430a8105025a0d5409b8501161a17fc15b8681053e4c241518dfd0b4e19642d084a10d1203ec4128b0f123236da082c52d108214aa026c68314d603541968613161a185c30a85ff056e199c340800b0b6e04d4174810505420a940ce859f052e01340f2863b0b56053a0f2c00b0b6e18b463a9179075a0ed40f2923a809b199c00585b7065e028435686610c760e5c02683fa854b0a840058a6b01aa1a0c19686150c2e041409a82e90c262c342ff82b70b6e37ac64585ab07fa030431642a180161a0453580d50d060cb430a8617020a04d41748613161a17fc15b83b10b4e167415092bf19160a946aa8bb5090a16ae25086891606209c587888d11310a86356826d239d04d61968a6b01aa199c34085b7054206742cf85a7026a)))) (q (q (ReplayFast.packedGroup 6 0x359c2ff92bc946b17ec6d1866b14c628d458e8a3a9bef04fc3764c77828a31da3aac755240d37c62808f9e9bd712949834ddd903a209c36587931555373e2ff8a9e9b8f09b46e14b6389522982371c6e316c5299e6b88a670c6d29e633f819f0c1a3b8453c4dc39a2a24ec1ef4db981d62562673c31f19cd36de2b18abc8aef38040b585768c6f18dc318862f228132867fe8a0890bb060442e46db98a21b6a583c4fd160d2b1617b8ac4937705c44dd45678ace328257bc66715ed0dee227837a973315a45cc4af5810a2bd23eac4f10fa91b6e35486da85ab489416a427f846a09fa552c0b515490c66770831894bf02f452f4da7934617ec5014da3830244826cac1d91e46380a6c7c5770eea3802379cd110bfe1bca6b5c6671ad5363651184a514213616882852a9afb48cc7ff4d6b8d522e0a6b1c73d16f93586033806b09cd35568698e0c9a53092c7114d258156495a683c5ff26853406869861899f7285425389fa99eb1a943508b1e99df119c9984bc79642459c5e34ce9813e449a673c60d21e532861379042853f4abc94c829e99330fbc2a94c8d8182087a092c2e106220492642cfa71d1a06bc7fd4b55828a2d520e6c6290aa6073463bc14717c101c605580709897402480683c51d053106973927889eb16dc692822c89cb13d427241a79c7a06cc0d38e6a81af048c06b44978d52125a1a3d155068d304e66d9116864f304c4d741cf864e073a1a3c6bf068d30f625d92688aef183433e90210ac615da310c6d10da629e230fc6210c3e028260dc6a721e2079a18bc31722ed305e4e884a5139900d61298034982743e44d441f3827e07ca605c5b718fe08b24d6c4f3135930162798c1297ef1a8c35289ce97db1cd42c34be9801e01e25dbc4fb176e31525f2c5ff20bd2f6e258909c81ff03fc8b086d697a3275c17589c48e6b0dbc39a4bcf80d6021454a4aa19542126220ec027083a3a4a5e4cb0313e92ede0bc82fc976313c45384aa18cb64c3a3f1c37d07e5037e55087e301bd2ebe34f86a318152ea61c7885696eb13cc5124af981360784098433185ae0cc4098c2d70262435257bc4ff1b110eee57b83bb17512bde8178e95079240c21ddc3d507763a5a559c09f23fd2a8659a8b7505d62ba23c7c78f15660be45508af8953f1a7c6b147b58f6a2bdc17682ef153d2eb6512813f13d12eae355915e936b4bd44ed40d3a56e034c4da4ba99d360efc8194ba38d461a945974b9ba4ca30125ccc4170be92e565db84e496772cec60b91590a062fda5c9c6b71f8e10ca199c13906652e462fc8d188baf044c08a85d722ae180a5c7c23902d92e362658ebc888b111421d8eac970f008c1d048118c163ca44088e0096fb182c6d34b17962e2df25c2cfe117092dde5bb8e6096832d049604b858a4641a25a0cb7116812e0e27d90ce96fb407c91f8e8c96ef3f341e28fd096ab051c30c4b4d9f460f147d241918afe06422cbc5971cf12d2e045809b029516ce1018d28828702b40a14013802616ca5a2c71b0e220ee43894b0f961e2d141ee83cf1d092d1674883d120352c5680e8b1523a23a2a5a0ca25167b128c5094b17962e3a2c1e08e86962f0f2491a48798b8621e258ad01507723a12588c09f23c12c3e8138e8b07ae405a01ac03524e52c1e544854e806b0ca41cc84ff25ee10cc017803526c201e4046876121dd2b1665882a70b923c92262c4fd054e2b140e684c49607129c50745df8fe61ff44998db90bbd2bae2788bc090c70e3c4314ac5999232c23b8c7711b392aae72092ec946313c456d46378d0e207440f87f30c6d279e939839926c2061c01a49bf9b9a39824dec5f91ae126ee3298b7d14da1b5a4d6c4f117f122b658384a7162d20366e68cb3043d1e8640691208dcf1a8455546598d4242a2236c00d01cd001e00389c30cde001c11689e70d0e206c83b89ad094228445028851094a27dc5118dbb08da286c8028a3088db1a9c1c788631849001e00389b90cb2001c4d684a11376129c25289b708da26fa32cc007138226b4250822d137619b42fb86a1210e49241be84f1137911b61ca8ddd1b7d0d8e2788bdc856313cc5004007935a08b415886590d0644840bb800714062b5c5f740078cde1a1c40e912110361dac133828b0ffa1a842fb85571b36421c0bd8eeb102a13c41b186e7000e11b43d084a706fd1966337822d0d0e20743f984fb094212241be89330732128450784a71bce27d2158c683056226b4116814d0cb222b44ee86a1045a280409f84f31efa3bac2e691908cb313fc3378687103a1fcc35084a109122dc432c83950b5526b656289c3158a08b43378685103a447c575890313592bae56289e7045a19bc342881b0ed6207488f8aeb13aa0bac5814aeb958a28141718667158a279c116866f0d0a206c3b5881d223e2c0c1778a311b8608b43378685103a447c34182b5158a279c7ba8177104e1e4c85b814d15d52b161168ac5161e270447489b8961f155c2fb818119d12c0e3378f750de2068c61e4ac5958a08b45814b0da1720022585d27313452c0e3378685103a447c576cee31ee92bae19f824b0346085c0b58f6695af17347404ac58d060ad41168ad7158a280c3378685103a447c575890313552bae3378685103a199c3658aeb09f635147cc89d295d719bc342881d223e3dd441387930d06) (q (ReplayFast.packedGroup 6 0x3c824afc95f1d3117862fc85e096db09745b1c5cb0c592d465558844969f0ba439f4b358b8e18b2599c04d02a9103e2b18f290e7a103a595c22d1e592c4e27c8c2a95571e4c3be8aaa830f03ac7a14027830e06140134b058a0e3f9257cce831f9206b4809427384e60b7a578c2e7109e0b7a574ca3305f2275a2ccc599171d296e0c0817d14b52b8e33c91de94e7013404740dd94e603745f846cf845a3d7a106c4a5244107f60e181fd0ea23d0204bc5c11021011617186ad0cca1a742ae809703b23e5c5cc891704e609246b78045041a1d5c367454d89fa18b431485b70a9909de13b90ca95a726bc0e189d6958f08b43434abf903a206c3b9907718cd2ac621b882e955b0ee49a84a9da32e1c7254dc04b267602b47b54a7381ba2e6a071c0e323e2003404490a294d304ac0968f0c914b22945064a678a8e32b42724a638b2a18a20d3c1a71f7e3b2c0d28fe894bf00345c34a579fb63a740d69034949713f46c44a45876a323402b4a4395f203e45a4429f8cfe0c5414f892e947f4c5c4d747e38ca21f8a51cc04d104128de6a6925f043528d60ea85669463196c7ca863a91cb1aac27c91a0854301e4006802f054107ce35181f290df1a0435885c1245a0674019886e917715748fb484187160e745da45ed8b6e1a0470085ed1e511e9e5f0862486ab076468a833d05d221143d341cd8d5213ec33384af06aa0d3c0e645ed8e7a17b241cc69f1dad20d6136830b14d2339240ac6a50d4227523fcca0d09de282a3f3c67b0cc61f8e32d865f237d1d560c187548f6b1a7c41c478f99ba086a39fc26d1a291b8e136831f1a291b260758b128c8313fc214461f82021ec2308c67f063e2b1a2b8cd631e5115a6316873b0ae514f63548db684af373412b8052872701dc1c9909e8a37105c013449788de147c98d43df8c76125a1cfc64d20490c861f085f103ba009a180c0251a810a268d38a4a83ef0b941cf41e5867e2984727417b9b7612bc0f240ed8bf6060c842408f8b76023a06fc2e303b2394c03b807517320194139891702620c8430f84130be5025617181d907be394c5cc806500ee09cc48b8ab314bd023e0fb8007011e025477080df05c607646ca8c790646104c60940df812a023c0fb8007028239545838a8901da425488b4095811e15c404a81f7000e199c27f82e31b1102560fb851b0c8215c497d817b0e7e184406f8289027e0254337912104ce4cdc343856f05d6207440a8b330d96119c2b44095827e2b8c556863301d61e3c04a428996da2afc58280eb19d61e3c41a40df95d2037c59a87b517fd05ee33591e7103a206c41288270e521b2c83b87eb0f261f8c0bd86c909e62aac6fb813f19e6238417782f30d8a14f445d8b63211d05ee8f388250fd6206c3b59077103a19ac97d81f726ce18443f3912104ce0a2c0bd856f102a119462484a10ff23ffc98a828908d63684524830111b21b8a3fccafb22fa2d6a3f3d1e7103a1dcc9688ab51536489c9a2878e8fc7479c40e911f254647323dac0eb106915c60fb808f000e316c2b846ef9ca6370c03b82728ae3146c3208a0903ee2b6434388270f2615c437787b522211bbe06f8309244d15c60fb8b4f0f6a2d442b88ab08c8307dc3f1460f80ee0e822b4c78f1dde2caa28dc1f7000e023c12cc6a90c1638043148015040a4202106c1d9066103c617b84fd08320e7c875842f006201d4109820d0c523afc74980f117c10506770860d028247dc32d864f0fce342a047c08f03ee15dc003408f811e469c4d8408f8a3613fc0fb82590c1e1a1c40e877310361a7c0aa808f1bfa3ff42b4838f2276265420086ef2242099c2b786408ddf28fc4728a3c8ad307dc34388250fd6207488f8bbb147e28e451b8a3d0952100e282908e811f13fc003808f08de359c53185010ad2489c2018b9d21d5146e28d81f704b2183c34388270f2605543778a3a8fc70a6400346ef94ae261453946378a021fe212cc66b0cde0962307c4fd03ee001c30585631e5218a44b291f7082645e487f92fe83ef16ec0fb454d8bfe177a0fbc1f706a717dc9b541f786a6210430784ff0a9a2c7433390d115e207dc59c92fd0c6e3054343912109e62074775856f1d9a2fd472f8467181118de86882e5219e2eac37780eb1811153630786670a9a2102308c4ff14ce18dc3f192fa8c1f21043078da31385183e884913104ba183c1729131073e0d4c569866f06a61a1c40e86cb223e4ae45e3817715390e7e27c84191196192432384e3199e47dc099839f17c1183e0ec92cb1732096c03b84770c1e18a2199d10922620b9427e8d891a22192c3238c770c2228c433a8333264921064208a35234e368c5214a35946a19f418c4a3586a6368c12c4841946a21045228353024a146a420ca0505ee0d4c0e48a7b05ee072427e83531d922074569866f0d0a12842a585531e4a17244204a35946a29168d38a76946b0d4c8d38d8f14f5146e8d38a7a84b3469c52241c984b2445c0a283490391096699284fd0c1a445c98f851b23ea096405046f385ca09743794353946a1a0c68885ff10420ba415983529a930e3c96f4d078bee4d7a633cfff1a0e239234ec4191b561a7432d87e69463076468a92cd04b6319a440c4f31461079620c846f071e3524440813303c937f627884f3150137ee4258ffe946b28d48ad4a63a3ee) (ReplayFast.packedGroup 6 0x349422d81e903da1eec5bd8fc31092354c84b8f3505a63f22000c05d1fa23f5421d8011011604f4081879512aa00dc0008e6101823f140718fcf1a4a10240f481f503da17447c98d031f85038e01b8e610e7a0fac1f6855101c63f5c34d804d12f5040e0088fd101464be2008cfd1011a0edc0088fd3079a0f047e58c351f9900467e8808d020600447eb83cf02dd00460818593020602347ec801102df33347e5401180223f547e8843d01460f4473080c1017202fc7e28eed1ece0c4c29a91d480233f4421e8103076e028c04680891c121cf47e58fcf21960f4403180230022398486480c1017203847b38fc51dda3c4418982290072045494641039fa2028c5bb8fcd018202e405f803d08720ee41e18fc51dda3d9c7e58fd700ba0c4c38181031fb208a40b79286820703047e2803d1fa210e405f8f6701723bb402e83130e0202cc7e487090f861e54051827d1faa040c7e79143098632e429790aa820703047e280bf1ece02e4776805d01663f246998d3506da0e147e18103057909f60608fc501723bb47e880bf1ece0c4c38487c30872028c13e43858bd629b41bc892482071d1402e8fd1011a088c223810312aa174479a8fd509c21d82189c0a9057b436c7c9422584863f0a10ed12d1cc1065e0818f3482df044c08a815d9e6a05167178f1082771d2415f411fa26e336423c40e58b86039208ec04d244d039633d86630d563c4c89c855b073a210433088c30ac242fa06ad13910dd033e8388c6f1da2103406740518d7e33241cb8e20809f333c8c284748077104c217401f8caa3e5c00f83fd0b06439c1c893710d7200ec029869901160e1410d403b8d561aa4871804901aa454c1d6401f8d6e007c01d857f23f900ee35686a9003e3c7407e8abb0d721aac32a81e90b0e0e441c5880d12b21c2c01d8051043e176c0278beb10161c6c39b811f02dd014635686a91e3a1c2c01d8069084601d410380490e321c6c3878437016e089491987370b2631943898c910e45007e32a86b90d4e1ab40f4801f043a161c10b842319664c2c024804f0e1a1c643728051032e0ba46d2862302b203944a786030bba08bc01c8f06803f1adc2bf8433003e01d444386b70afe4c4432a81e9085204ec18986070d561aa486c91bb08022564386870f0e361d2c8cc870b0e6e10e40ae844f1aa2160415e811d0e65007e32a801f0c0e065a00fc887003e01d40f481450d561aa435b857f08524364200813b062646ec26484450e1d132632a8606888b256438685810e3601443a5870b057a10e48324313a42e00ac39b41458d6e15fc2148145110e18a20cbc5d70c89051635586a90492132209dc8872465007e35b857f0d561aa404e801f00461d84214401f8d6e15fc98886551f2e1ae4013859f110e051409d83570626007a09dc57f110e051404e808901361adc98880fd15761954356842908020dcc0cb86050276322c30389590e1a1c3c2c087230e36191419b926c827703f444386050d5a044432a86a702760cac13d84450c0f360c6e6444581fa2aec002874b0e1a1c3c3918603088a014411192148c0b1aac3538522832f022404d86b70d4e1ab429782a70a9e329c09b93050e961c3c2c08e0f168a1c6c3228051087202cc97c414586ba03f455d8005025604b40948049032e0dcc0a2814d0a5e0ed438785810e46383c5a2871b088a46646a992f8803f360c00f4145825a04ac0248401032e0514852874b12b21c3438785810e462d1438d9199057a1b7c948459f8afe1adc219441d81ea1072152c9310eed079e1118aa481ff3c7419289bb11fe24bc0f380ff055204dc0b2867519ba3cca150c5cd0722167c15082a486d32d0c1b4849a89b7280c0478a068893141c9088b248607130c29140ed88aa153a06dcce512ae076c13680db26820b843548e6d08423ca42f5848509b618a41308d651da203cc0768c25264a2d5c0268a091b4e3ff2076c48512ae3394170830b1e5217ac314826d01b635940798e6d09b64d04210818b037e20d43548335147e03b41818fc1140e331c59d40ed849634347d08d0f0d8213b41a8908101d90c0e15c85d104f6112418144db81b60b84882911a889308d42248f490d8a181a181c23505721aa42e8827b1a461b0426d90b51e1e048418187850f0e181421e8fba8c0b08d4302448588263ca2076cf5d1f5e3eb429a8a8d01da303a210cf290d520b8478284210d6109ae85d8a32848f1f7c9138d71090a2a4a0c9cee9215e064a0e5c023004a290a00fc0110046007c01286ad0d521a9c3558005172609ac123870b007619340248719009e0cac8a38b1120b24b74031870f066a1c347378be302ba0c0489b81e9039609246328d5119161c8c8cf91db08821d720e5c1e90e1a1cdc31381cb0afe1d3c38880831a95193635586a90022008c01290d921662d12123c7b90342091c314426b80222e4c012826b0b6e1b2435586550c9a1aa45ce91e3009d2e76846826a8d931ee493a81a084d709ac0088b930d5a1b2414385c70ae52e4e35386ad1b9a014c046914517251b2635586ad17422e7c3648b9c9743172c196857284d71aa4356826b045a2e7435689c901d61aa411686ad04d61aac3538ba11dc64a825cec0fd0b82334a5cdc6b5254e49221fbcd7307ee05dc2db92a0970f156c2e186790f9637fc04f82472196))) (q (ReplayFast.packedGroup 6 0x8761f68a551fad07b60f681290e2a3f2c7e8852f02bb39840ae85c907fd07b67b38e2f0285038e1f383e51fae038c94741df8846077a0f3c3e7189d045608a8e6083bf2d647e7413d816a04f20c6d33b0dfe1f0c4174115a25a0454776415da6761bfc3e18ab102b905d621d8531128d059e29b85311ece43847ea415d8e7a3f3a08ac85501c7221c43940b99cba18aa046c43d08763f6487a8fd4808f0ed4776401180ae00060718eed0172398405e8fc5008e3f540468f671fa2004408a8fc30002082c5bd4115806e01840f3400181c63bb405c8e61006e02f47e280471faa02347b381191fa214d421d80010cba194c32f80a3011634cc0b881df05aa0b4479a8fc900be0cdc4c540e3871602360468089011633740618eed02ba3f12063c0c72525011e0f68f670286011c7e5801103da038c7308a9b0dee1e540008fd10112032c07c8db10319011e0238e6101c702e477681ed0715011e0f68f671fa20234023821d1e2204547e9853702ce3f341b590cb07ca038c37f87c302ea3f3c08584231dd905d67e8843704f9059e24786fc8287040479a411583da3d9c10e8f11022a00dc0008fd1014638247e68439032e02f40188fc502ce1bec9618fc302e2050c031805f1f9e3cd40658d38828700040f68f671c123f340cb80bd1f8a00dc10e8f11022a3f4421c80a30062059c37d92c31f86197c0a18fc919863f645368513019642f20b3c04700022dec07181671bbd050e02381ed1ece38247e68197017a3f147e88439043a3c4408a803700220cdc05986f70e622dec071814307de15fc297810f02e9087600080c72531057605f8e610022244c0ae81f483db0234045808919ba3bb40f681f5820e3cd20f6c0890116023466e8eed010a41ec7e280bf1cc200440ae8912831b130c0c6415d80021974329865f011634cc0f481ed02b906364218fce82bb0b547e140e39cc20044896815d1dd902a629b90cd166d00060c68eed043a398405d8f6700222cdc7e880011f9a10e40c68eed01523f4c10e8e6101763d9c37f87c3185d00060008fcb043a063477680bd011a0dac86583e510a900060548fd3043a39840c68eed01763d9c7e88537017a3f14000801106fa038c54d86ff0f8626245588fd91f9e1cf42c983fe831b06347e58085011a0004045810b1ece41ec7e2821d1cc202a47e980111fa244b448986f70dfe07a40fa81ed0f2a1f0c7c98fc3107a340c7ec85d10bd62adc7e7418d810a0234000808b02163d9c83d8fc5043a3984008891303d207d40f68f931f8600cc0c6857f2295087605c821c82df2ab43df91bd165102a6054816f043b104c77640a982de3bb40548fcd0002023404580851cc2065c7b3907b16f63d9c7e884390022028c46a8085011a022c83d8fc50a8e32ec0f481ed1f86053484b8ed301dd065e0858eec82df004405180b91cc2012c7e880a91f9a10e400880a31e71038e05c8e611f9a004405180e300961bdc37f86fb0f863f4405d8f67017a3f1421c803d0022028c6998d3510ea11847e7852f1c163cd402f81130166330c9618fc91fb20e147e140e38172398405e90d71f8902a60468d331a6a02a40718eed0172057605e885481c7038c1cb410390ea3f3a071cd351a660234054824b01c60fac42a40e39cf2168c31540a987d2165a000cfd1011a34cc69a8fd5000214d42988f671fa602fc0618e611f8a02a47e6914b07d2164c44c858c81533f540548fcf0112022c0468fd10a6a3d9c66e8eed00ba02fc730803701863f1421d801101c607a40fa81ed1f263f0c1218d031fb217441148a611062142461487c081c70224045808d1fa214d47b38cdd1dda02fc730843b0022028c46a8cba81533f4429a8f6701863f14044808b011a337477680bf1cc210ec0088365015232ec3828701237a1e540a88503080d02a67e880110146022c0f481f503da3e4c7e18d030ba2204a000cfd11faa00440008fcd02063bb40548f67017e030c7e2815d1f9e038c1268d2482bb02fc73080c31f8a05747e8843b0022028c22d87bd16f61c0c65d81e903da0892054c05d007a3f440088aa502ba3f4421d801102de39840608fc5044e088c7e48fc304fa1efc3de91bd05761c0c0548fcf06ca05447328407092a3cd42618f1105a644aa054c0a91f26059465182d3032d05be7e8843b0022028c0b787bf08b505be008816e82bb3f640ae8fc5018239840618f6700223f4441687bf02df1bec896415d80ba00f47e8843b0022028c11489890f761c5c424812302b9040e7ea8fd1087600440518461017205ba000cfd500020af47e781031dda02e405e8fc50452088c7ec8fc300ea090c5bd41039faa3f4421d801106261c1438486fb0f86040c7e280c104390c4e00083131cc2104e05f838a86270c4c1cbcfc501860e2e0858f668627093465d42bd9fa210ec008827d0f7e1ef437d82bb057a3f1405e80c1043a3bb215ecfd1044e08a41118fc91fb23f0c15e8fcb0b26452c64f8e60857b210c26184cb12323cd213ec0111fa2028c22d40019fa23f5421d80011dda02e405e8fc5020605be7308011014604f63df86fb0095040e008898f1fa100067e88fd508760044051805d00023c4401c8123212500067e88fd50876028c0008f67017e398401b8103109238bc79a40e39cc200dc7e2805d1fa210ec00880a30116) (q (ReplayFast.packedGroup 6 0x3f3401e8fd100063f3c03180b50a6e0a143e181de814f01ec7e48235022e002c7e980031f9e018c0538e61015600e4788810b1dda0314065c0031f9e0d841bf87990f2a101c2618101216a3cd2055c0031f9e018c0058fd300f63f2408b8235014e39840558197018b0edc6e640ab80f63f2405580b9816a3f42055c0031f9e018c08b823506c2488c8e040a7806e0f5404cc0ad00fb463c59b407b80163f4c7e8853700f6251c730407b80163f4c7e880011faa042c776806518ca3f64023853700fa3f340018fcf06ca0eac8de807a80fb00040328c651fb204e422880a70142088411d8fc513121f843e040479fa60edc1e683c11f96313c7e6400b9faa002c023807d021602645bb40a78006000461981391bea206204ccdcd1dd901f67ea8fd100163f3403e8e61015a012c37f87c300063f3c21f845c80fb01f4023800100b101f60018fcf00163f3421f8365008e3f2c04c807d0f7a3f4405a887480fb1e6c15d80031f9e01f420340a58f360aec421807d8702130c2b6810f0a45011e03e80468133000c64e407d876e000c7e7800b1f9a0d9421f83f11fa2398405a8cc080ab38340998142808f002c7e58fd1016a05bc7e6400b80063f3c7048fcb1fa202d400583b707d639843d7933a80472bf4291400b88a2432c535800b0971000e0238f67032e3f440238f6700fa3f5429a843b00463f3405a800300aa1cf422d83eb027a398203ec0231f9a011c7b38003028604cc0f64023808e3d9c7e8807d1f96008c79a805f0226029c052809900d6000411080a102723f2411a8231044e3f647e285eb040e2fa40f040a7877210e401e8fec80470264000806b004602967e8807d1f960ee421c80471ece02d47ea853508b604043df8f35237a051457940999fa201f47e583b90872011c7b380b5089a10447ea853508b604043dd8f35153a42d4788408d828a050a02ac07d1f960edc1dc873d1f99011e03e8fcb000601ac0008fd1008e398401b80b126761bdc02a80991f9a112c1b9873d07d23f5c0528f11011a02847088ed1022204ac7ea8f3522023f2421d8849046a08c417a8fd90bd612442618760811b000403580031fa2011c04c8fcd08961cf41f480a51e2201f47e58e6126761bec04d8fd11cc202c401b8001014e3f24090930d011a422c4ce8fc2814f092405c40a5825247c4112840c813301f47e580471cc24cec37f87c3016201f45568fca808f011c0fa800300223c4468f8fd5024600e402e807d1f9600047e880ab013210ec7e6844b0e7a3b441db83eb07d208848c7811481330ee421c871d092a1c7c3d58c5e80fb000c2118eed04863f347e880ab0216041c7b38f350e7239845bb804b0dee00447888a9d1a3e3f52008c0c52525000e04c80031dda029c03e8fd500223cd47e984231e363f447e583cd0a620294255848d00163c44853824c814b1f3c8cb815f0202029204cc0031dda01f47ea8fd31f9a122c2118fd11f962bcc8c18098814f01f40ba8fd4814b3c441838f6680fb000c776807d084a004479a80011a6634d40808f67025a058203ec0031dda108c7e580011fa201e47e983cd005200bc7308f9326761be43cd8181070500460018eed00d600040088fd5089a008e2708133014236c48ae8021001a008c06580791be634540e882e318ca08ec0e9856a80f71efc115401180063bb47e8817500523f4c298843b00d600042118fcb079a004422d87bf237a46a43ce87d102b6057c1bf8383095a3f34788835d011e112c65b8681176a2cfa008cfd11fa6000c776840102ea108c7e583cd238e14c421d80e900fa01ec05a80b71ece3f1413e8207110e3c447e18f93091a056406b88330fa9000e1c581f5002205d47ea84e11cc23f4c0678fcd079211340528fd1014e42b40018f10819f00440ba8fd5025a0004708844d00d60dcc0838f3509c2256c3ab80f922ba003406581db08ee033a008c011057a112c0368fd31fa2041c79a827d1e22088c7ea84e1213e42b2111c0ab0876123411142bd800225fa008c011076e3f347e98fd10156041c79a827d1e22000c6528fd50a620af2001c48f08720004699852f057a3f542708e111b6215148f782210046000c85c81211b120b247e442bd88722a7497c427d824e029c85380c51fce152a126c1011ecd05d67e98e6102ea3f42121c3e30e79088e02e80010246378c1108ed10715051624a814482bb18b439d8582801700040ae897f02ba0dac2978fd11cc202c400590cb086a088c7eb83dd1905088e7e8815d06d6002c39e8fcf219611447ea80630e0e3f6421a8e61016200dc2978aa904fe3f245bd82231dda00c48f6422380e2042c0f48c951ecd002e7e88e61016214bc00083b707ca0f8c0258fd70dee1bfc00591970f86088c2308435087a028430b8fd884473f4c0c68fd50aa2057c0948f10831b04b4126415d9fa23f2c0ae818d0446090c21d8fd50a8e093609981431ecd090e7e88e6126761bfc3e1852f105d06360ae8fcb0a5e3f4400082430a8e3f5421d818d1cc2015e1f58056848705747e5852f1fa23d9c1118e6107a24cec10e86ff1f9e1f0c0808f3503da20b47ea422586be2152111c3eb0e7a327210ed33b218e2ac20f6c4510e7a256c27083e921fa14b20aec2a71f963f44297815d043a07b47888fcb1fa23f4c1e6873d16fe12347ea85450851) (ReplayFast.packedGroup 6 0x2e420880690d56003c051823715de41ec8bc927921e219f429582a709620adc6cf40a38d5610641bc89250c51003e00182e1058e1af40128419011600241bc803f01721e0435580a30136022428c8137025a45e40f090f10b92003c3558053018a25cc05440c58cf61a343478d7901a5028e00182e10d7a009420c808b00120de401f80b9082a10446f080a281530abc5bd40a380d21aac0f0800f21e2164405084f90c5241ec05e843307423264889852b0cfe0abc6cf4003804a106427c808b0d5602e46158c250d82028c5738559055e000c68440a38d56309427c8025083202e404586c10c960024882841105b237d46158501007e105420081bf014602a40a382a70b9212f2054c64b1692003c16c82e90b6e35d40548433238e3c5405e82a70c52172425085ff018a28fc6898d1d18620f4499c40c5823a1a2c40e87fd018a1acc2f18bd8818b091c808885c815317241d040a38c963612045c4e1001100fe05c802508320cbc0b981710f02104403484f900120de4051808b0c4a14643168e0d007e3c946b280bd054e10cc66685b115a219e4157887281471aac31286d30d9a0b6435e8660811702e4012841909f2105400483790a020cbc0b8800f0f02104420081bf0d5618b431285ff01162e546d69105026e2e9435e92f121e2001c33486791522461c6ad82b10f2e2a7c4008c1f1e823072045c24b02e605c405c8781037e14ac05c8501001e13e40449105027204dc03c82e125e21f2c21980070cd219e400e8a9101161b1c54f883f180a1ff42f1408b953215ec60e40259dd213e405c8a95004a13e435586c1059e333c2378651059602f431685c9158500967748649199e02e48e382d309f22a54214808b014602f405d80731e521af41ab862d0cce13e43c081e1004a0e841db83ef193202a49a78a5b027e38d2054cd0d19ae30c46828d1d1a42045c19b80a8817313e435582e3018a02e432b86c1002a031c10f821700ea383431440c7817213e417186ab0d823c1406280c704163ba2063c0150c960b8c8b7821b100a01d463286288173031417184f90d56138420880c70d820b8c3258015220a45d486a8df500ea02e2063c0c5082a1044270806b05c60084006827505b6441486a8df519b601d410f84f90d563c146f640c589f2358434e800909f21aac1718e0709c502e6171821b043e10cc0ea8492815b08b484340ab827e30e434582e91dca2092053d18b248d029656a88108133142c5b3408d877637e47f583bf20ae1b1482d407d9a7622ca03dce591489019e1fe8b8680af171c99440558cf2171c8ef404b8b962b8a023c0eb101d00e61768a38806f207488f91d680531704994401184ba0b9418a88ff125e19fc1928e6d0cea04b407f878e801705f44d540038302280a000c0011cc2002c1db8fd10162012c37f87c30006040a005cfd100063f3c0058fcb06c2000473080b107a24cec10e91cb0dee1be4297856d0f2a02940878843172e3f52005c01106d6432c2288fd51fa21c1c0008e6100163d9c0018fcf1a6634d401480c71c5e10143f18f350b1a13ac2658fd707ba27c2014c01108a23f540008e611fa202c47ec8435006e000c7e780631e22048c01c80291f8a08a413f915123463f24361885516f609ec5888ce30afe00cc1048c928073000473080b11fb2000c7e780631f86206411787e11e7d00a67ec801108a23f540008e61016200dc0058f6700063f3c031802904fe3f22014c09d069232541028207127e28dc9528ab28003004415e80011fa63f4400880031f9e3f2c1b083cd06fe1ecc3cc879f09861e543e98ab70ba200a41f68fd7045a12b429781668053000c7b440018022000402b401180163d9c01481290002052c008800b1ece00a40948d331a6a47c43f18c6d00163d9c0948003000205248f88e2f19ca3cd428889ff01d6272a008c00b1ece00a409480031f9e00049498011001a03240e2814b1e6a3f5427590a509962ddc4f884af13fd00a67e6800b1ece00047888029092a123c7ea81c51fa500a67e680031f9e0d9421f8f11075e000c7e78365087e000469987a50f520aec862840901b21c7408d933f0ba209ec7ea8f351f92019c632881909be338c16986d11835002e0858eed0052002c01b89be8017002c7e88535016a000c7e784410232018c84d810b1dda011c7e5802900aa00e45848fd9045208bc7e2834d1f8500e6014810b1dda3f3401c8dcd16ed00e600180391f9d01560058fd10a6a02d40018fcf0f7e42aa023c02902163bb40058fd10a6a000c7e7821d137d00a60058fd10a6a02d40018fcf08820edc0148fcb06c248a422d402980523f3408580e31dd900a61db80031f9e0d940058fd10a6a02d4220845b0f7e00a48de83a8807346f40a88029811a002e0018fcf001610dc7e8400b80163f5402380991fb201ec7e481171faa000c7e78063000200a473080ad00fa08c40c68e0c805302647ec807b1f923f5400080b9007200a402a823080733f5401c803d1e223f340f380cb1f9500a67ea80991fb2115403d8fc9022e000c7e78063000248e4374810b1dda0194014810100f23cd40f48133014208f412a8fc480fb00dc03e4099832e002c7ea8099008f011c7e8409980f63f2411a811700063f3c03180a71cc200dc04c40a7814e3f2c03d8fc9046a002c7e98fd503ce))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc2008a1d08ce140c3f2813f05f627a2051c9af0bf617e45158073145d022e4348d728103022c05185b7009a08b404080bd011e283c4e089d31c0241e40df80b1027628b205ec0a3010201342db808b0942023c50789c120f228b42838ccb163a2792051c8ef01161284345881d014602f40628b1d13a503165078773223e4d1450c8e5f258a26aa05ec0a3141e022c25080bd095e279434588250fd62f5c468908f1f6a30e42808f9f145902f6051808b094202f4003868b00e6206c4128827141e27044f290770fd61e4c4ba9307145902f605180bd11de283a05ec0a3011612bc25984a111de19b4342881d163a1dcc4e993450ee2286205ccdcb13a502c64e9917d1459028e047808b095e12cc25080a309fe0e3c89d8a6b015220544ca8771080242e43b080b11fc219fc64b40b18d1620743b984f315ba13342fb8a1a8153000c58640a38116128434588250fd6028c05484af0942199c27f8ba9227610640588ce71a7e445c10982e6816327ac7f0908e8153028c04584a10d1620943f5881d0ee612bc34f86c3227605ec2008fe111ea0ba4054873f01622d0c84789e081631fe47bd89a4815302a44e689df0c12282a054c81b20ee20743b98b43139e3a644f040a381161284345881d007e39b4051803f0d521284345881d184a0b940c08ec91d76267a051c77313b2225c50a86a5268a13cc7bd8a1f03ee26c2045c4af011601cc5108a73094212bc5069245103a1dcc051808b00e6288433384ff2276100420c80a91d9226a2054ca17141a13c44a88fe1243234fa051c563011712bc04588ef1441022e2578a0d0cda12841168685103a288c27f92710bbd02061ca8c0a80e70e5403940798c16103a039c5c518fd013e15b8610807f036c0474025a5c6160a007d22d004a4c9417b84fd001e01cc01f842f213e3324226857f0696000c316804f1aca0b9a039c025264a003c3328bab199200fe4438f08804b170401f8625250618b42a48547245a199402790ff070e221c0128432809f083c00f8f04807f48b43328cb10a8a3c94316806b26160d3c360820f209500be7928cb0804b45fc024844f1f8d003e012862d0c52445c2db85cb0bfe003c1cc802f19621404503803b9efe2822017c025001e18b42ae8d8307323ee2007c00f0cca13f46c4855d0b0e25bc84f40258cca13f46c4855d004a486401f4025801e13f43548665069e15744b290fe801f003c2ae866509fa36240128213110e02f42c3839d00f10096007855d12ca199427e8c510d5200ec01280a1263e00fc1318c89005d00fe33284fd1b12157410882050c4617c2017c55d213e0e646c182a710f212f2012c4fd085e106499282a7213e0e642ae8d8302f218347b984bc801f15740078d731b0618b42e584bd054d003e3169117264a199427e8d890afe43ac84f8215005e05e403c4009a13245c2001c0b909f21aac001818b19b2199478286db26e6003c6b080090b42138c66a82cd0ca215fc021819c801f13e435580030172062c782800f19aa15fc63e862c801f009427c86ab000602e40c58f050cca253436d9137082237cc2e0800f05362bc2012c0b90006062c36d9137004a00fc6f98008807f02e400186ab09f2062c0128f0526e619944a686db226e168428b85150a32432c1bc85c1109e003c5788c710489009660c857f1939003e0b2832e800748b43558003004a00fc20a80091be60de4007804f00e609b494b829d0cc231d42c7862480e7003c004837900e618b45c785a50c4901ce2cc8a62809f02e4005804e80d306040be8a92809f000c012803f001210546f980b9009e01cc04584f90d56000c01280b9007e10540048df306f2003c034929700e6171c136894d124a18a464a82b71eb6042c773406980e613e40018025007e002420a8df3001e253405c804f086601a44b38273005a0204045cf25038d0206311808a80d313e40398003004a00fc00484151be6003c4a68069082202e402786290102028c06181c68147028483a8e7d2335020631484f90006009401f8009082a37cc007894d017202049279074810313e403980690006009401f8009082a37cc007894d05be09d431284f9086618a465980e7055a0a047d28fa11f363eac7858e51016210f4040407380d2000c012803f001210546f980b900e6028c0548629017a11b403c40a989f2003c4a6896725ae0b7a039c03f0006009400484151be6003c20880b9009e09b494b831b00e602f42b38681118618b42c58628814702e40018025007e01a427c8009082a37cc007894d009e028c05e907517a60b7c2db8265055a0a044e18f031381028e05c8003004a471c01f84f9001210546f9800f129a022e1568b7a80d313e40018025007e1aac00484151be6003c4a683790172026c09c812d22f24a5c16f80070ca605b431685c7055e28fc6cf91c7248100fe05c803f009f13e45e7400b8302002a01fc4f9085e02e40018a95017a18a43168595007e138c8c28af4807f13e421784290062000c05c8a95017a18a43168595009e03d42c891c70d5632d401f86c100d2022c69781a5187d022e0d181af186d01a66188d05035233fa01fc6bd059a222a012c4f908322a8475f8e371c7217d42f9841d01e6196c5f084e300e6064a007c6bd0c964352001c00305c20b2c35e80250832022c0048379007e) (q (ReplayFast.packedGroup 6 0x129c6f3922e82e712843418b411b760ac20b8c46f07e6108c274416f8c3202848d886d682cf02fc17e4165a45627420b0c1012679057e25187b4819305844ea815f13a6056c4e880c909e649720b0c0f300cd057e03385c324d6272a0adc067235a056c27e80e713b21a7c064806702c2060c0af85fb21860df44e584b10911058606c806682bf019c4e58daf09e2273a0adc00f13a5054630f887a81cf45ec03340c981ce274c24f80c881cf039c09bc5bd00ad039e03387a30193039c4e980c92272015a064c0e713a6003c03383b70191039e03381490b7a015c4e691ad0562039c99089d881cf019c8d689d101ce27542fb86711b9e444c03340e78a02141c49f89d880cf273403389d913ae0544073800f13a2050c37089d50bfe35b420081371176273a073c15113ae274c07391a7133d039e0ad89d302a2039c40e825d02be05842a689d482c335ac4e5415f82b609740a880e7103641dc03389d913ae27440a18d7d13aa04a44e7415b82a2039c41287eb139a275c03389d9138e056c4e88c170525056e4e9815b13aa0d4c4eb415b93a6056c56a868104b215c20adc08f13ad05464eb804d02a2023c4e94151801e275c27a8177182e013492589b281cf019c4ec91e713ad0206026868680cf019c4e9800f1396019c4e9808113ad019e4eb89cd1396019c4e8814b139a272c0738d9d139d052e05184be81cf33ac080863280cf19b495d84fb139e019c25084a700ae023c02686870a962074280877309e225044a84067811e19b4344881d2576273c5fb804d234e267c27887c50bee29e44ea401d8ab6170c18b8f6500ce1614073801d0341050e0a8814b0bee050c37386cb223e1744116815b23ce209c3c9815f13a648ac8e18177140627942058e5f037e459c50c415f91d217440a8822d1dc64a844e5415b9356267c9158177161505460a585f702861b9c2e881511356268c0acca6b073202a432041518006052c2fb85d1045a0b8c0a88a190a0a479c5018f7f103e2c742e9800704da0c3a0a8c5d12426000c11686830a5e1b0c2e0913909822f345c2414b8ba208b4350866b168d0516795932f0561050e33585d1045a3dc206cc5c701b219e476f89a281b30364081c4b10e8d036602b80d90b7a198c27e8d450302272c1348f03140a277408e80f11412061c4ff40d98cc6015c172807b030216f406c867309fa35141d682ab140a3bfc78182691365036617286a90ce5015e0a5805713ee040c4fa855d02a205644ed814313f2013408189f5001e27cc02b89f702ee05144fd866b254226d44e488e10dda094406c41598296050c4fc805713ee040c4fa855d1cda013406d89fb13924a840bb81519ae627b20a5c10313ea170402b881113ed040e02b89f7020605262db842a8207052c3318149134217ec08189db03060dc476284ed129a27242be84f106fa27b41f989f0829705244d0856d021e27ec4fc85bb02a9052608189db0ada043c4fd805713ee05244fc803f229a27220a4c10313b60b9402b89f70d5238944f64103820627e40a1c05701e627da081c5bb030215b408789fb00ae27dc0aa92a1224226844e489b702061cfa06ccb4f1341015e02b85ff24fa050a02bc149021e27d44fd805713b603644e4910d13dd03660a589f301b2050c3318d4509da052408789fb00ae276c4fa85f706e220ec3e286b5037e20fc58d89b704da0cf20a5c0d90286198c94a405781b2015c0a140d9829227d42ab8143134203642f089c90d5a0b8441a89b71dfe16dc33989f309e6054206cc14901b226844fa89db04a207f44e4814b13e6050c2e88003098a12c44f6414b93b6268429789b50dce250a0a4c9ef029626840a4800f13e644944fd85f906e21bd459241518bf2050c1b891c51bb226da0a5c14316da050c2e59303065a003c43388cd1e260ab44da814d0c8a0e344f64149801e13cc4f941478bee1b3a0a1c9f9028627ec0a2d125021d050e2e8822d23ce19ac40e814313b605144f9800f13ea17dc2ab8181165505162e8822d06e22d1c37389ed0bee26844fa82e5003e30920a1c5d1045a479c4138793104a1fac40d907710ca21841b883351bba272400189f109e21b3c2fb89f5001e27cc4da91111ffe0bcc0f2413d8fe606049ab408187323c6c04084be8277002c91541398b2a414209bc66d041904a689881f68247199c5c14121a5762e2208ed2bb0481034e19480d2823713e424b41178cca2fb208ac51d0c41044e3518588821700cc0c840678b86019a083c04d23cd03e66f680f8820701343358687104e1e4c174882120c60ce2004cc5b001103fe685893b222d03d65a68e5081e7171c21540e78cf2170c0ce858481c7060c0e1922b20061d9420f810719f903664fa817f1341035e33d90fa8193172c7b780c881a713fc4f340cf8c16075a065c85b110903263a386b114ba0f8c1b58b870f59031e2e5926a817b060460140b1a36e0c7468086d6814712bc2598081144a284c5ba80a30162031c05e8a1d0a06119c4a09090817b199c05e40c7896602040bb8297018b060451540bd89ee351449a89d6816312cc04080b115aa28ba058c5d1096602044778a3f145626bc0518ba9227629ac036840101522b4c65e40a3810212cc0518081096602c44778a2a816312cc0408a13095e289425086670bee28bc27f838f2276) (ReplayFast.packedGroup 6 0x2364001890909e21a8c044808b009a17e45cd40e780c2017c072900311b2484c48240e582ee03940c0890c81cb49cc482408b8112023c00388c1121a15740078d8312162404254808b12090226044885f01ce039442640e782fa039a07bc789248d039e44780e701e603da073c0e7111e092c5b140e7911e017403081fb0eb21cb4679800f030d039607288770112217c09a80e7111e21f4278805f00c633cc09f87270e5a440c3c88d3109a1039e07280e702b613c4496415b911e039c27684b10a961404072866302b6351427888e282b7223c02f80631c261dec3ed8fa908ca135443b40e7911e039402f806310d613ec258854b0a02039c3ee84d110ed039e09a886b111e198c27d8d450efa384c0734135912a05ec43e800f01ca022402f8061026a24244b1819105c6238c6c8841b0eed04d644780fd0112017c031815b0ce60b8c09a89070ef61f6c6cc415b89e2017c030818d0fba1df46c8819105c6056a0c8c88f01fa19ca0c6c88f00be018c6cc84d10a022ee4493417b8112039402f806300ba05ec4b88915027e1f54233895c82f7039402f8063032233cc39391031aae06340bd892c83230634044890502f7223c07e8e2481cb05ec04480e511b20b8c80c890481cb064444780e5032605ec331808900be018c679813f0e561cbc39690f70fde1e447ba833f067605dc12582e91e1a140484784a11b3a236c1718d45043e136426b8c8f1e5d06460c880e581ca22520c9c0e5032605ec47e82e32032252a0c9c88f02f6198c0c984f71a8a03220c9c17b11b6223c33182e31a8a23140bfc55909b246da0bdc0e5111e05ec0bf81911b5e26020c8d2bb10f905fe0bd817f257628020bfc0e5129505ee696817e81cb03940bd818d85c605fc02f806119e61c9c8f28d9110b105fe044885e81cb223c04480e5121636bc48240e581ca016c34e80e502fe03c44e8417f81ca017c0308d910eee43dc0bf800f10f905fe8eb80f112ed0396044805f00c205fc07288f3122236443bb877b21ee1cb46798979001e475c4c140e5831a05fc447806300c2384c07288ed1d9e13cc46d810313a10396447817f031a384c04488d900b6003c4e88cf30e5a1e444c280e5117906360bf80890ef21dec400872d1b36063446c88ed19e6063e00789d0831b223c33c8089031a243449b8cf30b8e3b7c4bb418d911e017c030823f02ee400a09ac089026905fe171817b911e03f45894167a0163ddc19b8ff6826b384c46c402f896a173c01785528247003c47640fd81fa2aea044c08902461d1c258886a81ef222407b88828247022409a8167132202246cd88030efa03dc45b8e1311ee2514356812282cf059c45b808900ba01840bd82e111ee384c3bc841f19fa04d20bdc17b0d52022436084fb128905ee333894482cf02246b58944826b003c4c340f780ba01846cd875119f90226044887d00be21dc43588710f621f743be8e13163a2162044c16702f6022427c9280811305fc47284f908322a54044813501ed05fe0bf89d112f2384c3bc88011b3625dc0c3c0c7140105fe42c817f09e6346a0bfc8e5109a17e4444417b92fa13cc0b3899b0d3e05ec45b81870d6a1d6c4a2817f07e5061e45b85f9053226420bdce5f1289059e0b3817b11ee384c3bc841f128a0fcc0bf866709ee434445b417f80ba018467e8399130d05ee17090191289059e0b3817b02fe061c4e588351371061e33184f7129a22f46f791c50556165414f417f82ce05ec02e80611c261de420f8cfd11063d94429417b82f621641528e1282f70b8480c886a82cf1aac43584f723422132095c3a50f6d04561868b4b2355030e03791170c5231dc1ad83590a9e45146324017802e063a035c06b0a35014e6e68c8d00a502ee501817f134502164e08a2d13561a7c6ec4065837e14a2028d2e50911010e5f88b2705da2d7a013c37521950086172814d05c60194013805108de1804533802104a6063a013c065041e1ae4172814d0d7e199c6ce92d318da194432f847108e6152c17e8bb701764a640428043004e030c08a845681870b9400382ad025628bc51589c5251e3bfa032c2e518de41c40a682e30186014402085471b390146172806500a20532095c4b117b62eda05dc14d0d7e1ce40b340658d720b946379071029a0b8c333806501763374206812b025a05ec78b886314d601dc73490cb0ec2061c1cc8c5508fa06349848abc831b001c1438c4b1df60b720c3c2e5193a05320bdc2e517720532061ced103c6030c10c4179801e062a0bad1e9257631a20b9c47308e2009c92840b182f202c40ba800f016205e4581817282eb16ac4778b70816305e40588d8d10a205ce6a48056816305ec2fb8683011e05d40b9822d1ffa252433f8187064e1d5460b831f098e02c20c3c1332366305a099c67f05c6156418f8469236e04cc6aa86d682f717dc350817902ea05cc250822d1ffa3cec924837d0cd236fc238817b25be33ea0bdd3190ec232720bcc17502e608b44ff8a050d4605e450185f71db905e6341800f1c0905d62508175094208b4341817b1b762d0495d817882f71a0c7028bef257628240bd9139140505ee3508173028d05e6250846f1b6636ec89e837d00ae33ec7988b0282eb28144288dbb00ad05ce9b6817302ea003c5e4417582e61284562417389e60ac4250817306c6))) (q (ReplayFast.packedGroup 6 0x16c67989d080b702240478122808b006400888bd0f1601140c98985031d011600c881d2556022200cc05d0032022c044805b008a1b8c031c10700c60202022c04502ee017402d808b00220cd406f809480b7016c022817700321b2c0448e13117a19bc34384f5011e064a02dc0190d960224040866d1c26237a022c087014a017488f808b00220cd4044805b008a023c0aa40a58032447c044906b0101021e00c8089010e1b2c88f8e1301c9021e043808080bb017405240e59eea22f2043d11f20d501763948019010e022402e92ef11d200446798976810f022c354808900220cd4663800f05ce021c56a89f512a6129c92240878116022404781070102339c031c66d12b901760088cf3115d006600c86cb0ea6022c02e80611c26021c031889b19fa064c2ae81911ae5018e04380190d96022c031817701ca064c1cc8cbe81cb0064043818100c71b2c70980890ee6447c3f9805f00c609e47ba863d0c7e18d445e817b009a064c2bc908906fa1acc1f984d311c5021e0728019010e03e41cc818a81f3006488f8011010e05dc13c863f01ca1d4c02e806107e603e496388aa81f31dcc02f80631a85021e00c808b01ca021c1cd8cbf09fe0e6c4ca87730ea6017c031805d00c20fcc07c8cfd1a8622aa07cc05f00c6350c4b140878032022c043841707121902073c089011e233a043c019103641dc045805b24e6039c32d84730c760c840ee85ff0ace022c0088089011e233c58d80871319039e00c8011011213fc07283350d06121c07380f908460adc008805f00c63d1478a82d3069a059a07cc08b00be017407c8ed5059e2bda07cc05b0116199c29e8011066a022434182b481cf006427f848701ce018402e8ef300220cd4937808881cf022c2118c6281cb004400c88270f26447c045805b03b22e64377808b05c6016c34e80d303b205dc13c82651ade04c407c40198d961ca4045801100b6029470988db0d3a006449b800f19e6280200cc089011e013405288270f2624b43b9911f0112017c03180e502ee09e400c863f0d66134a072c08b011200440c68dc7011d029645387530022017403092c88117022c044822d014a03946cd40a58112004411680a512f2039c67b868a81cf02c404440a5814a207409a40a58d9613f40458089045a056c8d388b51a8a199c49e408b8116017c03080a5132e00440448335000e041c40e86cb1b2223cc3b9898300c6003c00189791aae25a2045c089045a022c072c7ff103e039a045c08900220cd400380a5011618c431e8081103a447c365877301ca48dc91640e58022017c0318061131a2efc476800312c636644a9408b8112004419a8007014a018c03085e50bce17e42ff808b131a22c4072881d020d039607e801100be018c03086cb0ee6364447682e30006258c6ab8937198e25da045c08900220cd4003868100b619942ad922d0b821ac401285ad14ea205c42088c3011616cc31540a5826a2074365808900220cd40038783063e44940c9408b811208b4031806121b2166c7f84011811200440d080a5045a022c0d4874d119d022e04480a5045a070c008808b011e0394083907f132d02960e1808b0022022402f8061014a023c01f81071cda065a052c1a1002202240d48125131a479c2db80a4824b06840e1808b00b6017c030900311da072409241c3838e068404481c3011e233c3378011158d071e0d080890386023c0e3898d119e19bc008921d0d0d071e0e180890022479c2db80a50459070e0c081a98112004408381a1011641fc4c641a1a24a003c0d080110d6206a41c881a28353022402f8971130233ac4ae41a3811219ac08381a283430044045808900be01840d081c7009a041c0e1892120e6260400781a9030203948018997007e23f20e3c1a10112071c33781158cd604520e3c0110347022434385b7102208b20d0c0110116022402d805f00c2000c0d181c7011e233c476866f200606840be85b7265222c20e3c05b0116068c00180110112017c03081070352070c47e81c58302400a0e1d07f011506a60448011009a06843368952834742842e68d832652157415041a18d0e02220cbd00311f90456044808f11ae449446740118116004408a881c82ab3dd446741158ffa1b2c08a818d0326366c0aa815a8327384c476415595ee1ff46cd86cb0ea6017403082e519fa05520c6c6cb1c26236a08ac0890d5a0b8408a8d9b007e309449e411585c21ab461289368023004408a82e10d5a309440e911f15da23120c3c78d015104561858ce512ae09b421082e10d5a1994044868300c60174007894d00521e0408a800315ae309485a81cb055202a43278d790982161c2138efc822b255c2d981151a05004640e877300be018c0c3818d001e27440c982e5002223f46ab88e32032236a0c9c19124e6236a0c8c89b0ee6447c3a9805f00c60174030817703fe09e435985f90c7e23cc2698e770832238a0c6c81d0d96384a0c3c0290d96384c44d800f13a21b9c479855d0d96384c88f88bd1eea05dc6b988da82f7034c46d415b9c2623ca0aac089116a00fc709889a826b022411680e781621a2a072d2071b52366a045c08900be0184045804d01ca400c46c80031212241427f80e7113e04d44888ce7122a0554083890d001e0e642ae890b132a2afa09ac0e7113e018402f80e52006) (q (ReplayFast.packedGroup 6 0x1a7c6e84059818e02343a340018b824c0c00081390f7218aa000c029019a001c091832b05ba44e42ad85c100520abc000805915f1000615790130002097c0d58ff2824724fc89292b3001e19944658522819b0334091800f0006148a066c12305c61704014800f0ab6160c8739139019a067432986790d0204941b590cb0e0e027c3158203066104961578001000e0b8c82485af0c2a169c092885503563b6c7fc8ff507b20f0c5d34125a05a000c59d40cd8b82009487382e3260603346f2816b05ae245c1b58090819b17042c190e70d5a4c0c33281b704da1a040158c71071a264c0668c2722a623345034123824617040078783064624fc69b8524824719942f440898406082c0448628823b097c6eb4117840a380208ac52122d5044e6e68f32814f4aec05340f9809a03e206fc6a318e502960c180a481ab17dc7954037806e03f2068c02b000d023600784b880b3149c02c858680bf04ec033402b82261ab4332855b0d0209b4330802b01aa06dc0468a30805744e4437805f022619942ad868104da44e407e804d0d063e5c17181b7011a230c00785c101be12dc2918115005641a41848bbc811b061451a402b9412148c0158507140100ae33686ad0cca09b4330846501fa206c3e39077093a1f3488791f901a20e8c17485ff055245d406681170e6a00ac0464115856227bc5c581c11701017e89c868300be44e40588c510942044c35686650ab61a04136866102e621ba089cee30225007e27e801f1251044e06a922d030a156c7cb8113227203f440e911f245622b43328681009a1a0c13c826511ba230c892800f0b822c8425b8523256241a2089d13910de03f440e911f0ab635cc0bb83290cca1a040c28a3102261adc49c86608227156c6b981852272013451881130b8215a2089c55b0cca1a041c686610cbe121a083c0fd103a01343e28ffd0d46287a07ec0fd009a1a2c8f380b115aa33ea07ec107009a03f43454107809a1a2c083902116e1041e026868b23ce252207ec67f26321284058860d1dc2342c3148e5d054d03e65cd862f0c724762008c011234502ce00880b281e300446a940e780220a12072c0112135038e1cd863a813302645bc40df801e0b8c92a817f026502962fd8ec4812b02543c185c7119a02941488fe2818b09445ad40958f06025446640c38d262c52053c67726322c1c544811d00ba0bdc53493230141029633b893f0c26171c2b240958e8e1a4c0dc408b943e4494810810e811317ac21640878b7a4972032c8c7148207bc7ce40638a3e14846b240619cb63ef41e28fb680b7281c02d88e91455016e0308a2f0bee281c02d89e9163a032413480530d422dd43cb86b5083e1df46f489af05ca24d472f825d02ee2874032821680a7018c02d89e900c228bc5038035003228ac04380c901c626bc1729083184a40645d98a1d00a636e2043ca0700b62c744f44063940e021c333806300cd021e134805b13d205e4172908300c228bc0078a2b02ee281c3f683a680c7016c4f4894d09f6281a030c061018a3b8c030c05b13d201840338b1d140d0186031922b0ebe1da488182990d4a0ae44d78061144a2874277808704d6281c35a85fb145603ac2ae84d11ae6100473b408780c23952031c05b13d21aa41728c25140d018602d89e9001e28ac030806301b603249158765083e02044d78d6b140d02062fd8e010c1606fc860862880c7018402d89e91122072427e800f0d52271419982b3031634244a68ae9018626647d04061801e031202ec07512d5016e040805b143a1a8c0308a2f00c628ac2fb84f10dd61ad43be855700ba13f43518a070cce351450980c90226119c3fa80eb1466271499e8a891f3d02060308a2f00c628ac2fb805b143a28945038019168207cc509406391d2281a02ec061145e26bc2fc805b143a1a8c0318a2b001e289427786b50f260cd402e406380c228bc4d785f900b628743518557030613c43cb925311e2281c40085b706fa053c0a58f1a80c301840318a330c1a0204064826900b628740758629049648c4160408185d243cc5e8406380c2032402d8a1d05da03ac27890071425018650384ff0cce016c50e84f10d4635144d788e9145628fc2fd8ec50d6a1da47c080190bda271202fc00f1799016e02d8a3325761dc4503405b80b6000c033405d975a496202dc2ed04d221fc4d78aab108a1aac5038a130ce23a648878a250a0203c4663802180424c92022cd1503b20ba419e8eb48033028c6f34011808a016c0448019103a0044040866d009a469c4a9405b8112006440e8011010219b402288a90112006440e8011010219b4045805f00c2016c37188df038a254a02dc089003220740318010808b022400c881d002202043368107224a2572008c019103a022c044805b00ba19bc34385bb0b7e00444c6892100e62822008c0890022006440e805d0cde1a1c2df808b0ac6011441f878b16362fcc2ff8d2b15aa228202ec05b0032207404588d715aa068a02dc5770115011600c881d0f161db40448011008a016c47e88bd04ce232491e405b803220743b680890022018402d866f265a2d740d5868680b7006440e808900b60454343405b80c2017c8018177011213d4073404580322074044804523ce16dc02f80610022022433582c30bfe00643c580a6808b01143bd872d0022) (ReplayFast.packedGroup 6 0x2ce359869f028e20da040cf0100d901f62ff91f280db01b4040807d17890206040807d80fa026e0478a18810301f40368ae1180602041728c0301362dcc0598af7180d02ce5dd90f70d4217dc375409b84ba35ac603908d1dfd02060368ae104ce25b4543818301363dd43b287f7083e020402b81cd25be1fb46034081830616f426e8081180d026e0368a8715c22dcc0c185fb1eea1d943fb809b0d8619f404585bd09ba0c64603409b975e376203ec07d11d201b45e2407d80c6287c335869f0052003c89c805700fa08b405991210f42026a059c22d11022b6c51e8adf09522e4203ec063005244e450f806d0aba01f458e839907ee302c3d08aa280fb01f42db8ac92242026e0be8a7080fb04ec564406d8e8e01a425889fe80d3285c034805709e601640658a19010e286a034c747096627fa027c25d241e1c3a01ec683007a339c027403d80ba001c3568f37184900b613d802d011e279201dc1611a7900b613d8007029209ec003866f0d0e209c3c9802d0cfa03fa016c27b011e28b4177803b049600b4919882080770bbc33786f1005b16dc31285ff0b6e0bbc337807c802b01b40b38069002a02fc35d80e0802b199c02e85ff005a140401d80150cc60592016c02d0cc6199c25d802d0cce00f43338ced140100f66ea8cf1140100b635d854e802b005401e802d0c5a01a4331866707ea38146c5402d8166364c04d8d8700ae00b41dc8d7e805b01a435d86650cce00b41d0836d1b9a10ba059c03d0cc6015c33380b31b020f1c56040b3807a198c02b8667016635fc1e98ac0816701a4332866711cd00f600a862d007a026e2c98d80807b0054316806901360fd402b8d691b0e02dc29786bb0cca199c01e8439077235fc39c802d0742153c670836d08be10bc3dd8c33016635ea04dcd87002a18b46c585931b020f042e4805680e30f3402b406d802a18a2034c06d013601a402b807107920f6c6de409b802a18b42c9862880e301a402b80150c5a18a462983c10b263132036c015241901a600a86290c5a198c333859300e2015c3318667097a0a0a00ac06d00d2026c33286630cce00540c580ed186228fc5378071897a315a036c09b00da1cf435d8141207101b6034809b00ae198c333806d1b7a0f741ed8dc51b8212dc311852f1b92055421e807080db026c02b86630cce0f140b940698cca07a40c5809b00d203040a5406983d201b40aa812f0136199433186230b6e015c32386430cce308c6298c3118c228fc21e805d00d2310c0ad85b5189a08e401e83c124f2437462b8345185a12dc62380b51eae14bc11a80e482ab026c02b86bb02aa32041e2903918f5055604d86bb02d6055404d80570cc6199c6de8173879212f46ea416b8136015c3318667078a0f6c0ad84bd1b81056e04d86bb02ab1cf40a0c8b9085104be04d8057025e376c6438dcd1952317445c8140825f026c02b86650cc604bc700822d147e31ac68e8dcd237101b60aa81e900da04bc11b809b0d761994331866702b643742a982b1179a308469081f91ae228fa0add34b1a11055604d935a825f026c32386430b6e10ac57787811d1d01b635d809b00da055481c812f00ae1a640ad83c51abe07bc68e415b987607bc618415580da4d4a097cd1703de356204dc09b0d76326a04dc5c9013503b635d80c101c30ed466f84328137198c04d928502aa059a04dc09b02ce056c0708d930f4e08b2070c09b02ce056c33186430c960adc1598345009a038415480ed25d5038633182b30cca0a540708d47001a37b486f8d27034a317204dc1670cc60edc532809b02aa0acc1a2804d01fa33e4411874302d604bc0808cd082d7198c159827b0496190c3258caf0552224c0ca81ba82ab364c02681548137027404d86430c960d441a48ab9054605520b3c6630cce281a076c15b0d76198c33383b3223a03b461e415b84c2056a0b2c04d0565056e06086630496199433382b7117e364c02d805d009a16ec0d989c1145a31144f241558cca198c33384da82971aec12b414187a236d2022c26d008904ee2ae858302ee003c5e6924a826b0164501405d8cfa017409a861d260235b489c813b0e7a47ea09dc02b00b904e6341827922421da4565924c826b0174087c02b0185017609a822d00ba4084087880900c619f450080ab13b904d609a80fd104e1e4c41287eb2042043c031805d1012280498389dc826b023c566806300ba408408788090cfa19bc34488270f2603fc0478b5281f31abc07c41338f06184c1748d290c5104c64d585f91451017695d80630cfa0174098804d01fa20744138793001e277407f8133076205d43e241339762469c57541318aee030a02ec2f702620c9433e931914f2067c95d805d014104c633e80c30c1a2a2436a40c380c6001a009c0c300250196463806503d63bd2031d12500c504963518846823b1fa429d406fa69e0592031d02120f219f483f86130f060c4403781251d12018c83f808f135a1e0c1888ba300de184c33e85b70d4e04943148d11090a0d0c9018c250261018e309893f023a453c0318628823b4aec158893f0a42147c001912509f2050411680b119ea04743098def0263023c23183b11a310476172916f073e049430c861b04b6462408e41258dae47d488c41238bf2240c56740c7845a0ac44d189bd1409016689c8058811b)))) (q (q (ReplayFast.packedGroup 6 0x6016855b008e00b43418001045a00ec02b800f101248b42e086b119b200cc0ae818902c601cc034868a80e7015c00184f9217e247425b873d033501a641287eb103641dc40e8773223e207c404801f1402037c091805d1476228c0398a7a808f025c016403b805a1704935802d811e00ae4e0802d0056023c501402b811e015c581802b011e018c516402b802a01a427d8047003e023c01d8d4f103a447c365807d1eea02044a6802b0a1602e2015ca7f00562c9a040c0471a9e207403fc125003d01f604789c080d3023c4e0808f008e007c9018a2104ce19bc031808f00d2206c3b5828b104a1fac83b881d0ee6207c06f8a2d00e713bc28293151ffe29246d082ff0a72039c04181011aae133c2e9846b0811011e23784f709061a0c02384be80d3353c11940478d06023c001806700c6011c4e082f91459011e0018069103a1a0c039804701d201f2034c08f00ae2c0c0318ad900d21a1203ec46f09ee120c899806309ca05c407788d280e7005423784f7090644cc047800300ae2c0c355806300e613940b880ef0682367a039cad90d0603a4344881d008f1b2c99e80668077018c047804700ae01cc01d84a900fa41cc40e88250ee61fac5f8815100fd01f602b803b008e01cc03e807f9cbe007a03ec4a91a9e206c83b8dfa8077015c023807300c6023c60885bf23ce207440d877320ee2f9c72f801f135a037409287d912a217fc2e9803a80e7280400a880900c6023c5ea82e5159a01cc6a788250fd6206c83b876e80772b9460688eb00762742023c08f00c628b400a807d045a0b9405b8bab003e01fc8f3881d0d96011c064407f802a01f41728bab003e13f486780b7011e08b455380eb12b24a840bb811280fb00541728a4a80e7232c00f40698b7e015a029c6930ae500ee8f3881d0d963cf403e82be805707c415f401f803e00ac029810313fd007e039805d00fe007c07e8a1f1bba01a401584fd1782005402e8a1f166600ea00fc073003e277203fc02b001e026a039c01500e6023c02680fd103a3b2401584fb00fe35144d3407f819201cc01bc037011d01ce015800f143101b600a8d4480d3003c015403b96323514538402b805600ec02c8a17143213cc4ff80d700ae021c0798a1a807701a4015c01f00762d945b5806d00562d9c04d92ef01fa296440e911f16b601cc8eb8afa80e7026c00f803d0e7e201c50f402b803e27742ae80731ae6015c0bb84a9249600ac55a406d803e27740038b6916c203f440e935f0bee23a45b3403b803e01b45fe803b000e03f403f8a1f1bba27445008bfb02b20d4c5fc407f821e007c00380fd103620745fd8a8f17f200f42fb80ad0aae02044e8403b80da2ff4547801f140201fc02b808b143e44943068bf9013600f42dc80fd21e6274440e82e90d9600ea045c06d17fa280403f8057151e022c34484a717b9022e0368bfd1402022c2ae8d7302ee15b440e911f1eea030456d408b97f2026c97780fd1502377462d89d080ff0edc039808b17f2026c97780fd150237744e881d904da0b8c41490d5071e1d5c1d3406d80b601b4059807f016a007c01e8a1f013603f44138793104a1fac279813f22220ba439f8d7717be4bbc53e40b5813603f44138793104a1fac596813f164612946f58fb5143d01fe0599125143e007c05a807300ae12a475788250fd6034c1cc8c0b0cd613cc09f908f11c23ed4062807e816b02cc1589125143e15742b685d11b06015c2548eaf1d8e209441387eb0f2604fc888908f0a8224ac178845901e249642fe40b380da02cc05a80cd030e05645e1801f000e03f440e86e721de29c205ac8e9163102ce00f800701fa207403680b300362cc46838b2e8167007c01e84f30bb2007c00380fd103a1f1450f822d016617dc09f80b1253e0472059c01f000e03f441287eb027e2f7c0588fb480db09a4036817724561d9c88f87eb0f1602cc5b9813f23861d8c50f808b05d20bac570916b0a022cf429d40b3a456447c3c58769104e1d7c83b80fd0136449450f8ebb25aa14cc8f5406d84d2007c059922b0ed2209c03680fd000e026c73384f524e604e2036c0b32456447c3c5826916e648b409f91c3126a300c3b18a1f0bee0ba41758c0700da342a059c0b3245a02f2059d22d013603f46ee80b30952022a059c0fd104e1e4c41287eb1bba423c8888df1143d02061be814480db19fc570401f816a02cc036808100b603f400f8a81103a447c9628a01163a2742059c01f0102016c0318a1f00da02fc2e880cb020e003c05940cb819602fc036808100b603f440e86cb00c6287c0708b3301ca042495a40e5801e2cba070c01f134d032e00a929c817f007c040805b00da018c50f800f0196036c05f80fd103a447c59992c5165d032e5428b33180102de00a9294803f02dc00f8a18816f005405b84fd05ca3624040805b00da03f440e825d0a9a286a00fc01f016f02dc040805b00c63f82060c02b17f102de036808100b6018c50f804d10963dfa05ac0b50102016c0318f4b143d02d6036808100b601340318a1f1efe17fc688808100b6018c50f80b50286286a05ac06d01b602d4040805b00c6287c05b80bf9506453452740b78a5e01b4040805b01fa20943f5881d0d96018c50f804d166626b45978bdf020e09a495084a51f6a04040f882c4816b020402d802b00d9) (q (ReplayFast.packedGroup 6 0x1600d80070026001401c82f7007a0084280801d0bfe18a4109803f215d00f61168683007a18a42ff90411efd00f617b8213215e00f401fc44d1992146466d403d8d063d3a01cc0190036280a002c03f002600e401e807b000a102c79980871e3a01dc182804e8073004c05f801f007e08b48f3881b20ee20743b9803b0036010c01c872101d6277c04c87408087006c3b984f1024a2c9c28589510ba61f62002c177045a479c41187430602021c00281bd049618a42ff86151236208201fc0b70025001e0158007007b097490640138036288401d803d0026007c355822d016200fc17284f900f900fe27991e7104e1e4c41287eb103a1b2c00d8ffd007e2c9c8e189de807f13cc00d85070bde35dc84785d50a7e2bfa009c22d23ce206c83b801b1ffe3d842ff8d110026010a01ec22d23ce206c83b881f0cd600ec00d87df05c600f41368003003e3ffc18785d3168d00f611691e7103641dc00380031bf6007a01dc0c30cfe0174031803d007613ec0cf9319257601bc17b8e2105ce01d40b7403b821e018c00d803b045a2dbc05881328077043c02e803b0162030c07e881d0ee6018c116801b064a00f4025890f15fe2d7c9a2801f023600fc0e781150141012e33f80aa807f097c89a403b80ba018c27f8064800344e4000403787e6007a00dc03b011e03f440e881b104a41dc3f580b300ae022400d86ad05c64db401b805d010e000c404801f140200fc12e8d7d141100fe4ee803f0bee100c5ec403fa3d21f1201bc01b242600ea00dd36d006e006c0448a10806f023c07e86591039006e04780fd003613e43558089104e00ec01f8037028e012c58f8aab01362772025c01b011e03f440e804d01760fca01fc08f01fa207400d80890fe6013435792fd19ea19fc02540378166015c253801b0112023c07e881d009a00dc3e285f7007e2ce4580867f257602ac4e8403f89f21aac04d803a803702240598057011e03f440e911f1036007c00d8067245600fc05380690ade2582053c03f00ce023c07e881d0112035450840678d06019a044c03b011e029c07e881d009a05dc9ac837d0112380205ec42f0c1e10a2053c0bd018200ec12c80a681831a0c05e82b7016600ec27f8f910182034c3548057162e045c66384be81a71cf479440c184b212fc5a08c84817b1aa401d82e51e6601f42128f2881670064047803b016602f4053812904ba18a400f85ff00ba03f440d907714123ffc50040a780ba023c01d89dd1412280405382e905da1cfc4e540bd8166096401d40bb86fa04f2059c019011e03f440e87f31046013401d868301760e4c05e82b7140a24cc2a6837d21be02cc1d68086817b00643798a048177006402e82b1011e01348c68ca0807303f44138793248e418c01c40b3a13e084c2a640ad89fe45ca053c0fd103641dc0268a3922463d842ff80ac80774bbc01d403f89e2007a01dc3530076023c07e881d223e00fc0c0922b14a22c7453b403f830200ec01f808f01fa207488f86832456019a03fc4e3003d0106020801e80d319b4677404b88de453c1f98a6b17660df45da804b0ae900ee04780fd103a447c8eb806901660b9c902808f01fa00ec97780b3148e04fc27988250fd6294c6bb8a4c80d3023c97780b3014d00ee059808f01fa209c03482e709fa01fc05e85f70bf615b401d859d152e2aac528407f81660b9c04780fd103a02fc03f40698ada02cc047806901f902ce01e8003018202ec00f808f01fa2074092801924ee015c04780fd0d6617dc4d889a510361f1c83b881d0ee61f6428580b3046a448a060c003011e03f440e85fb00fd02ee04780fd103a013476489a28167126c0958950815b18dc00f40a7809a017453d914d0511019601e82e700dd01865a8910e8097155407d403181ee4bb200ec22d1efd004e27786a1103a206c3b987c520ee2d0c2e98b24801b171c02c87470962003425a8057014e062c009801d1c12280c05d85bd00c100760c58a03017616f47de8e5b07a23eca009c347017900363a3800d24f619dc25a80570962029c0099155003a3d8c01891df055a164c05d80f4806313f42a782f716aa49ea00ec00d0e8e12c425a801d0095004e3a3927b096a015c00986930b262c5473493248027003433b86d923a606e48ef400da4f619dc36c8747096a015c06980650d26003434b8012801b19dc3a3800d0cba12d493d91b709621a9c02c8a5f015a0484018837b215d0196006927b0b16474a006c747096a19dc36c927b0962029c95d86a7001a01948e991550216188c2ca8b7a80cb1a4c14680730182047c2c18a5e801b1a9c33b8747096a12c493d86d901a6015c95d801301ae01941468073227e003423c40658e8e12d402b86770db249ec06980131b9a029c8db84b10d4e474c86d8157016601944d140b38eea1f9c05940d78e8e12d402b86770db249ec0698aaf0025034e33b86a70b261c1c8e9828d0115033671384cb1d41032e47c83f900ad00be276802f00320ac200ac01507bd031600a82768183005439a40bf802a2eaa05ec015263902e600a8e78816b00542d440b3802a1dfa056c01518b1026e00a90ce812f00540b6408b802a0dda043c0152101020e00a836e810300540b4407d802a1b02039c0150cc101be00a8d3e80d3207488f806e808f0a3c392403b802a3622019cb0f00ad) (ReplayFast.packedGroup 6 0x13ec02a8552807b00f404d4047808e026a026c0590135007601b801d0151002e044800a804b0fec012400b806e01ec03e808500c602842a385491cd2002c39e804d00ea00540938cab00fa1524036804d80fa002c026805f1999013603e80850142002c39e8e690a92151c04c8015024e0134655405f813e143a026c0a1012e09b404580b90e0e027c315400b81360214050807d00c639a4012807b00be025c023837d010615240268a030102268c05e8401001618945f28a04805b010c0168ec080a7014c0379067005a414a026c07704a2002c50286a10bf205f402682b10f2e1f1420f878b04010136026807b140501360268081140a17e40f484dd0aae1fc43fd8089029d009604d80cb00b2023c012405d80ba365a037c053007600d4827905d09963d4200ac06f0029027604e8a8a80f3140c2858a26804b009403c403d851e02d2012c025007901e67519047005a40da000c00119d1001603c80048163000445240ad800242da055c00111a102a65dc8004814f3b7c00240a580022232050c3670009027e00092e0812f001400091de8123247c002408d8d2a0012043c67b0009021633c800480ef00044ee406b80022792033c00113c50166349800480ab12c4002404da35a0012022c00113bd00de000814c8067006400080050026000c01b8481006600bc031814d111a011201bc037000a0004259802f096222340a68033008b171c0324033989e01da017d2e5006d00760009071025a007200fc00100aa0012006c00500020154002801f140200bc8da800500b200345018a0901b204dc026401f800a000401789fd13ba04fc019800900b228245018671003e257c28385f71b4e272c0228a04806700cc125920c806700044ee813f067e1e2c019911f00f6019c9af40338d3e00ca033ca03000227f44ee818123ae17dc13c8da713962814132800906aa2822017c001000a01ec15889dd140621b4017813701b23b24086400b81e60012000c005001600048d682b101361d1c349806b1402002402c825d1b4e2824046806680d72cd4002400180020012033c00b13f9014e0338053008601aa029ceb11d56132c714400180161d1c25c84fd1f22000402980868103001409b8134806700245044001800a0164000800b800a1d1c04d80a1000a0024019874701361a4c34882ab0206001425992e508fa002c39e8ccd1c12016c049809f00fe1c8c0408097034d002e00292e5012241b402f80730316002c2b18085026e3edc72d803b1f7902165eb81310109028634993288103336404088fa813723340024033800a171c002874709661a5c00287470966026c3488032813700143a384b3014a1afc8e282e10142026c04e873d08a2016c655806e814b00143a384b301323092050c099018a026e047809b007a411a04dc09b004b00940148eac811f023c01a802b00863a7a047c08f1d52012c759403da0aa00f4761409b9d4606b40d981b51fba3ec49319000813315cc388802b0e35017e02f857280df01bc04a809901360094035c06b1c59026e81f84cb1e99026601a802b0199025604a803500563a9a04acec1004a4112037c067124600e4037408f807200ec81e407f80fe4694513407f8a1601fa044c5c7000901fe2828a0c80fb1d1c002407b80b2001203bc73d00b5007e00f883880633f9401885010a1603a4020405b8006016a03ac73d06d602f2037cf5320ce132c830406b9d6e132c7604069803e2f2a029c8cd0e8e1a4c08240018002280c3a383ad026e014a033cecb171a38ca032c0651f0a3e2c0168e4280cb019401d80431c91019671f80351f0d018e081800480bf1c4c021871a80bb386c0168ed880b7004c03f4057803e1122027c0030026120a026c69f0149012e1dc805680870f0c02b403f88b2015a01ec3bf00ad00ee1e2805680730f4402b403587ba015a016c3cb00ad00ae1e7805680530ef402b402587ae015a010c3db00ad007e2518056803b130c296401b8986457200ac4e7003d004e27b801e801f02a42174009a0420254002400782be015a000c001140d0016000805a800711bc00f4001800a000c00d800115aa00aa002c003000a0004138826f1e5201ac32f801b1766280a002c00115aa00042b186810d5201cc07e881d0ee6000c00d8005001203ec003801f08ca3ca420089ad0999002600280010ac61a04354807308ca03f440e87730006006c02e82b10c163ca495484010012007a002c001090a1aa434080b9000a158c0398003001e13f42b186810c162df495483e10c52036c23c8c4114be10ca007c001090a1aa434080b90ac61264002807308e6182c5be8629163a0c8462080ac800b000412c8004801303742664005800222742b186810d5201cc23280fd103a1dcc001801b000a11cc07d84ff003e26b4067801501c6001c03b90e90861001e00180010036140492180dc800b158c34086a900e6119407e8299003e017440d9077103a1dcc00d8bd518ce2802001c0010ac648b42e08e01004a00249454001800200d40014001800a00040014005800e000c00282b1001e05f407c80292272015c40480c6801f000c00380291345001e0688002800b003c001c005007608b400d8003003e13c400381311ff9000e01c802d01fa207488f80050d06000c02f4005800a00ec003c01b14590016002801b1451))) (q (ReplayFast.packedGroup 4 0xc0c5138723004e333401e8023000201141768a56804f009c0169053006a3ac2013d0671d9600ec82e401b803e001c4e882690606289c04380b100f2006c9728723011202340488023010e011c0398c710ac602ac0568137235d008e25084670ce21a8c04383a3199a00f424d84530b5a482c3e4401b802e013478d4017802e419c82280950052054c8294017802e00ac04a804302a640ea00bd04d0072012c765815320b9001e297803700fa12840268023060600cc00b80270036001c03d80ab026e06048268fbf0072396476540278a5e01fa00dcf891f1e00ac7c1400789de14bc05880a508ce015c00386dd0bfe174c66280ac802f01f423f801f25ca11f401b8023006614bc181804d094209ec00d802701260004229804914ea00f41c680171055006e297830309de019405880a50ce2140c02980e90036401c3eb80691d72044411a8443007e0042019c52f0606013425084010e7a00cc972806501620294281846706d21b74016803b1c6100ce39e804d004a373442b402380fa0134011805b0e7a00bc01b8025019200cc1be80650a5e02c402f807b00d6357409b813c8047000c009807d009a14bc011852f005e01f402680370026000c02c80250a86108c02e405f9a762c12011c55f00450166228873d004500de297803680ab) (q (ReplayFast.packedGroup 3 0x29ac00740038006022400084ff00da0e9c6e981988007001c00180890ca2029c0048303011a11ec05184730122197c00086ad004a1cf405c809d0029001e0448651011a028c34b400180120064003801f0002002c02a89d1144e005c00980110a022834033867113a20bb40304011805e019402a827b0082009c0748e2f02322834033850d00623d0c057824f035e06c40088e188027000c009873d00b2016a00bc001009a013a000c01d00aa01fc02a801b06063e2400080171f060134038803909fe0144722400180aa006c1818f8925ca0004723804d00423e32000c01f000e0154043808d012201fc97289d104d2) (ReplayFast.packedGroup 0 0xd00060064002800109fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40596 : (runProg 6 (evenMask 217) (s40596,get4 s40596 0) p40596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h20 h26 h28 h30 h64 h76 h78 h84 h90 h102 h104 h107 h115 h120 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40596 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R Z7707 u104 104),(R u1 Z11 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z4861 u12 12) u42 42) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨Z2839,Z6750,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4026 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,Z5285,Z1358,Z1358⟩,⟨Z2183,(R Z6082 u104 104),Z2183,Z2183⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6837,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4423,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1572,Z5517,Z1572,Z1572⟩,⟨Z2401,Z6352,Z2401,Z2401⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z4671,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z5664 u42 42),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R Z2607 u118 118),(R Z6542 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3610,Z7461,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7752 u28 28),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z4883 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u102 Z1955 102),Z5939,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2866,Z6767,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z333 71),Z4207,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,(R Z5422 u107 107),Z1389,Z1389⟩,⟨Z2242,Z6204,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6857,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4511,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R Z5550 u42 42),Z1594,Z1594⟩,⟨Z2443,Z6386,Z2443,Z2443⟩,⟨Z3441,(R Z7285 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4772 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1762,Z5686,Z1762,Z1762⟩,⟨(R u115 Z2655 115),Z6592,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3641,(R Z7522 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,Z7806,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6787,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z4319,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1470 u30 30),(R Z5444 u42 42),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2294 u76 76),(R Z6256 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6875 u104 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z778,(R Z4581 u42 42),Z778,Z778⟩,⟨Z1633,Z5590,Z1633,Z1633⟩,⟨(R Z2480 u64 64),(R Z6430 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3509,Z7346,Z3509,Z3509⟩⟩,⟨⟨Z1027,(R (R Z4807 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1823,(R Z5762 u42 42),Z1823,Z1823⟩,⟨(R u120 (R u115 Z2693 115) 120),Z6638,(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,⟨Z3694,Z7565,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4001 u12 12) u76 76),(R Z7835 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),Z5246,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2055 u56 56),Z6026,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6808 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4388 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1530 126),Z5486,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z6310 u28 28),Z2336,Z2336⟩,⟨Z3319,Z6937,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z827 1),Z4624,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z5623 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z6476 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7408,Z3564,Z3564⟩⟩,⟨⟨Z1072,(R (R Z4830 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1844,(R Z5792 u107 107),Z1844,Z1844⟩,⟨Z2741,Z6690,Z2741,Z2741⟩,⟨Z3756,Z7616,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7734 u28 28),(R u65 Z19 65)⟩,⟨Z1107,(R (R (R Z4867 u12 12) u42 42) u76 76),Z1107,Z1107⟩,⟨(R Z1894 u38 38),Z5834,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2850 u51 51) u56 56),(R Z6754 u28 28),(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4035 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2188 u74 74),Z6100,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4439,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,⟨Z1579,(R Z5523 u107 107),Z1579,Z1579⟩,⟨Z2411,(R Z6362 u28 28),Z2411,Z2411⟩,⟨Z3380,(R Z7197 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4688,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1743 102),(R Z5670 u42 42),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2612 u118 118),(R (R Z6552 u28 28) u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3614,(R Z7480 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7763 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R Z4890 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5964,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6772,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4219 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨Z2259,(R Z6214 u104 104),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6861,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4556 u42 42) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,(R Z5555 u107 107),Z1600,Z1600⟩,⟨Z2451,Z6396,Z2451,Z2451⟩,⟨Z3452,(R Z7297 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4777 u12 12) u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1787,Z5692,Z1787,Z1787⟩,⟨(R u115 Z2659 115),Z6604,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3647,(R Z7529 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3918,Z7812,(R u20 Z160 20)⟩,⟨(R u71 Z1175 71),Z5223,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5996,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),Z6791,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4336 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,(R Z5465 u42 42),Z1476,Z1476⟩,⟨Z2308,Z6268,Z2308,Z2308⟩,⟨(R Z3233 u64 64),Z6880,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4586 u42 42),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1640,Z5596,Z1640,Z1640⟩,⟨Z2493,Z6444,Z2493,Z2493⟩,⟨Z3521,(R Z7359 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z1044,(R (R Z4814 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1827,(R Z5768 u42 42),Z1827,Z1827⟩,⟨(R u120 (R u115 Z2698 115) 120),Z6650,(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,⟨Z3718,(R Z7588 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4010 u12 12) u42 42) u76 76),Z7849,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5254,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2097 57),Z6044,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨Z1553,Z5493,Z1553,Z1553⟩,⟨Z2346,Z6324,Z2346,Z2346⟩,⟨Z3326,Z6952,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),Z4635,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1680,Z5628,Z1680,Z1680⟩,⟨(R u121 Z2550 121),(R Z6494 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7416,Z3570,Z3570⟩⟩,⟨⟨Z1076,(R (R Z4836 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1852,(R Z5800 u107 107),Z1852,Z1852⟩,⟨Z2757,Z6715,Z2757,Z2757⟩,⟨Z3760,Z7630,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7738 u28 28),(R u65 Z23 65)⟩,⟨Z1114,(R (R (R Z4872 u12 12) u76 76) u107 107),Z1114,Z1114⟩,⟨(R u102 Z1899 102),Z5842,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2855 120),Z6758,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4044 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨Z2202,Z6182,Z2202,Z2202⟩,⟨Z3107,(R Z6846 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z705,Z4455,Z705,Z705⟩,⟨Z1583,Z5528,Z1583,Z1583⟩,⟨Z2425,Z6368,Z2425,Z2425⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z915 u90 90),Z4715,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1750 102),(R Z5674 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u115 Z2644 115),(R Z6560 u28 28),(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3618,Z7490,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7772,(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R (R Z4900 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5974,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2939 57),Z6776,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4231,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5433 u42 42),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2280,Z6228,Z2280,Z2280⟩,⟨(R u62 Z3182 62),Z6866,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4562 u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z5562,Z1604,Z1604⟩,⟨Z2459,Z6408,Z2459,Z2459⟩,⟨Z3469,Z7305,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z4783 u12 12) u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u115 Z1794 115),Z5704,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u115 Z2663 115),Z6614,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3663,(R Z7541 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3990 u12 12) u76 76),(R Z7823 u104 104),(R Z189 u76 76)⟩,⟨(R u20 Z1193 20),Z5231,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2021 71),Z6008,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6796 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4348,Z493,Z493⟩,⟨Z1484,(R Z5471 u42 42),Z1484,Z1484⟩,⟨Z2319,Z6286,Z2319,Z2319⟩,⟨Z3256,Z6918,Z3256,Z3256⟩⟩,⟨⟨(R Z809 u76 76),(R Z4598 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1649,(R Z5610 u42 42),Z1649,Z1649⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6454 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3527,Z7381,Z3527,Z3527⟩⟩,⟨⟨Z1051,(R (R Z4819 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1831,(R Z5775 u42 42),Z1831,Z1831⟩,⟨Z2719,Z6668,Z2719,Z2719⟩,⟨Z3727,(R (R Z7592 u28 28) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R u121 Z1277 121),(R Z5269 u42 42),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),(R Z6819 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z638,Z4405,Z638,Z638⟩,⟨Z1562,Z5505,Z1562,Z1562⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6334,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3333,Z6965,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z854 65),Z4647,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5634,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2573,(R Z6514 u104 104),Z2573,Z2573⟩,⟨Z3579,(R Z7434 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z1083,(R (R Z4841 u12 12) u76 76),Z1083,Z1083⟩,⟨Z1859,(R Z5806 u107 107),Z1859,Z1859⟩,⟨(R Z2767 u118 118),Z6722,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3775,Z7676,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7745 u28 28),(R u65 Z27 65)⟩,⟨(R Z1125 u118 118),(R (R Z4877 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z1905 102),Z5858,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 Z2859 120),Z6762,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4197,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,Z5312,Z1381,Z1381⟩,⟨Z2209,(R Z6194 u28 28),Z2209,Z2209⟩,⟨(R Z3120 u128 128),Z6850,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4474 u42 42),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1589,(R Z5543 u42 42),Z1589,Z1589⟩,⟨Z2431,Z6376,Z2431,Z2431⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u20 Z922 20),Z4730,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1755 102),Z5680,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u115 Z2648 115),Z6572,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3632,Z7498,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,Z7799,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5210,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z5980,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),Z6782,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z5437,Z1447,Z1447⟩,⟨(R (R Z2290 u76 76) u107 107),Z6244,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3199 126),Z6870,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4568 u42 42),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5583,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z6418,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3501,Z7326,Z3501,Z3501⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4803 u12 12) u42 42) u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1819,(R (R Z5757 u42 42) u107 107),Z1819,Z1819⟩,⟨Z2680,Z6628,Z2680,Z2680⟩,⟨Z3670,(R Z7557 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3995 u12 12) u76 76),Z7828,(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1217 120),Z5239,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2048,Z6016,Z2048,Z2048⟩,⟨(R u121 Z2960 121),Z6803,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z517 u9 9) u12 12),Z4371,(R (R Z517 u9 9) u12 12),(R (R Z517 u9 9) u12 12)⟩,⟨Z1496,(R Z5480 u107 107),Z1496,Z1496⟩,⟨Z2325,Z6296,Z2325,Z2325⟩,⟨(R Z3260 u128 128),Z6925,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4614 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u128 128),(R Z5616 u42 42),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2515 57),Z6466,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3533,Z7400,Z3533,Z3533⟩⟩,⟨⟨Z1058,(R (R Z4825 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1835,(R Z5785 u42 42),Z1835,Z1835⟩,⟨Z2731,(R Z6680 u104 104),Z2731,Z2731⟩,⟨Z3737,(R Z7596 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4020 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5275 u42 42),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2131 u107 107),Z6068,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6830,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4416,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1566,(R Z5512 u107 107),Z1566,Z1566⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6342,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3352,(R Z6997 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z4659,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u65 Z1703 65),Z5642,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6532,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3594,(R Z7449 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z1095,(R (R Z4847 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1866 u104 104),Z5817,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2781 62),Z6728,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,(R (R Z7692 u28 28) u104 104),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R Z7713 u104 104),(R u1 Z14 1)⟩,⟨Z1103,(R (R (R Z4862 u12 12) u42 42) u76 76),Z1103,Z1103⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨Z2840,Z6751,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4027 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1359,Z5286,Z1359,Z1359⟩,⟨(R Z2185 u74 74),(R Z6084 u104 104),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z654 14),(R Z4430 u42 42),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1574,Z5519,Z1574,Z1574⟩,⟨Z2402,Z6356,Z2402,Z2402⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u26 Z882 26),Z4679,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1738 u2 2) u38 38) u42 42),(R Z5665 u42 42),(R (R (R Z1738 u2 2) u38 38) u42 42),(R (R (R Z1738 u2 2) u38 38) u42 42)⟩,⟨(R Z2608 u118 118),(R Z6544 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3611,Z7465,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R (R Z7759 u28 28) u104 104),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R (R Z4885 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),Z5954,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2911 120),(R Z6769 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z334,(R Z4213 u42 42),Z334,Z334⟩,⟨Z1390,Z5423,Z1390,Z1390⟩,⟨Z2247,Z6206,Z2247,Z2247⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6858 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4512,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R Z5551 u107 107),Z1595,Z1595⟩,⟨(R Z2448 u107 107),Z6390,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3443,Z7287,Z3443,Z3443⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z4774 u12 12) u42 42) u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨(R u115 Z2656 115),Z6596,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3642,(R Z7524 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R Z7808 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),Z5218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z5990 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z6788 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1471 u30 30),Z5448,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨Z3211,(R Z6876 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z783 u12 12),(R Z4582 u42 42),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1634,Z5591,Z1634,Z1634⟩,⟨Z2481,(R Z6432 u104 104),Z2481,Z2481⟩,⟨Z3512,(R Z7355 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z1032,(R (R Z4809 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1824,(R Z5764 u42 42),Z1824,Z1824⟩,⟨(R u115 Z2694 115),Z6644,(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3696,(R Z7568 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4002 u12 12) u76 76),(R Z7843 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5248 u42 42),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6028,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6809,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4391,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1535 126),Z5487,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2342,(R Z6312 u28 28),Z2342,Z2342⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),Z4627,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),(R Z5624 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6484,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3566,Z7409,Z3566,Z3566⟩⟩,⟨⟨Z1073,(R (R Z4831 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1846,(R Z5794 u107 107),Z1846,Z1846⟩,⟨Z2743,Z6704,Z2743,Z2743⟩,⟨Z3757,(R Z7623 u104 104),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7735 u28 28),(R u65 Z20 65)⟩,⟨Z1108,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1108,Z1108⟩,⟨(R Z1895 u38 38),Z5837,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 (R u115 Z2852 115) 120),Z6755,(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4036 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),Z5294,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,Z6172,Z2194,Z2194⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6843 u28 28) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4443,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨Z1580,Z5524,Z1580,Z1580⟩,⟨Z2413,(R Z6364 u28 28),Z2413,Z2413⟩,⟨Z3382,(R Z7205 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4690,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1744 102),(R Z5671 u42 42),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u115 Z2640 115),(R Z6554 u28 28),(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3615,(R Z7481 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7765 u28 28),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5968,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6773,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5429,Z1427,Z1427⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6216 u104 104),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6863,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4557 u42 42),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1601,(R Z5558 u107 107),Z1601,Z1601⟩,⟨(R Z2452 u107 107),Z6400,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3454,Z7298,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z4778 u12 12) u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1788 u51 51),Z5696,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2660 115),Z6608,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3651,(R Z7530 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R (R Z3982 u12 12) u76 76),Z7814,(R (R Z163 u2 2) u12 12)⟩,⟨Z1182,(R Z5225 u42 42),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6000,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6793,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,(R Z5466 u42 42),Z1478,Z1478⟩,⟨Z2310,Z6272,Z2310,Z2310⟩,⟨(R Z3234 u64 64),Z6881,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4587 u42 42),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1643,Z5597,Z1643,Z1643⟩,⟨(R (R Z2501 u104 104) u128 128),Z6446,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3522,Z7370,Z3522,Z3522⟩⟩,⟨⟨Z1046,(R (R (R Z4816 u12 12) u42 42) u76 76),Z1046,Z1046⟩,⟨Z1828,(R Z5770 u42 42),Z1828,Z1828⟩,⟨(R u120 Z2703 120),Z6652,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3719,(R Z7589 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4011 u12 12) u42 42) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5256,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z6046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3019 57),Z6815,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4397,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1554,Z5495,Z1554,Z1554⟩,⟨Z2347,Z6328,Z2347,Z2347⟩,⟨Z3327,Z6959,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z849 65),Z4636,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6500,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,(R Z7418 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z1077,(R (R Z4837 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1853,(R Z5801 u107 107),Z1853,Z1853⟩,⟨Z2761,Z6716,Z2761,Z2761⟩,⟨Z3762,(R Z7633 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R Z7739 u28 28),(R u65 Z24 65)⟩,⟨Z1116,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1116,Z1116⟩,⟨(R u102 Z1900 102),Z5848,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 (R u115 Z2856 115) 120),(R Z6759 u104 104),(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4046 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5302,Z1373,Z1373⟩,⟨Z2204,Z6184,Z2204,Z2204⟩,⟨Z3117,(R Z6847 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),Z4464,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,Z5530,Z1585,Z1585⟩,⟨Z2427,Z6370,Z2427,Z2427⟩,⟨Z3388,(R Z7222 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4716,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1751 102),(R Z5676 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u115 Z2645 115),(R Z6562 u28 28),(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3619,(R Z7491 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,Z7778,(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z4903 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5975,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2940 57),Z6777,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4237,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5434 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2282,Z6232,Z2282,Z2282⟩,⟨(R u62 Z3191 62),Z6867,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4564 u42 42),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,Z5565,Z1605,Z1605⟩,⟨Z2461,(R Z6410 u28 28),Z2461,Z2461⟩,⟨Z3471,Z7320,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z4799 u12 12) u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u115 Z1797 115),(R (R Z5753 u42 42) u107 107),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2664 115),Z6620,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3665,Z7544,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3991 u12 12) u76 76),(R Z7824 u104 104),(R Z190 u84 84)⟩,⟨Z1196,Z5234,Z1196,Z1196⟩,⟨(R u71 Z2022 71),(R Z6010 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6797,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,Z4356,Z512,Z512⟩,⟨Z1487,(R Z5472 u42 42),Z1487,Z1487⟩,⟨Z2320,Z6288,Z2320,Z2320⟩,⟨Z3257,Z6919,Z3257,Z3257⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4599 u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1654 u128 128),(R Z5611 u42 42),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6456 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3528,(R Z7390 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z1053,(R (R Z4820 u12 12) u76 76),Z1053,Z1053⟩,⟨Z1832,(R Z5777 u42 42),Z1832,Z1832⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,⟨Z3729,(R Z7593 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 Z1279 121),(R Z5270 u42 42),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6060,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6822,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z641,Z4407,Z641,Z641⟩,⟨Z1563,Z5508,Z1563,Z1563⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6336,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3339,(R Z6972 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),Z4648,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5636,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6516 u104 104),Z2576,Z2576⟩,⟨Z3589,Z7437,Z3589,Z3589⟩⟩,⟨⟨Z1086,(R (R Z4842 u12 12) u76 76),Z1086,Z1086⟩,⟨Z1860,(R Z5812 u107 107),Z1860,Z1860⟩,⟨(R Z2769 u118 118),Z6724,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3776,(R Z7688 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7746 u28 28),(R u65 Z28 65)⟩,⟨(R Z1126 u118 118),(R (R Z4879 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1911,Z5859,Z1911,Z1911⟩,⟨(R u120 Z2860 120),Z6764,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4199,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,Z5418,Z1384,Z1384⟩,⟨Z2210,(R Z6196 u28 28),Z2210,Z2210⟩,⟨(R Z3123 u128 128),Z6852,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4475 u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5544 u42 42),Z1590,Z1590⟩,⟨Z2435,Z6380,Z2435,Z2435⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z943 u51 51),Z4731,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u102 Z1756 102),Z5681,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u115 Z2649 115),Z6576,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3633,(R Z7502 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,Z7800,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5212 u42 42),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),Z5982,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z6783 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4313,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1459,Z5439,Z1459,Z1459⟩,⟨(R (R Z2291 u76 76) u107 107),Z6248,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3205 126),Z6871,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z754,(R Z4574 u42 42),Z754,Z754⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6420,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3503,Z7328,Z3503,Z3503⟩⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1820,(R (R Z5759 u42 42) u107 107),Z1820,Z1820⟩,⟨(R u20 Z2681 20),Z6632,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3689,(R Z7558 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3996 u12 12) u76 76),Z7829,Z194⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨(R Z2052 u38 38),Z6020,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2961 121),Z6804,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z519 u9 9),(R Z4383 u42 42),(R Z519 u9 9),(R Z519 u9 9)⟩,⟨Z1497,Z5481,Z1497,Z1497⟩,⟨Z2330,Z6300,Z2330,Z2330⟩,⟨(R Z3261 u128 128),Z6930,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z821 1),(R Z4616 u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1658 u128 128),(R Z5617 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6468,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3534,(R Z7401 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z1064,(R (R Z4826 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1836,(R Z5788 u42 42),Z1836,Z1836⟩,⟨Z2732,(R Z6682 u104 104),Z2732,Z2732⟩,⟨Z3739,Z7602,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4022 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,(R Z5276 u42 42),Z1341,Z1341⟩,⟨Z2163,Z6074,Z2163,Z2163⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4418,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1568,Z5513,Z1568,Z1568⟩,⟨(R u126 Z2386 126),Z6344,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z7017 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z873 26),Z4665,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u65 Z1704 65),Z5649,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u58 58),(R Z6534 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3595,(R Z7450 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z4848 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1867 u104 104),Z5819,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2790 62),Z6729,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,(R Z7693 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3810,Z7716,(R u1 Z17 1)⟩,⟨Z1104,(R (R (R Z4864 u12 12) u42 42) u76 76),Z1104,Z1104⟩,⟨Z1888,Z5827,Z1888,Z1888⟩,⟨(R (R Z2848 u51 51) u56 56),Z6752,(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4028 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1360,Z5288,Z1360,Z1360⟩,⟨(R Z2186 u74 74),Z6092,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6840 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4431 u42 42),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1577,Z5520,Z1577,Z1577⟩,⟨Z2404,Z6358,Z2404,Z2404⟩,⟨Z3375,Z7186,Z3375,Z3375⟩⟩,⟨⟨Z897,Z4680,Z897,Z897⟩,⟨(R u102 Z1739 102),(R Z5666 u42 42),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2610,(R Z6548 u28 28),Z2610,Z2610⟩,⟨Z3612,(R Z7469 u104 104),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R (R Z7760 u28 28) u104 104),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R (R Z4887 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1959 102),Z5956,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6770,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4214 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z5424,Z1391,Z1391⟩,⟨Z2248,Z6208,Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6859,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4554 u42 42) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R Z5552 u107 107),Z1597,Z1597⟩,⟨(R Z2449 u107 107),Z6392,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,Z7293,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z973 20),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1767,Z5689,Z1767,Z1767⟩,⟨(R u115 Z2657 115),Z6600,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3644,(R (R Z7526 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R Z7809 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),Z5221,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),Z6789,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4331 u42 42),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),Z5452,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2299,Z6264,Z2299,Z2299⟩,⟨Z3231,Z6878,Z3231,Z3231⟩⟩,⟨⟨Z794,(R Z4583 u42 42),Z794,Z794⟩,⟨Z1637,Z5592,Z1637,Z1637⟩,⟨Z2484,Z6440,Z2484,Z2484⟩,⟨Z3517,(R Z7356 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z1038,(R (R Z4811 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1825,(R Z5766 u42 42),Z1825,Z1825⟩,⟨(R u115 Z2695 115),Z6646,(R u115 Z2695 115),(R u115 Z2695 115)⟩,⟨Z3703,(R Z7578 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4003 u12 12) u76 76),(R Z7844 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z5250,Z1235,Z1235⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6811,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4392,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),Z5488,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,Z6316,Z2344,Z2344⟩,⟨Z3322,Z6944,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z843 65),Z4628,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5625,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6488,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3568,Z7412,Z3568,Z3568⟩⟩,⟨⟨Z1074,(R (R Z4832 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1847,(R Z5795 u107 107),Z1847,Z1847⟩,⟨Z2744,Z6708,Z2744,Z2744⟩,⟨Z3758,(R Z7625 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R (R Z7736 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z1110,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1110,Z1110⟩,⟨Z1897,Z5839,Z1897,Z1897⟩,⟨(R u120 Z2853 120),Z6756,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4042 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨Z2196,Z6176,Z2196,Z2196⟩,⟨Z3105,(R Z6844 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4447,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,⟨Z1581,Z5525,Z1581,Z1581⟩,⟨Z2418,Z6366,Z2418,Z2418⟩,⟨Z3384,(R Z7210 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z913 u84 84),Z4691,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1746,(R Z5672 u107 107),Z1746,Z1746⟩,⟨(R u115 Z2642 115),(R Z6556 u28 28),(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3616,Z7483,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7766 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z4893 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5970,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6774 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4224,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5430,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6224,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6864 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4559 u42 42),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1602,Z5559,Z1602,Z1602⟩,⟨(R Z2453 u107 107),Z6404,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3456,Z7300,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4780 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1790 u51 51),Z5697,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2661 115),(R Z6610 u104 104),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3658,(R Z7534 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z180,(R (R Z3983 u12 12) u76 76),Z7815,Z180⟩,⟨(R u20 Z1183 20),(R Z5226 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2018 71),Z6002,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6794,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,(R Z5467 u42 42),Z1479,Z1479⟩,⟨Z2316,(R Z6276 u104 104),Z2316,Z2316⟩,⟨Z3254,Z6882,Z3254,Z3254⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4592 u107 107),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1644,(R (R Z5608 u42 42) u107 107),Z1644,Z1644⟩,⟨(R Z2503 u128 128),Z6448,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3524,(R Z7372 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z1047,(R (R (R Z4817 u12 12) u76 76) u107 107),Z1047,Z1047⟩,⟨Z1829,(R Z5772 u42 42),Z1829,Z1829⟩,⟨(R u120 Z2704 120),(R Z6656 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3722,(R Z7590 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4012 u12 12) u42 42) u76 76),Z247,Z247⟩,⟨(R u121 Z1274 121),Z5257,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2105 u9 9) u42 42),Z6048,(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨(R u57 Z3021 57),Z6816,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4399,Z615,Z615⟩,⟨Z1557,Z5498,Z1557,Z1557⟩,⟨Z2348,(R Z6330 u104 104),Z2348,Z2348⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5631,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6508,Z2560,Z2560⟩,⟨Z3574,Z7421,Z3574,Z3574⟩⟩,⟨⟨Z1079,(R (R (R Z4839 u12 12) u42 42) u76 76),Z1079,Z1079⟩,⟨Z1854,(R Z5803 u107 107),Z1854,Z1854⟩,⟨Z2764,Z6717,Z2764,Z2764⟩,⟨Z3763,(R Z7646 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7741 u28 28),(R u65 Z25 65)⟩,⟨Z1119,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1119,Z1119⟩,⟨(R u102 Z1902 102),Z5849,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 (R u115 Z2857 115) 120),Z6760,(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4047 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨Z2207,Z6188,Z2207,Z2207⟩,⟨(R Z3118 u128 128),Z6848,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4467,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1586,Z5531,Z1586,Z1586⟩,⟨Z2429,Z6372,Z2429,Z2429⟩,⟨Z3390,(R Z7228 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z917,Z4717,Z917,Z917⟩,⟨Z1752,(R Z5678 u107 107),Z1752,Z1752⟩,⟨(R u115 Z2646 115),(R Z6566 u28 28),(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3620,Z7494,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z7794,Z88⟩,⟨(R u7 Z1149 7),Z5208,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z5976,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6779,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4239,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5435,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,Z6236,Z2285,Z2285⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6868,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4566 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z5571,Z1606,Z1606⟩,⟨Z2463,(R Z6412 u28 28),Z2463,Z2463⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z4800 u12 12) u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1813 u107 107),(R (R Z5754 u42 42) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u115 Z2665 115),Z6622,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3666,(R Z7547 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3992 u12 12) u76 76),(R Z7825 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),Z5235,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2023 71),(R Z6012 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6799,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4364,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,⟨Z1490,(R Z5473 u107 107),Z1490,Z1490⟩,⟨Z2321,Z6292,Z2321,Z2321⟩,⟨(R Z3258 u128 128),(R Z6922 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z811,(R Z4600 u107 107),Z811,Z811⟩,⟨(R Z1655 u128 128),(R Z5613 u42 42),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2507,Z6460,Z2507,Z2507⟩,⟨Z3530,Z7392,Z3530,Z3530⟩⟩,⟨⟨Z1054,(R (R Z4822 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1833,(R Z5778 u42 42),Z1833,Z1833⟩,⟨Z2723,(R Z6674 u104 104),Z2723,Z2723⟩,⟨Z3733,(R Z7594 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4018 u12 12) u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 Z1280 121),(R Z5271 u42 42),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z6062 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6826,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z644,Z4408,Z644,Z644⟩,⟨Z1564,Z5509,Z1564,Z1564⟩,⟨(R u126 Z2377 126),Z6338,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z6982 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5637,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u58 58),Z6524,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3591,(R Z7446 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z1088,(R (R Z4843 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1864,(R Z5813 u107 107),Z1864,Z1864⟩,⟨(R Z2770 u118 118),Z6725,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3778,(R Z7690 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R (R Z7749 u28 28) u104 104),(R u65 Z29 65)⟩,⟨(R Z1127 u118 118),(R (R Z4881 u12 12) u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1914,Z5862,Z1914,Z1914⟩,⟨(R u115 Z2862 115),Z6765,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u71 Z331 71),Z4200,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,Z5419,Z1385,Z1385⟩,⟨Z2212,Z6200,Z2212,Z2212⟩,⟨Z3124,Z6853,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z719 7),(R Z4478 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5545 u42 42),Z1591,Z1591⟩,⟨Z2437,(R Z6382 u104 104),Z2437,Z2437⟩,⟨Z3428,(R Z7267 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u115 Z958 115),Z4732,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u102 Z1757 102),Z5683,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u115 Z2651 115),Z6580,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3635,(R Z7512 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7801,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),Z5984,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6784,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4315,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z5441,Z1461,Z1461⟩,⟨(R (R Z2292 u76 76) u107 107),Z6252,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3206 126),Z6872,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z758,(R Z4575 u42 42),Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5588 u42 42),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z6424,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3505,Z7329,Z3505,Z3505⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z4805 u12 12) u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1821,(R (R Z5760 u42 42) u107 107),Z1821,Z1821⟩,⟨(R u20 Z2682 20),(R Z6634 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3690,(R Z7559 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3998 u12 12) u76 76),Z7830,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),Z5243,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6022,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),Z6806,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z531,(R Z4384 u42 42),Z531,Z531⟩,⟨Z1498,Z5482,Z1498,Z1498⟩,⟨Z2332,Z6304,Z2332,Z2332⟩,⟨Z3317,Z6932,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),(R Z4619 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5618 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6472,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7402,Z3550,Z3550⟩⟩,⟨⟨Z1067,(R (R (R Z4828 u12 12) u42 42) u76 76),Z1067,Z1067⟩,⟨Z1837,(R Z5789 u107 107),Z1837,Z1837⟩,⟨Z2735,(R Z6684 u104 104),Z2735,Z2735⟩,⟨Z3741,(R Z7607 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z4023 u12 12) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1352,(R Z5277 u107 107),Z1352,Z1352⟩,⟨Z2164,Z6076,Z2164,Z2164⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6835,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4419,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1569,Z5514,Z1569,Z1569⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6348,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3355,Z7023,Z3355,Z3355⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z4667,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨(R Z2586 u58 58),(R Z6536 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3596,(R Z7451 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z1098 u30 30),(R (R (R (R Z4859 u12 12) u42 42) u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1869 u104 104),Z5821,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6748,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3803,(R Z7694 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3818,(R Z7723 u104 104),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨Z1105,(R (R (R Z4866 u12 12) u42 42) u76 76),Z1105,Z1105⟩,⟨(R Z1893 u38 38),Z5833,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2849 u56 56),Z6753,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4033 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z5290,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u74 74),Z6094,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R Z4435 u107 107),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨Z1578,(R Z5522 u42 42),Z1578,Z1578⟩,⟨Z2407,Z6360,Z2407,Z2407⟩,⟨Z3378,Z7195,Z3378,Z3378⟩⟩,⟨⟨Z909,Z4687,Z909,Z909⟩,⟨Z1740,(R Z5668 u42 42),Z1740,Z1740⟩,⟨(R Z2611 u118 118),(R (R Z6550 u28 28) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3613,Z7472,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R (R Z7761 u28 28) u104 104),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),(R (R Z4888 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1968 102),Z5962,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6771,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4215 u42 42),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,Z5425,Z1392,Z1392⟩,⟨Z2250,Z6212,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6860,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4555 u42 42) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,(R Z5553 u107 107),Z1598,Z1598⟩,⟨(R Z2450 u107 107),Z6394,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3451,Z7294,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z4776 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1770,Z5691,Z1770,Z1770⟩,⟨(R u115 Z2658 115),Z6602,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3645,(R Z7527 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3895 u12 12) u76 76),(R Z7810 u104 104),Z141⟩,⟨(R u71 Z1174 71),Z5222,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),Z6790,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4332 u42 42),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z5453,Z1475,Z1475⟩,⟨Z2304,Z6266,Z2304,Z2304⟩,⟨(R Z3232 u64 64),Z6879,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z804,(R Z4584 u42 42),Z804,Z804⟩,⟨Z1638,Z5594,Z1638,Z1638⟩,⟨Z2487,Z6442,Z2487,Z2487⟩,⟨Z3519,(R Z7358 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z1041,(R (R Z4813 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1826,(R Z5767 u42 42),Z1826,Z1826⟩,⟨(R u120 (R u115 Z2697 115) 120),Z6648,(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,⟨Z3716,Z7581,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4004 u12 12) u76 76),(R Z7846 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5251,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2095 57),Z6040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6813 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4393,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5490,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2345,Z6322,Z2345,Z2345⟩,⟨Z3323,(R Z6949 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z4633,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1678 1),Z5626,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6492,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3569,(R Z7413 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z1075,(R (R Z4834 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1848,(R Z5796 u107 107),Z1848,Z1848⟩,⟨Z2745,Z6714,Z2745,Z2745⟩,⟨Z3759,Z7627,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7737 u28 28),(R u65 Z22 65)⟩,⟨Z1113,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1113,Z1113⟩,⟨(R u102 Z1898 102),Z5841,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u120 Z2854 120),Z6757,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4043 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z5297,Z1369,Z1369⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨Z3106,(R Z6845 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4448,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1582,Z5526,Z1582,Z1582⟩,⟨Z2423,Z6367,Z2423,Z2423⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4692,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1749 102),(R Z5673 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u115 Z2643 115),(R Z6558 u28 28),(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3617,Z7486,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z7769,(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R Z4899 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5972,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2938 57),Z6775,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4227,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5431,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2279,Z6226,Z2279,Z2279⟩,⟨(R u62 Z3181 62),Z6865,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4560 u42 42),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,Z5560,Z1603,Z1603⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨Z3458,Z7301,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z4782 u12 12) u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1791 u51 51),Z5703,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2662 115),(R Z6612 u104 104),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3661,Z7536,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3984 u12 12) u76 76),Z7821,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1187 20),Z5227,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2019 71),Z6004,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6795,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4347,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1481,(R Z5469 u42 42),Z1481,Z1481⟩,⟨Z2318,Z6284,Z2318,Z2318⟩,⟨Z3255,(R Z6912 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R Z808 u78 78),(R Z4595 u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1646,(R Z5609 u42 42),Z1646,Z1646⟩,⟨(R (R Z2504 u104 104) u128 128),Z6452,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3525,Z7375,Z3525,Z3525⟩⟩,⟨⟨Z1049,(R (R Z4818 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1830,(R Z5773 u42 42),Z1830,Z1830⟩,⟨(R u120 Z2709 120),Z6664,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3725,(R Z7591 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u121 Z1276 121),(R (R Z5268 u42 42) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6052,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6818,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z625 u9 9),Z4400,(R Z625 u9 9),(R Z625 u9 9)⟩,⟨Z1560,Z5504,Z1560,Z1560⟩,⟨(R u62 Z2351 62),(R Z6332 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3331,Z6964,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z853 65),Z4646,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5632,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2567,Z6512,Z2567,Z2567⟩,⟨Z3575,Z7427,Z3575,Z3575⟩⟩,⟨⟨Z1082,(R (R (R Z4840 u12 12) u76 76) u107 107),Z1082,Z1082⟩,⟨Z1858,(R Z5805 u107 107),Z1858,Z1858⟩,⟨(R Z2766 u118 118),Z6718,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3764,(R Z7648 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R (R Z7743 u28 28) u104 104),(R u65 Z26 65)⟩,⟨(R Z1124 u118 118),(R (R Z4876 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z1903 102),Z5852,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 (R u115 Z2858 115) 120),Z6761,(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4048 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z5309,Z1378,Z1378⟩,⟨Z2208,Z6192,Z2208,Z2208⟩,⟨(R Z3119 u128 128),Z6849,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4473 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1588,(R (R Z5542 u42 42) u107 107),Z1588,Z1588⟩,⟨Z2430,Z6374,Z2430,Z2430⟩,⟨Z3422,(R Z7243 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z919 20),Z4719,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1753,(R Z5679 u107 107),Z1753,Z1753⟩,⟨(R u115 Z2647 115),(R Z6568 u28 28),(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3627,(R Z7496 u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R Z7798 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),Z5209,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6780,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5436,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2289 u107 107),Z6240,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3198 126),(R Z6869 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4567 u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,Z5576,Z1614,Z1614⟩,⟨Z2472,Z6416,Z2472,Z2472⟩,⟨Z3500,Z7325,Z3500,Z3500⟩⟩,⟨⟨(R (R u20 Z991 20) u28 28),(R (R Z4801 u12 12) u76 76),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1818,(R (R Z5755 u42 42) u107 107),Z1818,Z1818⟩,⟨Z2666,Z6626,Z2666,Z2666⟩,⟨Z3668,Z7550,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3994 u12 12) u76 76),Z7827,(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5237 u42 42),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2024 u104 104),Z6014,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6801 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z4367,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,⟨Z1495,(R Z5475 u107 107),Z1495,Z1495⟩,⟨Z2323,Z6294,Z2323,Z2323⟩,⟨(R Z3259 u128 128),Z6923,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4608 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1656 u128 128),(R Z5615 u42 42),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2512 57),Z6464,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7398,Z3531,Z3531⟩⟩,⟨⟨Z1056,(R (R Z4824 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1834,(R Z5784 u42 42),Z1834,Z1834⟩,⟨Z2729,(R Z6678 u104 104),Z2729,Z2729⟩,⟨Z3735,(R Z7595 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z4019 u12 12) u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1282 u90 90),(R Z5273 u42 42),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2128 121),(R Z6064 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z6829 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4415,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1565,(R Z5511 u42 42),Z1565,Z1565⟩,⟨(R u126 Z2380 126),Z6340,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6985,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4651,Z864,Z864⟩,⟨(R u65 Z1701 65),Z5639,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u58 58),Z6528,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3593,(R Z7447 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z1092,(R (R Z4845 u12 12) u76 76),Z1092,Z1092⟩,⟨(R Z1865 u104 104),(R Z5816 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2777 62),Z6727,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3780,(R Z7691 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7750 u28 28),(R u65 Z30 65)⟩,⟨(R Z1128 u118 118),(R (R Z4882 u12 12) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1923,Z5871,Z1923,Z1923⟩,⟨Z2865,Z6766,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z5421 u42 42),Z1388,Z1388⟩,⟨Z2213,Z6202,Z2213,Z2213⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6856,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4498,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,(R Z5547 u42 42),Z1592,Z1592⟩,⟨Z2441,(R Z6384 u104 104),Z2441,Z2441⟩,⟨Z3430,(R Z7283 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u115 Z961 115),(R (R Z4770 u12 12) u76 76),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1758,Z5685,Z1758,Z1758⟩,⟨(R u115 Z2652 115),(R Z6584 u104 104),(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3637,Z7515,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R Z7803 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z5215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5986,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4316,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1469 u30 30),Z5442,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6254 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3209 126),(R Z6874 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z774 14),(R Z4576 u42 42),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),Z6428,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3506,(R Z7333 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z1023,(R (R Z4806 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1822,(R Z5761 u42 42),Z1822,Z1822⟩,⟨(R u20 Z2686 20),(R Z6636 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3691,Z7564,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3999 u12 12) u76 76),(R Z7834 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z5245,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6024,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2963 121),Z6807,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4387 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨Z2334,Z6308,Z2334,Z2334⟩,⟨Z3318,(R Z6936 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z825 1),(R Z4620 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),(R Z5619 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z6474 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z7404,Z3563,Z3563⟩⟩,⟨⟨Z1070,(R (R (R Z4829 u12 12) u76 76) u107 107),Z1070,Z1070⟩,⟨Z1838,(R Z5790 u107 107),Z1838,Z1838⟩,⟨Z2740,(R Z6688 u104 104),Z2740,Z2740⟩,⟨Z3754,(R Z7613 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4024 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1353,(R Z5279 u107 107),Z1353,Z1353⟩,⟨Z2173,Z6080,Z2173,Z2173⟩,⟨(R u121 Z3057 121),Z6836,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z651,Z4420,Z651,Z651⟩,⟨Z1571,Z5515,Z1571,Z1571⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6350,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3359,Z7174,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z877 20),Z4668,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R Z5663 u42 42) u107 107),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨Z2602,(R Z6538 u28 28),Z2602,Z2602⟩,⟨Z3609,Z7454,Z3609,Z3609⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z4860 u12 12) u42 42) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1870 u104 104),Z5822,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2825,Z6749,Z2825,Z2825⟩,⟨Z3805,(R Z7695 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40596 ok40596)
