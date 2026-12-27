import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s13669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7231916401692590342182) (lf 90117) (lf 90117)) (lf 12282388627) (lf 3277077) (lf 1144008871808434220)) (node (lf 11611021453) (lf 15302435010) (lf 3473761) (lf 100061598548022)) (node (lf 1319053) (lf 122059885166742) (lf 125351037141003) (lf 125351037190220)) (node (lf 57727112241189) (lf 69826438324303) (lf 94564040146984) (lf 8781505937789120135176))) (node (node (node (lf 1335435) (lf 8781541996272953114686) (lf 1335435) (lf 1335435)) (lf 105015642742935) (lf 3326247) (lf 105558217064500)) (node (lf 7600842271574581133446) (lf 57729259970569) (lf 3482023) (lf 1026920777712959542)) (node (lf 12819095703) (lf 193520556818464) (lf 94563100622872) (lf 1035953265466703956)) (node (lf 26941055131685) (lf 1007715) (lf 5637734440) (lf 7305577262904345001996))) (node (node (lf 11074183301) (lf 17114341567) (lf 3408183) (lf 6040420404)) (node (lf 1543675923) (lf 5302214727) (lf 3408255) (lf 1144019866924826688)) (node (lf 15235063971) (lf 107598678058756990325784612) (lf 1026926274868150296) (lf 1144039658134257764)) (node (lf 3154468903) (lf 7986798647) (lf 139646433132584) (lf 891789699013197836))) (node (node (lf 79174032212100) (lf 4765294659) (lf 3490125) (lf 139646433181748)) (node (lf 10256632915856606773254) (lf 1728595) (lf 126450682724363) (lf 125351037190216)) (node (lf 125355869642914) (lf 131407143297191) (lf 6040485912) (lf 8781370829800298774536)) (node (lf 35737416605737) (lf 3260675) (lf 1144008871808237612) (lf 6125057710773940551712)))) (node (node (node (node (lf 155659) (lf 855775195645329446) (lf 155659) (lf 155659)) (lf 1387172460461703188) (lf 3293463) (lf 94565114216492)) (node (lf 647199) (lf 1630279) (lf 3424613) (lf 1144014369366573110)) (node (lf 4228128799) (lf 12765696389844702937114) (lf 139646433132555) (lf 125351439925324)) (node (lf 26940786647049) (lf 13503584176538181550126) (lf 5100699688) (lf 909801898499457032))) (node (node (node (lf 1597603) (lf 1071978764487688286) (lf 1597603) (lf 1597603)) (lf 12819194011) (lf 3457325) (lf 1035933474257109044)) (node (lf 2214731785) (lf 58829979623499) (lf 3449251) (lf 105558754033728)) (node (lf 53330676293649) (lf 6913040483) (lf 5100699672) (lf 139646433312852)) (node (lf 97318390292645) (lf 811059) (lf 7114129448) (lf 8781316788803793485836))) (node (node (lf 188423) (lf 12819292319) (lf 3408193) (lf 7114162228)) (node (lf 10403111059) (lf 7449731143) (lf 5100470283) (lf 9371972915721065496640)) (node (lf 15235113123) (lf 15369781412) (lf 5637734424) (lf 6124949611188743929864)) (node (lf 7449600047) (lf 25502367860) (lf 7114276904) (lf 6125057704176870785044))) (node (node (lf 1138699) (lf 14161584323) (lf 3473749) (lf 125351439925300)) (node (lf 18143619768341) (lf 1531287650685304900) (lf 105559156588555) (lf 7114326088)) (node (lf 88858040197222780681601030) (lf 130857387475110) (lf 7114227736) (lf 8781388844198808289288)) (node (lf 11215908654132681310224) (lf 3383707) (lf 864785692495446060) (lf 747685506053357600)))) (node (node (node (node (lf 548899) (lf 999890383721447462) (lf 548899) (lf 548899)) (lf 34638307581975) (lf 3277083) (lf 94565114265644)) (node (lf 1302673) (lf 12027736546106405347334) (lf 3457383) (lf 100062672355382)) (node (lf 4228112407) (lf 69825498701903) (lf 126450683035659) (lf 6443188308)) (node (lf 10920940892388331929636) (lf 17114718415) (lf 100060390408232) (lf 5682263784414951669772))) (node (node (lf 2483101701) (lf 11946770586) (lf 3309873) (lf 5637734452)) (node (lf 1187981) (lf 113263322349706) (lf 3391869) (lf 105559156752448)) (node (lf 12953329809) (lf 15369789635) (lf 126450682724376) (lf 125351439925338)) (node (lf 96768634470540) (lf 1859763) (lf 125351037075496) (lf 6125057699778824273932))) (node (node (lf 1237127) (lf 35738356162593) (lf 3547567) (lf 125351037141044)) (node (lf 7748434236364146507923) (lf 1827023) (lf 126450682494987) (lf 6443073608)) (node (lf 29140078370853) (lf 61029942616103) (lf 126450682888216) (lf 666607518621007880)) (node (lf 16040468655) (lf 14093884496544902529086) (lf 7114326056) (lf 747678908983590932))) (node (node (lf 614411) (lf 15235342531) (lf 3391835) (lf 864791190053584950)) (node (lf 1261025489527668744) (lf 1827027) (lf 5637767179) (lf 139646433312840)) (node (lf 127005875298467) (lf 57731139051561) (lf 7114276888) (lf 747672311913824264)) (node (lf 11879686289) (lf 3293449) (lf 94564040376364) (lf 891800694129475616)))) (node (node (node (node (lf 1335429) (lf 891809490222497840) (lf 1335429) (lf 1335429)) (lf 12282388647) (lf 3162407) (lf 1144008871808679980)) (node (lf 1433739) (lf 1035941177349128326) (lf 3162479) (lf 1035927976699183158)) (node (lf 12819112095) (lf 17114587343) (lf 5100601368) (lf 125351037239380)) (node (lf 90068884478223274941366282) (lf 1949872) (lf 1026926274868150312) (lf 6272559594774731063308))) (node (node (lf 9463472261) (lf 69823350956063) (lf 3473717) (lf 126450682888244)) (node (lf 11879587985) (lf 182524098199564) (lf 3506557) (lf 1144019866924777536)) (node (lf 2886000675) (lf 1035953273856082082) (lf 100062672109592) (lf 1035953265466703968)) (node (lf 3288719403) (lf 958549) (lf 6443139112) (lf 7453250294686092181516))) (node (node (lf 79790579942186610048679940) (lf 12953575585) (lf 3408201) (lf 6443188276)) (node (lf 1237015) (lf 16040714443) (lf 4832264203) (lf 6040485960)) (node (lf 55528894275589) (lf 108203214782563847118798886) (lf 6040420376) (lf 6493974564656153624584)) (node (lf 12819226791) (lf 17114710206) (lf 139646433312808) (lf 7453205266386399789082))) (node (node (lf 1663115) (lf 55530505183301) (lf 3277151) (lf 100061598515254)) (node (lf 1269907) (lf 1630359) (lf 7114162187) (lf 126450682986572)) (node (lf 1035927981531652230) (lf 13355992209000575352874) (lf 125351439925272) (lf 792708308187611144)) (node (lf 3691421747) (lf 3211535) (lf 94563637755948) (lf 792723701350400036))))) (node (node (node (node (node (lf 155653) (lf 7305703377987562766374) (lf 155653) (lf 155653)) (lf 1466531) (lf 3162391) (lf 94564040474668)) (node (lf 11610988677) (lf 13222035588) (lf 3490145) (lf 100062001201206)) (node (lf 87971266199692) (lf 52232909840411) (lf 125353654517844) (lf 7114276940)) (node (lf 26940786663433) (lf 69826438324271) (lf 1144008871808172072) (lf 882780300735184904))) (node (node (node (lf 1597579) (lf 1071961172301643838) (lf 1597579) (lf 1597579)) (lf 855784546461073558) (lf 3408169) (lf 105558753935412)) (node (lf 1187857) (lf 1477237857281687620) (lf 3359091) (lf 105558754000960)) (node (lf 14966841503) (lf 193520556818464) (lf 94564040146968) (lf 125351439925332)) (node (lf 24741897609229) (lf 1007699) (lf 6040387624) (lf 7453151215494289850380))) (node (node (lf 13221666949) (lf 140200686117039) (lf 3162431) (lf 6443073588)) (node (lf 1812111379) (lf 6375989323) (lf 3506559) (lf 1026926274868412480)) (node (lf 11476983971) (lf 13134604253569890156580) (lf 1035933474257109016) (lf 1144040757645885542)) (node (lf 7449468971) (lf 1040507) (lf 6443188264) (lf 8191264172823892541452))) (node (node (lf 79174032212100) (lf 5033746499) (lf 3375445) (lf 126450683084852)) (node (lf 12282159251) (lf 6107603027) (lf 9060565044) (lf 7114276936)) (node (lf 125355399856260) (lf 130857387704518) (lf 6443139096) (lf 6125057697579801018376)) (node (lf 91880723694654925561987088) (lf 3293443) (lf 819749696221659180) (lf 6493992592248802672672)))) (node (node (node (node (lf 286731) (lf 882796793409601574) (lf 286731) (lf 286731)) (lf 11363716796102272647188) (lf 3408153) (lf 1144008871808499756)) (node (lf 81605370723245044590002182) (lf 56629748359235) (lf 3457381) (lf 100061598613558)) (node (lf 6375612447) (lf 12765696388194831515674) (lf 6443188231) (lf 1144039658134208588)) (node (lf 57727649128485) (lf 17114718439) (lf 5637570600) (lf 999873891047030792))) (node (node (lf 7158066364012550996100) (lf 12752142506) (lf 3178801) (lf 105560230330420)) (node (lf 3288473609) (lf 113263322349706) (lf 3187075) (lf 105559156686912)) (node (lf 10625612834976808763408) (lf 7181475939) (lf 5637570584) (lf 125351037239386)) (node (lf 97318390292621) (lf 679987) (lf 139646433034280) (lf 7453160222693544607756))) (node (node (lf 319495) (lf 17114325175) (lf 3440961) (lf 139646433067060)) (node (lf 12013723795) (lf 7449862223) (lf 5637341195) (lf 1144019866924957760)) (node (lf 8338730055520019054755) (lf 15369535652) (lf 6040387608) (lf 6493884492663606050824)) (node (lf 11879702699) (lf 2089087) (lf 139646433181736) (lf 7010501419716539875348))) (node (node (lf 106507) (lf 15235326147) (lf 3490133) (lf 1144039658134208564)) (node (lf 18143619768329) (lf 1531287650685304852) (lf 105559559241739) (lf 1035953265466703944)) (node (lf 88859811084653856798556166) (lf 57731273498697) (lf 139646433132568) (lf 6494001586253917896712)) (node (lf 11879702701) (lf 3178761) (lf 8412580083304722071596) (lf 792721502327144480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8781650069469870669862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11437512784544503578662) (lf 3178785) (lf 1144008871808548908)) (node (lf 1433745) (lf 12027736546106338197510) (lf 3359083) (lf 1144014369366638646)) (node (lf 6375596055) (lf 69825498701855) (lf 139646433181707) (lf 125351037190228)) (node (lf 10920940888539839889416) (lf 17114718383) (lf 105557948629032) (lf 5903624713299868942348))) (node (node (lf 4630585349) (lf 104465551409306) (lf 3375413) (lf 6040387636)) (node (lf 10805715081) (lf 42336231399437) (lf 3416479) (lf 1026926274868314176)) (node (lf 105563922088080) (lf 15369789603) (lf 7113965592) (lf 1144039658134208602)) (node (lf 95119165653132) (lf 1728691) (lf 7114162216) (lf 738667311682322444))) (node (node (lf 1368199) (lf 175926223028272) (lf 3162439) (lf 126450682986548)) (node (lf 46732801155093) (lf 1958095) (lf 7113736203) (lf 125351037075528)) (node (lf 55528357437477) (lf 57731273252903) (lf 7114129432) (lf 675614717875765256)) (node (lf 11745452199) (lf 14093884496544902398014) (lf 1035953265466703912) (lf 7305703369191469744150))) (node (node (lf 1155211) (lf 1613893) (lf 3440987) (lf 864791191127326774)) (node (lf 1269787) (lf 1728711) (lf 6040420363) (lf 6040485964)) (node (lf 819750800901554310) (lf 61030076604459) (lf 139646433181720) (lf 8781397851398063046664)) (node (lf 12953460881) (lf 3178765) (lf 1026915279751938092) (lf 6494001601647080685604)))) (node (node (node (node (lf 1597573) (lf 7305793463174249873470) (lf 1597573) (lf 1597573)) (lf 12819292327) (lf 3227943) (lf 100061598367796)) (node (lf 1695879) (lf 57729259987013) (lf 3285391) (lf 100062672404534)) (node (lf 10671579287) (lf 17114587295) (lf 5637472280) (lf 126450683084884)) (node (lf 11611234467) (lf 958563) (lf 1035933474257109032) (lf 6493920523659648335884))) (node (node (lf 11074084997) (lf 11732696719620923834398) (lf 3506485) (lf 7114129460)) (node (lf 1319057) (lf 1495237412451287052) (lf 3539325) (lf 1026926274868363328)) (node (lf 11208532131) (lf 1876069) (lf 1144014369366392856) (lf 125351439925344)) (node (lf 3288719399) (lf 958517) (lf 125351037141032) (lf 7453277316283856453644))) (node (node (lf 79791760533807327459983364) (lf 106115691323553) (lf 3490121) (lf 125351037190196)) (node (lf 84022336846697872777953286) (lf 16040714439) (lf 5100699659) (lf 6443139144)) (node (lf 125905692565667) (lf 131407143526599) (lf 6443073560) (lf 7231844327605877866504)) (node (lf 16040452263) (lf 17114579134) (lf 864785690750517292) (lf 7453250302382673575962))) (node (node (lf 1155085) (lf 42336097181701) (lf 3318163) (lf 1026920777310076982)) (node (lf 1319067) (lf 14967005383) (lf 6040485899) (lf 7114227788)) (node (lf 8486322024707295297670) (lf 13355992207350703931434) (lf 1144039658134208536) (lf 7231979435594699227144)) (node (lf 3557187603) (lf 3244303) (lf 94564040409132) (lf 882795693897973796))))) (node (node (node (node (node (lf 286725) (lf 792724800862027814) (lf 286725) (lf 286725)) (lf 1466515) (lf 3227927) (lf 94564443127852)) (node (lf 139275) (lf 125357547602052) (lf 3514795) (lf 1026920777310109750)) (node (lf 2214846491) (lf 12765696389844703002698) (lf 126450682986507) (lf 125351037239372)) (node (lf 57727649128487) (lf 13503516619794991923246) (lf 105557411659816) (lf 891787499989942280))) (node (node (node (lf 1335443) (lf 999907975907491910) (lf 1335443) (lf 1335443)) (lf 1581239) (lf 3162411) (lf 105559156588596)) (node (lf 1140957193) (lf 1477220814650114056) (lf 3424627) (lf 105559156654144)) (node (lf 1318945) (lf 23623114784) (lf 94565113888792) (lf 1144039658134208596)) (node (lf 26941055082509) (lf 1007667) (lf 6443040808) (lf 8191020978444014092300))) (node (node (lf 13221798021) (lf 140200686117023) (lf 3309887) (lf 125351037075508)) (node (lf 1812127763) (lf 7449731147) (lf 4832034827) (lf 105560230592576)) (node (lf 12013854883) (lf 13134604255219358924836) (lf 105560230330392) (lf 5460866824533992112136)) (node (lf 4228243495) (lf 1007723) (lf 125351037190184) (lf 8781559983183671934988))) (node (node (lf 79174032212100) (lf 13356277955) (lf 3391829) (lf 7114326068)) (node (lf 12282224791) (lf 1728707) (lf 9329000500) (lf 139646433181768)) (node (lf 125355869642884) (lf 130857387704486) (lf 125351037141016) (lf 6493992579054663139336)) (node (lf 11215841098488869093392) (lf 3318163) (lf 864785691555921964) (lf 738678306798600224)))) (node (node (node (node (lf 548875) (lf 8191246172719034187814) (lf 548875) (lf 548875)) (lf 1387172460461588500) (lf 3522841) (lf 94564443177004)) (node (lf 1187979) (lf 12027628456416746422278) (lf 3506533) (lf 100062001266742)) (node (lf 2080595991) (lf 1826911) (lf 6443188235) (lf 1144040757645852748)) (node (lf 57727112224777) (lf 16040911055) (lf 6040223784) (lf 1071931485487693832))) (node (node (lf 1089541) (lf 12752142490) (lf 3211569) (lf 1144019866924613684)) (node (lf 3288604689) (lf 13826089098) (lf 3219847) (lf 105559559340096)) (node (lf 10625756950164884619280) (lf 7181492323) (lf 6040223768) (lf 7114326106)) (node (lf 95119232770189) (lf 111830139851395718072385586) (lf 5637767208) (lf 7453178237092054122508))) (node (node (lf 581639) (lf 17114325151) (lf 3506497) (lf 6040485940)) (node (lf 14161207443) (lf 1695947) (lf 6039994379) (lf 5637767240)) (node (lf 1351717) (lf 1892455) (lf 6443040792) (lf 630578721601978376)) (node (lf 11879702695) (lf 69826438225983) (lf 125351037239336) (lf 738671709728833556))) (node (node (lf 221195) (lf 13624729795) (lf 3539285) (lf 139646433312820)) (node (lf 18143619751945) (lf 12544308434414017740820) (lf 6040387595) (lf 125351439925320)) (node (lf 88859811120685952419553286) (lf 57731273498665) (lf 6443188248) (lf 7231871349203642138632)) (node (lf 12953460911) (lf 3227913) (lf 864785693569187884) (lf 7305793446681575456800)))) (node (node (node (node (lf 1138821) (lf 1071947978162110502) (lf 1138821) (lf 1138821)) (lf 11437512784544503578646) (lf 3211553) (lf 1026915279752134700)) (node (lf 1695889) (lf 15503777987) (lf 3391851) (lf 100062001315894)) (node (lf 6375858207) (lf 12913153249393756454942) (lf 125351037239307) (lf 7114276948)) (node (lf 1400875) (lf 1144045712428351662) (lf 105558753935400) (lf 6051198665889813790732))) (node (node (lf 1409392645) (lf 1564735) (lf 3391797) (lf 6443040820)) (node (lf 11879456905) (lf 182524098199620) (lf 3441021) (lf 1035933474257272896)) (node (lf 2617548835) (lf 15504007363) (lf 100060658843672) (lf 1144040757645852762)) (node (lf 96768634421388) (lf 15168323762) (lf 139646433067048) (lf 6494001588452941152268))) (node (node (lf 1630343) (lf 175926223028256) (lf 3227975) (lf 7114227764)) (node (lf 10182981044251920580612) (lf 13893198023) (lf 100059182333963) (lf 7114162248)) (node (lf 55528894308389) (lf 61029808136231) (lf 139646433034264) (lf 6051252706886319079432)) (node (lf 12819226795) (lf 140203773386943) (lf 125351439925288) (lf 7453277321781414592534))) (node (node (lf 1269899) (lf 42336097181763) (lf 3473755) (lf 100060658991158)) (node (lf 10404368998033136959498) (lf 1827015) (lf 6443073547) (lf 6443139148)) (node (lf 1035923583015338118) (lf 13355992209000575549514) (lf 125351037239320) (lf 7231916385199915925512)) (node (lf 864788446912544912) (lf 3195149) (lf 94565114118188) (lf 747687705076613156)))) (node (node (node (node (lf 1204359) (lf 882809987549134910) (lf 1204359) (lf 1204359)) (lf 12819292311) (lf 3260711) (lf 100062672109620)) (node (lf 1695903) (lf 40136939708425) (lf 3309935) (lf 1144014369366687798)) (node (lf 12819095707) (lf 139652943691934) (lf 6040125464) (lf 7114326100)) (node (lf 783720904639398026) (lf 958547) (lf 105560230330408) (lf 7010429357724455305228))) (node (node (lf 13221568645) (lf 96114251527134608588390430) (lf 3522869) (lf 139646433034292)) (node (lf 1450129) (lf 182524098150412) (lf 3359103) (lf 1035933474257322048)) (node (lf 11476967587) (lf 13134604255219359170628) (lf 105558217064472) (lf 1144039658134208608)) (node (lf 4228259887) (lf 8523800679) (lf 126450682986536) (lf 792710507210866700))) (node (node (lf 79791760605864921497911300) (lf 12953460897) (lf 3375437) (lf 126450683035700)) (node (lf 10256524826167014998022) (lf 16040845519) (lf 6040223755) (lf 125351037141064)) (node (lf 125905692565637) (lf 131407143526567) (lf 125351037075480) (lf 7305631303900850290696)) (node (lf 16040583343) (lf 3187075) (lf 94563637559340) (lf 7453277323980437848090))) (node (node (lf 9887652990688889487364) (lf 55531042054213) (lf 3375457) (lf 100062672257078)) (node (lf 1269909) (lf 14967005335) (lf 9328918612) (lf 139646433132620)) (node (lf 26940786663461) (lf 1957999) (lf 1144040757645852696) (lf 7305766411889671651336)) (node (lf 1499315) (lf 3260687) (lf 94564443062316) (lf 891802893152731172))))) (node (node (node (node (node (lf 548869) (lf 7305766428382346068006) (lf 548869) (lf 548869)) (lf 1387172460461703204) (lf 3277079) (lf 1026915279752036396)) (node (lf 253963) (lf 15302434948) (lf 3391845) (lf 100062672289846)) (node (lf 2214846487) (lf 12765696389844703002650) (lf 7114227723) (lf 7114326092)) (node (lf 57727112241161) (lf 13503584176538449985582) (lf 4832264232) (lf 8781541966586139164680))) (node (node (node (lf 1597587) (lf 8781650087062056714310) (lf 1597587) (lf 1597587)) (lf 1573046) (lf 3195179) (lf 1026926274868150324)) (node (lf 2214731789) (lf 1477237857281671176) (lf 3252619) (lf 1026926274868215872)) (node (lf 53330676293657) (lf 1859683) (lf 4832264216) (lf 126450951569492)) (node (lf 1351106279510458404) (lf 811091) (lf 125351037042728) (lf 666609717644263436))) (node (node (lf 73735) (lf 12819292335) (lf 3350935) (lf 126450682921012)) (node (lf 5570224147) (lf 6375989319) (lf 9328721944) (lf 1026926275271098432)) (node (lf 15235080355) (lf 15369781444) (lf 5100863512) (lf 6051162634893771505672)) (node (lf 7449468967) (lf 1007707) (lf 126450683035688) (lf 1071933684510949388))) (node (node (lf 9664798854) (lf 13624713411) (lf 3424597) (lf 1035953265466703924)) (node (lf 819742003734659206) (lf 1728659) (lf 105562445086784) (lf 125351037239368)) (node (lf 56628540153895) (lf 127008761233574) (lf 126450682986520) (lf 738665112659066888)) (node (lf 11215908654132681342992) (lf 3514795) (lf 864785692092792876) (lf 6494001599448057430048)))) (node (node (node (node (lf 286739) (lf 891803992664358950) (lf 286739) (lf 286739)) (lf 1499191) (lf 3195163) (lf 1035922479141044268)) (node (lf 1187975) (lf 98531217785703672605851654) (lf 3539301) (lf 1026920777310175286)) (node (lf 6375596059) (lf 69825498701915) (lf 125351037190155) (lf 139646433312844)) (node (lf 57727649128457) (lf 16040911023) (lf 139646432870440) (lf 5534689831825006821388))) (node (node (lf 872488965) (lf 12752076954) (lf 3244337) (lf 5100863540)) (node (lf 9731940489) (lf 13624688778) (lf 3375485) (lf 1026926274868248640)) (node (lf 12953329823) (lf 15504023779) (lf 125351036878872) (lf 139646433230938)) (node (lf 96768634470564) (lf 1859795) (lf 6040420392) (lf 7453205258689818394636))) (node (node (lf 1122439) (lf 9371810785588483047582) (lf 3522881) (lf 6443139124)) (node (lf 14161240211) (lf 1695943) (lf 6442647563) (lf 6040420424)) (node (lf 29140078338083) (lf 61029942616135) (lf 125351037042712) (lf 7010429355525432049672)) (node (lf 12819243183) (lf 14093884496544902529118) (lf 126450683084840) (lf 7010510426915794632724))) (node (node (lf 352267) (lf 14161600707) (lf 3359067) (lf 864791189114060854)) (node (lf 1261021641035644936) (lf 1531287650685190164) (lf 125353654517832) (lf 1144039658134208584)) (node (lf 88859811120685952352403462) (lf 57731273269289) (lf 125351037190168) (lf 7305658325498614562824)) (node (lf 12953460909) (lf 3260681) (lf 94563100852268) (lf 882793494874718240)))) (node (node (node (node (lf 1204357) (lf 882802290967740464) (lf 1204357) (lf 1204357)) (lf 12819292339) (lf 3244321) (lf 1026915280154820652)) (node (lf 1302667) (lf 15503843527) (lf 3457387) (lf 1026920777310224438)) (node (lf 10805829783) (lf 12913288357382577569822) (lf 4832165912) (lf 139646433181780)) (node (lf 10994466657705893576714) (lf 1958065) (lf 105559156588584) (lf 6124985642184786214924))) (node (node (lf 4630618117) (lf 69823350956087) (lf 3424565) (lf 125351037042740)) (node (lf 1187977) (lf 1495237412451287052) (lf 3473789) (lf 105560230494272)) (node (lf 2885984291) (lf 15504007331) (lf 100061598367768) (lf 139646433312858)) (node (lf 1433647) (lf 958565) (lf 6040485928) (lf 747674510937079820))) (node (node (lf 40134926082057) (lf 175926222913568) (lf 3293511) (lf 139646433132596)) (node (lf 10000416900) (lf 14966972619) (lf 126452897726504) (lf 139646433067080)) (node (lf 55528894341157) (lf 108203214782563847118798918) (lf 5637767192) (lf 6125039683181291503624)) (node (lf 16040452267) (lf 17114710238) (lf 1144039658134208552) (lf 792716004769005590))) (node (node (lf 1400971) (lf 46734412161093) (lf 3490139) (lf 100061195862070)) (node (lf 1302683) (lf 1826967) (lf 125351037075467) (lf 125351037141068)) (node (lf 1035927981061849222) (lf 13355992209000575549482) (lf 1035953265466703896) (lf 7305703361494888349704)) (node (lf 1466419) (lf 3162383) (lf 1144008871808401452) (lf 8781397866791225835556)))) (node (node (node (node (lf 1204363) (lf 891817186803892286) (lf 1204363) (lf 1204363)) (lf 12282290327) (lf 3309863) (lf 105557948629044)) (node (lf 1695919) (lf 57729259986953) (lf 3342703) (lf 100062672453686)) (node (lf 14966579355) (lf 23623114846) (lf 7113867288) (lf 139646433230932)) (node (lf 1417261) (lf 974931) (lf 1144019866924613672) (lf 7231790286609372577804))) (node (node (lf 13221601413) (lf 12953575583) (lf 3359031) (lf 5637767220)) (node (lf 1204243) (lf 1695823) (lf 3383707) (lf 105560230543424)) (node (lf 12013838499) (lf 13134604255219359170596) (lf 105559156588568) (lf 139646433312864)) (node (lf 7449485359) (lf 8523800631) (lf 7114227752) (lf 7453340366678639755276))) (node (node (lf 79791760605869320014209030) (lf 106115624206496) (lf 3457357) (lf 7114276916)) (node (lf 10256632915856673923078) (lf 1687696) (lf 125353654517812) (lf 139646433132616)) (node (lf 94569074278532) (lf 127008828350631) (lf 7114162200) (lf 720650714149552136)) (node (lf 1450033) (lf 3252619) (lf 94564040212524) (lf 7453340374375221149722))) (node (node (lf 81000834017446539126980612) (lf 55531042086981) (lf 3408225) (lf 100061195894838)) (node (lf 1269901) (lf 14966907031) (lf 125351037140999) (lf 6443188300)) (node (lf 22542605918217) (lf 69826438324327) (lf 864785690750451752) (lf 855758702970912776)) (node (lf 12282388643) (lf 3293455) (lf 1026915279751970860) (lf 1071946878650482724))))))
set_option maxRecDepth 524288 in
private def p13669 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x93a136c26d01cd082e10583a906850a06140801b050d22460fc843d040d223e23583fc911b117c15d421583f208dc10a488b875a11ec1bd4889875e0d241a3804504d20a0a443c44508b9221623f831e91070c3c184488180da01c442682e308e6119c175487f824e0c9243ec333066200aa24ec1eb093921ee1c980a090eb11ec1d64873846a0952433c45f08e9217e038806f06560dea426c2e30615115e025845710de12541fd800b02d520f603882c507ed0a3e14783f590e601721adc0330156063c150805c80b700cc14e828f10e6016a096c07d07ea04b20ccc1a103310ce61ad83b484e30ce41da426f84e209bc1da44bf84d60a0a25dc2cf01cd12e61c883d6896f0b8c18244b5894e12ce00b80608963027c16f44ab83fa08c220ac1cf02460f72200c04505050fd61fa8414870b06ec1a88384850b0a140148162827f04fc0af40138802004a254c03b00c1129612c822689470b6c050442790760d0a057c403015d06660dc8137084e0662135c26b04d20ed2250c3fd093f120c18f449b81760b7a24cc41d080e038203fc06b00fd0586025816082db012c0b643d387860f4a24bc07110cd001e02680068927015443a40dd820e0372248c10710bd122e1e1884c80bb011c02e4059808e016202dc04700b5017e023805e86f70f141bd4377878a0dda1bac3c506e90c261e38308860b0f1c1824341876e0d021a1c3b7068505a60258168833301bc0cc40f580da03d2147c04d051d01f6035807c851b01341464293809a0a4a148c04d052105be025816e82d7012c0b540e18092038206fc04901bd082e1dd820a84130eec104420d87760832177c3b905dd0bb61dc82ec85d70ee417542078776081a1e7c3c3079d0c2e1e3830a860f0f1c18342e987720ba21e8c3c307a10d161db8344867b0edc19e433f876e0cfa244c4a909491216254848887c312cc1f043f789560fda228c4ab0931113e228844e887b114421e440d88a21032241c485090511de242847688d712142354461890a118222dc48508b511ee250849688f31284248445f8942117a223c4a10915031625f80c4888b12fc249441f888e127a204c49b08f10f2625d83c887fb12e41e443e189620f221d6c4b70791043625a83c8818b128c1d6401387c2004a057c0c50092043201cc0af007201820a4c07702910abe03b883c82f7014c0bd417380a605ca14cc079055d05de029817682eb014c0ba417980a605e20cec0770339039e02a829880a301440734067809e019a032c03b00c9045e028811701cd0f8e204847b08890c5600983e3083d022e04583fd093611e418a487983ae0e5243bc3fd011521d605e82cf01410f7605e82d1014101fe1ee807e8803126c2004873881e0faa0b6c16d011521c605e886d80ee072c05042ad80f20ab224ec1f101410ac603c82b08833014c0e680a087ff084420c438981160ffc23d849d0711219e05582c110cd21ae04081b481bb011c07580dc90cf063c14f83df808e0f7a1fbc3f7011505860b0816a90c70fb4217485f81d602a40c181bb0833011c204847b083e05a4007800510bd102602383f1081221aa0b6c41902d9215e09e81b087bb0f74045441783de06c206dc0eb01b5065e0298856825701bc0cb40db808e02a4083812b01b6101420b43e388f60f8a42bc1cd10ad11c62598470905f0ffc045446589661192256c2d30141129e0288121043a039a212c4ab0849106e253841a87db129c1f6445581d604aa216c04910c5109e213842d03c90fd625683f487d30eb41e4882f09450f4e1f483d28833219c20d43e5809621b21eec3f709560fca003c419083e0f741f283eb08ae001a1fdc3fb01150f7e04583f707f60f741ef83eb08aa001e003805c90df129c22a486d827205aa435c0590006036a216c4ad085921a603c82cd01412196432808a880b129c2024867894e0fea432c3fd080e036a431c08b07f60f7c20280e088630f942184007800e0a3a201c4ab0805216e02c808b10b60faa208c49b0821043608680da88a712ac20c4061809e0182207c4ab08a50fe6045840f095a0fe2430c08b07f60f7c20280dc90bf036c02c885d880612ac1f5449587ca107a0b2c4c1096612520b0c41f01160f941ff401982c200640b2485b89560fda42cc05303b2215e09d817290ab00a40af4853807a018a428c3bd097b0f441f4c4bd07d212be25783c8909f0e2c1ec4839828a051c1da4435896610d2191c3c9064620e425843e789060f9c2268254909b0efc1e9484b824e095221fc4bf087d212618f884788ca20e6259847e886f08241e48839086d129625283ac88cf12a4233484588c611be25f846e908708b41178203033921062548436907f097c0f6c1f303da02820a4c14903ae067241ec1d30339084e1df8237042504fe09f813d0461110e116823100ee04f40ea819c85f70bfc17d80d0847701e416a826d0561079e0de81e7047610ac2558442880f126c203483b8792122441cc4a90969050609f8141076920de187832280cb013c05a8064855701e413382aa906b0b3c02a82650531018e02780b700c50aae16682aa90670f2412984b109661122418c3c908de20be25f84ae86f30f1c1548378890f12cc2434429878e069e0d383c90852128425b482d878e0aa4185417b86c205ea415c4bf097905ee0a181d302f5) (q (ReplayFast.packedGroup 6 0x16da44ac30d07b52146428837f065a22524cec20702a217024cdc30d12e524de171827701862264154846508fa2212462c1cb04bd11c61878471118920fe07b80fb107d0e6e17182a9018709dc49b403588be11a2009c3bb079210f421b8207029e068c1cd80c3002600d24ccc2730695265e13b8898932b20c44c642d78c7e193432a82d70c9d264e32c899184ee250a4c7c30d063d2636171830693170b8c416498592fa1bf438b89850e510e8e23283e1078e0e8c1e2898105d126261e383c50e59261e4be86f50e221c744c2c2a90735110e0ea8443069108161fe82a90409259e1e28966914f0b8c4534983874a081a4c0c70304ee1b8a4bfc5c3125218324bec3c7078a1c520eac3b1066607524bdc203045511f6336830f0cbd0b5e154847c855b0ab416b82d907ad11f618f847d061125e603a8077045d081623082b48407080c102802a92eb08bc03b8974886f0eec21b4977878e0f1435f49758482210c11781d707b1256e0fe824b12b6088a4b9c24107b525c61e286950d0625be257846f105925b6154837a92d7080c19983b492d304c412f492982a2081a45dc34712520d2a1bdc3c5095e11bc1d6847b061e220c46280f3074e0e7c1bd83d3032a22ea4b3c3c3078e1cda4b2c1fd049608b24b1c1fd049608aa4b0c1511265250e1e389429123055c448495f861e242a4aec05701e1256e157822a83ab08c411681d5033925660ab858092af0eec448495583fa0ed24a8c8411265194e32686570c9e2544329495387760f824a8c30f02c9253e0fe8232917708d41174165925e05944a3457f82ae05542bf470d90760cf2344c68911761c3236ac27f04fa1b524a6c0d305d5246e1e183b91235252e171894984fe2292261c4c3128f0dfc1de83ce928b09dc4a1c2e31149250616682ac926f24dc23482e8927f055c490493d87620d8a49dc8b105dd243642084671219160e0aa858287830f1447d40c583f20f040624939824e2182494c3b1088522961dc88a48c5b24a4316481190220d0a49bc45f056924d60ab893383f2081a47dc27f07720ff408688fb08c2121415d81a311ed23ae47583c892630eb423d892f865a0dfc1ba492d817a07d2448c891079124ae0ab88f692530dfc314492786fe222a492c43b087a11ac1e483a305d9248e12583da921b2434176424983fa09241154921878a0cac41d833e91a30f1419588d081ab035412b447188e22212484c0d30411222e1df823707a10e6e445839b073a0dec185c8cf0615222e257888b08de242248fc3ab05d524761978362911f223c176491b90620b8c46249198056081448bc2e70769211617188451099245617188c5108b2114174491385ce038c18040d185ce034223ec46f08f9244600d8162917707e445d490f88da10f445b488b878a222a457c2ef115e083247dc3c511f524361d5820891f70cac445412d87860f1433640a7814e04b246fc2d90561235646f88d4919309e446444a9809612a201ac0c3006903d608780f4828b051447d490b846e122a484c3a70615241e114825e920b0f0c1d6490387860f1c2894901827605ca47fc1cd02f123f6012801702c523ee10c817691f304ec0bb43ff87620d9a147c10701d60ffa12ec25d11e1001e147800685bb0b7409183d5063923de13f83f491eb04d40e281688c2b185413f860491e70cdc01542af82860aba478c0b9026523be090824e91af0d5446b489985c60ba2430c8990649113608380ad10c10356241844c806b00d406a48ed84221242475c43d041923a605581830376239e1fb886107d6000c02c48e582720582471c43906890f960e083e490530cbc1a4412982520582413c8e30ee10ffe0e283fe904b10d4103481382ae0d12147c011000a0a3a130c0d305dd016e130805a902310e41034499893205ba406c825102220341a78812904b20a44128351104d20a61a9835510511446288847c893f127c1e748e382fa1de224fc49f0985238602a805307160da204dc09b011e0b7a3b2c1850ec91d663ab81850eb1237e0c3818f0fcd2376120825e91b70044149485d865e0d9a06fc85d01bd001e003816a91b307f411648d7838e05aa16dc2db01cd23563f581830fd1234e41c817281eb0c0c07a40e182220382468c3ad08f60dd2467c47b08e923361c583d6841709f410582ed074e0eac1a184390411082e234846d088e10f4105433d86560cf2465c32f068d23261b58329067a0ad4230848c918f0eb422f82bc918b0c3c18248c3846e0952460c10d117f210410348bd87c20e8c17548bb87820cb41f4402182a60d1200ac073002a01dc0108163036522e60398077036110e62238438916f07e41044389858a0e2245ac32b067d22ce17182ea91630824457c43d08d9035e039801f002a01d406b8102915b01cc03b81b291570eb4223833c91530cbc1da487590ea0dda20bc07300ee105a453c30f060d229644782e89147074c0a181749143073444e485187860dfc428489f88e211fc190489d827605d2254c1c5022a0fea059c0b309510fd6195834285230fd4148489b8082035a44cc48307f90e1e1b98386912f01dc0ea80a090c3012443042d5808a00aa136c2d504d922561bb8893846a0654115444b9082112a288c82b079d1416194833e89c30d1c13982e889a31444282888109a2034c270428783aa) (ReplayFast.packedGroup 6 0xff423084af0552068c15a82b900da09ec13a83c50c0e13fc34781f9002511de1dd84d0874318dc2f9867b0776169a102c14903aa081423b84c30b62197c29c83a1074a1c0c13c861102ae204229cc3b703aa14e22d8c1d50d7e130e1db83c70986195429cc10d108224e4292c525126a14e2261c3b70c5617b4448867288ef0edc2d883c70dc508161db814901da07541e2820508ee170c26182790c9a043449c848507ea055c29145c3878a0edc312810d108212142e1848184f20fd40ab85e688ef03b40a48205078a0edc0ea810d108218cc33c89350be108161e283b703aa120423b84c304f20812261c3c5076e043442084c307c211240938323061a21cc1ed4477878a0edc0ea810d108211dc15488d106fa0f5c18684a0890307543518481078a0edc1fe810d08c221042e182790bcb0aa415a45c38bca24d433744818c4209e415488c9056a18a422f88cd0902263a0a4c1d50291169e0868841126605442d344d18d0a17fc268810c8b6319f42fa88910c7511de2f78675126a18ba105c6d512850526076820b08ee16c4398856f078a052223bc3c708ee170c307839b029215e2307c6370a9e0e0433d45c38c8a13862ae83810d0911de35786a707361b1a105c4e10b6211dc32f86e30ae218440698157041511de1dc83c50b860524296852302ae11da2e1c6410ab2148434045b18c4a14fc4bb86710a43034c4d044e1878e0b8c4a482e3078e0ee41fe810d08d6210426188b3114a034c13e862e88b7123422d82a689a316c44208960898715742948521126a14d2244c3b71241068e2378445034511de41d88f688e3223423a444381a622ba200c1db11a50e060fc831282bf034c49d413f878a0ff2076c0ed02be0e0409f415f82be03b21cec09d05bd0e0e1be830d07ad05261dc893882530b941da40ed825203b4321812901da05221bdc127064504a609480ed02cb059431a89930c9d05964b381650187030c32a8657055226941ce8470818724dc061863a82cb193431283b9127214b2094c0ed025218d4321864f0cb209dc33282a908022112094c1290293192c320830f0c9218fc09f814901e6191c22188a6825304a40b289370caa0aa40a4865282cb18f431d830f055205940a486388253193431982770a5a18cc2c68057044a186c0a488890cba25ac0b3836f02ee202c429877081870aa41dc82e306f6030c31e40ed82520e0c076424787761c542b880d31179069613b814f90922262076c1a5048e03b40a7840181e604fa0a7c9670776053c394871505130f841878884829f259c1dd8289029d0a96239846711310a26257846f114e2644378414f92ce0eec4c0810d121a034c2b840ed92ce10041dd8967025206941e4843d095e11bc4158225048e03cc07c80f7029222240768289105a053c1d5899d0c150a264cf860281db0eec1f0847f095e11bc4c5831f061a0eec1f0847f079210f4112805106020a2415280ed06490a9633c85f112c2168a076c3bb07c211641e4843d021a09dc15288a5121a03b41d5851d1252148a0d2c129048e06941c1c975070309044b98319013601d441f41a5844a069409f80f30701069609f80f30292259c11283bb07fa11dc1e4843d07c213041c181a507760ff423b83e109820b8c0a7868887071bf40a786f28703259c1dd870f0e061bec34388a705c607e41df84730912119c19384e08627034c45888b285b724e42b041a58bf61a0449981510b5d068e154882d06120e9c186837506fa0f5a094c12902bf0754113414f86f60c3c45382a9128e1be2094c1290293232c4148045111225ac0af4129834a091c0a4896707760f841e483fd095e10042208449098210f423b844501e604a40a786c1127215ca0a7c3bb12ce0ff423b814f05c6262c344414f8776259c1fe8461079210f437e86930c162614154893303460ae2094c3bb05b6130c1d886bd0252178c493860e82530eec42884d10d3207e4499888b1216084c4618151029e0e0c1c083130251130e1a48347008a215414142db86f6229c18782a90d52242c33f41a5834a091a0fac21b045506960d281fd0292222445441a592ce100407981a50e521c3c37889450e6d06961dd83fd08ee0f8426081f5114e1c0c35f86110d36260411b8957118e069441941f58e2a1adc4af8690829307d40fe888912aa0cc40a482db04560b7410e8300850f08c4143822c888711dc2614247848e07541dd898907920ff4200843d08c203cc2e184430d0607e4103814d069609cc34f894312fd1a7e3028711130e0aa40d182ba8d071a344b882e30d29110e37a868308861bfa2e1c3bb13120f2421e871d0d3e1cb4221c933128605344cc41d583fa092c4ad896312460f640a482fd076904fe0ea88bb0692011409f4247848e110c39f83c50801110e12383c3080307541dd8443069207dc0a688c0848f262407983bb079204341fe84af087a119c23b84450dd21004123860d0b8615b40a8855b81a60832123c2e3105a0bac069855a83eb07f41cc80bd03ea091c0e5822a88031c4437a871f105a0aa41d3892f06ea1c6c1be832f06c6232c414829508011ba61dd8989021a119c38e872d0e0e265c37443cf87c213041e74975848225d245ec31f08fe119445e49a58c7e25b432b49a381a622ca4d0c1f9086d1af642886bc933f1a2c0fc820702a2))) (q (ReplayFast.packedGroup 6 0x684095452186320282288c2f307691156054845489ff157406986448037006c073438783860e1a08ec231023a08aa21bc43709fe1d2c0c2874889ff061c0c787b4886f1ef421b874c89a323543ac875e895706040c387688917122c3f081870ea9122e0c681810ead105620a84d10956122a270c5850afe1662268c415031606340c0876a81ab049c06a8320898702d4033403d816a00f403040778946089c03b89788957061c0c7818d0fe5035e1a9878680ef096406b407580ee01d4125894e894701dc03a84aa89171d943b14481920e06c223bc487075320941d4834088bb0d0422dc3a9040d0de619488aa86330c6425c430b83da0aa41bc83a7061507b615481ec87a70f5c1cc417982f223fc1cc431b87a600aa091c31b07b5047e08f8122882b10544138766882b10540c1817f0ff110563fa81891009078e20e818903c50f5e1eb841507b1112e1dc83bb0a5510de0c187b6883b00c420e405f831e017a002c183000910a641c817483c7218c0f1441d831201621fec18706a6001a1fac1c507ed058605b80668023050c0e98172801b0034008816082f3076c0bc4335866a0a541b343ef83de097a03cc04500f10a3603b81d30141098e160826305190bae11a8894818f031c06082ea862b07bc1cc4135826a0c5447a438980e20e221c8c04910c9001620e83ef00b200140b54245872221ea121c245048602821f4c04302050f4e100891686c70a5c1c68362854b0a941a543338666056c1a442678452040a03cc07904cd048e091822c873b02441ce434586560d141cc411b8236032402843c1808a0d1a133c26700550e8e2dc81670e350e7e0f781b4872b07640ba438b83ba0e5210ac3bf04290cae1958398840307fc1004345812602541ca432b85a60b7a100c20100550c8e16882de8627012c47442a585060cc41a442898c5a18aa13dc2e704020ed2072c0e50601027604a809d026509d604081b0848f09f4123420586560dd20fbc3c3078a1ca20f6c375119e0c220b2c3c512dd03b61da833511e5030e1c588cd082a0e62010c39303da25a40504013802603b401087190042004c07687050e562644373402180260084383871d1312252c3964021802603b4010860d0bfa18544a1860480430edc1e283ad088e030c0b280210c86055c1fa827d0da1059632c892b0dfd030e37a864f02ae0fd413c86da80430f141fe401381da030c1128021002619a4350857903f21cc418987228027008407680c3044a004c1e2816503ee0f141dd820512da0a9437b42058d2e15bc290871283ef0eec08684670e6615ec4d1872482cb19ac32d830f04e9008606182250026259c0b2802103ee0edc112810d1082119c144820513461492102c691126a18220fbc32b076e12bc086846f08ce0814187896d04f60b8c4d188a701e607dc29a42059082081419181570bc6148c1a1c1f912110c8e42088bf041a07e40698536840b180c102868a804305940098967076e030c11280210cbe11f4272861d077e0f4c11a8655095e11bc45380f3064608bc4218125118900860b2801312ce0edc1d6844700420d0a0fbc3e109820efc24583e9046a07da010c30f00410d0e2ef864d0686054c2c6434386560d0c13e863282cb004c4b380c3044a0d141db810d1082119c1cf83a303f222fc0ab8164874714ec4d18692873f184c2b9871702ae156a1a2c6610cae250c13e863c85b705544ac42898d3624d4308420582ae2542010c2050bba162c295863f0c6209e41b8805708b600820b2c5830bc1030e00980ed12ce030c0b2828905b60c3c1a283a30cd2185c1dd83e1095e1304237890b0d4207f41cf81950baa05440f08428874725b41dc83bb0ca10d1618786450746157216dc70b0e821bbc1cd87248513196c105c3bb0415059636386c90d5e1aec4b683bb0c4d030e009896702ca030c1db828881870edc0098967075a111c16d80c30cda1864378827910260dc42ec40c3802605941db8967075a111c16d80c30bee0e6c30540c382ca004c1db8967075a111c16d82a90782030c36f815704f20fd216dc64b0e1e18040ab83f50dae09f437e41f783ee08b20b2c3b70026259c21b81651272148a0b2c01312ce112c1db83ad088e059432f81570dc609e41a283710b9105960098967086e112c1db8967075a111c16d88f702ae0592225c7030bf6190436783b7127e0dc42d74437876e189435586bf0bd2055c1d686a5088e23dc24043fd855223ea1cfc30f045608c411a80f307a60e7c18343a387760dea1d0c0d3021a10dc233891e863f034c47542d78a220c8215ac32b06ed06960aa81a4848f0f14386420b8ade1cc41e28938834b24cc21c88b48347212c225820882930154251401383aa03b40098975048225cc07983d9061a0df40d182b5077605244be84a08293082c12381a502921b54376420b8e121c0c10586fa856b18ec32f8649034a19520d1c3c5034609d41dd84a0854b138438042758ca2191431b81a50cb5068e1db83c5040a09d416b827b04f2068c30188910d15068e15481a308ba0ad213dc3b70cfe22442fc4275876e1b6436682a911a108161db831f074611fa0a4c2a51319004e07681d5040a004c33486170d4205241e3873082930eec0868841126605442ea4013840a052407681d5078a0e8432886b308ee1c4c1dd83c51272) (q (ReplayFast.packedGroup 6 0x1e540cc85b106e610bc3d183ed05560d6c3cf4025803e016c3d381610e8a063c0db80530156005c09d802500f21e7c1ad83f108620794030c19f0025009609d801f02c21d140c7805b03a61e640ed87a9036e027c04c8053002e1e8c1b9802506b61e7c022802b04ca1e8414f85a880b7014c1ce88690f46018402d87a080c3014c1ce82cf00c1016e029839d00b61e94168806180ee028202dc0530f4e007c0b08745073a01dc05082d30f520d3c0df805b092d01760cf82ae803f1e6c00f87a680b71264089878e804f169c3c9401f82c21d1403b801f069a034402d8797019222840718795006201843d0834f053e1ea402e82d907d6009c3d14061839a032a02dc01f00ee0e741a883530f521e840e88148803f05843a2801f00a61e5c0c384d7003e0154029839706d1007e03b81610e8a005c1ce801f030e06343cb87950832065c09d82bf04320184135879f059e1e8402d80bf04ba1e4a00fc01f0f5201dc0b0839d01ce03343cb836901ea21b405087990152073c03783e50f3a106c17a853909521e92066c0e700ee05843a2839d08320afc14b87a1059a0b440e187a30f4a03340cb879500c20412066c1610e8a01c414f80cd00c20f7a073c07701ce1e5c06481cd11421e540718145020b05843a2829f00620afc14840e7803e1ea40b08745073a071c07a886d0f3202a41f2845307d6039c3d082c9000d039e0b0874502de05843a2805d0066039a07ac1c700ee05843a2839d013e0afc071800709261e82003c29f000d038e0b080a8803f01dc1ce801e81a305843a28187031a1e5c4508794819b044c08a822081970bcc21440c9873a02f420c40bf81d6160a054c74500c302a43c980ab0f360e7412e4027881e098a012c39d00a60a343cc83f108620fac228804700ee028420c81db03b21e6c3d4879d0156063c162883d03c608e41c3401f817a178200ec7930e8a007400f85d8803b01dc1ce801d03a20f7200fc053003e1e5a00ec7930e8a1e6c00e82bf073a028400f879705ba009411e82bf073a0c72012c745003a03ac0a1401f91da0b743ce401d83b607743cb88ed0f39005e00b80f90f2100362ad8457001a0a4a00bc01f003a00940798027002e080c0684025834202fc01380c90f2201b40828525004a1ea40e881db0f361e5c055804b00c21e8417f87a511be1e8c07a82c307f1018608280250f52076c3cb80cb03ae1e6409c81a1002e024c0e8879b00c2156c0b54061830601843a240cb820a00943d481db0f2e012c064879103a21e6c0558525013e01b40d08027083617bc1fd4025820a00943cd80c9039e072c0658232804b0334065802505621e5c17c87a1076a038c0bb42f985621e5c05582f90e8a0bec0648791019603340d08025043e179c0bb42fb831e1e9a17cc105012612ca158c38501560bdc3d282cb0a4a012c064879100da06841fd886f105e125417c87a106aa236c46b410f81761e4a082c10f0f46041401382b0821f0c0c3d482c5003e00741ce81050142028c2f18797009603243c8806d0196068405f83170f420bec08787a486070c0c08285e90f3a0334065802707160ce43d085ed062f007c00e839d020a028405185e30f2e03243c881a1017e0b04291804b00da043e0878877082203d2181c01f003a0e7408280a1014617a43ce85e30f2e012c064879100da068401383cb07aa1e9408782b10f460b0c181887708120c5a027c04f0f4d041608280950bd21e742f18797019212b42038791059a1e8c16887a506060b3c3d483690f2e0b3c3d083550b8d101e20384b50e8904162f4879d0be2087408245f1928203243c8806d03420afc2f18797009621dc20880bf0f4603d429145ef858217b615887a2809f0e740c281870f36013c3a244ad803a007c1ce80a3095917a60648235019608b22f1c21f0bc50ed61af83b48bcf179c3d482c9069a01b43d3829f020a0f7a2f1c02502e506862f181b7004a05cc2f185e90f5207240d045e9803e06dc00e85e3004e005c012820305ce05d42f3c35d0769178e3cb801d0383071c3d4839d05a6070224cc115020a08743ce423d87961e4c083820f011a1e6c1ce80eb04361e7424c823d0f4d17860e884ac8a230bd43d04407830e1e9a1f1c40701b907a617c878e815702ac0b0874483c706fc0f441a184361e720cec795031a1e9a0a3c2f90f4105160ba81450f42051c28841438e8a1e7412881bd015224043ca81e3033e06843cc814303390046008806f0f3108f60548251031e0f8c11e45d9872e1e6a11dc05500ee028444b81d9039e1e643cb823b0f35170e0dc8421817a1e6a0e1c07709321e740e184210f3112660de81c90931070e0dc81c309331e6c3d480bd05a61062216c0110f3105be15080e781ce09943cf404982220124108849907f610b420d800f02dd1266004800b093108863c782210f3916c60dc81a103c9169e07580510f1d04ae0dc812a85ab003c0b5404f809e02d405041c1837607043cd88710f3109ae13582d48b07087c3c7455b86a61e9a08cc11911e114ee48087948843086c008441f80de23921c2c1850f4d08ee1a8818507ca108420f838506e608ec3d14385870a14e616482cb0f420bd43d2453580de01b43cc82290f21045e3c782ff0f4904160828793022e14960648791021e148e17b87a4820b041408d87908257) (ReplayFast.packedGroup 6 0x934091413784ea0caa095c433087e084a03bc077007504a61c6829706d104661e183c50e85045e10c833482270024429834a8223073421440ed855224c206dc2db0b1903361d7835f0601031617280ec81370edc4554033806609044bc8017813607cc00b409b848225e44b480178632005a019c09b0d461b6c01980c500be1522062c0cb07c1026e06280cb0136007406d8546818b18dc37082e30dc21b4c2778033019600ec37586ed02ca0cb425780f3018a259433d409b8c5e18cc0668020811f026c04740ed813603b200bc09b002d043e04d8520820b026c43e40f581362462075c09b07ad039e04d83d281c7026c4bd40e18136080206fc09b0939037604d83dc8143026c050402b813600aa06dc553019a152a068c27f0a8d0336154827f05c62264234846308f611bc10283830609032e1e383c50dc503261f383248187096c08c40bf8552008205cc48b0fca1d7c0bf87e8815f0f1c08640ab87620ecc1b38401127901460288209074a0eac44740a982f2059c3b84093812612c200bc01704860f6204fc1fd097d026603580710f59023e094831a81130ec41b24079908e20da02fc47f0892049c42582eb064101761e684a080b70ee41dd862280b31ad41bf86b6807700ec427405583de06ba028c3b9124900ee47080c2804319543328649004218ac32f82e30c7609dc174846508fe00ec19240218042199423e899b0043004c27284e3004219b43328051044a0efc30e4021804209041f7402186320964097802107b1014e48e885d1052076c4804051862a0df424f404f824e0c82024c171029500ee093853280670edc1dc86dc8063108c0c9402782aa00961dd83ad0792111c21e845b067d007e1dd831e803b0eec1d040178486048c12240118c5e09fc318400f90f20e2c115400d861e0b5a005c30f113e0c1a002c155000a0832004c03b00c5001e00388150ffe05fc3c6400789561dcc0c687f6800b10e41a04003878e0ee44ca40018006083c00587970002001c2e1842c800700343c781610e8a00143c980eb0002001c05180090f3606e40de80030f321e743d087a7053e017c11483eb015e1e42005c0070002023c0e040058176001a001c001037a1e740dc8799037e1ea40dd8797043605ea000c007001e02ec0008161000a1e8c3c9801d0f4200343c78745002e1e5c00183eb0806114c136834d05aa0372002c00d0f1e058416282c30021000e3c980170f2e00343c781610e8a03ac00480070f36007c000801d0f42028c02c800b00061e7c41a834d07c6001200bc01f000e024c29d800d0f1e05843a280eb00121e6c00380a3083a0fac2128025002e1e62012c3f1086200243cd8007014601740f2401f8002083c00f8797001a1e3c00381610e8a02ec05e879309221e6a00fc20f011200343c78007014605843a2801f0f2a02ec05e87930f3603ac06f841c803f001c049801d0f4204ec0ba83610a721ea200ec00d0f1e001c0b082c9058e02ec008c7a9003a1e92007c1610e8a002417d879a8003000400787970022086c0b0874510b20672008c00f0f2e0004006878f02c21d1400880eb0f26086c2524011803e004200bc13702550046000800f0f2e14d4006878f000e028c0b08745008e216c001803107221e541078016801f00343c7800702c21d1400780eb021d003e000800d0f1e001c29a8011001d007e003800d0f1e0046083810e801f003c3cd800d0f1e05841898744801f003c0008535001a1e3c00380b90f26041c05181610e8a011c473400f800e0254049808d009d0006000879b001302f40034001801205843a280010312060c013879502761e5a000c007014605843a28047001a1e3c3ce811100020fec20d840500221e5c1088049001e0382008c00902c21d1400880310f2a005e09d8007012605ca008c009001a1e3c3ce811102c21d1402380070146000400b839d003e216a005c1610e8a00cc012400180121e74006878f000e024c037800100161e640088795027a009c01283eb08a601244808796809308440b44027800e024c0b08745030605cc3cb4025800e028c0b08745002e0e7402c801f8176009a008c009001a1e3c3ce81610e8a0624008879704221352008c01100131e740038421003e0024107800d0f1e001c0b0874501761e4c12880da803f00343c78111000e028c0b08745008e0fdc209800d0f1e044400381610e8a02ec05e87930f36094422a400d800e02f40a3879b003e1e5c29181bb02c21d140c18007058e0034085810e801b001c051800c803f005c1ce821f00a1001e02980070f42015400f80250f2e06ec0b08745030602ac023839d059e01243d380770142075c3cc806f00b60fec20f83ed069a0d6c41a879e80b7012400387a100aa0b3c1ce80770142077402d40498f4e01243d180710f52001c3d082cf00a6007c0128797037605843a281830156011c1ce835104761e7402d8389107a05b411b842b03c5016e3ce8111022a045a024c0070f4209b41a68025000e1e8400f87a900b61e740298797037602ac02481e880b7001c3d082cf073a08ec3d34053800e1e8402a839d0a721ea402987a505861e8c434838f04d9014e288800780a605843a2801f015600943cb81bb0306156c00387a680a70b1c19187a4804b016c0e9879903b61ea400f80ab02c21d143d3818f004a)))) (q (q (ReplayFast.packedGroup 6 0x134a042c07100d603a417b87aa810702044a080fd0131020607f8083079602040cf8085010e01a4036807100de076415681010fb61f640d587dd021e093409d87de810703fc0368071012a020c04f84f709ea13cc441847508f6217c27c409f8166027a041c08300da01c403789410fb606b415240b380da01c403580b30a1a003c426827f08e102ce1db807100d602cc27d827f0576117c48240b380da01c4035888308ea117c23d82bb10be09fc283409f80da14542878501061e000a04ac90300da01c42898509077220c44264035812a00d404f807100da02cc1848883061a25cc28440b380e201ac23a845f057213c204fc09f09b601c4036884504ee136204fc07100da21342398467108a268c2648277098900d626e84cd09f613b406984f300e201ac01a40958a1a06bc05984cf01a6220201ac27705de00d415b40678632019a03ac8570369019e06f81b480c701d44b1803b114607f4125892305ee088a030c06100c61d1c0c387b080c7063404f404b80960fd200dc06700c6025400d418191fa226a0bec1e502fa1f9c0c587e882fb06040be87ea83cb1f8c3f081850fc905b60b6876a83b307ac1c9839882d309f42214117887a116a028c0d300a100160aa820d000a05a421d40e782fe05da070c55301c200cc2aa854d0a96045c48d854881c3004c0ec837d098e039c19983150aaa0dfc2a8882911960cbc48e815d044e099407080c483b315340ec80330aaa07442a480d10a96045c48a41d983ca076446582730aaa15342a58117122a15220f2c4c7007607662258551065a032c2578445022e0dd20bfc155019d04fe24381550751033e067813f00be146c17482770a3104fe28f851b077211ac09f40cf8a360b8c28e407983b205fa011c32f0666033c07a80c503fa008a02fc51703ca164c2d2812700be16ac2d185a50b0e01e42d0405f83ca164c2c3805f0b41079611285910a2e16842c383810b45074631b854f0196007436e41b7835206dc1cc41bf862a0b4c24d81e507dd05ae1b8816a835f003c01086430cb20e6c31a41a584f20dc40aa88e302c904de0f78136832f06fc3e3417f8fe21fbc14e875e82f307f40cb41778a560084294852d0736149a0a3c30f029d045e2a585530552151a067c3c10691027e0c0874880c31ecc3db817f0e99014e11f825e801f193c0308605013e1c641dd805309fa07f4007871b035e0ccc06782350456088c04782f70e3a065419383db0e3e0dfc0a340cf813e1c64007871b0ac616e406786db0226015c1b7877e819f003c38d83bb00a6092c38f83c3077a1c741bf84bc801f0184302805303fa027c38c84fd1152232c4148269029a003c01581a9019e08c2059c22500a5027e2dc81550db60dc4244871c80a716e403086050d1a089c029871b0746027c38c836d0c9e05540f780b302f21fd204fc0610c0a1a342dc805307461c6c2b186db06de015c19981770ee200e6004803880a71c7432786db013e1c64465882900a601140f4409f8d1a16e41b881a4801f003c2dc80610c0a13f404f81170e320dc436d4117865e056c13d808f022e00aa04fc00f00c2181438e84890e32232c0ae809e801f02cc11381d103fa0e64169800e83a3193c1dd871b00c218141cc831906fa0b7c38e80b1065a07440d840b380c2181405981e504bd02ce112871b0b721a3447c83a30ac602cc36d836f00ae1dc2012c505091e10f410383a5004904ae0fc812b116d07a6132828281e3102c07841e78f9a1d440bf87d080a30ee402841e584820c54169838a82d311ac0b441e387760432098c6290a62049c33140ab82620282011c023015603120d1c1f9046e068a02fc0d300be069e21a846504120eac4a6418f9126069a015c15d02b600aa0c1c1e303061e140c2876e8307063c0c1880e83c720643bb81871005052e0a584e10c4e05442f541dd824e20da0ecc1d905360a843ae405584fe23dc0a6831500aa0e7c1be819500f60ad444382bc83b70eec47541d98fda0a7c3ad40b5813a126a01cc039016a019a075c39701d501260cd804883af228c1ca822a83a70c3c42488b283a306540a341cf87720eec31841cd87860f1c39941cb8c4e049c297408f868e0d24022808e82af0b8c005407980f2268a00fc157003d070e0aa8488813722941d3809a81b7036c16d81530bbd070613e863e82970cec0a54029805224420dfc7b706aa1f020dec81f06aa202209ec55d0aca09dc2a740d1827a0342024c337009103b61e280ec83730f0c4a9404983fe01220dbc2d310f102d605a81b4835f228c0fa41a18f9e1d3c0bf87ca832f065c1114141828209c20cec0bd05bd06661db8426832f0b9c17e84a707b5032609380c883270edc1bc412182360a1c090822c823b08ac08e824e8287050c0c9877b053e206a0c9c2a105361df2068c54901a2153a0c4c82310420a7c3c0417b86a20d3c403417587860f3a0b9c5b9061e16da055c295015505c60c18816818b245c062802a81af035c3b7834f0ee5035e1a880d682df0a74407416d90020a74401416b876e091a0b4c3a705d9059e45680df10d602820b2c1551265052e2bf84e102a6176a0a4c081014102660368098828f0f1443a4135809604d20a2c29f07f9038e4bc80e28287207c3bf829d103904f613e82790aad04ee12881e68273037c0d4811c8247) (q (ReplayFast.packedGroup 6 0xb201bc013008e005201ac7d70fa61f54160814480531de43ba829b0eed006600880190052060a016c1ad02c60104016403386d60042014c29b053e1db40c28774803300cc3bc87710376060c3c182d10646126c05880070146134421b8037009a105400c8029033e0a643c482c1056601fc08382f70ea500ce0c18011082a0a7c14e8007006605c40254033808a0a12017c277002100b613381b0803f001c00c401d84320ffa000c001005a0044017801d000e007c38980350066196a00fc02d000e0a040178011007609e403483c3007a006406d87fb06e216dc2c6801f0b0100f60168007002209e40f7803d0092013c246846109060af4192807b024a0e7c24081810205013e008802d04f2015419e83710b6d0126008802d04f200bc010806b0b9100f6017802d003a004434a81af001e00ce0fc80d304ee24ea017c033005e033a019c01d0a6d00be003802d002205dc0d2856e805b1bcc00387010c8200442ac80330b5d007611280018002189400885970a7e0164019803c80030004016800100421634008816b0c990006027805b009200740008696803b0074008804f07860dc4013401d805e013c1e1801d0b6d016e19d804f0092000401a404f800e01a401d802f009e0f141dd89390e55013e034803b000e1cc2017c5710ab2013c034803b005d013e1e285610776043424280490a6e00040bf88f6809307e411b8049009e15840dc84410892130410a821304a6095448581bb062201c406380c1121d013e11b81a31096034c2248435000e01b43894049846e142c007856d0686034c2198435025620ac224888b1216094c12a81c702160b2c05680828003012400080070415000630680010e55012600385c5009207340fe815103c20eec0c788328093067c0ea40438786066408b8002807f09f4008403d800e1aea01ac0070d2d00ce0aa8168805f001c2b7402d800e196a008c011001e06bc065802c8023001c01980cb002218f436f802d803a0382008c011005e1b64187822500b2073c065802c805f001c0e88011019600bc11286a5006a0382017c02f01c2034c0e9402f839e18cc01780cb061e00b61f0802c805f0044112861e805b11fc02780e0802300b4070805f076e004401780d30cee1b640b28841015d00be02f81550196076a008c1af005e18f431886330c5e004405f8914806b049c1db8860805f001c019402d800e074200bc017005a089a00bc503002d00b6125892307b2213c186872306fa1c84196896501e61c4c0f686f6805705544c180268047035c01a400780260006017800103fa089a000c001023e011c168831c80030ccc01184a303fa023c198832f000200ac25d891280030ccc01181fd0946023c19781d706620c9c1d78047005e067c1a5827300c607c40f5803d054a00b401f8043036601240ca83b909760394180813301be036410e805b00ca02e4030807d05a6001c0008067024e0a22000c0e10002046402e857c80fb04240d780a700cf034c13081e708da10340778187031a1f22032c0cf00ce01f41cb806480fb01440d7406784c222642c6406588d2119423d847f10fe166c2cf859d101a0f341bb405b83be259c032805f019e0b4c0c4805b0b9e03242cd4065877202e40d082d3000e016c09880d31066150a031c34b065e0cc40da84bb007e244c0824023805e011c011882906920ebc1d88331097604841804023808e018c45c8023008e0d12031c15d066600bc0f581a9023a0ecc1d8834700c6099418088ef023608ba031c11d076203d40718097049d00061b7800100b5011e0178063044d00be20b8023037d00061cb892d033a20340cb8035033e0afc08a8047005e029403e83f300ce00040e4881480b705ec0de4049809207f4251805900c6003c07c83331112255419881d7068a00ac0ef84c3010a0192024c04903fa08c446c8965068a06dc0d580c306960fa402d408581f602e41cb8127000e15a42b5837f0acd0196007851b0b8205cc06a405b836e0a92024c04902ba20a2024c1fd00920cbc25180c480b3016404280650d69016635c800f00b20c3c3584059810a1ad435c805900b60ef40ba40858d6e165400986a309ce008c35983710386188a032c34d00c6004c0df8226807b019401e834a8097202c0b787708093056c02440018002012a041c00101150206000813480e30004226406780020fda008c01104f2070201dc01306760e74038808d007602c403380bb017a024c46e8227113a092c0fe802902f20502038c2df064612e2036c1650b6d01ae02b8371054e04fc22c40698dca01c4330806b00d2089434e81f9119609cc036871680e31c5c113820f00e101ae399806b0e2d01a633080810e6601a438b40818b9615cc02b873506de044c38b8071041e02a2038c72f0ae6172c34e82250d82198409380d300de102c4ae406f81a6069a036c15f0ae501ae33080698b961b9413e8371000a034c2b940358ee21e141aa878c80070edc1e44001806a004c4a0808100d6020c000806d00e201bc3dc809904521efc0438069013a1ebc04a809f0f86021426680030995027e038806b079a0b4c3e24069810201ac038809900de1ee411487bf01ee01a418e87c301be025407d87bb0f5e0944274830f09d5021e04c806d00e201ac03783db07b20c341be80fb0f5e021426684c90616) (ReplayFast.packedGroup 5 0xd041ab835902b2010449d804f07a1002e1e181e28013011c0d7801f0022001c016807d0042002c004839709a10026261800902f9002e00d8011000e199c00f802100fa012c00e80190cd60d7410d822d12aa03cc170800b00010086003801100fa006c333804b003a0064335865106d2086c042822c803f05dc01e804b003600440038667005a137c1798297035e01f40b0802101020df404484d1017204e400f402180360044333802d0ec207f419c401b835e001c00880190cd60ef40018011003219ac03e800d801a0002008c03700360064096802d002206bc0108177024e00f401c875e804301542ee401b8042054c01b84888023001c032802100ce00dc02c803f067a1234235805911320002002c0370009000e1bf80110036008400385d5019e004c2e885b3024e000a00dc00706fe0f0c00d803d0af200ec02b855e80370df4025803b069a058400d80310045006e1be821b0efe0f343c582f102220e62008c37f00c20dfc0348011069a006c025803d002200ec1a6803185ea1e2c1e6877f042e09bc25d4011802200f4003803b0062022c3c2803900f500c6003805906fe0d5403c803d007600fc010815508ee00c2008c00700b200ec1be817700d6055401f839908ee077c211845903220d54008408b8f0a00243fe4087841e012a042c0f302ae0002041c0bb0162040a040c219076901fe00c804880e7016401f802f00e500b601680b480fb00b40e5407b805a052a03cc02d0d8d01de016859880b300b402c4075805a1ab2039c02d0d5d01c601686c280db00b429e406b805a1502034c02d0a89019e016858480cb00b43134063805a1b12030c02d0b39016e01686c880a700b4365404b805a089a024c5c1000216d41e382e31292001c2eb4029800e16ea001c3c3076e00a400188c700b6113c03d814d04ae077c0da402d8026001c00a831503de0b4c049804b00a601240164005807e0012023c58b035e00642c780210b1200041878046805b001c12f8013073e04dc0cd802c80bf0eec000873b00321cf4076870480bb034c03780f080b700a402140578052064a02ac03f0135013e0fd8080808b0114234404d805e2262023c2a9008d012e09780aa809301cc0a44047805e12dc43385e4806b00d409e404588be1792008c2a3002101061458010807b015c008403b86de004201bc3710021005e00b8724806b0cec068402984f2004200cc01303b2006403b8319024622740b34019806e004c0cf8047128203ac19580a3017602dc01d83db05ea00441e5828100f2050c00c82f7007a05b401481c5051e00d201ec109027500ee19580b1036a06c403a80bb008e))) (q (ReplayFast.packedGroup 4 0x340178443108a0aa42bc400d8e161c1427f81d280170024002803f00022264234844708da10f400684670032002c024400d806e055422e400580320024002801700fe1ca40aa8037116a123c21e802a800b07dc002800d001200041dd800f061e0dec2b24005801a07dc004800503ee0eec1f0847f003e003a002c0cf001200dc01340038006001439080090b7a00dc0e18726800b00640048003002200fc002857d01ce010a002c0010012034c008800d00060014037804908fe07742e740118012003400185770ba600f402e81270e7100360068059007e004403a80630002011444c4011801a016401f801100b20024028806c8023003400c8059007e000402c804d08d2117c2f2814700a5000e0088003000e003602c80190002016c0388073028d000e004801b00220064003801d0006005c39e8127007a0172001c3bd00060084007812700190086037847f00be007e0ee8000803b001c00c80110af615d42b28001061e00d40a7401b8022002400d807f019e001c03b800100de11fc0ee85cc803700a4008c01b001200441b683c3004d0046008801b00120eec2d6800101da16fa00dc0090022006c00c85c080230024008801b82aa0db401240118012033c00c8049010e034c00183bd065200cc01f826108d2118c22384791056) (q (ReplayFast.packedGroup 1 0x161cc81eb033a0e7406e83630252087c066400180960004048832b03520922000c003071e0e340c0814d000a000400a800b00320024050808301e6) (ReplayFast.packedGroup 0 0x38013002a000c0258005071a0e3c000839d02cd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13669 : (runProg 6 (evenMask 217) (s13669,get4 s13669 0) p13669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u92 := (R (R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124) u128 128)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have good : Claims4 f s13669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7580,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u121 Z1277 121),Z3417,(R Z5267 u102 102)⟩,⟨(R u78 Z287 78),(R (R (R Z1759 u100 100) u102 102) u106 106),Z3761,(R (R Z5456 u102 102) u109 109)⟩,⟨(R u110 (R u78 Z693 78) 110),(R (R u107 Z2241 107) u123 123),(R Z4567 u106 106),(R (R Z5726 u102 102) u109 109)⟩,⟨Z974,Z2839,(R (R Z5065 u84 84) u109 109),Z6855⟩⟩,⟨⟨⟨(R u65 Z29 65),Z7781,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1384,Z3506,(R (R Z5341 u90 90) u102 102)⟩,⟨(R u71 Z333 71),Z1834,Z3830,(R Z5495 u117 117)⟩,⟨(R u71 Z748 71),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4773 u76 76) u102 102),(R Z5774 u106 106)⟩,⟨Z1077,(R u57 Z2942 57),(R (R (R Z5128 u84 84) u100 100) u106 106),Z6894⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1583 93),Z3574,(R (R (R Z5365 u90 90) u102 102) u109 109)⟩,⟨(R u1 Z389 1),(R u7 Z1990 7),Z3882,(R Z5631 u109 109)⟩,⟨(R u65 Z847 65),Z2584,(R Z4832 u76 76),(R Z5859 u117 117)⟩,⟨(R u7 Z1141 7),(R u57 Z3033 57),(R (R Z5156 u84 84) u106 106),(R Z7020 u116 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u1 Z1663 1),Z3677,(R (R Z5396 u90 90) u109 109)⟩,⟨(R Z519 u43 43),Z2083,(R Z4295 u90 90),(R (R Z5681 u100 100) u109 109)⟩,⟨(R (R Z912 u84 84) u90 90),Z2658,(R (R (R Z4860 u76 76) u106 106) u109 109),Z6792⟩,⟨Z1193,Z3323,(R Z5207 u90 90),Z7398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7603 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1311 u28 28) u30 30),Z3428,(R (R Z5273 u106 106) u117 117)⟩,⟨(R u7 Z315 7),Z1765,Z3778,(R Z5463 u102 102)⟩,⟨(R u7 Z713 7),(R Z2319 u46 46),(R Z4587 u106 106),(R (R Z5739 u102 102) u117 117)⟩,⟨Z982,(R Z2850 u56 56),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z6872 u116 116)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7852 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u93 Z1487 93),Z3531,(R Z5347 u90 90)⟩,⟨(R u7 Z339 7),Z1879,Z3861,(R (R Z5598 u102 102) u106 106)⟩,⟨Z778,(R u57 Z2509 57),(R (R (R Z4788 u76 76) u90 90) u102 102),(R (R Z5785 u106 106) u117 117)⟩,⟨Z1103,(R u57 Z2946 57),(R (R (R Z5134 u84 84) u100 100) u117 117),Z6900⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u93 Z1591 93),Z3615,(R (R (R Z5369 u90 90) u102 102) u117 117)⟩,⟨(R u65 Z424 65),(R u7 Z1996 7),(R (R Z4007 u76 76) u102 102),Z5642⟩,⟨(R u65 Z856 65),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z4839 u76 76) u100 100) u106 106),Z6718⟩,⟨(R u7 Z1149 7),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R (R Z5168 u84 84) u109 109) u117 117),Z7082⟩⟩,⟨⟨Z194,(R u65 Z1694 65),Z3712,(R (R Z5404 u90 90) u117 117)⟩,⟨Z547,(R (R Z2157 u44 44) u46 46),(R Z4439 u109 109),(R (R (R Z5689 u100 100) u112 112) u117 117)⟩,⟨Z938,(R (R Z2664 u116 116) u123 123),(R (R (R Z4864 u76 76) u106 106) u117 117),Z6805⟩,⟨(R Z1207 u56 56),Z3341,(R Z5239 u109 109),(R Z7421 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7630 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1358,Z3446,(R (R Z5288 u109 109) u117 117)⟩,⟨(R u71 Z320 71),(R Z1790 u43 43),Z3789,(R (R Z5469 u106 106) u117 117)⟩,⟨(R u7 Z722 7),Z2409,(R Z4631 u109 109),(R (R (R Z5761 u106 106) u109 109) u112 112)⟩,⟨(R Z992 u28 28),(R u120 Z2859 120),(R (R Z5090 u84 84) u100 100),Z6885⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R u93 Z1498 93) u94 94) u125 125),Z3550,(R (R (R Z5353 u90 90) u100 100) u106 106)⟩,⟨(R u104 (R u71 Z364 71) 104),(R (R Z1923 u109 109) u117 117),Z3874,(R (R Z5609 u106 106) u109 109)⟩,⟨(R u78 Z798 78),(R u121 Z2541 121),(R (R Z4794 u76 76) u90 90),(R (R Z5824 u109 109) u117 117)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2962 121),(R (R Z5142 u84 84) u102 102),Z6946⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1614,Z3620,(R (R Z5376 u90 90) u106 106)⟩,⟨Z436,(R u104 (R u71 Z2012 71) 104),(R Z4031 u76 76),(R (R (R Z5656 u100 100) u102 102) u112 112)⟩,⟨Z875,Z2620,(R (R Z4844 u76 76) u100 100),(R Z6746 u116 116)⟩,⟨(R u71 Z1165 71),(R Z3233 u64 64),(R (R (R Z5174 u84 84) u112 112) u117 117),(R Z7105 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u65 Z1701 65),Z3735,(R Z5435 u109 109)⟩,⟨(R (R Z572 u28 28) u44 44),(R u108 (R u107 Z2216 107) 108),(R (R Z4515 u102 102) u106 106),(R (R Z5704 u100 100) u117 117)⟩,⟨Z958,Z2682,(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z6816 u116 116)⟩,⟨(R u120 Z1224 120),Z3357,(R (R Z5250 u100 100) u109 109),(R Z7472 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7716 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1369 92),Z3498,(R Z5309 u117 117)⟩,⟨(R u71 Z325 71),(R Z1814 u100 100),Z3818,(R Z5483 u109 109)⟩,⟨(R u71 Z739 71),(R u107 Z2444 107),(R (R (R Z4757 u76 76) u84 84) u102 102),(R (R Z5768 u106 106) u112 112)⟩,⟨Z1046,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z5121 u84 84),Z6889⟩⟩,⟨⟨(R u65 Z62 65),Z1563,Z3568,(R (R Z5358 u90 90) u100 100)⟩,⟨(R u71 Z368 71),(R (R (R Z1948 u40 40) u46 46) u54 54),Z3878,(R Z5616 u106 106)⟩,⟨(R u1 Z823 1),(R Z2556 u117 117),(R (R Z4809 u76 76) u117 117),(R Z5838 u112 112)⟩,⟨(R u7 Z1132 7),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5150 u84 84) u106 106) u112 112),Z6976⟩⟩,⟨⟨Z162,(R u92 Z1638 92),Z3653,(R (R (R Z5390 u90 90) u109 109) u112 112)⟩,⟨Z493,(R u71 Z2019 71),(R (R Z4267 u90 90) u100 100),(R (R (R Z5664 u100 100) u106 106) u109 109)⟩,⟨Z884,Z2635,(R (R (R Z4851 u76 76) u102 102) u109 109),Z6782⟩,⟨(R u71 Z1172 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5189 u84 84) u117 117),Z7301⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1724,Z3754,(R (R Z5446 u100 100) u109 109)⟩,⟨(R u93 (R u78 Z631 78) 93),(R u108 (R u107 Z2224 107) 108),(R (R Z4539 u102 102) u117 117),(R (R Z5712 u102 102) u106 106)⟩,⟨(R Z968 u84 84),(R Z2743 u54 54),(R (R Z4890 u76 76) u117 117),(R Z6837 u116 116)⟩,⟨(R u57 Z1239 57),Z3384,(R (R Z5258 u102 102) u106 106),(R Z7520 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7581,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 (R u93 Z1279 93) 121),Z3422,(R (R Z5269 u106 106) u109 109)⟩,⟨(R u78 Z290 78),(R (R (R Z1760 u100 100) u102 102) u106 106),Z3762,(R (R Z5457 u102 102) u112 112)⟩,⟨(R (R u78 Z699 78) u94 94),Z2310,(R Z4568 u106 106),(R (R (R Z5728 u102 102) u109 109) u117 117)⟩,⟨Z976,Z2840,(R Z5072 u84 84),(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z7796 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1393 u123 123),Z3509,(R (R Z5342 u90 90) u106 106)⟩,⟨Z334,(R (R Z1839 u40 40) u44 44),Z3833,(R (R Z5588 u100 100) u106 106)⟩,⟨(R u71 Z751 71),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z4776 u76 76) u109 109),(R (R Z5775 u106 106) u117 117)⟩,⟨Z1082,(R u57 Z2943 57),(R (R (R Z5130 u84 84) u100 100) u109 109),Z6895⟩⟩,⟨⟨(R u65 Z70 65),Z1588,Z3606,(R (R (R Z5366 u90 90) u102 102) u112 112)⟩,⟨(R u1 Z392 1),(R u7 Z1992 7),Z3885,(R Z5632 u112 112)⟩,⟨(R u65 Z849 65),(R Z2585 u54 54),(R Z4833 u76 76),(R Z5865 u117 117)⟩,⟨(R u7 Z1145 7),(R u62 (R u57 Z3125 57) 62),(R (R (R Z5165 u84 84) u109 109) u112 112),Z7024⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u1 Z1672 1),Z3707,(R (R Z5398 u90 90) u112 112)⟩,⟨(R u107 Z535 107),(R u57 Z2089 57),(R (R Z4298 u90 90) u117 117),(R (R (R Z5683 u100 100) u109 109) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2660 u116 116) u123 123),(R (R (R Z4861 u76 76) u106 106) u112 112),Z6793⟩,⟨Z1203,Z3325,(R Z5214 u109 109),Z7400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7610 u116 116),(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1312 u28 28),Z3433,(R Z5276 u106 106)⟩,⟨(R u7 Z317 7),Z1768,Z3780,(R (R Z5465 u106 106) u109 109)⟩,⟨(R u7 Z714 7),(R Z2320 u46 46),(R (R Z4621 u109 109) u112 112),(R Z5742 u102 102)⟩,⟨Z983,(R u120 Z2856 120),(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z6881 u116 116)⟩⟩,⟨⟨(R u65 Z34 65),(R (R (R u93 Z1495 93) u94 94) u125 125),Z3545,(R (R Z5348 u90 90) u117 117)⟩,⟨(R u7 Z340 7),(R (R Z1919 u102 102) u109 109),Z3866,(R (R Z5600 u102 102) u109 109)⟩,⟨(R Z779 u14 14),(R u57 Z2512 57),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z5817 u109 109) u112 112)⟩,⟨Z1105,(R u57 Z2947 57),(R (R Z5137 u84 84) u100 100),Z6911⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u93 Z1592 93),Z3616,(R (R Z5372 u90 90) u102 102)⟩,⟨(R u65 Z427 65),(R u7 Z1997 7),(R (R Z4011 u76 76) u106 106),(R Z5649 u117 117)⟩,⟨Z859,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z4841 u76 76) u100 100) u109 109),Z6720⟩,⟨(R u71 Z1158 71),Z3211,(R (R Z5171 u84 84) u109 109),Z7086⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u65 Z1695 65),Z3713,(R Z5407 u90 90)⟩,⟨Z551,(R (R Z2159 u44 44) u46 46),(R Z4443 u112 112),(R Z5693 u100 100)⟩,⟨Z940,Z2669,(R (R Z4867 u76 76) u106 106),Z6807⟩,⟨(R u120 Z1212 120),Z3351,Z5241,(R Z7442 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7631,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1363 u28 28),Z3469,(R Z5291 u109 109)⟩,⟨(R u71 Z321 71),(R Z1791 u43 43),Z3801,(R Z5472 u106 106)⟩,⟨(R u7 Z723 7),Z2411,(R Z4647 u109 109),(R (R Z5762 u106 106) u109 109)⟩,⟨(R Z994 u28 28),(R u120 Z2860 120),(R (R Z5115 u84 84) u100 100),Z6886⟩⟩,⟨⟨(R u1 Z39 1),(R (R u93 Z1499 93) u125 125),Z3563,(R (R (R Z5355 u90 90) u100 100) u109 109)⟩,⟨(R u71 Z365 71),Z1931,Z3875,(R Z5611 u106 106)⟩,⟨(R (R Z809 u76 76) u112 112),(R u121 Z2542 121),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z5827 u109 109)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z2963 121),(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z6957 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3642,(R (R Z5377 u90 90) u106 106)⟩,⟨Z456,(R u104 (R u71 Z2013 71) 104),(R (R Z4035 u76 76) u117 117),(R (R Z5657 u100 100) u102 102)⟩,⟨Z877,Z2623,(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z6762 u116 116)⟩,⟨(R u71 Z1167 71),(R Z3234 u64 64),(R Z5178 u84 84),Z7241⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1712,Z3737,(R Z5439 u117 117)⟩,⟨Z599,(R u108 (R u107 Z2217 107) 108),(R (R Z4523 u102 102) u109 109),(R (R (R Z5709 u102 102) u106 106) u109 109)⟩,⟨(R Z964 u84 84),Z2735,(R (R Z4882 u76 76) u109 109),Z6817⟩,⟨(R u120 Z1228 120),Z3372,(R Z5252 u100 100),Z7490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7769,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1372 92),Z3501,(R (R Z5319 u90 90) u109 109)⟩,⟨(R u71 Z329 71),Z1821,Z3823,(R (R Z5484 u109 109) u117 117)⟩,⟨(R u71 Z742 71),(R u107 Z2446 107),(R (R (R Z4758 u76 76) u84 84) u106 106),(R (R Z5769 u106 106) u112 112)⟩,⟨(R u93 Z1054 93),(R u57 Z2935 57),(R Z5122 u84 84),Z6890⟩⟩,⟨⟨(R u65 Z64 65),(R Z1577 u29 29),Z3569,(R (R (R Z5359 u90 90) u100 100) u117 117)⟩,⟨(R u104 (R u71 Z369 71) 104),(R (R Z1949 u46 46) u54 54),Z3879,(R Z5626 u109 109)⟩,⟨(R u65 Z840 65),Z2560,(R Z4812 u76 76),(R (R Z5839 u112 112) u117 117)⟩,⟨(R u7 Z1135 7),(R u62 (R u57 Z2972 57) 62),(R (R Z5151 u84 84) u106 106),Z6986⟩⟩,⟨⟨Z163,Z1640,Z3658,(R (R Z5391 u90 90) u109 109)⟩,⟨Z514,(R u71 Z2022 71),(R (R Z4271 u90 90) u102 102),(R (R (R Z5665 u100 100) u106 106) u112 112)⟩,⟨Z897,Z2651,(R (R (R Z4852 u76 76) u102 102) u112 112),Z6785⟩,⟨(R u71 Z1174 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5195 u90 90),Z7337⟩⟩,⟨⟨Z247,Z1725,Z3756,(R Z5448 u100 100)⟩,⟨(R u110 (R u78 Z682 78) 110),(R u107 Z2226 107),(R (R Z4559 u106 106) u109 109),(R (R (R Z5713 u102 102) u106 106) u117 117)⟩,⟨Z969,(R Z2744 u54 54),(R Z4893 u76 76),Z6848⟩,⟨(R u57 Z1245 57),Z3385,(R (R Z5260 u102 102) u109 109),(R Z7544 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7586 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 (R u93 Z1280 93) 121),Z3425,(R (R Z5270 u106 106) u112 112)⟩,⟨(R u7 Z302 7),(R (R Z1761 u100 100) u102 102),Z3763,(R Z5458 u102 102)⟩,⟨(R u7 Z707 7),(R Z2316 u46 46),(R Z4571 u106 106),(R (R Z5732 u102 102) u112 112)⟩,⟨Z977,(R Z2848 u56 56),(R (R Z5075 u84 84) u90 90),(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7830 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u124 (R u92 Z1427 92) 124),Z3517,(R (R Z5344 u90 90) u109 109)⟩,⟨(R u7 Z335 7),(R (R Z1840 u40 40) u44 44),Z3837,(R (R Z5590 u100 100) u109 109)⟩,⟨Z758,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z4780 u76 76) u117 117),(R Z5778 u106 106)⟩,⟨Z1088,(R u57 Z2944 57),(R (R (R Z5131 u84 84) u100 100) u112 112),Z6898⟩⟩,⟨⟨(R u65 Z71 65),Z1589,Z3611,(R (R Z5367 u90 90) u102 102)⟩,⟨(R u1 Z398 1),(R u7 Z1993 7),(R (R Z4003 u76 76) u100 100),(R (R Z5634 u112 112) u117 117)⟩,⟨(R u65 Z851 65),(R Z2586 u54 54),(R (R Z4834 u76 76) u117 117),Z6713⟩,⟨(R u7 Z1146 7),(R u62 (R u57 Z3129 57) 62),(R (R Z5166 u84 84) u109 109),Z7026⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u65 Z1689 65),Z3708,(R (R (R Z5399 u90 90) u112 112) u117 117)⟩,⟨(R u107 Z538 107),(R u121 (R u107 Z2123 107) 121),(R (R Z4300 u90 90) u117 117),(R (R Z5686 u100 100) u109 109)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2661 u116 116) u123 123),(R (R Z4862 u76 76) u106 106),Z6795⟩,⟨(R Z1205 u56 56),Z3326,(R Z5236 u102 102),(R Z7409 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7615,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1314 u28 28) u30 30),Z3439,(R (R Z5285 u109 109) u112 112)⟩,⟨(R u71 Z318 71),(R Z1787 u43 43),Z3782,(R (R Z5466 u106 106) u112 112)⟩,⟨(R u7 Z716 7),Z2401,(R (R Z4623 u109 109) u112 112),(R Z5746 u102 102)⟩,⟨Z986,(R u120 Z2857 120),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z6883 u116 116)⟩⟩,⟨⟨Z35,(R (R (R u93 Z1496 93) u94 94) u125 125),Z3546,(R Z5351 u90 90)⟩,⟨(R u7 Z342 7),(R (R (R Z1921 u102 102) u109 109) u117 117),Z3868,(R (R Z5601 u102 102) u112 112)⟩,⟨(R Z780 u14 14),(R u57 Z2518 57),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R (R Z5819 u109 109) u112 112) u117 117)⟩,⟨Z1108,(R u57 Z2948 57),(R (R (R Z5138 u84 84) u102 102) u106 106),Z6926⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1595 93),Z3618,(R (R (R Z5374 u90 90) u106 106) u109 109)⟩,⟨(R u65 Z428 65),(R u104 (R u71 Z2007 71) 104),(R (R Z4019 u76 76) u109 109),(R (R (R Z5653 u100 100) u102 102) u106 106)⟩,⟨Z864,Z2613,(R (R (R Z4842 u76 76) u100 100) u112 112),(R Z6729 u116 116)⟩,⟨(R u71 Z1161 71),Z3231,(R (R Z5172 u84 84) u112 112),(R Z7093 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u65 Z1698 65),Z3715,(R (R Z5414 u90 90) u117 117)⟩,⟨Z557,(R Z2161 u46 46),(R (R Z4483 u100 100) u109 109),(R (R Z5694 u100 100) u117 117)⟩,⟨Z942,Z2670,(R (R (R Z4876 u76 76) u109 109) u112 112),Z6810⟩,⟨(R u120 Z1217 120),Z3353,(R Z5243 u117 117),Z7461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7632 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1364 u28 28),Z3470,(R Z5292 u112 112)⟩,⟨(R u71 Z322 71),(R u107 Z1805 107),Z3803,(R (R Z5481 u109 109) u112 112)⟩,⟨(R u7 Z725 7),(R Z2423 u43 43),(R Z4651 u112 112),(R (R (R Z5764 u106 106) u109 109) u117 117)⟩,⟨Z1023,(R Z2877 u117 117),(R (R Z5117 u84 84) u106 106),Z6887⟩⟩,⟨⟨(R u1 Z40 1),Z1553,Z3564,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩,⟨(R u71 Z366 71),(R (R (R Z1945 u40 40) u46 46) u54 54),Z3876,(R Z5612 u106 106)⟩,⟨(R u1 Z814 1),(R u121 Z2547 121),(R (R Z4802 u76 76) u102 102),(R Z5831 u109 109)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5147 u84 84) u102 102),Z6960⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3645,(R (R (R Z5378 u90 90) u106 106) u117 117)⟩,⟨(R Z462 u14 14),(R u71 Z2016 71),(R Z4131 u84 84),(R (R (R Z5659 u100 100) u102 102) u117 117)⟩,⟨Z879,Z2632,(R (R Z4848 u76 76) u100 100),Z6779⟩,⟨(R u71 Z1169 71),Z3257,(R (R Z5179 u84 84) u117 117),Z7242⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1713,Z3738,(R (R Z5443 u100 100) u102 102)⟩,⟨(R Z625 u29 29),(R u108 (R u107 Z2220 107) 108),(R (R Z4527 u102 102) u112 112),(R (R (R Z5710 u102 102) u106 106) u112 112)⟩,⟨(R Z966 u84 84),(R Z2740 u54 54),(R (R Z4883 u76 76) u112 112),Z6831⟩,⟨(R Z1229 u84 84),Z3373,(R (R Z5254 u100 100) u117 117),(R Z7499 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7774 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1373 92),Z3503,(R (R Z5323 u90 90) u117 117)⟩,⟨(R u71 Z331 71),Z1822,Z3824,(R Z5487 u109 109)⟩,⟨(R u71 Z745 71),(R (R Z2451 u109 109) u112 112),(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R (R Z5770 u106 106) u112 112) u117 117)⟩,⟨(R Z1072 u117 117),(R u57 Z2936 57),(R (R Z5123 u84 84) u117 117),Z6892⟩⟩,⟨⟨(R u65 Z65 65),Z1578,Z3570,(R (R Z5362 u90 90) u100 100)⟩,⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z1950 u40 40) u46 46) u54 54),Z3880,(R Z5627 u109 109)⟩,⟨(R u65 Z843 65),(R Z2581 u54 54),(R (R Z4827 u76 76) u102 102),(R Z5842 u112 112)⟩,⟨(R u7 Z1137 7),(R u57 Z3029 57),(R (R Z5152 u84 84) u106 106),(R Z6990 u116 116)⟩⟩,⟨⟨Z164,(R u92 Z1649 92),Z3671,(R (R Z5392 u90 90) u109 109)⟩,⟨(R Z515 u43 43),(R u71 Z2023 71),(R (R Z4283 u90 90) u109 109),(R (R Z5666 u100 100) u106 106)⟩,⟨Z909,Z2652,(R (R Z4853 u76 76) u102 102),Z6786⟩,⟨(R u71 Z1175 71),Z3318,(R (R Z5198 u90 90) u106 106),Z7347⟩⟩,⟨⟨(R Z268 u14 14),Z1726,Z3758,(R (R Z5450 u100 100) u117 117)⟩,⟨(R u110 (R u78 Z685 78) 110),(R u107 Z2228 107),(R (R Z4564 u106 106) u112 112),(R (R Z5716 u102 102) u106 106)⟩,⟨Z971,Z2825,(R Z4897 u76 76),Z6849⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3386,(R (R Z5261 u102 102) u112 112),(R Z7550 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7598,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1310 u28 28) u30 30),Z3427,(R Z5271 u106 106)⟩,⟨(R u7 Z308 7),(R (R (R Z1764 u100 100) u102 102) u106 106),Z3776,(R (R Z5460 u102 102) u117 117)⟩,⟨(R u7 Z710 7),(R Z2318 u46 46),(R (R Z4575 u106 106) u117 117),(R (R (R Z5734 u102 102) u112 112) u117 117)⟩,⟨Z980,(R Z2849 u56 56),(R (R (R Z5076 u84 84) u90 90) u100 100),Z6868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7831,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R (R (R Z1441 u76 76) u84 84) u90 90) 92),Z3519,(R Z5346 u90 90)⟩,⟨(R u7 Z336 7),(R (R Z1844 u40 40) u44 44),Z3854,(R Z5592 u100 100)⟩,⟨Z777,Z2507,(R (R (R Z4787 u76 76) u90 90) u100 100),(R (R Z5779 u106 106) u117 117)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u57 Z2945 57),(R (R Z5132 u84 84) u100 100),(R Z6899 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1590 93),Z3613,(R (R Z5368 u90 90) u102 102)⟩,⟨(R u1 Z402 1),(R u7 Z1995 7),(R (R Z4004 u76 76) u100 100),(R Z5639 u117 117)⟩,⟨(R u65 Z853 65),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4838 u76 76) u100 100) u102 102),Z6717⟩,⟨(R u7 Z1148 7),(R u62 (R u57 Z3130 57) 62),(R (R Z5167 u84 84) u109 109),(R Z7036 u116 116)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u65 Z1692 65),Z3710,(R Z5403 u90 90)⟩,⟨(R Z540 u76 76),(R u121 (R u107 Z2125 107) 121),(R Z4432 u106 106),(R (R Z5687 u100 100) u112 112)⟩,⟨Z926,(R (R Z2663 u116 116) u123 123),(R (R Z4863 u76 76) u106 106),(R Z6804 u116 116)⟩,⟨(R Z1206 u56 56),Z3337,(R Z5237 u106 106),Z7412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7616 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1341,Z3443,(R Z5287 u109 109)⟩,⟨(R u71 Z319 71),Z1788,Z3783,(R Z5467 u106 106)⟩,⟨(R u7 Z720 7),Z2404,(R Z4627 u109 109),(R (R Z5749 u102 102) u117 117)⟩,⟨Z989,(R u120 Z2858 120),(R (R Z5087 u84 84) u90 90),Z6884⟩⟩,⟨⟨(R u1 Z36 1),(R (R (R u93 Z1497 93) u94 94) u125 125),Z3547,(R (R (R Z5352 u90 90) u100 100) u102 102)⟩,⟨(R u71 Z361 71),(R (R (R Z1922 u102 102) u109 109) u117 117),Z3873,(R Z5602 u102 102)⟩,⟨(R u78 Z787 78),(R u121 Z2535 121),(R (R Z4793 u76 76) u90 90),(R (R Z5822 u109 109) u112 112)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u121 Z2961 121),(R (R (R Z5140 u84 84) u102 102) u109 109),Z6940⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1604,Z3619,(R (R (R Z5375 u90 90) u106 106) u112 112)⟩,⟨(R u65 Z431 65),(R u104 (R u71 Z2010 71) 104),(R (R Z4023 u76 76) u112 112),(R (R (R Z5655 u100 100) u102 102) u109 109)⟩,⟨Z869,Z2619,(R (R Z4843 u76 76) u100 100),Z6739⟩,⟨(R u71 Z1163 71),(R Z3232 u64 64),(R (R Z5173 u84 84) u112 112),Z7098⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u65 Z1700 65),Z3733,(R Z5432 u102 102)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2162 u44 44) u46 46),(R Z4492 u100 100),(R Z5697 u100 100)⟩,⟨Z943,Z2676,(R (R Z4877 u76 76) u109 109),Z6811⟩,⟨(R u120 Z1223 120),Z3355,(R (R Z5247 u100 100) u102 102),(R Z7466 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7710 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1368 92),Z3471,(R Z5299 u117 117)⟩,⟨(R u71 Z324 71),(R u107 Z1808 107),Z3806,(R Z5482 u109 109)⟩,⟨(R u71 Z736 71),(R Z2427 u43 43),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z5767 u106 106) u109 109)⟩,⟨(R Z1044 u29 29),(R u120 (R u104 Z2914 104) 120),(R (R Z5119 u84 84) u109 109),Z6888⟩⟩,⟨⟨(R u1 Z42 1),Z1560,Z3566,(R (R Z5357 u90 90) u100 100)⟩,⟨(R u104 (R u71 Z367 71) 104),(R (R Z1946 u40 40) u46 46),Z3877,(R (R Z5613 u106 106) u117 117)⟩,⟨(R u1 Z817 1),(R u121 Z2548 121),(R (R Z4805 u76 76) u109 109),(R (R Z5834 u109 109) u117 117)⟩,⟨Z1129,(R u62 (R u57 Z2970 57) 62),(R (R (R Z5149 u84 84) u106 106) u109 109),(R Z6969 u116 116)⟩⟩,⟨⟨Z161,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3649,(R (R Z5381 u90 90) u106 106)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R u71 Z2018 71),(R Z4170 u84 84),(R (R Z5662 u100 100) u102 102)⟩,⟨Z882,Z2634,(R (R (R Z4849 u76 76) u102 102) u106 106),Z6780⟩,⟨(R u71 Z1171 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5182 u84 84),(R Z7246 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1723,Z3739,(R (R Z5444 u100 100) u106 106)⟩,⟨(R u93 (R u78 Z628 78) 93),(R u108 (R u107 Z2222 107) 108),(R Z4531 u102 102),(R (R Z5711 u102 102) u106 106)⟩,⟨(R Z967 u84 84),(R Z2741 u54 54),(R Z4889 u76 76),Z6832⟩,⟨Z1235,Z3382,(R Z5257 u100 100),Z7500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7780 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u92 Z1375 92),Z3505,(R (R Z5340 u90 90) u100 100)⟩,⟨(R u71 Z332 71),Z1828,Z3825,(R (R Z5490 u112 112) u117 117)⟩,⟨(R u71 Z746 71),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R Z4764 u76 76) u84 84) u117 117),(R (R Z5773 u106 106) u112 112)⟩,⟨Z1076,(R u57 Z2940 57),(R Z5126 u84 84),Z6893⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1582 93),Z3572,(R (R (R Z5363 u90 90) u102 102) u106 106)⟩,⟨Z387,Z1977,Z3881,(R (R Z5628 u109 109) u117 117)⟩,⟨(R u65 Z845 65),(R Z2582 u54 54),(R (R Z4830 u76 76) u109 109),(R (R Z5849 u112 112) u117 117)⟩,⟨(R u7 Z1139 7),(R u57 Z3031 57),(R (R (R Z5153 u84 84) u106 106) u117 117),Z7003⟩⟩,⟨⟨Z166,(R (R Z1656 u94 94) u128 128),Z3675,(R (R (R Z5393 u90 90) u109 109) u117 117)⟩,⟨(R Z518 u43 43),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R Z4292 u90 90),(R (R Z5671 u100 100) u106 106)⟩,⟨(R (R Z911 u84 84) u90 90),Z2655,(R (R (R Z4855 u76 76) u102 102) u117 117),(R Z6791 u116 116)⟩,⟨Z1182,Z3322,(R (R Z5200 u90 90) u109 109),Z7364⟩⟩,⟨⟨Z270,Z1729,Z3759,(R (R Z5454 u102 102) u106 106)⟩,⟨(R u110 (R u78 Z687 78) 110),(R u107 Z2233 107),(R Z4565 u106 106),(R (R (R Z5725 u102 102) u109 109) u112 112)⟩,⟨Z973,Z2836,(R Z5060 u84 84),(R Z6854 u116 116)⟩,⟨(R u121 Z1276 121),Z3388,(R Z5262 u102 102),(R Z7566 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13669 ok13669)
