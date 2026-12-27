import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33177 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 101166479114282) (lf 90117)) (node (lf 10847144912192639614982) (lf 136348502524000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 8412616116499787612212) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943823) (lf 675614717875765256) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205143287027277830) (lf 139647037456408) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 1026926274868150296) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 8412697182392592056374) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 7305793433487435923464) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 819754097288069172) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 9371810766343270563868) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 9371927884122838220872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 747685509006147604) (lf 3260687) (lf 3260687))) (node (node (lf 156132597514260) (lf 1035933476740448320) (lf 156132597514260) (lf 156132597514260)) (node (lf 9445602264933595480224) (lf 1144019866924613676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099004218327990436) (lf 9150639022727563657306) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178821) (lf 909815095994433562) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 3383707) (lf 122058139566174) (lf 1597573)) (node (lf 12416508041) (lf 1053968763756265483) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 1144013269855027252) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819088) (lf 747685508200841224) (lf 17181819088) (lf 17181819088))) (node (node (lf 9887580933094851559428) (lf 85770967367708) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282405043) (lf 1144030862041055256) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 8043681241621995257920) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884026638398) (lf 8781650052977196253192) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 29139004497941) (lf 98965375418420) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222563498) (lf 1053928081825906716) (lf 104466222563498) (lf 104466222563498)) (node (lf 1826911) (lf 1035944469373567060) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 936849887495585812) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 1144024265575612488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 1117009263874179116) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 9150639029324633423974) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 8781650062872800903194) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 2952986635) (lf 936859780147445834) (lf 4630585349)) (node (lf 11745452195) (lf 1116978477548142616) (lf 11745452195) (lf 11745452195)) (node (lf 14027415749) (lf 9150620987438333214772) (lf 14027415749) (lf 14027415749)) (node (lf 2023651) (lf 8191093033839028895752) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 1187979) (lf 1187979)) (node (lf 9002857885867424759972) (lf 1035953265466703896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 1116998268757917760) (lf 14295916741) (lf 14295916741)) (node (lf 17249067201) (lf 666609717644263436) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087519248530) (lf 900819985864507403) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 69823350956063) (lf 9371999917527620468764) (lf 69823350956063) (lf 69823350956063)) (node (lf 139652943790286) (lf 8634112170965712289876) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162411) (lf 792721505414152214) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 9328918614) (lf 1335331) (lf 1335331)) (node (lf 13490495621) (lf 126450683084844) (lf 13490495621) (lf 13490495621)) (node (lf 1621361843598311524) (lf 720652915320127496) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391835) (lf 891817190561988670) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 119855827861528) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 981883680853491736) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 9150485880549023481910) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 8191120055436793167880) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 116553870049291) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 1026906483658686492) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 9150639008433912496192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 7010501415318493364236) (lf 3514795) (lf 3514795))) (node (node (lf 153933305790484) (lf 1116992772206690358) (lf 153933305790484) (lf 153933305790484)) (node (lf 21475369022) (lf 100061329932332) (lf 21475369022) (lf 21475369022)) (node (lf 15772475619) (lf 1053967664244621398) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 101165136936982) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338053) (lf 1026940568519524363) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 8043600170231632674868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071985919098699946) (lf 7305577260705321746440) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457383) (lf 828759099599880230) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 936856486981271620) (lf 548871)) (node (lf 12282290339) (lf 139646433230859) (lf 12282290339) (lf 12282290339)) (node (lf 99135754491495030974873608) (lf 8043735278220454035508) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 17114718415) (lf 6125012661583527231496) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 810733703893778460) (lf 1138699) (lf 1138699)) (node (lf 1369121227842879504) (lf 109956934729752) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 1035927976699232310) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315284664) (lf 882780300735184904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 864790093830291508) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 8633977032190565351452) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1144024264971386952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 855771900063236116) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 1144019867529101376) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 109957605818412) (lf 5033730115) (lf 5033730115)) (node (lf 57731273482279) (lf 1053967664244621408) (lf 57731273482279) (lf 57731273482279)) (node (lf 3162439) (lf 8191102050933888303130) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3539327) (lf 8781650082664010203198) (lf 1597575)) (node (lf 12416589961) (lf 1117019160754192486) (lf 12416589961) (lf 12416589961)) (node (lf 12175328513094792527882) (lf 9150566944242804670516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17181573296) (lf 855771899257929736) (lf 17181573296) (lf 17181573296))) (node (node (lf 10537279629) (lf 981870490002604060) (lf 10537279629) (lf 10537279629)) (node (lf 1499315) (lf 126450683002904) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 954868679890862144) (lf 14698586323) (lf 14698586323)) (node (lf 141304358756543) (lf 720657313635139596) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 29139004465157) (lf 1035926879402246196) (lf 29139004465157) (lf 29139004465157)) (node (lf 104465551409306) (lf 9150566931048665137180) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690001999) (lf 8412697198885266473044) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 116557293027412) (lf 2080595991) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 125351037157420) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143297191) (lf 1103464381204840456) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293521) (lf 891803996422455334) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 100064618266648) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 105557411594264) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771269) (lf 9372062981116543303732) (lf 14832771269) (lf 14832771269)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1144000076588236828) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1117019159478976536) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 9371927879724791709760) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 100061329932299) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 954862082686615596) (lf 12953575607) (lf 12953575607)) (node (lf 23623114846) (lf 9371999948313946046548) (lf 23623114846) (lf 23623114846)) (node (lf 3309867) (lf 909815095725998102) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 126453166162006) (lf 3422871587) (lf 3422871587)) (node (lf 15369674949) (lf 1035953265466703916) (lf 15369674949) (lf 15369674949)) (node (lf 7449960523) (lf 6493884492663606050824) (lf 7449960523) (lf 7449960523)) (node (lf 3211615) (lf 936857584882286662) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 9328918552) (lf 581639) (lf 581639)) (node (lf 7449468971) (lf 1053941275965161496) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8486457137089800208438) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 7453277314084833198088) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 119852807585803) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 1144000075715149852) (lf 105015642742935) (lf 105015642742935)) (node (lf 2031828) (lf 954873078608461896) (lf 2031828) (lf 2031828)) (node (lf 3211529) (lf 765688909446594572) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 900825487650652224) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421873) (lf 1053942375476805676) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 1117019159478976598) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 8191237156723686408214) (lf 3522871) (lf 3522871))) (node (node (lf 15369281699) (lf 1117012563415990362) (lf 15369281699) (lf 15369281699)) (node (lf 927851487757353094) (lf 9371765743541136310324) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 200118230614060) (lf 5682272789415183171592) (lf 200118230614060) (lf 200118230614060)) (node (lf 3309929) (lf 909828290939273254) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 999907981276201030) (lf 286739)) (node (lf 127005875298467) (lf 1053967664244621319) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 9150539922645040398388) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485263) (lf 7010456377123196321800) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 614411) (lf 819740897712504843) (lf 614411) (lf 614411)) (node (lf 1581233) (lf 1117002666804314136) (lf 1581233) (lf 1581233)) (node (lf 1712329) (lf 9150611981338590085174) (lf 1712329) (lf 1712329)) (node (lf 2007229) (lf 891787499989942280) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 954862086109429812) (lf 14161207443) (lf 14161207443)) (node (lf 12819341483) (lf 8412670146501176623132) (lf 12819341483) (lf 12819341483)) (node (lf 990912328639266970) (lf 8634112164368642523208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 999887088139354132) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 981894678989979720) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1117002666804314156) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 1117021358502264928) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 936849887898239002) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 9060401163) (lf 909834883848290372) (lf 1335443)) (node (lf 101166211170440) (lf 1117021359777448042) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698537163) (lf 1053941275965521972) (lf 14698537163) (lf 14698537163)) (node (lf 811091) (lf 936836692550746120) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 1026906486276390940) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 1026940568519524376) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 8486457142587358347328) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 6493920523659648335884) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670547) (lf 1116991672695062580) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 8486529180390187106332) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701855) (lf 1026937269984690260) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 999880488116797460) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 1053958870097805396) (lf 6375596055) (lf 6375596055)) (node (lf 13490495683) (lf 139646433148972) (lf 13490495683) (lf 13490495683)) (node (lf 1071983720075411622) (lf 134702523662358) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 891809493980594224) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 109960223064088) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 6442811416) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960239353996) (lf 8486367065097252634678) (lf 120960239353996) (lf 120960239353996)) (node (lf 2007269) (lf 7674593206973476683784) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 98965375057964) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 810733698323677212) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1116998268757999680) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 8781343810401557757964) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 100062001020939) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117039) (lf 1026919677798285356) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 1053962166686400598) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 828753600967917590) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 136347495612427) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1117019159478976556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411962059) (lf 7674476113383164837896) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 114359947558992) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1630343) (lf 125353654517784) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 981884780365135896) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 981884780365398070) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 891813890416492552) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 126452897726508) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 9371756723147742019612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1035937872303800392) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 720658413683654676) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 981890277923356683) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744801) (lf 954868679756480556) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258181) (lf 1144050653250650198) (lf 7047258181) (lf 7047258181)) (node (lf 3326271) (lf 936831192845123606) (lf 3326271) (lf 3326271))) (node (node (lf 15369281669) (lf 1144034161180262490) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 864790090944610356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291503) (lf 6272568599774962565128) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342701) (lf 1071957877524906022) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 111063023288394) (lf 1106053)) (node (lf 12416508069) (lf 1117018061242564708) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 1026919677798563892) (lf 14027399365) (lf 14027399365)) (node (lf 17248936145) (lf 8191047997842755108872) (lf 17248936145) (lf 17248936145))) (node (node (lf 1663115) (lf 900805692213133323) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 1026937269984591896) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9150639002936354357302) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 909801898499457032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 98961818288139) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 981870486714236956) (lf 12819259563) (lf 12819259563)) (node (lf 14832853149) (lf 9372062992111659581512) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 747678908983590932) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682637) (lf 1026930672914726923) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 116554675683372) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 9371981942711529554020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 8191246166121964421146) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 85770966892568) (lf 8191291226307494019142) (lf 1089541)) (node (lf 58826892337187) (lf 1144050654123114616) (lf 58826892337187) (lf 58826892337187)) (node (lf 15772377291) (lf 8634103146174271488052) (lf 15772377291) (lf 15772377291)) (node (lf 2023669) (lf 6272631650169745866760) (lf 2023669) (lf 2023669))) (node (node (lf 385031) (lf 1053928083772227612) (lf 385031) (lf 385031)) (node (lf 169328347856916) (lf 125351037239320) (lf 169328347856916) (lf 169328347856916)) (node (lf 1531270608053633044) (lf 981890277923536960) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708313116862) (lf 7305577262904345001996) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 117110136348821) (lf 864791193073483830) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356211759) (lf 8634112140179386712092) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 1144030862041153620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 8191048005539336503318) (lf 3227943) (lf 3227943))) (node (node (lf 10805805200) (lf 119855827861590) (lf 10805805200) (lf 10805805200)) (node (lf 15369543875) (lf 1053962166686400556) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 134703462809670) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 111063023747146) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 116557561364504) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 139646432804888) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 900819986804178998) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 6494019600652427411464) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 105562176487468) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 954848888547016732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 9150611986836148224064) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293443) (lf 891800696545394700) (lf 3293443) (lf 3293443))) (node (node (lf 100065692762246) (lf 1035927976698888199) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551833775) (lf 1144013269854748716) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 126450683084886) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 882806692101259286) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 139647305891926) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 1144050653250650156) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857656139978) (lf 720657313366704136) (lf 130857656139978) (lf 130857656139978)) (node (lf 3539297) (lf 828753601907441700) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9739988966106397196292) (lf 128649974185995) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 1144014369366392856) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1053942375477067830) (lf 16040714443) (lf 16040714443)) (node (lf 1144050661371723958) (lf 101164197412872) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7674638256168252833928) (lf 136347495268363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115288719541) (lf 8633895967397272535068) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 8412697192288196706376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 675621314945531924) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 1026926277217255488) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197695649) (lf 1026926274868150316) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134550210374361710628) (lf 1144034160576036954) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 765699907918315546) (lf 3440961) (lf 3440961))) (node (node (lf 56628540137507) (lf 126452897726560) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 7231799291609604079624) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3285391) (lf 8191291208715307974694) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 891813893100847152) (lf 155653)) (node (lf 10847144912193109417990) (lf 136347495694347) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 8633977045384704884788) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 8781325793804024987656) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004101) (lf 85770967023644) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 1035933474257109016) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791076936) (lf 9150566945342316298294) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 25233924200) (lf 7453367386077380771848) (lf 25233924200) (lf 25233924200))) (node (node (lf 5570224147) (lf 819754091852234763) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 900805693153017884) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1026930672914923592) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 765699907515662356) (lf 3293455) (lf 3293455))) (node (node (lf 156132597514252) (lf 1116998269764829248) (lf 156132597514252) (lf 156132597514252)) (node (lf 9445602263833815416992) (lf 954873077803057196) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134155788124324) (lf 9371999951612480929882) (lf 134155788124324) (lf 134155788124324)) (node (lf 3195205) (lf 87971265839130) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 3408255) (lf 130854232637544) (lf 1138823)) (node (lf 12416589989) (lf 1053968765970890854) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 981883681256456244) (lf 1663051) (lf 1663051)) (node (lf 17181819056) (lf 765699906710355976) (lf 17181819056) (lf 17181819056))) (node (node (lf 9887652990688889487364) (lf 85767678558219) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482931) (lf 119852807929880) (lf 1482931) (lf 1482931)) (node (lf 5839151171) (lf 8412616123096857378880) (lf 5839151171) (lf 5839151171)) (node (lf 141304358953183) (lf 1071931485487693832) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 46731190542357) (lf 1026919680147488820) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466222563482) (lf 981870487116922908) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332690034775) (lf 1053958868151484500) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 101165002719252) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 116557292945492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 1144030862041055276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 9371999958209550696550) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 891802896910827556) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 9328492568) (lf 999913473465630800) (lf 1409392645)) (node (lf 15772016811) (lf 1144000075715018776) (lf 15772016811) (lf 15772016811)) (node (lf 14832771275) (lf 9371981916323250487348) (lf 14832771275) (lf 14832771275)) (node (lf 2023635) (lf 8781388844198808289288) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 1053967664244621336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 8412697187890150195264) (lf 14295916693) (lf 14295916693)) (node (lf 2105593) (lf 8781316788803793485836) (lf 2105593) (lf 2105593))) (node (node (lf 954862087049461892) (lf 954863185621057590) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11732417495893667069982) (lf 819754091852234796) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17047478478) (lf 9150621005030519259220) (lf 17047478478) (lf 17047478478)) (node (lf 3195179) (lf 101165808402454) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 125353386082390) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 128649974775852) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 6051162634893771505672) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440987) (lf 104464342908990) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 119852807421963) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 98962489376792) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 954863182332723254) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 8781415865796572561416) (lf 8523800663) (lf 8523800663))) (node (node (lf 10035389090457605734408) (lf 9060401196) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107859607) (lf 1035913683047645212) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711852233) (lf 9371999937318829768768) (lf 16711852233) (lf 16711852233)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 153933305790472) (lf 1116992771199516683) (lf 153933305790472) (lf 153933305790472)) (node (lf 175926223028272) (lf 981884780365135916) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1117018059967332438) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7305766419586253045782) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 1035947770123173978) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 819754094670823476) (lf 127007083520195) (lf 127007083520195)) (node (lf 876645) (lf 7453151213295266594824) (lf 876645) (lf 876645)) (node (lf 3539303) (lf 855785095410728998) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 107764488405060) (lf 155659)) (node (lf 15503515811) (lf 1035953267681312868) (lf 15503515811) (lf 15503515811)) (node (lf 12101532526851584983048) (lf 954862083492184116) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114718383) (lf 6272586614173472079880) (lf 17114718383) (lf 17114718383))) (node (node (lf 106507) (lf 810733698323546123) (lf 106507) (lf 106507)) (node (lf 1369129474381430800) (lf 981894675969933336) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027448521) (lf 1116992771199860790) (lf 14027448521) (lf 14027448521)) (node (lf 2105589) (lf 7453376393276635529224) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 900818886352863239) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 954848888681562140) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 8634103157169387765832) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 882793497827508244) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 954873081225707592) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1026930672914726956) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1117018059967332448) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 85770966892555) (lf 7674737355146901635140) (lf 1204363)) (node (lf 828759099600830600) (lf 1144040758250029158) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328519692063694858) (lf 9371927873127721943092) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974947) (lf 882793497022201864) (lf 974947) (lf 974947))) (node (node (lf 10537246853) (lf 85770967449628) (lf 10537246853) (lf 10537246853)) (node (lf 12282388643) (lf 128649974693912) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 8043735284817523802176) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388959) (lf 6051198665889813790732) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 46732801187861) (lf 1035926879670681652) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581245) (lf 9371927859933582409756) (lf 1581245) (lf 1581245)) (node (lf 69825498701911) (lf 8634058127770183745620) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391773) (lf 891794097059708948) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 116557561462868) (lf 4228112411) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 126450683002924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 134702523547656) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 999890387479543846) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 100059182202891) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 109955994976280) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366541) (lf 7822284278442500816950) (lf 14027366541) (lf 14027366541)) (node (lf 1728691) (lf 7010510420318724866056) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 98959536521223) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 1144040757645852696) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1026926274868412480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 47830433718291) (lf 981884783385329718) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575599) (lf 98961818288172) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 9372062998708729348180) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457325) (lf 999887088273571862) (lf 3457325) (lf 3457325))) (node (node (lf 6644097059) (lf 128649974693895) (lf 6644097059) (lf 6644097059)) (node (lf 14295801989) (lf 1117018059967332396) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 828739306377019400) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 999907979665588294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 125351036649479) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 1116991671687872536) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8634031089679745056822) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7674638242969750470664) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 9060483116) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 6715425576528734748700) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644735176) (lf 8412670170690432434248) (lf 16644735176) (lf 16644735176)) (node (lf 3227913) (lf 891813890684928012) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 954868683179196480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 1116992771199516716) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1144040757645852758) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 8191246163922941165590) (lf 3244351) (lf 3244351))) (node (node (lf 125906229436579) (lf 1117012562409111563) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 7379562419573154644020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 720658412878348296) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 936849888703545382) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 108864000032838) (lf 548883)) (node (lf 127005875364007) (lf 1053967664244621323) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 9371900851529957670964) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485231) (lf 7231817306008113594376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 819740903416971292) (lf 1155211) (lf 1155211)) (node (lf 1450129) (lf 1144024264971190296) (lf 1450129) (lf 1450129)) (node (lf 14027399313) (lf 9371972910223507357750) (lf 14027399313) (lf 14027399313)) (node (lf 1810621) (lf 8781541966586139164680) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 954862082686615563) (lf 12013756563) (lf 12013756563)) (node (lf 12819341467) (lf 8486457122796149047324) (lf 12819341467) (lf 12819341467)) (node (lf 999919527894007962) (lf 9371981927318366765128) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 87970863185940) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638229) (lf 981894679258415176) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1144024264971190316) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 1144050653250650208) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 8191210137324945391642) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 9060483083) (lf 8191291225207982391364) (lf 1597587)) (node (lf 101166882275464) (lf 1144042956669141003) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772278987) (lf 1116991671688233012) (lf 15772278987) (lf 15772278987)) (node (lf 811059) (lf 999887087334047752) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 1035913685262712860) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 1053962166686400536) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 8634031095177303195712) (lf 1744981) (lf 1744981)) (node (lf 1153061708850118878) (lf 828743704692031500) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 117110136283283) (lf 1116991671687872523) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559197) (lf 8634103132980131954716) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451415) (lf 1035944469373648980) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 1071938082557460500) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 1117009263874179083) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 119853210615852) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 1103489670912180246) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 104465953980478) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 109960491499544) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 125351036813336) (lf 3288703013) (lf 3288703013)) (node (lf 120959836651660) (lf 8633941017687197483062) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007253) (lf 8191102041038283653128) (lf 2007253) (lf 2007253))) (node (node (lf 927837190414745734) (lf 100064618266668) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11437260579116744491030) (lf 819740897712635932) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65427317907527) (lf 1144019866924875840) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 765699906978791436) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 1026920779659116598) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 1035926877187244076) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 1117012562409111638) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7010510428015306260502) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 136348770959446) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1144040757645852716) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 8190984947447971807240) (lf 131407411962027) (lf 131407411962027)) (node (lf 3440993) (lf 122056528953438) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 126452897726488) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 100062001020952) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 100062001283126) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 909828288926007304) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 126450682658827) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 7379517370382741323804) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1053952271081717832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 105562176749632) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171361) (lf 105558888153132) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258149) (lf 1026940568519573594) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 999881587628425238) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 125351037239303) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 8412580087702768582708) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182190) (lf 6493929528659879837704) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3162479) (lf 7305766428382346068006) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 999913478834339920) (lf 1138821)) (node (lf 11208532105) (lf 1144039658134208519) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 1035926877187522612) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248936113) (lf 693629116385280008) (lf 17248936113) (lf 17248936113))) (node (node (lf 1155085) (lf 954848891969896476) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1035944469373550616) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 9371999931821271629878) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 8191291192222633558024) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29138736029715) (lf 981883683873701940) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819259547) (lf 85768350122012) (lf 12819259547) (lf 12819259547)) (node (lf 1810645) (lf 981901273039814740) (lf 1810645) (lf 1810645)) (node (lf 3490073) (lf 7453250299084138692628) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 1035937874518523976) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 1026937269984591916) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 9150639028225121796196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 8781541976481743814682) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 85763786211339) (lf 936857581124190278) (lf 872488965)) (node (lf 10994466657705893576714) (lf 85764859985944) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314800843) (lf 9150611980239078457396) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007267) (lf 6493992579054663139336) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1053928081825431563) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 126450683084824) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 1026926274868330560) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1148553160883421374) (lf 7453151215494289850380) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117110136283269) (lf 864791188308672523) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356211743) (lf 9150620974244193681436) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658223678075989245982) (lf 8634103163766457532500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260711) (lf 8781343815899115896854) (lf 3260711) (lf 3260711))) (node (node (lf 12886220956) (lf 119856096297046) (lf 12886220956) (lf 12886220956)) (node (lf 125908377182403) (lf 1117012562409111596) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 5460866824533992112136) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 114361558630480) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 9060401176) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 864790088797028376) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8043681236124437119030) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 828755799051681800) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 105562444922924) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 85767678689308) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672278) (lf 9371972915721065496640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 909815095054909452) (lf 3318163) (lf 3318163))) (node (node (lf 10134634630) (lf 1035927978913873974) (lf 10134634630) (lf 10134634630)) (node (lf 1144019871287656622) (lf 864791188308672556) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15772459235) (lf 128649974775894) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 891813891356016662) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 119855827910746) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 7379517383576880857140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139946) (lf 6124985639985762959368) (lf 130857656139946) (lf 130857656139946)) (node (lf 3391845) (lf 7453250307880231714852) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 900825483422728216) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1116992771199778870) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 136348770959404) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 8043645193033766928412) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 8486484168583169130568) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 720660612706942996) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1026926277485690944) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 1035933474257109036) (lf 141300197630113) (lf 141300197630113)) (node (lf 125909316706469) (lf 8634103167064992415834) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 101165808435226) (lf 3506497) (lf 3506497))) (node (node (lf 56628540203047) (lf 126450683084811) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 900818887292551220) (lf 57729796874311) (lf 57729796874311)) (node (lf 110621361574202983892762670) (lf 7305586267904576503816) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3309935) (lf 999890383721447462) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 999903583229689918) (lf 286725)) (node (lf 88859811120685952352403462) (lf 136348770959456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 9150485879449511854132) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 720660611901636616) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490069641) (lf 85764859985931) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 1053947873035026456) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 9371927874227233570870) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 7674728314962298044424) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 864790093561856052) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 8043681221830785957916) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 1053952271081799752) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 792721505279934484) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 109956934729772) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 9372063002007264231514) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 7453223280784909303834) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3441023) (lf 8191246185913173721150) (lf 1204359)) (node (lf 11879620745) (lf 1117019160485757030) (lf 11879620745) (lf 11879620745)) (node (lf 58829979639883) (lf 8412697181293080428596) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973613744) (lf 792721504474628104) (lf 15973613744) (lf 15973613744))) (node (node (lf 9887652997285959254020) (lf 85771235803164) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170915) (lf 6443155480) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 9150485886046581620800) (lf 5839151123) (lf 5839151123)) (node (lf 141304358887647) (lf 5534689831825006821388) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 29138736029701) (lf 1026919677798285323) (lf 29138736029701) (lf 29138736029701)) (node (lf 104466222497946) (lf 8412697168098940895260) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825498701915) (lf 1144030862041071700) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7305793440084505690132) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 116554004594699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 119852807929900) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 9372063010803357253738) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 999889287967916068) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 98965106622488) (lf 1071978764487688286) (lf 2483134469)) (node (lf 15771984035) (lf 98959536521240) (lf 15771984035) (lf 15771984035)) (node (lf 14027415693) (lf 9150639001836842729524) (lf 14027415693) (lf 14027415693)) (node (lf 2023603) (lf 6272640657369000624136) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1144000076319801372) (lf 1433745) (lf 1433745)) (node (lf 9002857884217955877012) (lf 1117018059967332376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804037) (lf 8634058116775067467840) (lf 14832804037) (lf 14832804037)) (node (lf 17249018049) (lf 6051225687487578062860) (lf 17249018049) (lf 17249018049))) (node (node (lf 7822230220957683957892) (lf 954863182198259723) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732696719620923834398) (lf 864790088797028396) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 139652943790286) (lf 9371981933915436531796) (lf 139652943790286) (lf 139652943790286)) (node (lf 3244331) (lf 855771900197453846) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 126452897726550) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 136347495694380) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598311496) (lf 6124949611188743929864) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3490139) (lf 891820489096872004) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 9060483096) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1026919677798285336) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 954863183003811894) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 828759097586614280) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 9328836652) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 1053928081825562652) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644735176) (lf 954873077937373256) (lf 16644735176) (lf 16644735176)) (node (lf 3383707) (lf 8781388846397831544844) (lf 3383707) (lf 3383707))) (node (node (lf 153933305774088) (lf 1116992772475125814) (lf 153933305774088) (lf 153933305774088)) (node (lf 21475369008) (lf 100062001020972) (lf 21475369008) (lf 21475369008)) (node (lf 15504007331) (lf 1144039658134208598) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 8191210135125922136086) (lf 3408183) (lf 3408183))) (node (node (lf 10773348923200854310916) (lf 1035947767908483083) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 8412535051706494795828) (lf 127007486189767) (lf 127007486189767)) (node (lf 876589) (lf 7674512142180183867400) (lf 876589) (lf 876589)) (node (lf 3178857) (lf 882806693175001126) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 909835988728627270) (lf 286731)) (node (lf 15503581351) (lf 1035953265466703883) (lf 15503581351) (lf 15503581351)) (node (lf 12101532530700077023240) (lf 8412670159695316156468) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 140203773485287) (lf 6493947543058389352456) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221195) (lf 810733704162213916) (lf 221195) (lf 221195)) (node (lf 1450159) (lf 1026930672914726936) (lf 1450159) (lf 1450159)) (node (lf 1712335) (lf 8486529194683838267446) (lf 1712335) (lf 1712335)) (node (lf 2105565) (lf 7674737322161552801800) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 900818890580885556) (lf 10403111059) (lf 10403111059)) (node (lf 1116998273120780468) (lf 8043735265026314502172) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999920078253867162) (lf 9150611991234194735176) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 891800697082265620) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 109960223178824) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 1035937872303685676) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 1144039658134208608) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 891813891624452122) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 98965106622475) (lf 891820485338775620) (lf 1335435)) (node (lf 101166882275492) (lf 1144040757645852683) (lf 101166882275492) (lf 101166882275492)) (node (lf 99740291233317385788735498) (lf 1026919677798645812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 891800696276959240) (lf 974931) (lf 974931))) (node (node (lf 702640716170477700) (lf 85768349646859) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 139646433148952) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 954868680561950784) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388927) (lf 6124985642184786214924) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 83418980732527781374738436) (lf 1053941277911760948) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548469) (lf 1026906483659112476) (lf 1548469) (lf 1548469)) (node (lf 53332690001951) (lf 9150566961834990714964) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 909808495569223700) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 1026937269984591883) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 128649974693932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846534) (lf 1103490769484300296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375445) (lf 91270203375654) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 105562176487448) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 116553870049304) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960239354052) (lf 8043645207327418089526) (lf 120960239354052) (lf 120960239354052)) (node (lf 1108019663920054450) (lf 7305658325498614562824) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433735) (lf 98965106622508) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1117021358502264856) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 1035933474257371200) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 7305604284502109274124) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 981884780365135883) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114341567) (lf 981883680853491756) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818512) (lf 1026940568519524438) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178801) (lf 87970997403670) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 128649974693899) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1144039658134208556) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 108862389420102) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 1144013269854748696) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 9150539923744552026166) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 855785093397463048) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 125351036813319) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2031816) (lf 8634031099575349706824) (lf 2031816) (lf 2031816)) (node (lf 3293449) (lf 936849886958714892) (lf 3293449) (lf 3293449))) (node (node (lf 10404368998033204142090) (lf 105562176667712) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115691389089) (lf 1144014369366392876) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806309) (lf 1117021358502264918) (lf 6778806309) (lf 6778806309)) (node (lf 3277119) (lf 891795196571336726) (lf 3277119) (lf 3277119))) (node (node (lf 12148056197) (lf 1117012563684425818) (lf 12148056197) (lf 12148056197)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324327) (lf 6051207670890045292552) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 999900283486847014) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 1071965575314260038) (lf 548899)) (node (lf 8486322024707295297670) (lf 1117018060974129252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 981883680853770292) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452495) (lf 7305604282303086018568) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 864776894657298443) (lf 1269899) (lf 1269899)) (node (lf 12953460881) (lf 116554004594712) (lf 12953460881) (lf 12953460881)) (node (lf 1712273) (lf 9150620988537844842550) (lf 1712273) (lf 1712273)) (node (lf 140753864720572) (lf 7674755336560062316552) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 14161240211) (lf 954862086377865268) (lf 14161240211) (lf 14161240211)) (node (lf 12685041819) (lf 8634031075386093895708) (lf 12685041819) (lf 12685041819)) (node (lf 14832853205) (lf 9150639012831959007304) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682645) (lf 109960223260744) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 116554004594732) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 8634112179761805312100) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424585) (lf 7674728324857902694426) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597603) (lf 136348502523915) (lf 936856481612562500) (lf 1597603)) (node (lf 101166882259080) (lf 1144050653854679160) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698504387) (lf 1144013269855109172) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 87970057879560) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 1035913683047514123) (lf 647185) (lf 647185)) (node (lf 29140480991253) (lf 1117012562409111576) (lf 29140480991253) (lf 29140480991253)) (node (lf 186922681647172) (lf 9150539929242110165056) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153061708850118846) (lf 7010429357724455305228) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 99516339626117) (lf 1116991672963498036) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 9150611967044938924060) (lf 12685058205) (lf 12685058205)) (node (lf 69825364418639) (lf 1053958868151566420) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 720660612841160726) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 1117009265149542484) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 1026940568519524396) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 134702523793446) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 107764488863812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 116557292929048) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 128649974349848) (lf 3288702989) (lf 3288702989)) (node (lf 120960239304844) (lf 9371810780636921724982) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007221) (lf 747672311913824264) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 100059182366731) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 864776894657429532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 8486529200181396406336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 101165808320524) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325175) (lf 1053941275965161516) (lf 17114325175) (lf 17114325175)) (node (lf 7181492323) (lf 1144034160575987798) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 7305658333195195957270) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 139647037456470) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 1117021358502264876) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 5534689829625983565832) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490145) (lf 1071978767843180638) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852209157) (lf 126453166161944) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819243183) (lf 1026920777309929496) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1026920777310191670) (lf 13893198023) (lf 13893198023)) (node (lf 17114783927) (lf 936849886690279432) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071633) (lf 126453166161964) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 8043600157037493141532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1117002666804428872) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 6124994653782087483412) (lf 3244301) (lf 3244301))) (node (node (lf 14698127515) (lf 105559559241739) (lf 14698127515) (lf 14698127515)) (node (lf 106115557105825) (lf 981890277923356716) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 1053962166686449754) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375425) (lf 1071939182069088278) (lf 3375425) (lf 3375425))) (node (node (lf 1026919682161262724) (lf 125353386082400) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 8486367063997741006900) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3244399) (lf 855775195645329446) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 114361558171728) (lf 1204357)) (node (lf 12416589991) (lf 1144039658738401380) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 1053941275965440052) (lf 13490495625) (lf 13490495625)) (node (lf 16040730801) (lf 8781343808202534502408) (lf 16040730801) (lf 16040730801))) (node (node (lf 15944059559941) (lf 954848888546885643) (lf 15944059559941) (lf 15944059559941)) (node (lf 3557187603) (lf 1053958868151468056) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 7822320312737077985344) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 936823496263729160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 29139004465171) (lf 981883680853491723) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819194011) (lf 1026906483659030556) (lf 12819194011) (lf 12819194011)) (node (lf 14832803997) (lf 116554675699796) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 765693307493105684) (lf 3522841) (lf 3522841))) (node (node (lf 6936696433977169445004) (lf 1117002667811340360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 1035944469373550636) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 9371999957110039068772) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260747) (lf 936833391868379162) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 85771235328024) (lf 999907975907491910) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 981870486713761816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 9371972909123995729972) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 1053928084040663068) (lf 647215) (lf 647215)) (node (lf 169328347742228) (lf 128649974775832) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681532436) (lf 1035933474257289280) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249067257) (lf 7674512144379207122956) (lf 17249067257) (lf 17249067257))) (node (node (lf 810733704834072708) (lf 864791193341919286) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 69823350956087) (lf 9371981903129110954012) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967062734) (lf 9150611997831264501844) (lf 14967062734) (lf 14967062734)) (node (lf 3309863) (lf 738678309885607958) (lf 3309863) (lf 3309863))) (node (node (lf 105563922071696) (lf 9060483158) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295834821) (lf 1144034160575987756) (lf 14295834821) (lf 14295834821)) (node (lf 66527500755017) (lf 5534653800828964536328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 122058140024926) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 5771558923) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 954862082686615576) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 8412616117599299239990) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 109955994976263) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 981870486713892892) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 9150620994035402981440) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326211) (lf 87970326315020) (lf 3326211) (lf 3326211))) (node (node (lf 12215050374) (lf 1035927976698888203) (lf 12215050374) (lf 12215050374)) (node (lf 1581121) (lf 900819985864507436) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 136347495694422) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 936849887629803542) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 119853210615819) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7822239241346715402292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857655943338) (lf 828743704423596040) (lf 130857655943338) (lf 130857655943338)) (node (lf 3359079) (lf 891813892295540772) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205138888510980100) (lf 136347495104523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 981890277923356696) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1144014369366655030) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 7453340364479616499720) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 139647037456428) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 8412580074508629049372) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558295504352788506) (lf 8634058121173113978952) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 7453178241490100633620) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1035933476472012864) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 1053947873035026476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134155788370116) (lf 9150612001129799385178) (lf 134155788370116) (lf 134155788370116)) (node (lf 3522881) (lf 882793498230161434) (lf 3522881) (lf 3522881))) (node (node (lf 10846928735012479320070) (lf 128651921014880) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 8043681235024925491252) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943847) (lf 7453160220494521352200) (lf 16040943847) (lf 16040943847)) (node (lf 3342703) (lf 8781650069469870669862) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 891820490707484740) (lf 548869)) (node (lf 11745419427) (lf 139647037456480) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874249) (lf 9371846808334429126708) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 6051225685288554807304) (lf 16040911023) (lf 16040911023))) (node (node (lf 900799099506311300) (lf 85771235459100) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622125) (lf 1144019866924613656) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252492816) (lf 1026920777310273590) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17249018041) (lf 8191237149027105013768) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403094675) (lf 864790088797028363) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184565) (lf 8412616103305648078876) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 1117002666804510792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 101165808386068) (lf 3490065) (lf 3490065))) (node (node (lf 156132597465100) (lf 1116998270033264704) (lf 156132597465100) (lf 156132597465100)) (node (lf 4765294659) (lf 981894675969933356) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616163) (lf 1035953265466703968) (lf 61029942616163) (lf 61029942616163)) (node (lf 3342661) (lf 828753601236353050) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 3506559) (lf 891817186803892286) (lf 1335431)) (node (lf 12416491657) (lf 1117019159478976523) (lf 12416491657) (lf 12416491657)) (node (lf 12175256455500754599946) (lf 8634058110177997701172) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753461969072) (lf 101165808287752) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 9731940485) (lf 981870486713761803) (lf 9731940485) (lf 9731940485)) (node (lf 12148170899) (lf 125351037157400) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 9371846814931498893376) (lf 6107586627) (lf 6107586627)) (node (lf 141304358887615) (lf 5682263784414951669772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801155093) (lf 1026919680415924276) (lf 46732801155093) (lf 46732801155093)) (node (lf 103366039781530) (lf 8634058096983858167836) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332690034719) (lf 981901273442500692) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 882786897804951572) (lf 3326235) (lf 3326235))) (node (node (lf 8117414157133615890572) (lf 981901276059746388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042054213) (lf 6443155500) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 1103463281693196296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 101166211137574) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 98965375057944) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 100059182366744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13624713357) (lf 9371999930721760002100) (lf 13624713357) (lf 13624713357)) (node (lf 1859795) (lf 6494001586253917896712) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1144000075715018763) (lf 1695889) (lf 1695889)) (node (lf 9002857885867424645268) (lf 1144039658134208536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 9150566950839874437184) (lf 14832803989) (lf 14832803989)) (node (lf 2105537) (lf 6125012663782550487052) (lf 2105537) (lf 2105537))) (node (node (lf 954862087519248516) (lf 100064618528822) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732696719070564040734) (lf 900818886352863276) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 193520556818512) (lf 9150639019429028773972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 891800697216483350) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 126450683002891) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 139646433230892) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 6272523563778688778248) (lf 1925227) (lf 1925227)) (node (lf 3539291) (lf 107762877792324) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 6442647563) (lf 319495) (lf 319495)) (node (lf 4228243499) (lf 1035926877187244056) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 8412670160794827784246) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7305703361494888349704) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 119855827861548) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 1116978477548273692) (lf 105015642841255) (lf 105015642841255)) (node (lf 1736904) (lf 8043735289215570313288) (lf 1736904) (lf 1736904)) (node (lf 3178761) (lf 828753600296828940) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1144014369970962486) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 1026920777309929516) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 1053968763756265558) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 855766399552307222) (lf 3424567) (lf 3424567))) (node (node (lf 12148056227) (lf 1053962166686400523) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 8633895980591412068404) (lf 127007486173379) (lf 127007486173379)) (node (lf 827437) (lf 666607518621007880) (lf 827437) (lf 827437)) (node (lf 3228009) (lf 891813892429758502) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 936857586492899398) (lf 548875)) (node (lf 15503646887) (lf 1035953267949748324) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 8634031088580233429044) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411994831) (lf 828747002958528520) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 819740903148535836) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 1053952271081603096) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 8634103147273783115830) (lf 14027448521) (lf 14027448521)) (node (lf 2105533) (lf 8191246156226359771144) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 900818886352863243) (lf 12013723795) (lf 12013723795)) (node (lf 12819341491) (lf 954848889352650780) (lf 12819341491) (lf 12819341491)) (node (lf 999920078253801626) (lf 9371972920119112007752) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 909815095591780372) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 109960491614280) (lf 103914386186389) (lf 103914386186389)) (node (lf 6644359235) (lf 1053952271081603116) (lf 6644359235) (lf 6644359235)) (node (lf 57731273252903) (lf 1144040757645852768) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 909828290133966874) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 7674755369545411149892) (lf 1597579)) (node (lf 96768164659336) (lf 1117021359509012586) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198019) (lf 1035926877187604532) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 909815094786473992) (lf 974899) (lf 974899))) (node (node (lf 139275) (lf 1026906483658555403) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 119853210615832) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 8412670166292385923136) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 6272559594774731063308) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99516339626131) (lf 1053941278180196404) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548445) (lf 1053928081825988636) (lf 1548445) (lf 1548445)) (node (lf 69825498701903) (lf 9371927890719907987540) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 936830093333495828) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565910847266820) (lf 136347495612460) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1108016365720846502) (lf 1103463281961631756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 891806195445710890) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 105557411430411) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 5771722776) (lf 3020251149) (lf 3020251149)) (node (lf 114362766885004) (lf 8412580088802280210486) (lf 114362766885004) (lf 114362766885004)) (node (lf 2040053) (lf 7453232278088559411208) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 98959536521227) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1144042956669141016) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 1053947873035288640) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 100064618610742) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117047) (lf 98962489376812) (lf 140200686117047) (lf 140200686117047)) (node (lf 23623114832) (lf 1035947767908483158) (lf 23623114832) (lf 23623114832)) (node (lf 3211569) (lf 1071944682311630870) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 136348502523990) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1053968763756265516) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164155175485482) (lf 7453115184498247565320) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375457) (lf 111061412675658) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 125351036649483) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 900819985864507416) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 9371900852629469298742) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 882806691161735176) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 125351036813323) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 9150395794262824747036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644735176) (lf 1026930672914841672) (lf 16644735176) (lf 16644735176)) (node (lf 3326217) (lf 101164465848332) (lf 3326217) (lf 3326217))) (node (node (lf 10404368998033136959498) (lf 105558888153099) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691323553) (lf 900825483422728236) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 1144042956669141078) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 8781541974282720559126) (lf 3309887) (lf 3309887))) (node (node (lf 15369412773) (lf 1144034160575987719) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177416278150) (lf 8043645206227906461748) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438291535) (lf 6124994647185017716744) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441003) (lf 101166210678822) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 936859785516154954) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 1117018059967332363) (lf 11879637157) (lf 11879637157)) (node (lf 13490512009) (lf 98962489655348) (lf 13490512009) (lf 13490512009)) (node (lf 9372022478413690945710) (lf 7674539163777948139528) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1400971) (lf 864776899690758172) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 116554675683352) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 9371981917422762115126) (lf 14027399313) (lf 14027399313)) (node (lf 2089087) (lf 8191264170624869285896) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 98965106901044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684976283) (lf 9371900838335818137628) (lf 12684976283) (lf 12684976283)) (node (lf 1810651) (lf 9371999941716876279880) (lf 1810651) (lf 1810651)) (node (lf 3408153) (lf 8191102047635353419796) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638221) (lf 1026930672914726919) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 981901273039798316) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 9150621013826612281444) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 882790196339834906) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 139647037456395) (lf 999906876395864132) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144050653250650123) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 8486529193584326639668) (lf 15772246211) (lf 15772246211)) (node (lf 1666396739890462770) (lf 6125057697579801018376) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385035) (lf 1035913685531148316) (lf 385035) (lf 385035)) (node (lf 169328347856932) (lf 1144034160575987736) (lf 169328347856932) (lf 169328347856932)) (node (lf 186922681647124) (lf 9371900858127027437632) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708849987774) (lf 7231790286609372577804) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 117108525670533) (lf 1144013270459334708) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 9371972895929856196636) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1117009263874277460) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211559) (lf 7010456384819777716246) (lf 3211559) (lf 3211559))) (node (node (lf 105563922071696) (lf 1144030862645379156) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295802051) (lf 1035947767908483116) (lf 14295802051) (lf 14295802051)) (node (lf 9076870067985174806694) (lf 1103490773510832196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 108864000491590) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 116553869885451) (lf 11074117765) (lf 11074117765)) (node (lf 3020201997) (lf 136347495268376) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 7822320307239519846454) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 100064886702124) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 900805692213264412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 8634103152771341254720) (lf 65426780905495) (lf 65426780905495)) (node (lf 3285391) (lf 882793497290637324) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 1026920779927552054) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325167) (lf 1116991671687872556) (lf 17114325167) (lf 17114325167)) (node (lf 7181459523) (lf 125351037239382) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 139646433148939) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 1144042956669141036) (lf 56630687883331) (lf 56630687883331)) (node (lf 129207851638955) (lf 5682263782215928414216) (lf 129207851638955) (lf 129207851638955)) (node (lf 3514795) (lf 130852622024808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 128651921014808) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468655) (lf 1035927976698888216) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1035927976699150390) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 999900281473581064) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 128652189450284) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 8412535038512355262492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1144024264971305032) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 1026926274868150279) (lf 14698111123) (lf 14698111123)) (node (lf 106115288670369) (lf 105559559241772) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 1117012562409160794) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 747685509408800794) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 125351037239307) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8633941016587685855284) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538449985582) (lf 7010438362724686807048) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3260783) (lf 8191246172719034187814) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1071971072872398928) (lf 1335429)) (node (lf 11879637129) (lf 1144039658134208523) (lf 11879637129) (lf 11879637129)) (node (lf 14027399305) (lf 1116991671688151092) (lf 14027399305) (lf 14027399305)) (node (lf 17248690353) (lf 738678308946083848) (lf 17248690353) (lf 17248690353))) (node (node (lf 24740957921293) (lf 954848892238331932) (lf 24740957921293) (lf 24740957921293)) (node (lf 3691405331) (lf 1117009263874179096) (lf 3691405331) (lf 3691405331)) (node (lf 5704933443) (lf 900825484362317888) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 999873891047030792) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801122323) (lf 98965106982964) (lf 46732801122323) (lf 46732801122323)) (node (lf 12013887643) (lf 1035913683047989276) (lf 12013887643) (lf 12013887643)) (node (lf 1810589) (lf 1026937269984608340) (lf 1810589) (lf 1810589)) (node (lf 3162395) (lf 891813891221798932) (lf 3162395) (lf 3162395))) (node (node (lf 8117288054694580748428) (lf 1144024264971190279) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 1053958868151468076) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 9372063007504822370404) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 8781587012478017601562) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 9060057112) (lf 8781650087062056714310) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 1053928081825431576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 8634112153373526245428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 7453223270889304653832) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 1116978478555529244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101716973625493) (lf 139646433230872) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804051) (lf 1053947873035206720) (lf 14832804051) (lf 14832804051)) (node (lf 2105599) (lf 8191020978444014092300) (lf 2105599) (lf 2105599))) (node (node (lf 954848892909928580) (lf 900819990092513334) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956079) (lf 9150638988642703196188) (lf 69823350956079) (lf 69823350956079)) (node (lf 17047478490) (lf 9371972926716181774420) (lf 17047478490) (lf 17047478490)) (node (lf 3326247) (lf 747685509140365334) (lf 3326247) (lf 3326247))) (node (node (lf 12886220944) (lf 6443155467) (lf 12886220944) (lf 12886220944)) (node (lf 15369576645) (lf 125351037239340) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 5682227753418909384712) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 12349341800) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 9328836632) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 98961818288152) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 8633977046484216512566) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 109960491499564) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 85768349777948) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 9371981922920320254016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3449251) (lf 6272631652368769122316) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 1035927979182309430) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 954863182198259756) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1035953265466703958) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 999900282413105174) (lf 3506485) (lf 3506485))) (node (node (lf 29140078338083) (lf 1026940570868416602) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768226848774) (lf 819754093999734836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207784521898) (lf 7231790284410349322248) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408231) (lf 828755801064947750) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959384) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226791) (lf 105559559241752) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 981884780768084022) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 8191210127429340741640) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812111379) (lf 139646432804875) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 8486367050803601473564) (lf 12953526455) (lf 12953526455)) (node (lf 12765570287405265141786) (lf 9150566955237920948296) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 738678309751390228) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 1035933474257109003) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933595545760) (lf 1116998268757737516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134155788370084) (lf 9371972930014716657754) (lf 134155788370084) (lf 134155788370084)) (node (lf 3547567) (lf 891800697484918810) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 128649974775819) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 900818887963639860) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 8191029983444245594120) (lf 17114718443) (lf 17114718443)) (node (lf 3482023) (lf 891813892698193962) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p33177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a34349837ca34314ac5d247a18ee61e828cfc49108991c7e40c871ea207440c102512f87f644ba3a1c743047d418e0299062a33b09243a6470184fa185a0ffc06703fd02fe38080bea33703dc23780d2a33303dc8cbc47101a51bc637880a2a1c71cec37346fb817e438c37d5195851a034a8c9c7210f15464684485b6a2ef0e2c8bb4d519b0635d42958d50a22b445405f510184ca44028c7c0f723151e6640d8798a317025c13880d2a237018c05f86fb10321b9c03e800522411e3605f911b02a91bfe05f86fb0dfe206440486e70f1a462c1ed443f813210fa8c6c06f04e6034a242c4030909462e003807c8e270b3c38951898076028a381c0bf0e061f2c3fd85f88e8b45043a2518781ba11848b9518388b2018c1c59182a30b018c8c1c3fd07b9460606e84670b1e45ca8bfc49501a51c1638280bea2fb1a641a3517b817e1bec40c86e700f945e626484eea2ef17342165175a2821e9a8b9c3ff2263018c89851718df602fa890d10303fd1fe63fc80be900720744018636a21b018c886408180c60202886c03f00f11cf603191108e27018c38987cb0e7a07f4008800522191c4e03186ed0e26448288ad11504051fe6380876d8ff21db28b7c70f0e451b3e00b80bf0d9e1b323a4c7cb0e9145b613b861682b701b40ad478590121e123c9c7730f251bc637880be8dfb1bf405f46d7817e1b5c0b4516b84ee18828b4ca9d06c9459e1da9060a2cb450437a51638942148c27c423b811e08ea89bc7ab0ee61be258ac09301d244da54ec80f0ef128fe51f8121024e2c5251fca9d025628fa87bc49d21ed1b8637087b2a2c342642a4515f8cb219fa8aec8230f8320743e0480f9022203a8adc703017d45663de87d7104d1ebe40e87aea2af09f43115155a1d20ada8a9c6630a561a7a8a8c7610efe205c827514f85220df28a6c2b722971d843bf88170d0145262f38cd6a1fb039c87e481f9042207c875514788e6034a8a2c47f0a811b6e07286da8e8702fc36787428e8320643a05143838e165c102473990121ce28a0c8090dd544e60339138a27f019405f911b02ad1b4e39c86d30fea17d289ed0e90cfd1d3e3a1874f051144ee027907ea27300f403c46f390361bca89bc057015944d6131874ca24f023c03381c7224e08f439b911990361d0a88ad1190e711cd603391268de31bec40c86f08db7024c02680ac8d971cd439e86cb0db61b9c3c89114a2671bfc05f5131817e1bec37f86cb0da61b9c3c69115a22a01f2897c0bf07ba1bfc896c8090f1944ae39e87cb0f2144a63a98288a24f071c0ff5125871613541f0512381ea06fa3a6c0bf0df61b2c3a68288a24301e400181528e9f206c3a7511f8132447623680d2a22f445c05f470f90121c3a88dc70f2233202437f51178e0241ec0a947538db61d4a88ac00707b9444e2f68b52a1fb024c0c890fc8e172064385511180f243fe05f90ff0dcd443e1ae828a8e4b1fe43925109a2121cd23c4c8190e691c8640d87208e7720643c446d78e421b3e40d86fc801305ac39087250d9e1b5c37e879d017e002421347118e221fe439d510d82a601e4885c70b22132064373470990361c22883c291070541d604c9074a20b1b6c39e47ed903a1fb2881c73d017e1b6c3815101838e07f287fc8190df543f602a80aca1f7415c33e50f983de421a82dc65920b51da635f86050d691b8e3718768a1ef12dc87ac7b30d021b863708814a1e7196487586e58dca207a878c2910d8e18a2877c0a908a943b632d85bd0cf943ae32c869ea1d320343acc81d0eb1439e4068680a1bb195486e46e58dca202c34050e5850a0d7a871c6cb0f46121a870c49b096d437e33383d509b1437615082c2a1b703442a150d982320ae286bc64f0d861a2286ac81f0dca1d5c15c50d38eb61522868c6350571433e32c8680a19b074401b50cb8a92126c3e990c98f6212da863c7d50dc21dec1b050c58cca1a7a861c77506c143063ba876390421d8a3adc7af103a1f4236fc75b06c21b7c3bc50bf903e20843ab50bd85320ae285dc5170d2942e60a882d6900b201431b47b190221ec23dfc7bf10421ca285bc66d0d691c6e370871aa16b20843df50b38dbe1d9c16b50b18f5a1ede41087b6a15f0c8c19282af048d42b639690ab90221d6a147c295051e034a854c1d904fa091a853c66b214b054426d50a384f2091a850c51b0792113284fc5170872113284ec67d2137151c84cc80f10221f4a2bec6510af9425e35e8688a12b199419e82d4a127126c25a509186460c9c847c097039e09ec123508d88f614f2845c34d0645422604c8475073210fa843c655060a0cc41605085820a04f2841c2890e6a20643a65081818e06e21f4c07107d141fe03580ed010d41f63c7907b8ff21c4283cc32d05460b020e9c0cb019e00da0e8c1d103a6193283bc07108ea0fa283ac477087d41ce03580f5083e021a838c6210c5209dc837c47f01a541b6238853c8a9714942a5506b81da01ac20e8086a0d3030c0de50678caa07bc2c1506588de01c4207839107d5418e03580f10836021a20ac46f082a0fa2830c1f303d600da82fc51f0d291f6e40e87daa0bb16a4824505b8cfe416634e905790164156410881ea0a719743405051822a05e2827c65f0d01413625584ad006d412e340862f056d41260ea82790429411e29184a109ed) (ReplayFast.packedGroup 6 0xcbc28c9243144e49a63279268a4d70e641f552698d861a52933c5250a9149961518326a4c712a426552618d8e0a44311525f8a56152292ec299067a0b5a92dc3c90b01490e92189faa4b3156c2ec5257866e0c8a92ac5170872142a84cd0990d01494e2ad924f878615f2921c729145a490c92752518abe00da927c729145a493632c924ba2c21a02924c68f0c41491e29284faa48b023404892232193127486487c2a48714ac4e352378a3248da883c6c7220d490636386948e531afc394523f826e132a91ec55f0aba00da91dc4a90a1548e632886948e531ca44fd523782ea143291ac60b01a548ce479850ca4631a04510ca9d06c125fe09c82c492bb04ac0c248f386261a52394c8f30e52147c45a4729944225fc915872f0ef61ca485a895d141b0cdc1b0495d91e6257404680910d6e14845064a2191e625740468091069a1adc290922b0e5242d4506c4fb0a2e2792479c95d24622834328869511e61794510855b0bfe176c18886b4a463179c479522f8ab615fa916c1cf048d48ae046808b030525764e3866d144e19d44ae8639011a0244045904f101a1cac3e0904713ca48b434a8519245548b6046808b065e48ae0c188b4a453458c913c7c3244b203c3405223893a13f2910c0670f2244b48829133001a07fa90fc09108ca1f5a7c9c09301ce034a7b2c5170a213ce61c8841107d13cde79b81a91ec93cde79c8f3703623e4a79cc1af035606cc79c521d81ea06f27b2c1ad03563d9290dc38b07fe438e1ee90e300f9141e23d85070a79486607a9196a42f019426a880120fa055a90ac04101ba101403e52138ac21762908c10d02b1483e283905083a319340e880370aba07d20a9c1af059e054a906c3912381482e373807c8ebb15a43ae52098066042408583f1240f167c2d2864ca40b147434a5203873a0e6c32646d7811e099c36b5201866a0b023a1c08f04ce1d0a8ffd10903fd47f640e81fe86eb0dec1ba8694a3f7050c28e81a28337066c36d51f988260fa28fbc6090d6547d624e84f6a3e744240fe512ba25608028f8c2a1058147be20b8086a3db11ec1f851eb872246fa8f4c03b0806479e03d9165a2ca02828f2c61b0d29478e2ad857ca3c317fc2ee46d38da61cd28e9c35b065e474a8efc06d01a5477630f8694a3b713c40b751d98a361a528ebc1ab02d147561ad91d385520c9a8e8c2752331473e2b085dea39b0e1c1ed51cb8c02034a8e4c15b00660fa28e3c25f0b1a17d2837c28320dd471623d83eea387156c2ef512ba2560f7a8e0c47b07d146fe23783e8a37b0adc3ac877706bd1b560aa907b0da946ee00383daa3731a3c314508384be163484181fea36f13540ab51b58e4205a28d9c2830c4546c62ef855b0ad207d28d7c39107e146b62c283f0a3571ac42a2519b83a207d28c4d14100f9461e36e8756a30b163c40e8734a3030e1c1ee5177850645c623e80d2a287124431451298d620a0c1ad51278062043c16181f4a24b1ef431b5121a28201e288ad1290dd91d163a28078872b0e5c1ca864c9043117c24346a785061a9c1ad474f8ec61d5a11ec25d049207143a7823c85eb1f542a342ed85da191417a481da2560f72004c09100111bc604586f09037019c890481980ce4452408c091230d202612f91808d9701a4365448581be1212403c09122ed201603491429003118c89247ff8a3e06e23fec07123351fee22d91848fe7022c8c447f184ca449a03ec06300f901e6031807880ff018c03f407b80c601ea0b4c08d02d107f603381fc8147022c05140a58116029211ec08f047905ae046816a82df02340b743dd80d20f72214c09108510f6e03483da87c301a41f043df80d20f7a0b6c08d02d908060338200840b019c102420380ce080a0abc06502ad0556032815482a701940a944278122109a215c0910855028604580a0847f023c11f442d812210b23f3c81110091eee40887ba8f2b20443ca476790221d9a38cc8110e311cae40e872a8da3202436847e190121f9a399c8090e651f5e40c91708d932064364479790321fca3bfc8190f2d1df63bf877c8ec31dfc3b047318efe1cc238ec77f0e39038e3eb80e28fab1f5c3ea47c58fae1f123dec7d70f791ece3eb87b28e5f1f5c39747dd8ffe1f8236ec8210db91dce41087dc8bd31dcc2f447eb8ee61ff23f4c7730fd51f363b987cc8f571dcc3d547878ee61e1a3e5c7cb0ff51e0e3e587e88d9b206c366470790361e0a31bc8070c6d1b7640086368bd31fc42f440e38e0e038a00bc6dd002d1b6636c80168dab1b5400b46d18da2005a366c6cd002d1b263648016a27306ac1338342a203019c88050a9812e42a2851c0972145425e3279096882b01c420a457f8ca215fa162c65505894176037905c842b01bc10a4247812e091a1f5c07107d50576036815c810f01ac04340ad812602b22c1c6510b05160632885808997194c26542c38caa0b0a163c655058d0b0632a82c08d13193c3445051812a41420bcc09502f10fb603883ec87df01c41f750798caa41e283bc39920ed41ae029906aa09301bc824475d8ace00da375c6eb10121d44145474b8eba1ffc3a5419f81ba44e20acc06d02b106760cf869303393b6e76d817d1e1d1fe60878328868f1fe41a351a98c82177a1f8c07107e11dae387876aa34f17fc8d2c6bf0d711dbe3e5876ea347)) (q (ReplayFast.packedGroup 6 0x640af830b037e3c4418481429e2f030c037806d00d6009400c8e531eae057c7f68f171f56050c18381be9ffb40e47fd8ff70b163ff281cd039207a163481f50398b1e165c8224ff980e201bc82190390b1e3fe2938d2710f9d4da633790d6a6cf01c4808536185ea1a7a1bfc96b10ca22049b0936510924da436292e50c8a216c1bf833726cd0dfe43280c306560c8c1bf8167037215340ba87d110c21f048b15369909221944b58881109a0cf49b3d0c505eb0bd4413536580de01b4338936385520bca9b0c96b26af22043429356a6bf0cf4862935d86be4d6e3be8828a6af01bc035830925ee0c0c422884d10920a6419e86650d3e208c41487590efa0adc9aa835e9e1314640ba81a092d725ac061866d26724bdc0df830300e201bc0358e211c6a38b42c78f091faf4d3c4ad4f098cda4ce418180c325ee06fc4b5806b1c663c240388e2d1c6a01bc710858f00da37ac16781511c521ac42da89c49e1301ac0388e2d1c6a01bc710858f00da37ac4248873059e16d43588e2892d74ce4181866d25ee0c24037806b12d62194426884926ae21124b5d339061219b497b83031e123f5c4b553598eb20ae24b5c06f00d624444d4894312d64d5e2a682990fa21f643ac877d056e0d949aac1dd050a08ba7ebc0250032050c06181bf00e201bc9aa81271e1a3c4c780858f1fad4d5648b891f1202126c2a69335214d3f5e9a78fd69f870b3c7e15353865e069a7ebc9f910e624a44ad89af0532049c2a682b921561f4a784c0c30cda4ce497b81bf060601c403684e3269e4d4c784887312b627140a88f4d07fe3d1a784d353018606fc03693551e9a4d4c06181bf00e201bc7e98fad1f9a165c1fc83d526823f5c7e3894702be1ac426482cf1e114d5606181bf00e216ec1ff840526aa3f1426483c91e1a057c436535587fe01c40368f46a6a7030c0df807100de01b4428893f131a266c9a8c1511e7e3d342c78f46a69f01c403786050b694d361968694a6970cd482f4839911220e29a4c5190d294d1e037806d06aa4d1615482f6a163136c85884b4a68701c47db534190e621441ea885aa67f01bc03682a105e54cf6038806f267715642d953398cda425a99bc667224a437a99ac7b70f9d4cce037806d069e0bb2998c49b265e42c4853532f824e4382996c5cd047d4cae12f9220a653097c40d53278d9607fa992c1c3264709b40ff5189a3121e9a990c04d01ca021a3c2c7850f354c7e23e83eaa3ef1afc8fb531d818e06fa98dc0c7018a1ac430b531981fe05f40b553178cea1ad298ac32f20bd4c4e279816ea2fb06cc137917ca62306a40808156a61f01940d8915aa61b039c0c580aca6170e84326530984ca0812983c11102b14c161e7930380b61602980ca210d054bfe3d88778a4eb056c17b489b865649d241cc83910aa04ac4224889a5fe2224093889aa5ff048c0908910a5fb01b40ad802b01a51efe3df8182a5f70cac34a52f98c0a19cc35952d78cb619f2317c62d0c5e4b5a967c675069e4b3a97bc30b25c94bd621c8452a5e715642be52f1854e04cc16243c78a4a13da1dac3b5078e00da977c33d06c1473e04c8097239d4bb67248fe507f23f9a975cfdf1fd217347f852e98cde4b928ffd1ff00f946a604c809723514b2609190e093b3179447d47698ce61da24e0d2c9110d26ee4dd89c10a4a2762973c1511ebd4b963628688a5c7147419992cca5c3147c22852c98132025c96452df852218a296ec1ef0afd4b363299240a297452c15c51518532048415c4f03a2a20ae2381c4650e053b4e04b92cd1da605f47814ed38126025c76952d1893a12da48ac099012a14549684859a5ba2454423812b10b12456091812112294b7641e888d024e227a85cc66b21714b6e3298694a5b3127409392d7896e4b5615c92d38ec21ed28fdc0930056006c04a91fb03394b462548510a59f1b0435b52cd812e02547bc52cb8076486e230921aa593179445e91c30bce22c2468c8d10bca24ba963c099012e4782962c65f258942ce8598824a58b0b5c961c6810dc6205a960c52509f14afe3f38824a57b17fc31352bb8c5618c426c52b98eb2095c15e52b783ae076432652b58d1e1a2c15792b38c9a076419352b1a08e4abe291926ca55b023c12e915a8d93019c0e186c8a55711941c5859707c14aa613581b322654a9e06c8dc0a54b198434e52a381e6034a950c47d07dd412e1b087770ef21d64407904aa53f0144043481f903e202a94ed28d01a60254193529b9442413a94cd15d09f13dbe07a80e71d790b6e7b68f6f0b1a3d52169c2d30c5e0b6a94bc5cd04794a562d48214a52701ec948d175090d4a3e2e685f6a51b025c13d80d2a51703f40808ea6a5131b3437452878eee0d82701ce030b9a37f23c6c0650f194a1607e817d22df06a40b4916f02a94a0e12581c704754a0602f8036a4ff0714126823aa4fb19dc326527b88d2162c1ee526b88ea49aa93cd0ab0ef149de1bf81950d2949d61a4927385520c82938d0550d35279624d89e4945b14ac8a989fb8a921f5441349e5a2a612dc3d88824828f1b1434a4141828e00740a049c78ab622d61df857c8e53279445a8729145a023404589fb138e14ac2a481830e561f42513c57d074a12d24f2ca2713ca27ec3948a2d24df02340488525248e49b63e087d10a91490e13d835a944f) (ReplayFast.packedGroup 6 0x1c4035818f1bc6369c6ef8de100d601c46ee8e2c9bbf369c0358de71bbe37747154de79b4e01ac1fb8de71bba38d2742c07100d63a147408e8d08023a42742cde51d120fd474e4de587f63a126d3c06b004a006432a86530286369a6f1cde5080a378c0388db91e5637747e64f1d8dce01e2051c25101453c66815840720593796038818f1bc63c946db8ddd1f89378e1ff83f9031e3c9c9df8fc71bbb4f349d045398a721f3438a4dd7859220620c7c3f3031e37740358f1f269e01b46eb84d51baa0ffc77c4dd79e524d3c78f83f31bae0ffc6eb8467278201bc0368f2f1e323be42248441089606c47968ec10716378c9558f329bc7035c048806f1e32033403080270f1644b43cc9133085209942e382471e39375e0358467278201bc0368061004a37946ea8ddb089211042258de30716379c2c788010f161e6421384f109e6375c79181792742069a794cf1f00d60ff41fd8de69e3f01c40358f1f1f1a4ed47944f8d831e0fcc6ee4f23804a0cbc0bc4f1f87e6063c9e084491bba13b4343869526e24e7a6eed1790d0e4ee20c7c3f327820e949a7807100de01ac014801926964f3c80583d10882377478f8f23031e400a791c06b00e24034290806f1f1a143c27989a7046207740f784bd123639963da8761057937769e783f320164d2c035934f1e46377403584411ce6112c9e08e79071601ac0368df5036201bc724846700c200942c788010f161e6421384f109e6383c0c7817923ba062473292a726553c8e1f9900b1e464ee436184eea01701ac03884c9201637729e7c06b27a24f4c9e78e74a7a74f441fe86caa7a301ac0388e71201e101c809534b80e21a3426293d327a24d2c78f53d380d61314346934b1bb94f4622483fd279f0ffc80e53cd818606540dc483188ce01840d884d510624f2e06e825f0fae1e34373800300f14f2685e8946a78f071c40d53c584ca49fa39ac2650e69207e40f915ea787197c89e90bca78300a400c86530ca20f429dfc025003219543298142a77b05d41548322a7774d1c4b052bba57616629a3c675268d4ee6264934aa76f39e41fb8e6ea76b37842038f2aa73f01c47864f339e6618649cf86948393072c0e486dca76719f436e880aa76315844fa93af8bc627f2742c3f71d094eb62ac857ea75701ac117534b804a00640a1813f0caa4d2a9d4c7990e6d1c4e1358712a74f21ec82d8880a74b4dc40df93a3889249029d0d39b26e249029cfd3711e254e763ac82bc8b6b0f2427745b18b6a19042d8539b818606fa805cf1f1e470ffc7915007a00e10141fc9012a00f401c1ff900aa7330fe48045397801e0f82801d1dd0465063e0128019031e0cb40a24fff9ffe092c80153959efe05f476c53938dc2424a9c8c6bf0d294e3e35f9238a71b01c40368f472717057c786537b8cb21a6a9bac4390bb14d5e0e19328a69f0b44871c3f309d9434e339934ea163458434150978716109a1b3c0cd06ce0d6a802c1a90e993f5e6ec8e059b8205f47024f4f8d8e4bea78bc0170f260f824b5c0c3037e4db243bd3851ce11b2e038806b1ce20fec73c42d190ee4014365896b02a20b44271893f09730c0c9b242d18d9621dc4b5815105a2057c78b80c3037e0dfc240807100d6009400c84e708420e947a784b926ae250a25cc49b21a612e27a7c02500324d5c4a7496b85a221dc365815f200a0dfc240807100d626344de84e30842268c1d285490eb612f2365c2d1200a3c5c06181bf06fe037c067807100de01b47a58f4d1e8e3cfc2a1845b0b1e1b2c7a2896b03fd3d1600a800521c525ae136826b1e9e1ac47a242d19e2e030c0df806d00d637ac8028f17018621dc0df837f090201c4037806b1fae0b240a8898d09c610849ba8e351c4238b41d2896b0b1e0b3c16890b126f638a27ebcf17018606fc067807100de01ac7198e351c4238b44b585430b1e425c1818fd6a6af4df40a1830326d9401678b80c3037e0dfc8028071080e40861fe8fcca00b01c40358e3507f638b243bd021200a1a1c1bf84810c4217fc43b85e5107d40869ab9005a6724d9478b80cd06b6033c42685431102212419e90049e130cbc7844f1786163c5c36286890cde25ac439936700de40847f65389808201ec1d587070dd14e1e1999204a70b0ff42019006a7031b9c39d83da9e2f1b141bf848100e201ac9c1938109c610841d2830b0d12195c337896b26ce3c5c85890218b1e4082858c95b135e271424d815121614e0e338830125c94e06362938106160dfc035868912d64d9c1fe83fb1d3d4e0649f938100da4bdc185896b1ebd4e060a8898ca6ff049c25e510da21a1b9c0fd87d6a6fb19c417e933ea37b0a648de537ba25216d29bcc33705ed25ae067896aa6ef1e0c2e25375818601ac9b7c1bf1c6525ae336854286ff033c4b5854306fd4db6036936b00d6389a9b5cf0702be3d0a459c929269622ca7fcc15f1eb90dfe061936f26d60dfc7fc936f208a4db40388fd31f960ffc4c6815126e70c0c49f536fa6de193c361851b0d2a3ef49b8c0c3037e0ccc0dc536f9ff2139a9b6c06d1e9541160358e329ff30dfc4b580cf0186138c2a18ff9208a4dae18581bea08b01b40358e33208a3d2a7fcc37f09c625ac06785431e2e01c4037806b26ca4da49b58ff920721874119536b819e150c036895b25ce2712822c0c3004a))) (q (q (ReplayFast.packedGroup 6 0x503e236857d281b0e8421f540b837e068a9d9c5550cb64eca2dbc6730b6d50261d083930af9501e0ec81cf0afd489e32c922727f1501614c918721791bc619f86f0a8070efc979532b8d0220343ac87af2655500696984b6a7ff455434153fd8dbe42f29e0d2312781432686493f8a07f14cc81f53fb8cde16b281fc3d5207d346e292852b1a35290e095812714854e769ce880ca7f312741e353ed82564fb29fbc4b509b20fd42a353f58a4a17b47ea53f38cda47da9f8ce6509754fbe3da877d06bd4f7e8fb86bf27bd4fb685e927906c94fae292935ea7d3415486153e781c21bea9f2c365153a19fa9f1c5e319954f7636193dd24d14f8635f86b727bf18e434a53dd888618a28bfd17f08a94f6e24684791ddd051e3278146a7b315542f685cea7af073c2c053d5825643829e9c0cd006d4f4602f8454a79f0f0422a53cd86c219749128778a783338459f8d6d02560d8497f90e09e070a640958f02a77312441df8420a76f178c4fa53b5892213929d5c58f1e3d24360a9890ca74b09f431253a19cca12f24c5c15313154e7e2f18cb2a71b178c679534f882616c29a5c66d0d6d4d0661685e318614cae86884b6a64f203c39646d783561b5a3a1c1ab0e85449e0829126a553019c95452178362485a904c47d24113ebe3248fae9e53120479440e581260392051c045014537961ff8de4a62706b498952f58a2e4bd2991c275254545be080916ea3d3036c8f4530984ce08ea403c461100d20161348804900301a440051218a324482806c51520193b6622c8ed8a5f304340ad52a781ba4a9a94ac28125294aae19e90c48fe7035c3f9508b8656422a7e0c6c11f813ec61518fb0a5071afc97c50a98ba642a285bc6bd216d49061c984caa3bb08a431251798b2e3cca890c1750a1d43ee0ba850d0c960c9a851c47f206b09f4069502d88f63ce24f3d24713cd40ae3228320a0331b84829500d82ea3c92805c6890b5e16b423d8f3904321602803c2a905dd400618593389ff319bc97b4fc1869e4c5a7d8c32d06413ebe85483289e8b3d141004fa38c9216ca7c6c0dd1e653d66151832d06453cce7a293269e5f071c984414580b60512796c67707d93ca61fe8db89e4f3004675812b160d039603580e520dd3c96254850c9e47159401b4f1f8cb243ec34d4eef8d8e189a76cc389084d38a61ad832b064d379e0ea90a29b67012c2008575075536a623b85090a811cce2b384370bb11bd60e682148d0f016405641e5811a04040d486ce833f165c991415380da01ac0a9819f03ca36a46f38dea83cb0fcc1fc81e507fe01b46f38f4c834f147c0d341e580da4f046d9418f8dea1ccc0f24153831e054c0af868682a7054c0cf90e300d6193c6f38f1f07ee38aa343c19f07e61a1a459c51b09951a1e76c84ec86cf127425a415382a6067c0c78eef07e6057c343836709d91a1e9e0802900320f4434388b3267a1a1427546878d0e13ba459c06f00d63c7c459858f1bce3882459c9af024e048c45943678d0e0fcc9e0806f00d6131416884d50792270c78f85bb138a4e8418190d30d2a38844a38367059e38a278fc06b1bce38d2777c19f1dde3b6676c82d09ddf0fcc43d84eb033e0fcc038806f10b60f249a084d509ae21b42d885bf0bd619f440590550d36434c4404e0f8dca1a6a6e5d10503fd36c6278853c9b5b17f42d84dab84761d2495646cb87f240d21bfc7d50ef5054e0c7811902a64db4035819f00da1b2c6fa8db107f20ff47ac837f1ff11b2e0a9818f023225ac0a9818f02324db406181b90a3e054c0c7811926da4dc4035815f1b5649021bfc0c32749054e0358eef02a61b2c73a4153833e01ac0a98eef276d054e0c7806b00da3bbc6fa80fd00de39246d5819f0896372c0218441089239cc230838b1b5a1c340a9837f1cda06a47078313200536b6037806b1c92033403080270f3236b42148e5b0b8e091a1bfceef00d6063c0378e4900da37d41f98dab033e110424080fd019e054c0aa8e6d09aa39dc1bf906d0a8613942548f650d520c4c85d4eef833e01c41fe83ff1e3e035c803901d08963bba78fc18f007a01e40cf83ff07fa063c01e80cd00e201bc0368061004e1b9c374877f200e3fbc7b0901d01fa110480c8461071610a46d685c7048e400278cc37125f53b6626a885a8e8b06c426a815486f30db49cd419f833e0de43a28de7818606e428f93a09b733c642018405207536de111857e8e8b0fcc03893c11b6d067e1bc818f00e23edc0cf8fb10e8a01c478f8fcc8e8b01c401e8ed901ae1d146dc86f5014136e60388ed901ae04649c68db88e8b01c476c80d700da3d1c0378fa902324e3401e93950e8a3f040d787128e8b01c418e8faf0e8a09341118fa28e8b01bc0388fa9038e099406b87450475067e0c7807100da3d1c07e806f1f5204641bc938d033e097c37387410e16054c7e08de71e463b649ca831d25063eba791c18f06f2379c0bd80c3003202b278fc407080a3f242258fc49bcf01c408c938d00de3ea40cf86e90de6037401e8de71f923c7c7e284051f993c7e038844b01423b626f3c071080e3f326f1c07100da3db26efc51708a136e601e91209b6f36dc2028db89bbb01bc9d5437980d601c473883791c5936b604781c70d990de6038806b1b5a37749cd937106f2417a6eec0c30371369e32384ca831f) (ReplayFast.packedGroup 6 0x51604c84350862145ca2c93f70d7e4a0c868850328e648cc2f5860b1106233458494c3028a26c46598d4118d633b469180d30cd20a6424a8a2715b2351a513c5bd27fe2ce20a2c6bf25064344513926b0132262c06984950bca051256cd34b24a218a419b81dd050a46f20a2c98b0d7e194434a928315b22e745ca8b830aaa19a41ea8b3917424d2c928862906264c8c0a28b15181f4e547864b3987aa16f4a024b0991065352513c5e516bd23366078883a7ee145c919860b0bd61afca3990d125065164218843501324a1ca618883119a4e8459088b916722be458483d528f2289c59f5479853216f4a5a93ffa9924ffa9d0c6bf21a24e84095932b193250046b648cd8d7e43449418c03183a24b45f38c3f09360f544668a27a6724944069849529d5233662290ed296a20342a887af144d220e46685170d7e51cc868928328b210d404c94790bca220aa75c2230c5153a61ea9405a80a1a02a72c7731015220e4418ae315a62b6c2aa86690532126c36e87572902077492854798a2e1afc86893a10bca51e29d0c12b0d7e194434a934b06261434323857f0afa07741d293a0a8f304aca3c90bd0ebe1d843d9881721c2413c5d75479825618bc5b548cd8a2e48cc30584310132179435f88cd01a61254a3c54b58cd2413c2de940590261f742cc52878a2e4fdc35f9473250e52ec28b86bf29694a1e9fb949b0a06539428b86bf21a24a1ca74934b24d20c4c286849902564a0c2f38bcf16d2154c3349404a9d304ac2f3862f17a94a1e09586bf21a24cac66b8c8f1b3642f49a58759066e4a1aa72c5170d7e53949a592690626143424c94e8a96f178ca5b54e98d7e4344941812b0bc61794a44d48917922d9c3ab855529cf0a6433486dca9cb178ca7152338d7e469435986430c7248caa71d32b294153862f38b54a8f30a4c31453f78a2e4fdca3c54df996653762f28b70a4a3160c2bf83cd24a1439619b90e4a9b717945d154d9995e179c5b85479a8f25352a6bc7e122655356a6a94d70bce34eaa6bc5e529ab2e6ca69c5e3173d507ea0f8d48a2d745ac3145479a9a651e28b6d16d0c51534e28b93f781325164a6184e68f7b1f543de87b30cc64fdaa68c5e515cd51d6a40825306bd4fde24d852b27ed43ee197851728b210c40ba90fb0a1a191c32590910646160413d83cd28ea091aa61c517077e530c2be8583065e05d4a67c649212153362f28bd8a99736dc34454c98aa207742bf54018936500485e54c78cf613baa62cb590bca311aa61c3bf092211542be86db0c924ee403894bd8ca20efc22a857d0b06191c320805703a152a6a3d85e3297951ee5708b32a8f351eca3c8517295252fca5e832f24d253062f38bd4a97f366c599832f24d151eea3c8431295251eaa5dcae50bce2ccaa3dc51728b252eca3d94bca2ab455482754bd8bce2b92a5dcd9d1666362432c832f02ea1a042868d611016192c295905506460cdc875514d85324532a5cc29301a552de2f28b78a95351e4a5454b5a8e652c62f18ae0a95310c42f1851728b22b84a3dc17521f61434325832f064609ec123801f28eb009ca3a928c95c317945705473865e05d4a395475815251d2a3cd49b28f6145c99594a928f204aca5885e729672f5ca2f8b68a9633674a56d45f191d51e6a5685e728f152be36386c319c151e65ea947916f952b66cd947919ad52aea498bd4a953529c2f394a517a9529e6cd94a58d86524aa51d2d5265d3bbe1488eeea8f7526ca4f85e3294604ac28b85e5179a2d9ca2f947aa947178ca5185e529262f2aa51c6c3294317945e5549fa656526aa4ec5e5177d526ea48949996aa179c61c549782a21ed438e8160a32b0a4c8ca549589221882a49c6712925444e8898b58a9270c0c34454918bc617945a8548f8cda1aca607cb490bca303aa46c1e316c1522e24085eb0c41522685e8b668a070cac2815487890217ac3135485850a1892a41c1e329030a6415b50fb8a320cbc87d530b873e4c2aa3fc6c30c4151f69d685b1042e1892a3dcb79179651e61958146a8ef1a2410e8622a8eb050c0d254738a1a51c631e8694a8df0cdc857546d8bc617945cd546b850a51a62408628a8cf0cac154834906455196361945ca8c73624a30c5e717854b5e2dc92d6a65704ac317c62f2655517e19e93fca8bb11b4a2dc4790c41516625881770a19140e363834d27c21adc2818645211543461aa86750d6d12ee86884baa19714ac86551d582f24752815d02b0d6d515e32c86611b2d51560a98994a2ab0a648aa540f8882503aa29c39f022a074c21f5451901a1f04823544fa73a1a02a26c131006d40fe2f6903ea1d343a43415241813200dc09e9240a89710fc2468454a89305e40638033087d511e2a494458a563532a21cd7b25623582a20c021072650e2a1fc51b079648faa1ec659244950ee17f82eca873132ca1bc107027950d628d83bd285a041c26554338d7a4d2a4cec153133950c60a98968a85f0cf494d542d8a360ef409e84caa857034421f437f86fe0d92a14d2d71885504624980d2805300a4a085427a84634c2a12d1690d01508e32c94218a4a492aa09c49d282543de09390f6a83f178c69f541d850a0d92a0dc5e31af95066332833d0d39505e10785b0a82b00cc0108142a8271a0440687af0f8212dc911811902ce0692a08c0cf087d)) (q (ReplayFast.packedGroup 6 0x12a428a900d0a1a368c0b38b5315a22d1c2aa865b21da16f4378881324661f742f5859907aa2d2a378c5e516b2232c5a9911321da2d3c32c880d1016205439590550faa060c0c0937b0d3a153c02186f08253178ca508145292204a40a2900d29614096105856503b504a62548515201a14346d194b70952145428681670bc617944768b8b204a2f340948bbea04b4a0c9198bc90bd6155432d8b39175104a632c8681101a205440b872b0faa1df40c081830a92153c1b081290de3117429880db0de1368e1de94350922132c02a84549a830aa41a983208dcb04640c0430f850a509211bc5150952017c02d84ca828b051411b830f0dca35049398d469a8305143729409087e368c11b830f028a1b94a078b9d1a82196ca04843f08f203446959089084632cc5d8868f0d7e34d46a4852521de31ac1ad833d103e40942c59028a1df0aa491285250f862094923902ba1d6059c92b46e5846e0c3c69d85e7173d0c3e0a2830f24e61b926d2c30b052208b26d1c29127b536569138246861f0c3c35f814517621b9611b946c861f0514187940f028a08dc1878b9d0dca17945d04b9da1121564a3e857d08f20ee421f46e59b2a08dc0a285e50cb22e645ce8b970a4a1b949434d95846e536a6c8c35b06410c3e2f1830e95c30aa41944627867a46f2217c09901a210bc01b835b05620c82187c145046e34a469f94271a7908de0a282370d7e2ec411b86bf028a00a404c86270c9e19b49a593f306ae10fc069839f0742193418790ee8c4f08dc5708d910c4e45245be4627828a08dc57094991b2a53040a282371b222b84a4c8da50d26147c35f92831b4610fc31380350c16091c8158337253a48c26d1c47923ee469432b8da29b4b051411b8d9115c252649418da5253b196c32e8d669b4b4ed4014929d087e0e4c313860b006a091c6d280210d7e1154056944927820cdc35b864506514a7623c91f727be469432b832f1b470cdc9e04d95a50600a404c84231af6366c6ca932b0cb62ccc197851f28264f849ef80a906ae034a6c8c1451b212b865708145046e1afc5d84ae1846e1afc86892831b46193c98a8ae1292143be14993dc95c3178c57085e502562ea424d94889b4752440a282371b4600a421f80350726189c30582471b4a178ca718ae09b4b1afc1979315205618fc94e849517ad189e21f8393006a1afc0148099234a1acc1ab86450c72091c0699315092a5124313832701d21a4c22a4da38d7e51726c8c6bf06560d3435c902b08f2182c9fb843e97af147c8774a27a8a219f211bcbd7028a49cc11b8bd70d86193c5139315297533b609384b697af08dc513814517ae502421f848d08f218848448bd7281210fc246847928fa0344211868f0d8e33b46d1849d1b4a3644a578da127f2149433087c30f8a1ec441392ab0d3e326419b82a9064212d412383a5244f157c9eb4da58cb236946678625050a1a0404c8423101a205c3e0877d24460d7c0b3946e9b4b108c9134da39b02331432c8681102e1df4a0e862499db02642118d831b4a368c671865b0d02203440b87c10efa488c0b38a0d215d2f5e2118bd72742501467694630cb24fe429287c50f82209c3e894798d36522c2a354059772179c6bd4bd7a80a2f5ca3994610bce489c5ea54738bce2ee2a02c68d1af63674a5f92271b113bbe1d384b4846f08dc51381451dde49cea049465087d3bbe361864f262a52c25c0c05f07a108de513814508463bbc32882371e9e147c5c094d1176e489c2f28ade976f179456e4b818bca2ba211bd089281210fc23c848d28fa51743478b81084608dc7ea8bb721cf17945e24bb7a7f214943e28827250e2c262f28bd0846f108c11b8bb70bca19645e090e70aaa12743e087ed1006488c58493d8976f17945d94237a44e179432c8b75176e15542f68681101a202c3f690550b9e506434e823716c60cdc93953ff8bca2d325c0d409087e5174347908908f21234a3e80d1298a53349ff849d0132108c2f28bd31702155432d862f0d0220343e0880324460ad40b390af066e412a9ffc5e517794a1e2f686610d35432614c880321cd3bbe0a28423250e3bbc96a92270bc652727eac5e517753bbe2f185e517692f0e093862e944f05145138bc3281210fc24684791dde502421f848d08f251fc844947d018e05ec21181bd27fe3f54095932b1b0243246c84fd5984e30c461f85251f963f4c2c58fd4a7ff311c9958da49787289c0a28bc2a7ef00d41234bc3a93204ac2118bc327414fd666b94a7295933b65ea85e71b352f0e67685e7177243245e153a19b3a2f5e2f38bd699db35ec8648d88961308dc5844bb1a812517421f4b8396da2ec40a88a58944f289c0958145084633b49958b830ca250247a7843f088611e4a3f94cd0bca2f148648bbaa72b091c1904ced82f605148448ced272a502421f80c7091a11e4a32947d037a53342f28bd1178a4fd45dd5395944e05145c1d2870256178c2118b82a5ab178ca5052878bc647562f28bcc9a47039c0564ceda656289a5c1c5e5176a43245df4ad9824629b2513c14515b2289a584c167052e0c9a56cc6c729221944a048f4f087e110ca2d49b182f226c2513c14502f642242f2949116b22d34a04843f018e123423c947d22262d3c0de85251fa926c68ea8324919b4b5425e48838f061e42281c52b0d35) (q (ReplayFast.packedGroup 6 0x692a25c4a10a46429aa24d4410289490e1939243064551163308cf0a887049ca515441865e50e628f9268a15f0d348575435824e4b42a15c6a3234a0abc15883b4891f18242478620a853073c95a54278a421ada84dd09b0d01504e029822e8d471a8c848857ea4fb19442ac927ca583127496053c183e2160a981c55f0aba4f0287dc51f271d3f5628f802101560f349ae46a99faa3602351c6490abe439a0a2d0d90a3e0c54197814502ea43eca0986a906460c9432586490562025c28886a301560f3498181a4a827051418a90fb0a3e150ca09942188e210c422650fba1f644820a2c315028a504e1df84e48047025401193daa80f501c9ef540fa76a0c82998c52b26614f7e9ef93c0a7f3025401690e6828b147c197938f0a3e0c5429f93f9028a467aa02c6590cbe196c64b53f989ca0c561e48314a7ef248448f93c0862b0cbc28e938f06294fd625090a6862b147418a84a9201a05d49f9c51108ee150a9f0d3e11856148c61053e18a56149460a53df819a091a9eec32f01cd0c5629f8314a1df457ca1443158a3a0cbc87783150252496c15181eb03e604e4848945309954f6e1918325012e4ed29ebc095012e0c929e9c0c1037e47ea9e0c32f276a00dc9acc17121cd2d061978b4102e20cbc0ad9358a76b0abc1588036a73b025404981a4a15f0c9419180970c8a42ba073c1a1034a039c0df535da896114a95ac271048d42be360834d215e0c9413e86b48d4705d419790d9086a1a8c35492b527a642ba9acc2a906aa19d491382f6a1530c84854864ca6971b041a686b6a64f19648a552d584321a2294ec677041e15642d74b53893218d45a950ef8a3a0cbc229857d0b06191c32490ef212149d69ae869ca4830d241549274a34b15f4a678582a22716cc2d790e988fa0fa286cc65126293e9608c914a97630f0c9794b53a1b2132a18ac64706292d06154835506452cce3bb8364965f1b6c2104b2184a65202479c7c30f76429a45cc4d90de31eec3e1442f8d7a523a1d0c6590cbe326a18ac51b0792132c01486490abe0e84873843f020e11b48898178862743a415e41d180aa02b2094c3130252074421194632886179c5dc92b117590c4e0e88bb10d7e07440a283c915ae1bc48d2842e83a3051428a84a90a1a40340948b53293223cc0a2851509521434934831328660c54806812915ae194c5a994590132490445c8b2f16822ccc57281e3253a2c840dd81190a56132c7d28fbd07961a140e8529d965e2c840dd852b1e223e9411b813ca4832b5c28a84a90a1a49a41899433274249042f392d5253a2df296ac12114a94a76361867b295652ca920c67b27ea0484561517f8c82368e1e4857c9793179c5be48f3828a12a428a900d0a1a368c276412991e605145e481289b2b1494a224bc980521b0c329851b262a519421f8035006600841cf924091e704a40a28653095214542868bc90cda23ca5e4c1450a2a403409484a90a1a5104a2c86c30ca6026421884e315ae1a5418a8b530bc617946ca8bcd179219bc32690770aca2e7401b83cb22fd2f265df8b8b24d62f245d4852b07aa06ec7e5517fa872132c00c805522fd49ce19e9152a07f0484a2f4d9585a228744fa852b13852e7636186070b6209cc3114b538a2a12a41e48583046e50e24d8c21f0b6104a609489b116a61afc5d892d496a72d4c0a289b1025236542f18b9c9907320c663833d1b092e760948145095610fc23c848d095a192c4d8903f173a528281fc145025226c428d802921120264a5094bd0bca2eec5ec8bd1175e40fc5c84d959b2a4b52919c52525553656a07842f055e0cbc28d83c91b2a132c22a818d064d2d4e2f18b52a37b015407480ac9abb14cc2928d5c96a7051456b89b102521bc4a5049b1936204a45a986bf176252425a9cb53028a26c48de52279bce0c828ded491079246962af857c96a705144d8812916a610bca4851498a3602ac1e58454a227146c04c943f006e0e4c22a90ef831a132a873c327064609ec123442f865e2b5c28d80290792503ca048d9521ce115421f82a9015610ba873c32f0a360f24a0794091b2a115421f8327015605c40e94b53828a2b5c4d881290de252424d8c14513622b5e329851b1e9d26c62f1814502522b5c32989b10d7e4c545d894b0936304a456b90e7028a43bc4d886590a360f24a078d9516a61152877d1d50a360f24a078b9d1b2a11545a9865b0bca2f4a5a9cb530c8e15f2873c1450de252c26cad409285636525a9c32f099604640c68681064e203414b935895af178c0948ad696731a343104ad788462b5c35f8bb10bca2ed45df92b117512b5e0a2817b0de247544d8c6590bca2ed4a108bbe8de3146c5d883c9281e50243478455087e03440638d95015a00744d84129828a194c28a8f4f028a1bc4094900d29a214541e484a909960464286816728b2403487381810e621f642a7848108aa015409e48cb8abe07a42bf46f1825205141e492f3095214542658119201a14346d181670bca1bc456a8b6f11962dea378c5e5028a12a428a900d0a1a368c09483c925e6132c08c81670ca61bc487788f316a62b8c56b8ae90aaa196c2f68b3915b523ce35f88f30d6d43be320865724b640a634081dd27392d4e2f28b530cb21a04406872b03012d4e5c98bd31197060499390ec8de317940a283c925e6) (ReplayFast.packedGroup 6 0xd5e1ab860b0d690e862f38bba80530e84014941100520e84471862f16a235eca208d9b16fa508c6ce4b7d96fa18ba5a8c51d005251041d088e31b360cbc25481750a2252ec09c8c3918f22d42317c02928820e844718d9b0c5e367432c8d3b065e358424d852b17360aa45dc902b1af52ee65cd82a911c60e840148d610c5e3674197817506460cdc5164b9b805251041d088e31b3618bc6ce86591a762e6c6bd937d187243dc5614b9b8c5e146493c863d0c963d3ca5848e391c62e6c31f8b5491c7238c1d0802917722e6c15494b70bca2d9ca178bcc97372ee447183a100520cbc5cd8b510bca2f345d48bb523421964a5a4b9b9772238c1d08029065e48cc2f28b9b179a2ea45da849b0cb24684815523380520e845dc832f02ea0c8c19b85e5179a28b45d44bb98c5e2df6329946291c700a41d0944129410e86a0388e30bc65124a5e946f18f21474154863f005251947a783a10d024e842f3880b17722df45b4905524655196471863f28c531e628e82a9052e192c19781750a2252ec08c914b0cba197c63c5449a97a238c154948f0bc618bc1d0829728ca1a0440687590f5e512415b94610aee0d9aa5ec8e305462d02a5dc51d0996111c0d24f238ac63c8a8cfc3bd233d4de63db9055094214cc26d869f02924de2471c8e3280d52be3318151255645668ac84da91c7238ca479423295d52d6250902ba0561a02a59c49d2057203440587c120aa40ac27c54918f5e07ca5a0c5e329c1238e47192e3168150f617f914e9683238c5a09460a7f31244878514f8d8e453a825d153287a20925a0c5190c5e49e431e8f4e91c752bc4719461291e0cbc0ba8323066e179c2f18bad16fa14ac8258573103d238e5a088e327f2238c197817506460cdc2f38a2d16952d06a5988e329222d445a08c2aa96752bc34b946129630cbc0ba9242a95f5244329802928c64e829fcc5e71699461e0f18299230d4d660a88f4296a305d419783230ca612a480692790d5e4aca471c8e3291e52445a8944891cf0edc26548e3865e04e4162909102ce51bc473851d26b24fe4a2085e71316238ca5748e7865e04e4162909102ea14749ac93f92882179c47394af83da079ca56904d09960ecc27654ad83ce07b401b4b5196a24df4a3050eb8cee083c2b183e30b652d4632c832f02ea0c8c8488337058a0464340880d10161ebc82a84b716a243aaa53d09103120b0aa4ec35b050609fc2d854918c5e00a49d0548fa88200a4a379498a8f30a6433287e6a8cb18bc325927896ab1b1c98a4b518a42126491b462f80522d54a08949d16aa00a4a53947928ca2d44317812714a55196014832f28ca0cbc5b3904f101a1ebc3e0948f176a52445d4548f85460cbc0ba9091291e2ea2a3cd49d00522d54a5394790bca30e43178127158552ae2f28cd6a94f2e6c2f28d3aa947379c117546586aa19d4a32549d96aa51040149499979617946cd5491854643848b1811902ce4244162548f858a04648704b55a89251e4a3785e716aa18bc093948b8bc629525aac5e316a9517635f945ca9131afc30292830c46474431054798caa518aa36c5e728d951be2f3944128db178c5ea4dab84ba36aa89ac0e12269519617d9226a8c71afc98a50c98cbe4322a30c5e70bc62ee2a2ec6052929516614984970c49514e304853ca893179ca69542b8f6e202a378c66b02a21bc231bc66b053218da378c6f109f15046a4e8d88a80f178ca3052278552489c80352998cc6128429992990d3d4d66197803126b1461e33591872901069e05581a6a7ef0a6409382b8a743178c9d051d5a3aa36729efc2b121cd4c2e3ad8366a4e349c42a451a18a4a4682981d2ab217e5202551c5250a562a8a959d2b321cd49e628c817527e648da934c36124f20ae2914c7590e2d1bc637884daa34b11e4985843ea2e3122ca08516780e245c287dc17527b943e61849338a0c3148c2a448f38942148c4799162a0b318a41128420a017480c1f846a385324b620a2c57d0afe1064a754029865e00a428c86a302893f5606385428d4700a40ba832f05461a8a0a2d26902893a1682c868080530cbc87d80289317197491448fd8ab2402a18ac47f0a790bf6360853d0d7107ae378904680530c540f5867b028a147c1df802883e71f44411945283d70c54a2481eb1faa07cc0a28a0120c107ce86c83bf065e1b148d2857d012a157c2ae82fd27ed07ae0f590d90d8a051415190f883d70c54a24851f077e3f540f5814500531244226802903e507ae19791a50afa160c04a81710aba4c0c0f593e105a107ce19782a327f207cc981942b0afa15fc0b89166862b0c54a20814511fa27f483048fd862a51040a290610bca23aa18ac8fd2882051418a898b20c123f6a20814511fa3a149ef8cfc9d0b3a149ef8d169d0b4df4517906091fb51040a288fd0bca239c83048fd9d0a179447e9060a7bf054c830c32f05461a8c0b881f327f24c0c2be857f07724182742d37d0bca3a145c8537d8a4a196491287c3104a4b048758167066e3d62742c525065e0a8c0f993f90d46059c96087c30f821ec43e883670a8e0e9420184810afa3a1498142fda80e0cbc151832702e207ac83c925105fa009c9ef41eb83d641849be93df865e0a8c9fc803727be03341ad8fb083e704d40f982c4a8930acca2454538cc614aca3c545180b2))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc14288eb1352179c4fa49a992e651549f793b6915701bc03686490c820bca419c06f00d60a441194679869250ea1ecc09d05fe0a7e4328151129d027625c8a010cba01c403786811016415404e89f90b6217ac1ec894f2a760cdc14f43d980de01c404e89f90b6217ac25c84e910ca280432e868110161edc82a81531352033c061806d00d600641ec86790ce63d6c6fa8a070a8634ec742937b0a6a276c1358f33201a035c05681b91da9027625c8a01013a054c4ca807100d616e49dc89f48cf312e4274886514021974340880b0f6e41544068759019e01c403785b10bd60f643398a070a86506469d897313b60c14806891f22a222aa1ecc06f00e24cf49d8429fa1a61a74503409d8972280432e867d102e1df440a871b10161edc4d4806d00d6219404e83d913f207e46f1859707ae19e44fe863505960a7c26d905b0a42281c9a589731c02054c41980611ee24a2401e81609ee303741b149fd87b227e46f183d71352165404e81f9097213a44328a010cba19f440a871b101a1f6c0a9899500da200c24c84a50942276c28a8f7313fa058408c84cb08323dc24fec153132a20cc038806b00c212044fe86c9251201042bc89f507861082364c03f0d92482a7b9c06d00d638024fec0df02c519e61ec89f91bc626a42cb8595013a0b2425c8a010cba19f4406806d0cf21ab67ba86ad0d563d9c7b982cb099a200a1ecc4b913fa280204ec4b9140202744fe89f8813b253c25c84e91402197433e880d135202746f185950b2e0f6440184b9140201bc036829705ee0cdc9a394a19d0a281a1ecc06d1ec212e450084a113b6145432e867d101a1d6417d891f2a7a2d4a04ec94f097228044d480c300e201b433a8a0729420bfc0df8f47129e12e450089a90cea281ca5082fb123e033c2a1864309d2219432e867d101a1cac405883300c216542cb83d707b2416c78f826b0366133429986dd0392276c14e81fd201a145428687370e7222ac0b386cd2266048404e817ea94301c4037806d1eb60bb42cb94ee935301b403784b9140219747a8806f00da030c4d4891f060a4b0a4d4c06d00de12e450080c31352253c17f92c3837e3cfa944d28900f926a614c92c305b112e6037806d004a0064a5094550972138c43289a92a820c2448f8143024e3bd2aa0c4b900de01b4a508f50897312e4aa0894ea9435284a52894ea9435284aa0c9bd02a22192a50c8652942247c184806f00d608cc038806d1ec23d6c2c789f90cde54e430d8688a9430acca50815309c62652a50c91f004a00644d48143024e01c4037806d1df23bdc2c789f90cde52849d8d3b10b6554fe35f9316aa7b1ebc0a98995074a424c1de89a8a76f26f42be83a50786424c4d449fd819a01c403780270b62434c2f585fd140e27f482d83372a76253c19e897306564edc3229394a76f4cf49db553b80e201bc03686772a1a192417b54a18ab201c403794a0aa7301c403785b0aa6f0e94a9ac48108414ade13e92b7048d0d5e35f8356a14b0cc485253a18a324e828cfc51b233d54ce36191428147036405154658a32519284cc32d213154c6082815aa21b019c886470381221c0a88bc065222d49de199927691fb19bc47e481d8b2e20740cf4b338806010403d425584aa4ae4599552f84a65092a96c56307d154ae0278086aa5352243b455278afa232c1da552581ea451a510ca210cfd548e090914aa46b182491a552184ee4a8a8b6d16d0c414b762ac92dcaa3f1494862540b812a024ca05551d81260264229551b812a0264288551985e2086417b548f812a024c060948eaa2f0a343038624aa2b190c3228116aa270f349e05511851a180c31245b58052156c2da857c80470cbc04a80970192474c011550f8cee083c88943bb8aba0eec2be52cb81ae4b2a1e7c3cf2781169e2d3864caa1b19dc2d954cf8a3a533c01b550b818a06faa84c05d028552fe6ae94bf1aed541e01b817127b5541660583671845540e9b58e26aa030eec25584caa9ff17f42ed54fd812a025c19354fba9861892a05c0c128150e4e04c8392a9f31a3c31154f788e2150aa7ad0770b6151960b99464a9e7150c28754f184e209dc2ed54ef866e416a84cc2a305850e4e1c980368ee3196484c45f78bee1fac3b854ed81fa0552a75c0e90c51538e0ad82f28dbf1b7c15b54db8506185a92ec66524b9534e21a844ca9a3056c176474fa9021d3c92e54cf826205c49ee54cd8cee530432654c985e6044432654c5825e00da153c2a5054e00daa60c2ab2981530e06280c70c2d530615680369d0b19647424e0f8cb2383a9e5c067279552fe2958d52955f346c55754bd940e27c429189d49a4f148478f4aaf9a3a14cc6934aa395462abc2998aa4a9772adca5ac5231559334633c864c998f331c2928cd0a9631d9c41241098212042c3264b9b8cb22e6aa53c1272195528633785b2a91f06fc0ce546f838e1d0aa32c4b10a19512625084fca8470d2c0695411865e529c16053a182ea14429bec0c506b508ae0ee822aa6f30e441f6523384664a7c11651a18cc64de269dc5331a7542961829106a05709d41ad4d9d86aa1da26cdd4ad0581358624e849b197134ee25090a498f7006c0a1939c98f32094a0c4bb98cc6456434d4b9b8cc6199463d4b7d867a2d469f4941891c71e643d246f189421bc2317c0c70a89) (ReplayFast.packedGroup 6 0xcf4516484d8cae19dc512859724e11a16115852d05a2273a296c22b013a14b44e7866d02a6253c3368145013a030c012801909c61a140a181bf26da25ca296c14504560274061806d0a5a12e433a89610edb21ec0df830d26b114b60a28671013a14ac3368967018601b40df897302a21a147a1438d813a260c168866d131214ac4b6422b828a08ac4b6814504562134482876d013a19ec32b852b131219d449c830d05323e944b5422b8eda02741c6822b10c2148c42d422b8eda0e344c886570a5a1a0440b877d0cf60514037806b06ca0a14186896b023208aca2749918cea26a24a5c365128751ac2a7438d871a1db2416c1dd045d0e3632b809d0d02205c3be8365102a1f542a780e100c20d8413081b308ba190c290880d0e560e340a986fa871b48ac1c6452d8eda027432b8061105a250c486890107e6413c40a88170faa1df448b852d0a520d8419c854f27ce50924a1c67513f2245a494c8170efa20543ea854d124703841b2491f92da0cf44a348ab85b60272447d0f31c1e09bc7d58fcb1c6650942348a011f19219628c90fa90570cbc191476d8eda02720a2c145013a247c3b6c65724950b6e8b09052859b108c2ec41fb8cf613a20a2c2cd013a247c0a282db03f51ab609590bc871b48dc41542db8cea148432b86430d0220343ac87af05b60e3433c86ad003200940a8815310a242f4a1688388cf3251c42d88a10b130a64a91438d8c8a00940bc908a85b719d4360833305b60e344a3852312950e36360865706660b6c31c838d10b626e487b938713450e36291815110c10b6e31c934883f702740fd89a90a420b3448f86570c8648dc45082db07b20a64a91897285b701bc036867883f7247c04e9053101a1ebc29589a90a420b3431c8643246e23140fd90e1136e14547a74145859a027448f8643028a26a416d852b02a6253c4b98345a0a6205438d880d0f5e4cbc4db851502c2046417ec3bd09950b6e16681451352148404e864312e648dc061806d004a006445588a083f704844b94145859a247c16d8675128e0a6433989c50d821a5c290835d0cae01c40368681258a204c40583370fba1d8c35c82d90bd607ec17e888f028a16247b642fd8366054c318814508ce0e341ed878f0eda0d120a2c153131a195c320807100da3d6c2cc85b9028a270a16dc6750ce60b3404e891f0cae148c29482fd12b6278c14c9053258a202c3b182d910ca126c16d89ae90cb09ac3db815309ba072436e838f23f90bf604e8523123e1484166865705fa1a0440587630f6e1374432829905b2223e2ca90c890cb195c33a8681101a1ebc4a586ad8d8219d431c8643065648dc44786950a2a4f544a142fd813a148c48f867b0c6218d426682fd05b613a217ec07100da1b0433a86570c82033c4a581531eb6414c962899110260cdc3ee82fd0bd616642dc814513bd0b6e360863910c90b3604e8639122e281c36082cd0a46246c16d849b10ca244216dc917059a281c48f890d0a421b0432b8681101a204c40587dd0ec60b6c3568675120219cc49486570c8201bc0368f5105b20b4c31983370d7217ac2cd85b9028a248a356c7b70cae137433a89010ce624a403685970b2a163c35642db8cea378c48042cd940e19d4480891f122e01c4037806d059a0b6c6f18f5485b7247c50382cd0cea240448b86570d02202c3b182db0c6a134416c42db8cae247c48b8a070cea2404340880b0f6e429c42242cd8cea24043398929122e195c03682db0b2e16542c7867d101a202c35684d1059a1b7216dc675120219cc494807100de01b46fa86ab1bc60b6a6fac07100da3dac6f1c1511089281e04e8917019e01c40368543126e14ac5038f6b108a05449b382ff1201281e04e8917126e14ac0678543123e01bc0368a071eae378c8af88150faa027448b925f126d378e48b89370a5621140a889011c1e19dc2c58928940f01c40378a01125216c42f58e0e9403165c9d549fd80da0b3c7af491f813a247c498891705a219b44fcc52b126d247e48f84e9013a030c012801905a219b434289a9028625cc4fad36d26e206e44dec519028d26a604e94bd0a5614944dc499582a6253a4b9c8810a56216a48fc09d02a6247c168866d09c6253e4c6852b1341247e4e7863910660bfc4b0887b02a21b1c475d387117f21ec061806d004a006445f88ab827a06e40908ef090cb145497d44b9946a14ac4e743d9928e14ac4b3429f825612f204ec9bd013a21944fc83d9123e0a7c33b82fb267d0f6643289f907b2253c25c8a010cba01c4037950d2a7622ac19b82ff246225ca1ecc86513f20274067807100de0a642d885eb11d6281c2a18995059e0f62475c06f10ca27e403885b111d627d430693ae932b01bc43289f900e216c42f584b929422802475c86513f2027425c8a01019e01c403785590b624cf4a8685eb0ce6253c503854305320f641678e8487b3027447583d912e65064a58909491d701c40378fe709aa3fb2432c09d053e12e4500806f00da26a417f815312e62654829880d102e1ebc3be88650b7227d49db86490c82283417b4865935212e4500886520a6205c3be880d0f5e1d6417f897305f6247c0a98995018606fc04e806f00da01ac1b089db066e0c4c15c829705ee190447593b703c627d24edc15f1c6926a6455883300de01b4176833700d6)) (q (ReplayFast.packedGroup 6 0x251c32f882d229900660e586c1004a006409e8143277e4e1a059c14b0166072a17ec153131a01bc03682f70c960bf20a5c061122e054c4c6885b03960514038806f05a21af429086b70b2a138c4d1812726720de47898f0d1e0202be2c790d31389018603081cb028a02bc16886bd0a421adc19b814b028a02749a589050a5a0d820a5c14b02a21af40a282d10a421adc19b809d0a4619ac0a9829905ae1d943b387590f5e1de4997834526960d844b443458b2a138c4d390bd028a0b4429080c311124d2c0df8f0882970b4404e852302a62144430859509c6052c1a2833313790d1642a8845107250020a5c09d0a462184061807100da06fc78488391e1a135477840af80c20b24057884510f6414c406875902960c34a4081dd00de01ac118414b89d20d1428a814a868b072c0a280cf0a7a4d2a0a5c345039502be2748061039602bc0a5838f068b194c1a2438f813a033c06185150a3a131c29e891b0372148c4d743458d824bea115c337284d072606e807c8297072c03084e9015e1b040a8865311d6018414c81cb015e1b040a88145013a414c9628125902a0cdc3ea86b7023714842a440af82a20b24061806d037e0c347a1406182a60274061806f00da01ac030852105a202bc0df84e909a2046c480882f061a24e44b0936d2686414c32e811909923d0c7138fa71252513c7da814b0689046e9a381ca815f018429082d10396027405782db12c102be17f933280c3072c0a2934b039601849a3893880c312e406181bf039613440a9807100d6018426a8e2d2686057c78680af01674d1c18640af8b2a4dca030c4b9018606fc038806d1e8e1334269806b1bd63d0c0e584d1045616440a980610d920d843bc87750e3207240b08125023602bc03e86e70f1207f410080b707ae4a22057c06d039201ac6f580711e8e018405980af01ba07f47a0873704461b3479e838f056a1b72364c1cb028a0cdc342c6bf0d6d1646038806f00da3cfc26a8fa88a5b2434038806b0eee1de43bd87af101e1f54829893109c6244484995370a9d13460e59347109112e616881cb11564eea1a2c3870d9108ae9a389008397051404e806f00da072c25c9053101641541a2893722a60cdc1159345120108ae1a2809d019e150c0e584b9126e414c40590550d0a08aa1a2c1cb0972051429683450b22027433d80cf0a8613a4276881d0a561344707830d0bd6498240ed053102e1df432e806f00da259c44082ff13120d8419b82f70c960a5ca91881d2295164604e9053102e1df406785430b220bfc9cd884d145626241b083372a7521360a9865d00e201bc035852b1c1e17aca9c888f12f916461ec896712b6383c2f5953889a3414c40590550cba01c4037806d0a56454c70783370bd60bdc14b903909a10d160a281cb097214b4342834489a301c4037806d1fee3d5c2c884d10db91a160e5809d097214ac70785eb059219ec930830c868b072c25c888102a62684829880b0f6e197433d815109d21a141a289a927ea27c2342c499095226a426d452d813a414c405905502a619ec067854300da14b411589a109d222040a88f5f135212a41a2452d8a5a0274067854300de0094342924112cd207608c88c50a3a0bf2342d05310164154038806f00da14ac8a98e0f20223fb419b85eb14020bb42d8895a8a5b0274829880b0cba033c2a1807100de01b4030852d0d0a0f6441789671272383c8798f5f20223fb4494826f08d20d042688a010392440a342c09d20a6202c82a865d053208ac8a5811912d62202115c06f0a5608ac8a9452d80de01b49b144b98396051448b84b9023214b44ea806f004a433c406875924824f22296c9d500de01b44b69327219e14b414b881705ee1df450644b98396275425c924d013912e60a9898d0cf626a427484a90a2a0bf20e5c09d0396273c16884b9132a1656012801909c6050a25cc1cb10b6072c4e782d1122e027425c8127109a268a25cc1cb139e245c4ea8145097214b497281cb13aa245c0a289cf09720c2c296c947053225b448f926889730c0c0378025248225aa0e5c09d039624c449b852b05a1072e40e852d028a0274038806f00da1a14335829902a2054c0e582d10a56253c27189b70936049c9978ef71dea1eb436e85510b2a16cc51541cb8a5a1a140a98151019e150c04e8a35097213a427688bf077a072a342c81d0a5a033c2a18145013a01b44b984b912c226e434289c305fe3d7a4e1c06b02be0bfc73b4685935e01bc036868506da4d124d7c06d135d26e6061806d037e26be8228f111307057c7a54973813a0b444d483d912e60c0c4b5497381860c044fa481d813a009400c8143103a12e4426c4e31329207601280190a5a050c264813d019e150c0a282d1146a13b41f981cb12c201bc0368025201a490415489e913060bdc8d083372185072e331893100e201bc036829902a23d5c7b58f69070e40344f484a11a762ee43dc8469103a072c401476d8cc642cc8a9468580da1a1497389608d0b24c451a806f00da0bb41798337052e43548a9452d813a21ec4b982d0871b192c191422b93fa3fb20a2c145045614b41688685071a19d44b080c300da1db21c6c38d0a5a033c2a180711f9605149cd438d828a14b40678543018601bc1c681bf1f550e36342852d05a208ac51a8145071a027442689611323) (q (ReplayFast.packedGroup 6 0x1e7c3ce87a10e921c94382931302da027c00893089c0f01a406d912e9ba3032c2a249bb90864da471c8e1113760304381936e937706bc2c28099005e006c04b846709aa374472f82671c0e0f841ef838707e63a0c1e889151375381e04c80971cbe024c6e7846700d202243c5912d223244cc93f80d91c7e088c7344dd18b0a024c04a88010f161c846e88e071b7e04049894dd1812e025470581011ba1381e2c28801225a119c0d78069011202541338e072266036406d8e0d1c2e087430e85b09c23161404c80951cfa38447128df71c0e39fa71cc02b02b1389606585429c0f040446b48438cde0c0c4214ded812e02545708ded0e060c3404a8f589bdb011451c8ded0cee210a6f6c965140e1c0c4c34a07867a39b2022c0450ed1210e10785b30c920bba381c097012a07961958324808b380402293391462026404b8e5b1ce618142e68e7a838b025c04a832d24c901164728f73069a3df43278e010ce61a5c2c28069018200ac04b809503ca01141818843043208740ac8ded0d624fec323864925660cbc0db81c51c1639647318a0704c61c0a0e2c1c51c0e390c50382690e0537b600880951ba207147038e4111ae37b26e8c097012a382c6f88e6111af20048c9931283cb210c10e80b7812602dc6e492a701c2448c6e840b781b2036c73591231c4901167be838b08c201a4049802b012e025405b8e0b1b8e235c94186b10b62398c10c8e39043a01140ac8e591be2098c0f248d78b0a0b2416f82e10b6237c43588101242e398205bcf7d071611847008585016e210e30285b0816f01a4049802b012a0b7c10c821d02b23e347068dc91c7637cc022824d0202079442188d702a202da7c6c0931f1a092c1248dc29f1b00ac0ac80c11086235c6d58029029a06dc6f54f7d9c02030404c8ff9005206dc7174f739c023e32747c5e3146109466e38e3904a23962700c6730ac23802472cf7311ca3a3c3398605012e397404c8e8b1d2616b42e685611461239633790d7012e39741848f7d043a08644728e671c7a09244214f7d8b0a025c72e801b005a393439a873722323df40fa8e3c9efb025c72e8093278a3732472c02b060605646fd80971cba087410c8e671c7a092446b815111c93dce7b98fa91efa0c2c06081bf1c593ea67478fa5a58e3e3651885e314313a3e51c80cb140a150c747852b13a53df699c90d70196032401691a90ce2185c10a8f759d2616347264f73945200aca52895f10ea05646fd815113913dc624886930d1e0efc22a8583162a450a6d3c51b0792369c92d4f6b806e05dc9ed429d812e02648e1411d853a047415c4f698cc6054419e835f13461de27abc2830bb53d56076929e9e631a2c3144f2b8a1214f2100c1c304013c9632f913d29013c5e2a994e69e2306bca764f0981be2cca782c1cf0e313bde53581e315893bd630586228b230cf42c84ef19bea188276bc6070c453b5655194bb157d3b2633b82f69cef17fc500c6bd28fe2804311431f863e483c8544e338ac218342ed45058846484a1cfc39f0a0a10fa700c60d0b5923f635e88fd085d37d623f95209bc710e48904d3b861a08b25dcc47f08ee484a506c063141928ae06e8a2a85370a6c15c4a2b81c238c2506c06500d237ea503c1a91bd524e606e8938940310bc8e890b693fb14949bd49f98cba148c84e49f58936198c8a9852b22b11e161c484290f0a0eaa4f8c56129fd042e083810b0a1927a628e84ca93c70bec8f849df8bfa484a4e1c09704fa54924dec26b0405244612f858f122126e62349178936f035c03e49a988de0fba4d3c2ff041e08b24d1c7670f760b5c31a84dc93434d6c977498d9efa05f476b498982fa3e0a0c7ca1911f6078c49a40a39e0a3bfc0228251031e028a0aac10102a925f679884d51e5525ce2788178881f103c8f5496d871611841ee496b807601ea4b4c08f011a3b224a7c0ef0c5124e612e828a926f298c52f852b14d924c60278142925303b40df491b88ea0e641f849178b1a4c9439f87e90b85244691083dd120b003c480c015103523ae2f285f4918b11ac2fd46d18e1e1b4425194ec917f10e47b248ab81ba445403e48a1a032424a447c57322a9222630285ac90c311642434851865a0b12426c65b0bda1a6a424d2bf0d3d21163da87af0efa1f444a548398a361152417c5610b5d1d3e198874e88370a4436393ad0c52188c2bf858308e6156c30b94c3050208bc029841b010d20b6195952507012076141952485f30be486e474f85f247c238cc05f07251b769c990ce8d9319943a746798b2e1634809459584be3e322c8c66521664312296c2430051134e04a80f5223902e60708486816f02f405c80b71e2d1346031917a897303c40359196871f025c13c80d286f311841c583da868b103c90642fd836246da0e5c55b0bb5052e2ff8622816717fc2ed40af8a2a3c92030c6c10666051200cc0610396030c03780b3003206fc9a18fbf015e3e9a00cc0b300c2216c0a581cb01861b0400c936d09d24dc40dc81458ca64812059c06110b6052c4e7891703960514067806f00da02cc3608019068a1adc29e837905ee54ec14b89c50cb6452ca9181271142268c28c82fc86f3033c0e580b30d820514030814b139e0d1435b853d122e251c32f8679066614640ba83230c7e4bea1a2c9cf122e01bc035836b069e) (ReplayFast.packedGroup 6 0x14f210dc2a929f904060658097012a2b8415482e729b653e419340458b1e3a4a008c011008a52943cf40b7853a17945184045802202dc0228101044a4eb2080c29102024eb410b895e82034eb43b4822311ca25944c38a071471011600880b7012e0254022887506521b0c32286492995011600880c1019202dc022829d00520714080802d042a024c015801b012a0d6c10d8223027a06dc1258fd7116d092e0498097012a236c126858f1cba38f41258de0849b024c04b80951c8a38dc6ed824b849a3814443421b802202dc08080c9005a085499c8a291c92163c7384045802202dc0808097012a1c0c1b4834d008a0c9a0c7c759290104061128229052215fc324829d0192025c04a832906b64ce40c740b780220a740648097012a1af410d80b702020d34714864525ee063a080c1c5066e03241ad8843019200b410a8093012e259449a88fb145219a414c8d3b03ba089ca4087570ec60b542c78fff1dd502de00886bd043609441a68889019200b410a829d013202240158097012a056405b842511ea1d1c0808e671cd239647068e471be6118413281c70352206a080ca0d00220a742b580990112025c04a8287049604047058e5f1be217040d4846129ad1d1e04c80930112025c04a8dc71b9e37346df8dc91b8a36f40e3846103524ca2212c0930e8e109446dcdcd0b1e37123a3ce670b1e391a212ca0d0132022404b80950202163c7228e4f1c1237bc125825d08c24012080ca0d0132025c04a8e8b1cba38547268dfb04ca071c12581a9020223dc11d8dab0e8e1094392816e91130324016821b042a1af419b8093012e0714128834d127a24244c082990cd208bc46d81dd056e1d5c3b182d50b1e39746e6824b1ccd094610d86bd0192025c04a835b1c520116022864525ee28a210dc6bd00221944064888912be086c128835b25e61b1c97d84490c5109461a6898711b64ce410c825092bf032404b8095267622943398e28911300442ac86bd01920d741ad867311110946049809704a2257c6e182491b91257e125824d1c751af635e88758f3e004235ec01110ea1c0c35e88e513020114498d4330196025c04a8329064a192c349951b0a791af6008887512621af4381862912be270414e802892bf0a740bd921d12be026404b8e2f0b96388a4afc093012a38140e2892f11ee09546e0493180220a7406580c911ca185c3618622808b0324008829d0196185c0168215008a3dd2472c6c310fd01162c7804490ff156433785b325aa4eb243ac8750f3d210e99c80c10036210a43ac097012a0ca419286450c921a3c34482270afd210e1138087083a160a10dc21b27591e7e14e818f93b228c2008c0c90182006c01680110f3e21d404388e5042a063c4218703038a24c2421c01b005a07140fa81c5126a0fcc43f802b003608b469d836d065647ec461813d0242210a0c7c87511ca28a4064802d042a089411481c5031e3f742c78fd891cb21d44728a18926307d469d48e5812e27c474748a58c8a3e8a43ac6c301960324060801b010e21d418490f90d12191433791a9083e185c9248625044a0b0243ac01b0182021c36180cb10ea4ce4344866f2352107c8b6487580360304043802b061621d445284e31261229604980951252067243ac2270616088400d80c1010e0fcc0db887509c6216243ac01b005604f40ac8843112622c44468887107a22940f181511de5210e7698f011e1a163c39a85c50fd21cfa3e4ceab0aea3ada3cfd4a509af135c50c42e7812e02541aa8ae080230b9c0088fa50d7a524a26bc5e711f50b9e00880c9012e025457081c511360aa48e994fd0d1e006c01681f500220304a49818f037a387a008c01111ca0b9c022858f141e1e7c26b8099012e17723cfc0c90196025c04a879e808b03240658097012a01143cfc61702da19247148328808b032401682150132393c04b80451cae162c2ee8a2285cf032401682150132025c173879f1c9e011472b858b23c2288a3cfc02b0b1e257c3cf81590132025c9638875144605447018df08f3f163c4e442e785ce163c507858f258e135e2f18a2285cf0324016821500560b9c0ac8dee85cf032401682150132393c23080931b8a025470480971c8a1a5c03480cb011204040d482e71ca61ac472582670a7a13c40b78725017e036406d8e470c3a3942173c0951c1206a404c8e4f0716118426a84f30a761f243cc842682db026404b85de808b39142e68e568023032404b8095008a00440b686450cee38a20b6c9bb0f3e05b40088337008a23940648097012a0b9c3248e29294a15842c280990126022404b8095147228c44e984d709aa3a5c6e98e191cc211841c585cd03523a842d08e53140a0994703936085cf26ec3cf816d00220114472801b005a16cc42182e7293a07147fc818f03ea274c26a8e409087025c2d98011008a032404a88429377004402280c90132025c04a8dd11376144a6e8c0451c4926ee32186470c9616cc421c20f1c5105b602280cb0a8605b23cfc0451ba105b60b6802b02b505b62c288e50132024c017801b012a37a46de8dff1bfa13cc23381ad0716109c3cd879d225a1c941ee931907e60fdc6ea8df909920f42008c04511ca01a404c80930112025c04a8ded108638e47088e251e6e26ec6f48dbd1be237fc6fe84f308ce0e2c213826709e6)))) (q (q (ReplayFast.packedGroup 6 0x372604782672265371e05a80bb08b6116422e845f1d723aec75f8ec30132246c6fa859f1d61371612f82651d62463c7574dc3816a02ec7b780f308b6116422e845f1d623ae475d8ebf1d86167c48d4415873210521cac39525010b8e75982e31d49370603580ed20d606e475b8929066637046e18eb91d7a0e1c22d83f51d820044441847f01a6096c13e82811d5e46147564dc3883e50e42764dc1882e47147fc84ec9b7f0fec7604db98386097c070847f08f23afc75d8ea90122116c0348a0d1b721e448969105226607f40d881ad059236f675292111d4d36e61c58dab87ba34ee2c78ec098f703b47b78dbb141a00fc5144ad9807e486a521c1591d4928e600e907e9453037c03e4a2384c23ad2441d06b1d6e0e1c76187551d6208944414a0f8eaa3b02506c3fd07ea36ec8358eb6851309241444a0785c63aca441c58b1d6e1f241fb927b1106170a1cfc477073d281616f8eb28be7019c382881b0f420054216431986321a5c18890910b8e18442f98ec2927b023c9e344b981c209b41fe89b8817302c42c687350e7e1fac25c85cd01723aea25cc3370b1a004412f91c70be6117c23586971d7a3afc49e8005038e3abc13d84b91b76281403e82030dda0b243a9910f06b524f62c6825f210607fc39f87e91279281639f87e921e617124ecc58d1376274e047808d13833abc4dec31d1d4d26ee12f80671036456c0e081c70f963abc2fa8311063a171c18c90e6919316344c088c8817302e4240899513433dbc754499588ea01c42c6928d1d5e071c39a90830f1209243738eab08823adc90a8dbb0f53089c75940b981763af43aa8eb90f52265405c8eb4932b06cc0d58ebf0a123a9a3d4c39908ea10fc2e38487238e1f2c3d440b99d7a163405d825f132a3a9c0d48ea502ba0b2410180b90e7d26562c680bb0a123afc18e8eaf0e6a1cfc3d587eb091214c42fc49839d7a161412f89812236116c22f845d1d723b0c75f859f1d512606000800d23fd167e2c2847b00e216a47568ec104be0044303921901a63af40768dbb080e1fd475d859f20ed1fd604884592235167e7608ebd01da36ec20385a91d5a16146d789811d6a167c752902d059e3adc4de91092429167e1f180110b3e161403887f5059226f43c486e700fa00e40ad81112999260623d895f8d62150a475c1af25f23a923fac159260e043c90347e18d2e150a3aac26301c21d54144858b08b61f843fa88ea8fc3098c07087550512162c1fd87e1127b179c2e1475587f6116c05c8754924f3ac413180e107fa26e475689271257086475949279d620ff422d80e11d5600fc03e86ef01731eac05c490988b611a475e8ec3092a41ba47bc6750d7e0d5419686b50bfe489a47ac6f5046923964548aa091b7147c22648d181be462443048c984da446a45ed137090d22de134928e916319bc417c5fd105d004e00983da9153290c56c8af0913f2f8c5b281e3190d225e7a68fc31f59224e32485d31c5122362a0836901a50dce07a8373037d221e078952a90e3179c5b746f98df217a4a7b4853a9e2180c31146f98df217a484f853e8fe3198ca22437f86fe152237cc6c30c4218048b586290df21fc4a5c48438bce2d7225ac49b292212d23f9c3fd07ea3a223f8c01b005e0a7412583d08df317a41688995013917a696385ff1cee10bc29082d08b97025c2f185e711ee27c447a44d78d1a11420cec1390339093e1078232833b0cd428e939c8147026404b8095064a0ca4349864b0a21004605180110cf607140ce8927111213bc24884d6833b028c00880970b7224ac4f888d08147004404c888d014622248cf88710b7e214a051c19d0242006c01582b302f604f44438ed30126172c7838ea9049e1fc42f486f90fe605946ec8717044e08a43ac829b01451fc676980931d52093c00885b90ae61fc477f82191e01172e09085ca833b2234444888d110e024c04a8843033a1474264951c9087025c458884313e2178c45e488d83f600422e5c88d0b963b4a446c0990126025476d8efc9113146c1e4951c910f03040df81b910eb0ccc0e2802b0a3e4b3463d4843802222dc2dc88b08f3f268495547478132024c22846bd8d7e525226bc09901260efc22744258c8e05b21b4c0cb01320254a7942518d1a1a3ca054011819600bc00883e90022032c04c809308263ce4227424d865653f2008c1c5002102de32286490b590046008824d11f602dc008824d09ad02de00880b7049b094412694a506d200ac0ac80c10126006c04a813d036e109441e8c0f07fe214c27188591df5109677d815f1e690936126836986d20cbc8fd436984a203040df428787fe36e2126c251018206dc12642518192025c04a938325ee1c0c322866d1c51093600d802b027a032c06480c104a2216497e891501260254271824b050e20f41268852850f02640af89831e923d1c279828684a3006c015813d0132024c04a8251181e3b6c0648093005a3aa478380d700760c0c90d85850b1e08547804251803600ac09e883d111a0da444b842504a2524a212c097012a224c14c82b90eae1d7c3b187b3084a0cdc19e8329064a232432586932866546c12588a925a2227a212c4250132024c7868ea925963c3a212c66905aa163c786436980564e0c185815926d50a1e1ff899284a31a3c10d424d87fe303a125c0cb122a) (ReplayFast.packedGroup 6 0x10b60868ea701f617ec4628725085a11fc23c85a6885b231439285fb0f3a043475381ab140e3ab40468111021e09940188daf085a16149038eb914463abc12387430b8e175475f8ebb08ce13cc2f94a238356099407d8033038e24f439a816f08c21cdc2788ebb223208fe21f85c7047d1d0e123860d0a8510b6015802501a6231439285fb0f3a043475381ab140e3ab407d80331446380c2168ebb1baa476c83a442d806617ec7018db91d721e740868ea7011a09940d58a071d5a019c0878111005600940698a230e0a1e848ad874900620e2c21682471d5e071c98485e50e8510b60338daf0b8e10b42788e3b0c9a174c5704e3b8d561512701c5fb0f3a04347538a071d5a00cc088802b004a034c51188c50e4a03ec75f842b1d4e37546ebc43f0a2e14326eac0670b8e1754570d46f1d5d288e6dc8eb908b62682462c5fb0f3a043475381ab140e3ab4033808d0222043c1328daf017e231422d84591d723aec903891a918b17ec0868ea7035602341328a071d5a019c3ce80bf0056009422b87f79342034a3cec0250056035470c80d308e63af22fdc10d1d4e06ac5038ead04ca03ec012802b00623b0c2fd80d51c32034c75e846f08e211b475c8ebf1d76165c34c84f314461fdc3ce88c5100e171c1238eae9447386475e84711d7e11b475d84f30e4a05ac0bd90811d5117ee76185fb1445240648083e094470434753808d04ca06ac5038ead00ce2b648ad87cb15c23afc5118dc58b1a3b02511c69904ca23142e38a2295c32b6401991ed1d7205745038ead0b2e0434753808d04ca06ac6eb4ad988d211946ea45fb9d86281c7568067021a161456c8673144617ec22b846b15c117ee2e385851d863a9c0d5808d04ca456c05f87cb0e4a17ec34c8ebf177206ac07d91db0a89288e0868ea70356281c75682650062288a56cc5851d86043475381ab140e3ab4088810f04ca00c46d7864d0ac2288e1238eaf127a00cc012802b08be11a475e8eb922e246fa503ca0702b916ae234821f1b760ff489885a38b163b02174c5a30b561932132c25b05d2288c761803104ca2b642fe82149b570bf4570c5431d7d2b6613289951d62098470149b19d72085410b858513623aac6dd8ad91d81288e511826485d309941748ec31447098c6f445a79d7e10ae9898eba85d70bac0ab42e984ca096c07d8031085611cc23e847f08f23af475c8ebf1d76169c10a82c91b7e0ba475284d505fa0bae83e837885d300c4132825b0b4e08546d7811105d60ba475a92b71c75169e215847d1d7211e475d838b08fe3afc2398ebd04ca02f407d8033003a00940158daf0b0a3b041fd83dd0f161c849da93130b420454753442b8056096c01280d304ca00cc00e80311b5e4ed421585a1042a185c149835514463ac22d0c5a10b4d10ae019802b004a00749da826504b603ec018811109620454752843f1d4e3aec21585850b523ae457088d723563afa570cde7065110ae10a861706aa091c570426584b600c475682651d5e091c756826b1d6a36ac1368ec30856257c75f442b9d5a0994757826d1d86175475d85c704d63ad418e8ea7017a03ec27993130e4e1e842154dab9d5a09b476184791d7611f475c838b08fe3afc0128dc51d7a0994757826b1d6a02f407d831d1d4e4c4c391912d1b7e36aa6e2c26d1d8611cc6e24e438d6619042ec4e3f836605741708eb49bdb163413681ff0e7e1eac3f58dec9c7b00c452185851c7a082c7564e3d9c7a00b40138e3f011e02447578ebb04e211d4720cdd901a538fe136845f1c32070440d4e3d805a009c0d881af1d7e3aa475a847b2645081613684d50b2e081271dc2671d5d38e62c285a90ff63ae271bc45f04de44ca717c277228d38967578e23811e467270fc4071d81386606f8e049c2b00840434e1187ea4732706c5c11d51232613688c89c17104c9354dfd880e37f2704c4131351381e06e8e059d5217046dd428b84c60a2a701ca051d6937fe20380df1bfb11742684dfb88d2117c2328eb91d7a3aec6fcc41320ed37ce26a83de8f931f246dd4de99d62265610e8eb2817301c400880d3251a096c13f82751d5e3ab4758808f038e37a40ff80dd26521cfc05c87eb080e471c75e85cd132a3aea6f6c26d08ae11ec23784750bf23afc75e8ebb080e037c3fa85310911370606f84d09b7311f41f8491787fe163c7a2488381e6477a3f4c459071210a210fc21f141e3ac22e0c5c10f93088475945c18b821f246f68eb88f933ab4760858f20d63adc1fb83871b823afc23383dd0f22441439a8eaf0b823acc11382291d5636e475845c1a0d63b0c7608ead0b1a220c75587c9122e4c941f9873f0fd217046f8c67b09d9220e76080ed00a24a7c83984171d7a220c75c49179d561f2448b4def87e610141f583911d6d37b620b907f004243a26dcc27d012e03b403589c31d7a36e40694de98022163c2c68eb922ee3b0a388c2791d5e023c1398eb105023b0c032825b01a2038422f87050dfa1fac39085f50bf2173434b86991d763afc2a284f10a123a9c945816e840b081438893109bc33a941748eb4851309741444ddba21201f26ecc0f31d51375675d891b1d7109261b5912884770974124823a9ba713545214dbd836206b46de4dd18e76281482e90491d7216141ef8dcf87fe3b026e6ceb304323aaa3d4c7a91d55)) (q (ReplayFast.packedGroup 6 0x16b438287cd0dfa1c8407d803308561a5c29d84f109e63aec2ea843e8857530c2ea842a8b5b043475280b71d5a12241678eb505923ac41a182051d86059c18c8eb900660074012802b08ae119c23080d31d7e3aec358931b0baa169e9da8e2889133ac41a183191d72009401584891d6205a475a8e07040a3b0c0868ea50352023418c8eb904ca03ec89f842d89aa3afc20ac47f12bd05a61a18e0702d20c6475c8025005612221a1ce07040a3b0c05b8ead021a3a940d483191d72099407d803301a20a0c13e8eb51d5e0b3c21685a702de119c23084f11d7e3aec21f86132289081605b8ead021a3a940d483191d7209942cb8469082a08147588e0706860b3c56c8eb4840b105406883191d7202dc756810d1d4a06a407d827104ea3abc75a81c7059e08144028ebf0e6e1c846d8816e882b0c6475c80b71d5a165c0868ea501f60094015841501aa38640698ebd08e211b475f88d71d75105618c8eb908d202dc7568597021a3a940d4808d00ca09948ad8705220a1e4c1a184151d6223140cf8dbb002a00141f08151222110560868ea5016e3ab475983191d7211a40d48265011a01948ad91050b2e088c9928eaa86870c6475c8469021a3a940d48265011a02dc756859710310c5618c8eb9021a3a9407d80250056035470c80d31d7a11c42368ebf242e3aea05bc3191d72043475280fb004a00ac01880b7062a035470c8e071d7a3ac4139918d1c5e466410a846d1d863afc1648ebb1d82162c90b43158686043475281a9011a0c6475c8265062a3b0c75982211d8236ec2c59172862b02340868ea5035209940328167016e0d0c05f907b06323ae407d80310502085416482ad05fa045c75f84b106290d0e18c8eb9004a00ac234845b1d863af414095251d5102de05b8ec082d30434752808d035203ec132806522b61dbc37e8721068610540b445a7821a3a9404681a901f60994032915b0ede1bf439091d7227210560bd835d03763aa205bc16706323ae40868025005602dc14084150913115c22d87f6882b043418c8167016e0a043ce8585021a3a940d4808d06323ae41328eb3044245cc6dd40b7aa2a02dc2d68647022d0c660868ea500ca288c6d7841506323ab42448ea70352099404685fb22b61f2c37e87210b523b0c2c280fb00660074012802b276a0ba4258816f0bf217d42f985c721121a5c2a285a68bf7105418c8ead041a009401580d51c32034c2378ebc8913044c08a82e8863338346dd84150b0a12240868ea500660b3c18c8eb5016206c40d4814d1d7e3a9c23d831d1d5e1cd43c486e7140d0c66019802b021a3a9424482cf1d6a099420a8585144638346dd8ad905923acc2fd8eb106d61ff475e8e1906b6019449e8eaf063a3a9c046881b2236456c0e183f30f963aac18c83e88bf710544de847d04ca381c51185851c1a36ec49e8eaf021a3a9424482cf1d6a00cc18e8ea707d202342fd49bd84ca381c51184150b0a24f4757810d1d4a12241678eb51d8626ec04689bc95b309d413d8eb11d5e381c49e4a2388ae1224164810d1d4a009401580311bf63aa476192951d5a0b3c75a82831b86034a503c08107e60fa24dcceb5251a3aba464c10d1d4a009401591d101ee3ad48c682cf1d591056019841507e11fae70c84868fc30c7475746d784ca4124757808f09a1105624482c9021a3a94019803101a2115c23d846f08fa085475f8ebd1d863ab40d88e1907da0fcc20b84151b7512260868ea500ca099401986d708ae11ec23a846f1d7e3aec75e81b10122386438287ab09120fb41f9886089131b5c23d8ebf021a3a9422b81b108de3af470c80fb04ca11d475d8091227e019438287ab22b61f2c23e8ec3018e00742c283e5010e36ec7608407091214ac2fc46d780661b5c1f447a9839200140fe46d7821a3a9436b80bb036206a475f8ea7022604543d487e11d5902e605c8ec28fc309940198daf07e2161490382031d861cfc3f587e10bf11b5e36b8eb507e6099401980250056105c1f88dbb0b0a104c7548ebd264638646e388c88daf0fcc0868ea504ca00cc01281af07e2161420b8dbb08263aa475e8dc71c321b5c464c7f91d5a16a431247f99302206236bc10d1d4a019413280330ff209cc13a82711d5a3ad475781af011e1b5c8998e1923f23af23fcc025005639023d4c10d1d4a00cc6d781b103523afc753850702260ba41f84743932a3ab236bc739235a3cba2f9c47b08ea3afc2798eba885b1c8c39c81c7068b0b3c0fe410d885a0d14761827d050604343fc4345885a0d14758810d04ea09c43fc43458be63ae41a28ead085a0344019820d07e117ce1a28ead1c1a36ec031810d1d4e10b413f8eb504f23abc70385f3018a023413280fb08d2456c36b875302f61d0c1ae81b71d511d0e703828a868b381c2f9810d1d4e02341a28ebf08d61d0c6dd8dc51c0e1ea2462ce070b2e1ea69ab87a8882b2324760434584ca26e422f846908ca2b6475e8eb91d7616141a284151d6e36ec76092150dce1e2446282029373381c70287438be60434753808d04ca10b406880330e863ae42cb8819118b0b240ae474387e20fa42c285fb87e6446a2f9c42d01a203140868ea704ca009401580b1017606b40d58ebf1d523ad483785c104fe3b0c6dd8ead01723ae46e789b8817302e4760442d885a3ad475982e102b9) (q (ReplayFast.packedGroup 6 0x3ad47578611211d0e667068dbb2552245c75a82c906b60dbc754438f806e0dde1c883991d6e3aec1a8c40110c10d0e0ad8ea48633116c1fa918083ab3b0c23f8ebf00d2386422b81cd03aa3aac757825d1c460a2c6de43159d62381c23e84751d863aec18a81cd03aa3aac94b8eae862b11d475d847b1d7e11f4761821505161f24132c40704c90a2e0d881b31bc10996031809104c6115c9f3419fa05a387c75b891b0082234475d40158f121cec0cf801524f508862408e071305087e2ad8580840b00940ad41739d52381c7588e191d7a3acc089c37722450436037838f1d5e1bb43a986e70f2e018c00880d3231a0a0413f8eb11d863ad47038465243e0a2c1a088b6817f03dc71740b780223b02012cdaf00660c6475c80b71d4e044c08a802508ae11a423384611d863afc75d8509087e174432686ab1b51009605f8ead062a3afc18c8eb9004a386470383431d7a3ac406888c904ee09c429e8ec31d5e165c79793a9043d009618c8eb9021a3a9405f8ead062a3afc05b8ea7004a00ac10281af1d523ad42e084151b763b0c0b992191d7a12e475892a306de4c720b9c0c501a2150c29e835102e606f2102c0bf1d5a081475a83191d7234ec05f8ead016e3a9c132893d0fc1081618c8eb9021a3a9405f8ead059e088476182051a76099405f88191d59088611080bf1d5a0c6475c82650b2e206418c8eb9017e3ab42cb85eb062a3afc05b8ea700660094015808f01221ca47578ebb08ee142421f80d30c5e175c2db4221817e3ab418a8ebf016e3a9c18c8eb900660344110808f01223abc75d827d0a1210fc76185450bae165c2db8728844302fc756810d1d4a019413291330e720884761827d22023aba110c3191d7209942cb8202817f0c5475f80bf04f23abc1408ec3011e09941398eb11c0e0434752806504fe3ad40d787050f42087c068853c843f02dc75383191d7213c428488071d7502fe18a8ebf016e3a9c08a8113021a3a9413280fb004a00ac0188daf068602fc10f8ec30b42081423f821501a60b2489f81af1d6a1ac40bb862e843f0f6c10f8dbb06323ae44ca8926817f0f6c18a8ebf068602dc75383191d72043475282650856053c05f8ec309123aec04885aa817f0434752842b029e05441ed8481062a3afc1a180b71d4e045408983191d72019413280fb004a00ac0188daf0b42081423f82150fae02fc06986e720f636ac35886752a320bc4755821d044231ec07c442b8856381210fc319043e3ae2215c3191d72043475283db062a3afc1a180b71d4e099407d803109a610ac0d78eb509123aec20a8ec306323ae41ed83151d7e0d0c0188ec1140a1d544d88eb089a70c5475f80b71d4e024475d848988ee3caa215c065222e1c1439e82c90f26001c10a85850ff50f6e18a8ebf004a00ac75e92191d510d0e012802b01aa386406984711d790c561a18ead062a381c6f44315816e3a9c1ed8315059200c41a18ead04fe08546d781150226168418e8eaf011e3b0c2c2810d1d4a06c418c8eb900ca099401287050b561e4c75e88011d76134c754431586863ab41ed827f021a3a940d883191d72135405b8ea704ca03ec18a913f011e1f8218ac3191d721e7418a43db86863ab418c8eb9004a00ac24483db01aa38647038ebd1d6238bc13983159d86168c18a43db9d6a0f6c18c8eb901f60434752848905fa1c543c9870f06863ab40d884d5016e3a9c089806504ca00c489f8dc9001e3abc1f082790b0a081410a8ec305e219d434c89d687b7122418c8eb901f6043475282fd0e2a1e4c1a18ead03621354132821d08563ac41ed8e07001e44fa244c3431d5a043475281b106323ae426a8265059226547588eb31c0e088410c842b1b763aac01f807d0dde1b5c26887930b0a4e5a215c2211d820ffc6dd43439d521224761842b1d6202dc75383191d72043475280fb02e20d0c13a8eb5059e45f43b582fc868710ac75880f306323ae42448ec30b2e04347528343062a0b3c75a8eb306d606da244c42b1d62043475281b106323ae426a80b71d4e099407d82770f3a081489f82cf1d523ad41b780f302e206da102c0b71d4e00cc10241698b2e05a2215ce070687043475281b106323ae426a8265047f34ec0b44205811e02447578ebb08f217540bb843e82d3488448283e0816f0c6475c810d1d4a0194132808d035202dc75684891d6208fc703858502d23afc26a84670e0a1e4c480416982d23ad4015802506323ae448482051d8605a475a86b1005612247588343004a381c21580d3021a3a940d4808d00ca099407d86fd0e4205bc278862e82d3122475880b71d5a043475282cf02d112261028ec3004a00ac13b879d1c8210ae1028ec3021a3a940d4808d06323ae4032826508ae11e423f84730e0a3aec75f8ebd0f2610aa11fc2051d86043475281a9011a0c6475c806504ca3ac470385ad0e0a1e4c11f847908fe11cc75d8ebf1d7a10ae1c584d51b7e0f6a11fceb11c0e043475281a904ca023403285ad0e0a1f3437e9119016e3ab424482cf1d6a0b241a182051d86059c019801d004a00ac4af8ebf08563abc2d380b71d5a071c18c8eb9021a3a9426a81a904ca00cc34b853b09e213cc11f8eba88570c6475c810d1d4a08147618eb10686122405b8ead059e3ad44af8ebf09aa00ac01280d31c0e06a4132808d00ca) (ReplayFast.packedGroup 6 0x2ec0868eb900e200540018ead04be38346dd8e07004a071c75782171d6e0104201820d09a21b9c048800d0f123aec0fe847505924a341108eb4842f071c75780970176043475c8071002a000c756825f1c1a36ec70380630722085c89980911d7611d4069827d1d8608f42c2898107e641da11ec0031d5a37143944217821a3ae410b83e9042e02ec0868eb9002a000c7568e0708fa11d47618ebb01220fb42c2823d13763ad20e3c1691d7a02ec0868eb9002a000c756825f1c1a36ec7038063011e071c49e92ad226616143a49141041a3adc1c8821724d64c7c75d932d1d85085e7068dbb02d23af48a0820d1d6e04342088eb8841b01042018a2882d302ec0868eb900e200540018ead04be38346dd8e0700c611bc0b48ec10022034c13e8eaf011e0834899893d2282161490a90651d6d08360b4810d1d7201c42378ec10022034c1418eb5035623ac7534169821a3ae423780711c1a36ec00a80031d5a381c1068249042e4a3475782650b0a419475b804102d21e6c8a0873900f205348804169841a043475c846f04ca16141f5838502d23aec76180710492085c9468eaf0b9a02ec214426582d23aec761810d1d7211bc038820d0492085c9468eaf0b9a000c75680bb002a097c369424982d23aec048810d1d7211bc05d8071002a000c756825f1c0e092449e823d137109260868eb9041a16144d4423d817600540018ead04be381c0128819059208861678a42842f3ad423781b31d7e47143b48542841b04342098eb882d3043475c8e0b00064d3c08690771d7102ee0868eb900e237ec76180bb1d7e11742318ebd1d76104c88f860724d502ee6fd8ec30176043475c80151c0e40b475b81691d7a104c754859f254105a67068dbb0176043475c801500063ab422c84031d76088448d410d804a05a405d810c829b0b24012814d14850756012814f068505a60018ead1a7638346dd801504be381c1ed8ec0821b056c00a80031d5a097c7068dbb1c0e3acc08685851d820f6c40884671d763afc75481d51d7a41b4244850106e606940dc410d9d4a00540018ead04be38346dd8e0700c60434761859708d205a4394881b10321f5c00281511e3904360ea8ebd002a000c756825f1c1a36ec1428ec10b1e0ffc4088ebb1d52083475787350f121b9c086420d9386266c30c914283ab00540018ead04be38346dd8e0707fa116c69d8f32816f018c3eb913309a21bfc3738739000a02040a881fc800700541428e0d1b76000c1408ec303aa3af405b8201924e3ae205bc217000600540ea8ebd04f23abc7038e0d1b763b042038201041a3aac93580b6842f000c1408ec3002a075475e845f04f23abc047827f1d6a096c064806f1c0e38346dd802507e6080475581cd141e3ae476082171d7e067c2c2821302b23a940d78710842f38346dd8063004a06cc6fe87d700721e8c1c74201807e01f437687530511075600182791d5e0a0476180151c0e38346dd8ec112563aac11e82890b9a1d4475d9141021b110490a8eb6816f073400a8e0d1b76000c13c8eaf05023b0c12d80d1019201bc0128ebb0b9a043490a8eb700be00dc1c883971d7217841ff858b041a3442001c06f00063af488f8ebb016e075475c40b780063af4037846f016d07560018ebd00de075475f8471016f02dc06941d580063af40378ec1002a38346dd801101a611cc761858b04c620440b9c2011d65000e0378015050a38346dd8ec10022101c0698173062a3ae43aa8ec303aa11fc23c82151d7e3aec164828b05c61354175837900061e4c377811282e738346dd8ec1002a009410b8eb90b5211ec23a8ec31d7e3aec107815902e6099210bc5851c1a36ec00a87551d8611e43078ebb23061e443a98ea9037e0d7449c8de71d5d080671f817383623a9200ac0151d61044e1fe8a28802b3b043a18015002216342c78ec31d7209dc8b340159c1a36ec10b806d00de01c475281731d5a3ae41ff81130402256c1678eb51d66088c75581c3007e01f4373873b0f1200540ff8ec3017a09246f98ebe8403085c7068dbb00e23ae41ff806f1d5a05cc16482011d56088c75941139c1a36ec10b80711d720ffc0378ead00da05cc4528113059219dc17982231d560806100803f1bb5044e7598217022601c403785b1019a09241b5928306b5044e7068dbb00de3ab40388eb902e63ad413583db08b63acc75e81131d51085e1cc8ec3002238346dd842b042e3ab42d8826d082a462c0698eaf02e609d404787351d6a1ce41ef82051d4a06bc1678dfb0ff10f7e7068dbb080a3adc8168dfb25523afa10bc42b07323b0c008918d07ce3ae410b8eab02e60f7a1f3c273002200943fe83e707ca3af4269803903a6084471e44d39c1a36ec13980110ffa3af42038a290dda1e0c6f885c4885710ac3a143df9c1a36ec1ff803f08ae009490d807d1d761b9c23b873b1d7e0f7c6f982e31ba510ae1cc8ec31c1a36ec136841523163abc0b987350f121b9c2158eb908d20f6a215ce0d1b7637bc7068dbb00fa01048d78eb6882b09b40088e0d1b76034422b817307b63ae43fe847b08ea3af475f8ebb080e1fd46f681ad0366071c75387e11d690f6e1ff8f32873300447068dbb017e09dc75e80d31c32115c23e847908fe3ae475d8ebf230602443c8912d220a486c01f8eab042e3ab495487350732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6e0fb9094876b09140ed427f84fe08521ccc5e3171d0e5e86082d4872b116c243438f96c252945d740bb8176191c45f437780ca018c0b14025804a16ba1b9c51d26a50db63ae85de8173156c05d821f25ea073c02b80b886d70efc2c143458cce1edc3b992ba86870174a0a83d08637480c1f44315803e00c409f42fd818a06da17cc031006a49441e842eb929e021a0d1c4550a2e10fc22741138226116c9c041a1834601540d042e9818206f2171c70129b60c8216fc10702f10b760908161245242f2145d20307d90a2634692de84f31494938426d8a4a49b427c4265a97e364a12ec43923c109662b480ba849348bc02f91e2847f17fc35a423d8956543a11dc6bf051a3bd2110d527119648f41da93c0842f520485f9418841b180c8e54205879622ca100c5fd092252540ffc68d08a907f66a685e71749075632c865d1aa9073634181610e3620520e4c033004204f20e3c09908ee034a0cfcf5d1e42057c73a417384b21d2c15b416b866a25fa0b4d0cf067a205c742877d0bd652141af414d874a1b720a2c41913d1043697a83b701f300dc2b482450175035609d8237007102ee21c85de817302b406280eb213e091a05bc037209a0edc4f440818d1a1134229807581d602b2027c32f02890096324864105dd005614180d2801b0504a81400b809e47ba003c45d01b613cc0b587270e4a1e8437b8427000e0282002c33105f1000e7548005000603cc75882611d6a097475782631d86097c75680bd040a3a947068dbb00163ae400686e7085a3742006c00301e63ac40058eb9000a097c7568c7b1b99002e00282611d6a097475782631d86097c7568a0520b900160018dd9000a02ec2408003018638346e380f8800b0014756800b040a3a9400180d51c1a36ec0318eb31d520b7c10c836d01e63aac9be8eb1001a005475f8039061a00942178eb918f613543738dd11c4900e61518850804b005400580051d5a00340018e0d1b763aa40798eb11d660b7c1b6937d04323aac06a8063061a10bc82e8e24802b002c0028ead000638346dd8ea901e63acc16f836d1ede44a40dd8ec3124e21948468eb8801b38346dd82051d4a3acc16f80031d520db40798f6f035206c47538ebf063644a400682011d8500360018f6f040a3a940d88ebf03523a9c7068dbb1b5e067c28382e8800b38346dd80051d56070c00180d500160054373878903fa00943a0800d1d6208ec75781ff040a3a944e9831d221a06a47534025800a3aac0e180150dce1e240fe800b000603547068dbb00c605344e987d6802b00147558e0d1b7600fc00180d500fa3aa470f8f6e800b000c0618e0d1b76009401c8ea91ede01d4373820d1d6e001439f8739220a1e4c00a808f01223abc7828eba802b38346dd8003040a3a947548f6f041a3adc06a806322664c3c0ea8ebf205a3ae41fe91bb0225001600182051d4a38346dd80391d523dbc03a86e7041a3adc02f80050f4603cc758800b01aa07fc0fe8585029a054400a8ec11d7227641bb8411263e3b0a002ce0d1b76083475b80030186030401281c1000a00dc08983911d7101d60058e0d1b760814752803900060354031878913a61f5c0a681a92202270201cc00301aa0034758808106ba1bac00180d51c1a36ec03c8075000200e2040c00d1d62002c1028ea5000638346dd89d3007206a40d88ea71d7e3aa47b780750dce1bbc3c487ab01023ae425c8ec322520b2488087e08103000c7548f6f0fd6000c1028ea51d523dbc0d88ebf1c1a36ec201902d1d6d01d600182051d4a3aa47b781b11d7e03547068dbb1666020475b8a0d205a3ae201cc00d1d620814752800301aa031c7068dbb00c61f5c899911127961b9c39c8005010207fc1f983d50b0a0fbc75c400d9bb2000a005c00302d2000c06a8e0d1b76018c1028ea51d6a06bc00691330e721f5c37380c701723adc0058ead059e1c4c40c87a90176161403a8113235e3ae2005c00b040a3a9475a81af1c1a36ec031800301aa00343eb86e701723adc05b8039007e3aac0e68003018a030c0608e0d1b76009410a8585006e0e4c1c88ebb1d72204476040b7840a3a9475a81af1c1a36ec031800301aa00343eb86e71d5205cc7b7400d9d6a08147528003018600940478091001a3abc75d80b71d56073c38c8eb701721b9c3c4834512563ab205cc0031c1a36ec10689a0816f0a1470681dd045e000c0058ea91ede03d47068dbb011e3abc0078001050a03548248ec1080e01f4373873b1c721892005ceb5000602dc75680b9021a3adc4d080911d76000c0468ea70016000416482051d4a031c0b986e70e163ce475c82fd09123afa0b9ce0d1b76000c06a8e1f00f905a66ec8eb0821b000c4d0800301aa38346dd8403252238341068dba8173081475281af000603547068dbb00c61f5c37380bb0172083475b40bb9342000a05cc2051d4a06bc7068dbb0006035406180c1004a36bc75982dd05ca02e4755803f1c3e134205cc1cd072902de16482051d4a3ad40d7800301aa031c7068dbb1d523dbc0798eb101723adc79c8eb907fa02dc000800d23e6072205cc041041a100c26886e7001a1e240fe40158006035411f4003821a3ae4001801508f605cc75f4015821a3ae47068dbb0006081475281af1d6a02ec0d48ea7012a01c40d88ebf20de02e2001c1691d7a) (ReplayFast.packedGroup 6 0xc24274430f818606dc169802705a2054c43b807100de01b403584e30032027417d830f12b621cc4e28a250cbe054479f8deb1e8e509416d85290b290c3e169801909c6030c0db82d100e201bc03682fb061e258443d9351139d0c3e169809d00e201ac32d8681102a1f5418784c52a6a153a187c019065a4b6c32d801906c60c3c43b436385a20bec06181b703de0d8c4a985e711a50d8e32d8681102e1df443b806f00da4bbc94d8337112e16e435f8a1c85a70b4400c80cd861213b2013c06f00e20b4401385b10bd621dc066806d00d60b4c19d887b106a273c51785b70ac228d4a868b9b12c20d6c0a8833d28323d9c6fb8f531ec6209441487670f761df485c863509b614dc404836285a70b44169833b86120062169c02705a2178c0378071114a28542d9927d25ba0c32013c02721a601bc03885b10bd6275474283372a76247a013d0d300de01c42d885eb20a6202c82a802705a60cdca9d833b0a06027219dc87720a6205438d865d019e030c038806f00da220441b896702a20cec0df854302c63cfc7a38f4b10125092169c06f00e216c42f5887720a6205c3be880b0f6e1d8c32e858502a60334036806b1d0a2204357835b12ce054485c8df705a63d8c31a84db08ce16541af46af916e0b42013c06f00e216c42f5867b05a2009c9d3905b0d5e22de17d80188d5f0334036835b12ce05447b34027819a1abc168867b004e0cdca9d830d048e3ec2454c299288520c60ee91548d5f01c40378dac8b67191c321807100de16ca187c30f1bb902c6058807a85db0cdc8d342d185da1abc42a801905a21c0609c909885a30b44176887b013a216c82988150faa19742a482ed10ee01c4037806d00d641a47a18fb71f4e389c41894248d5f12cc357454786ce0e942a342ed85da0062357c2d109d10f661ec868085db030c0df82d110ee033c037806d26863d0c38089cf02a213544b08fbd05da4cfc35785428e0301b404e8f43268601bc7d386e10e020bb499f83370cae48c2380c7010d0220543ea894709aa1522370c2cf25350f6637090e085a34d9406680c300de01b499c835b013a0b441ec81bf1f4e3ecc1678f4290ef21dc4bc85e711b121dea18807100d64ee22dbc07100de158430685b690cb4dd4323925490c314ac16d4851848a0c9a40dc05d28a1206625490508e03197432f89468d971c0474e86cb2075204668585e517151c0679487011d21201ea1280dd02c920162468495111920061aa823e8ffb025406947d7a7c21f5c61142bb8d8e188a14fc29f02560aea3fdc08b01223b3a387c65d0e1d1fe682684ca8fef128465547f58c9a12c625884af006d1fce26481408fd705dc258811686a303841a847e1812e428a3ebcc350a66305a3e6c5250a4633da3e4c65323b11ea619583208f43413c82b94188cf3408c33c8fee884b1094a8d479d88be4f9a3cbd3b524851e0e32385d88d6f1ad46fa86b68ba30ec42e847738c521144074876e82971afc0a547718c8a19242d7476f88a21a1c226476ba8da52623adcbb90a791d562508523266d1d4e2f585028ea31984292869e872f0e5c1b0474b8eb21cfa3a4d2d325a11d0e968875b24cd1d064c48edc8e7f1f443bb822b86c208ac2a4473d86c22a748af47399152239458b812118251cde1f9807c8e6b3c4c4ed8f4c8e4f2ae4392c5e315791c8666d85e319c509ae9f18cce84cf09ac1338fde85774b4c15d4719894214cc26c47138cba1284291867d28561362388d41b1b011c3e32f865918f91c16a5f8d8488ef198423b45038cc6140a380c3fb0fe506760ce93d28be717cc3b446ff88c2425a145c63b05151bf622d8e10847f1afc11f46f78a36239a376c0d712d51bae01d89b6804700bc01146d78a2a48ea369c41f110d184e04589688c230cbca83460f855a53222fdc45f226917e615194108be7434ca4445e1803a449a011c01b0045174628b94d28b9b0cac85745c58a2e5082247c6bf091d1706361949487370e441cd84ca8a7314e4a7645ad8bb2177c23e90348b5723d411941a980b643320aac1a902a916a628490748b4f09f42ea922c8b4721dc807428b8c821924145459f8bce295213cc59f0d7e0d146228c3104f22fdc60e865d20a620543ea89432849167e6188c470b3e14ac60e459f988e30c42a483450ee231122a3c54709ee120421188da868b1b0c1a245018a2a14021a2c64f262a0d122c0c3c9077615f4323855f13d250fca264345a9c230e42c08345183916063448c1d14d25294a8988cb17ce05442c08c032a66088c1b54581983a09e40dd892d125e0fcc273851b07920eec82684cb25e60fb48428c3f07aa3d1a1a2c27917ee30c43368671188e26445f341cd82a2073213cc3451862311c2c08be70cca49842f582790b3e309a2c0d383188a167c6138c3124c217ac1a28c4713fa209c3ea85250b02151a2cfd4e11872194436382108b0312048784345a4c24fe4497892d2a5230fc60e86670bd6300c1ea9001188a16f4a7490ed0c62202c3db834509ba14849678be702a229a229dc52526c1141e25492788423145c97d41db8422076a280c129247513e61e492f289a709fc82483208973178c5e444778aaa17b42cd44698c1a484a216c55b116a16d2215cef10c510d0e2648342882b03cc0df43e783ee0a1411642d982a20b621efc15105b9)) (q (ReplayFast.packedGroup 6 0x19641598677041e20bc2c282c906c20d949338341050a055c26e84df12b62c6415484a91d9224fc0a4874f045d137e2f18aaa89bb2c2c4ad8a9482af170c58e8aa70fca048408e870b02ae05821e9d0cf10161edc82a86590cee083c417867b128e24f427486530e4e0f4c1548ec90c9a4be47d743d38cb241543db893d041e19dca0b877107a63b248d0814925f2137c26e85210c6a02bca918b22927b083c281852b125b17aca0b877107a63b240a484de90e721cc19b892d0cee083c41793cd12d521ce8758677041e20bc008896900e6020c4398ec90292250c49e896b20a6205438d816312f3178c567496992d219dc107882f128624f44b58653041e19dc32e9053284a203440582850eb21edc117894703ba0adc31a82971d9219340a492f909ba0f4c7d79416927b2b1c6b28b37127a19740909028928719dc107894292d7178c6b7496992be19dc107882f283d12e625c892e92cf00c415594e292c31244312495f8cf612cc274495b824215cca2743c58a3a192c43983c5247d254e299865d20aa1edc9bd858b0e31253e0998036928f19dc24c86470c96543417b83d302921372012c67704ea09dc0124943855220ac97c82f6927f194c11b919a927b414c40a871b0cba43ac1078011284a0a1411780730106058c439893982923b22497d4ab16f124b61b08779101e414c6b2474f80e6058a2f0d07903da0cb432a82a9002219dc10782f30bc202d446b92032a19001615080050e9e0414179460f8c1e538a495c52b1c1d1d3e42d874e924f0a8c1959087060a07b48489099123f041c09f4917886e0202488c877114924362f581dd042d242668a85e51721207e2fe9260862b149414c951f103e0c5441149058bce2e4a480c1510ed9226e27694a509da43e42f48029067631745468b0718020f7c677431f869a0cac33a92cf063e3f0204ec5ff047e469c3228641013a0c8a18fc31f113523d62f38b8c8eb71d6c94148f18bce292a475c5ff0c41239e2f38b848d77128478b460d8ce6183435d48e5818e06da18ac7590ae60ada118c5e5149503be118822d01de021a11ec64704790b1618a82c48ff309849f3401980321fe23f0c0190fc11ff600c87fc8feb00643fa44b1803212c20d4c01903511ade00c86b68f2f00643cb45ad803216b240ec019103910ae00c842a8b0300642c048d9803246521b6c01906d9071e00c81c685f3006417c48d780323c8a106c0190419234e00c911e817f006405f40158032005205bc019016d234600c94cc919300647b548c5803248f2446c019111922de00c8a00914b0064a074897803248d2440c0191be9088600c8220905b006441646118032184243dc019299d0e4e00c839290ef0064a1142a780320a9a439c019298121b600c917090b70064a56485580324ed241fc019231520de00c928c906b0064991483380323e4a408c0192431202600c906e900b00648e8428f80320a3a3e9c01920e1034e00c80d2806f006401b4789803241323aecbc315191c7635f867506aa434403894530d691b86732932e8d5f41843e9865d244916dea528c588b6725f477c43458bd217941a24595a94a317226dc5e7168d0f662f28d14879b34342f38b908733204419dc5e70731051e199851f028d0c3e00c85ff0d7e18840a592c71c8617648e88641047d0b4e00c8675262e474435942d1a06e40c42798f96849300642ad84390bbe0914168824909610b4600c84390ab6177c12288bf029e054c18b83cd07723daa101c3cb019d054e00c92550872145c84f8495100a083412185dc829f006445f817724aa10e418e836d0bba41bc24a80a71bbd043600c810d07964bd20a2c47f0a8503e61979348819f006445f817701f1030e32680bd80321d7205ac0191b35027624485d880df431c2a7406b803204d4a624019803201ac185806e80fb0e1c1d4406b80320a4403593f9003101be419801880d701f44ce806f00d608bc00c815305fe24fc1828831121901f6037806b046501b628a9262804f07749174019804e046403e8018804f01b41878019004e215409c807c804f01b442d833b004e21cc32d83d880fb0c3c197806d0546136c1624071865e4ef2036c09d018606fc036833b0cf60c3c16980cf09d2006403e8145040601c425480bc813b027406181bf00da0cec33d830f003201f41019053102a1f5403884d5016a1532038c07100d64e2c71640b5867621dc00c830f0cf601f41019053102e1df4036814f018606fc05a815300d6116c1b28a2b1222276c7894203816a01b419d82d110ee0bec3708946817b14f426a89ae816b01b419d867b061e030c037806b037e38840af8f0100fb13a409c801880db01bc036807d01864b0a03ec595016a02f435780270b660cec33d82d102a616dc40a871b02c2046401e807d0dce1e2410182c9061a00e40f788f10bce282a2dbc0270b6e0cea2cac6af0b660cec1688153018601c403681bf1e8e16547a082231e7a070c38e9053209e44aa38ed16910ed1abe2d9833b004e058c38e88170b6f414c4e245b3818601c403685b3037e3d1a2d9c0c30b1e06fc0368f4c8677009c16880c300e201bc03685b3067621ec00c81bf139e0bec9a8896086770cec16845b386762892262c36108ba038413081b30df50c3e18784c489b707bc43685e7107d1316168801906c7) (q (ReplayFast.packedGroup 6 0x22262f38b60905b0f242c1427383ba04646d3402584e6009238cc6630e310be601682f88abb226c68743778aba0dda3fdc08d0ff51bde25586f68f3b065426381408da3040c36846e58e0620b22fcc2831125098e131879c8b4319ac4d1411387fa044a2c0c65f0b110be600f82f8800f06b400340a381462322179c8890b010bbe9eb88a4854300a415040b782e202da150c2a10cf60c3408581bb1f7d0b860b8885a85434b742d082a10cee0bec10782ef05c20bca2d0c6e506620c1414890a520f20a8c2fc9091124e20640dc80ed01ea168411946e58cf600a425c94a90dca13b2170c32d05c11fde3fb8ca892872b1c53a833d150124fe1e18582900f12446f8479782e21e5a3f5c12908a10f8e24883e28deb104c1d141a389220dac1df88b522862c542ae81a28217042c6f886bf0022450c24788d88443124422781a3084210d4844411d8cb6201a085c029021637c437a8221023a16e48ea411d823a366237ac2c5000a042c6f88491044224fa26cc17727bd134615887ea84431244008822106d60efc01984d90577015c2684235852208d411986f505020aea19ac33503da079c4a14335866a48041638135054d250e19a806b054e0b0a1f1c3b107c61082085c029021524fe49f84b8858b4fe46f8410b82164b7416294a8927f05a449e42c5821637c400282c50dcb0cb4151893d0922413ca8b880d102e1cac3be8361066e0c84191922d02ce1b9401c42c5858a12e249ec93d16ce178c5b4493d8bca179c647449786b60a8c1969079245a0c82162c10b1be200448528305052241e40f381ed124e1e240dc8497010a24f2152c2a5058924f611982a30b41042e6f8940302152446195891092730bfc8d18629103a0e0a496c86d0c49042e6f880110be624b4248851b077a467c22a86db08420f94844806d09520154a168543021524b649694d4925f2d7c2f38c66925b526c4969155125e15cca3d492f925a3c0ca4d492d800a527c57b85e715a5201e32e865f18ed201662f85e516b90a1e1438de51d021004746426b8bd609aa283c4410c490eee2f2827885a703d43fe4005800a141c0fd8df1078600442f986bf06b20b4c2c183bb1b7221b482c47b7821204fa1dcc55907710b4e35f80110c420b4c311435986b2182ca9f47718962142a38ec8cb03e200da2e2c67725e6156410783b98772444a283c67b000a141c6f84271848e09c49d245359b721882283c3bf0922500c1b591e32a2622d42ae84d909a200442c084e889b3113c0d1845508f22ce2268c0ad162a53ea1ebc037118a0dde1dc857c867f148c6c7429b8b8a150a086c495091a034a01fccd50b7a328a002c0050e3a00fa002c03f053600140868d870b7a226c0fd822b8922146c8cf83bd12362cbc22a410d807e0a6c086822b067e226c32d86bf284a0a148a1422b8cea1afc002822a867f19d435f80050b7a08ae6af9053102a205c3ea877d045504361a4829b007e001466a85bd11360434497429b807e16fc44d810d0b72001408ec5e70bc62f3a086c6750d7e00442ff823f0e42188201fc771100a07ec1bb8d8d007e355c829880b12a6141c6b9403f8ee20ddc6c688050b7a0d2466589f713e607ec0088b2d1572355c829880d1016205c39589530efa35cc1b08337007e30b417d90991f623d6408c813302ce53440bf8de70136043201fd053102e1df41b08341067e205438d880b0f6e20343ac865b0242548c08e8165100e513c14d8635007e4a2426883d70a6a13622a0c541228a218623886208e9f23641174377900a196c2de877106920ddc66d8a1f1436131634088170efa20543ea85490a9e1314a124377900a1dc449683770cb61a0440a88170faa1df41b0833700e21d3a1bbc92d100a1dc432d85bd0d02203440a872b0faa21841bb925f16390dde915837690c32184553492d8ee20d244308cba90e73f543b748058ee200146cc8d8710c2357a3b8c0050b721f942dc80050ee216fc2dc8005100a1ca41bb8861155120162dc8349000a14ba3f2c5e717a51dc62f38bc08a63179c5d5452f8bce2dea1bbd0cf102a1c6c1bb88170efa1f5432c85490a9e50941b085310a5e038419f86fa86930cac1a4943c8e9f36542a442f18832132a109c67705de0bc410992fc8e430d6443645e18ca61e2446845a18b4218921a9c35301a5168679885a085c30a84170815b020a0b0a2e1c8050c4116c609d894e89bf145c6ef850b014e12c226ec5b10b5e11eca9643d38cb2149484d42ff8d1a188a135c2850c45055e02f9412800b09ac0ab820f0cee004417f8291134e093c028800512ce3d5485281f4800b014417f820f0cee43ac002896703e909ae107867700221814941876906b216bc2d8856308f60fa4a2c80d282af055c1e98677041e20bc135934087a7055c1e98677041e20bc13582790bc630621e9c3d302ae137433b820f105e09ac5a044dd987a09ae17d85e082af055c33b820f105e09ac65d85e3197d09ae26e81570cee083c417826b07a7083c1e944dd82ae19dc107882f0e41055e33d815709d90f4e867880b0f6e415432c904b0a0614ac19b892c82af21cc86788170efa055c19b8e8506be17ac1429417082618920abd0cf102a1c6c32c83f312be083c4a183d302ae2c6c55281212a46058414b893882af433c40b877d102a1f5438d880d0eb2) (ReplayFast.packedGroup 6 0x26c432a851b0f92479430c81ef089a1dbc15f822703da0edc9be80a305be179c5e88a57172216ec39a40d5860a0cb41518d91048a03340e282830612195406a803903da26da01fc28306120c14196805d019a04d415186031b22175482485eb1362195428d87c923ca18640f78451057e089c04d924302ce00fca028681101a1cac0dd85e703062b8c51d85b90e6900fe0dd897d0e6a181c3d6803f285e317202ec28306120c14097805d0072088c0f68135065a0a8c3018d910ba6175412285eb038a195424891430d1a0204228876f074a0ec404d937d10b6490c051811502ce193432b82ff131a0b7c1f185e714ae048c57342ff8d02203417f87af0e56179c183836703062b72183c5e716be04cc3d08b7085ff1ebc395818316220d9c592405d85060c2402e8305057e04640978135065a0a8c3018d910ba6175406690490bd6195424881ef0c3646f485d844f074a251c32b83e280bb0a0c18282bf025e04d419682a30c0636442ea80cd2092124402e81ef845e18a436d84d680bb501408c86031b22175414291bd089e0e9402e83b3123e495a09ac32d05fe04d40f78583245e24fc152831a826b0c14141830908860bfc141813505060bfc01c80d5060e1b4c8ee40d5819a0c1406a8968860f00e4182828305fe0c24a2c80cd05460cb432a82a509a608bc142828d237a364408c84910c421a34452876f08aa175c1d2805d0f6e247c32b8323066e0ecc18382de87671a0440688170f5e1df425e835f29b10c1e46484bd25fe0c1a16fcd8b05be35f42928d9e860f179c1af8b7e85ff0334151832d038a0a0c182830705fe07bc91788cb07650bfe1418309060a0bfc22143b389a626743a74307844e4774443803885ff0a0c0e28309060e0afc0f381ed04460bfc31284ef003211042ee836384860432183c32d038a00e409792f102760c1c12287330b610b7e6488d9f0f3e3362103c2df21cd033696e8305019a047414183090ed508061de8838825f0a0c18484ee819b071414189f10bfa09140669459026a00e409782830bfa033409a82a3061205ac274413584462582097c12f0276268c0568200825f0d8c14140cd819a0a0a035c2a3065a07141418305057e04d4097806b017a081a099c5e717450356182832d054626c40e280d5007201b426883b310b5035625480d50546071414183090caa04cc05e8cd0840f0ed412282071b2125a6151832d026625a24dbc78919a126c69089242914b427c02e88a4935f48b46c849a78dae25a24d1c3b30b61268683b9212933b0344380939493374a844d4862085070cb414149958dae3b52175c05320c60baa4c4c1ef245d125ea7b887285070a0c0e283350052125c399470181a20d6a24bc701050600a40e28305092e180c4c4820c931b32d46a58b7d18d9262604282930b551c06141870109cd260e98e854293030e742ec497f8b1a162c7f947ad9a2634642dc855c87c7232425e87ad20aa25fc1f18d9e92ff1a7434d8c83198e1494a0c8c8a919334dc4648d2d0a4a352a303c5bd0b7e00fc6cc87a11919125e2fe8607092d232665a8d4b0f3e31b2221c11d0ed50b0628685130886516c6eb4283858207b4182828311910f8e2f38bd885830a0c160864521ae13a2153cac50bce295a141c2a720f207b40f383050caa138c0e282a321321e2409983e3083e0894312897f092e09c4141832092ff02f42fe8cd087c7426483c81e7038a16c415383e3045523261519099114b247c92142a7838a139c15383050546125c83c80c511920a340f388a509a608ca452c8a50cde13b2153c2a709cd25f65408ac5158e05a453a42a7a0f207b40f382a703da245e1db89170f9125a60bc924291df23bc56643318bce2b12182c331060a19540e289398d8e0a4449c869492cf10dc2ef4705a7e61432132d4bf04ca1c142918d7092bf13cc74c495ba0423f42493d10b29d90e0e6078fd707f226341c1481da4d64c7c92c43839e160fe478642c78d8e0bfc1c1881d06f90b0e18282c706620b0c46480ed214913ae2758e488587249c27642a7854e0b0a4a9c51b08a5253e4a7858d0b1e40524a7cfe70b163fc2022c0451c9a162c72b44eb9fce0ff47f543078bb6177404c80bc858f0cc42758307214a0c1489d82c6928f01743db44eb86620c1c1138f55220d0c1e2758307124f4ba49c18234808b1634022431b854600e4873805d123d074e90181d3063523be2f28a568d9700f401d8002850f0a1c36548c9a53e021c09d82c68b47168c46493991ce9229632a81c50546426445286490ac61594161c5b1058523b68e292a1085d23269c283f51cdd22ae99a944a914b130c326489391b218a221fd4e50cfd03ae6d383c90a3654049ae8057015a031c075843f21411a1633a86848fef0a0435a47978f2e00da2cfcd610fed12e61e4806c867341d409442a1826e04c446241cd8bce2d120b1c5e5148904760fd8df1023a0f0c33d810b005206ec0b1411d927a00a408e41639f7e419c186411d821637c408e867b03763efc18681ef127d04760b194b702c637c41f982a1023a178c2f288ed11de13145df41639be20fcc150811d02c6335c5098a11098a36220b1c4b9054204746f8889307e6042c33e88170efa205438d836506c20ce42cf810b02a207340b1803d0bce22aa449c3f31396273465f84c51ab5)))) (q (q (ReplayFast.packedGroup 6 0x119c0098744827f006c015813e8c0f3f141ff8e2a8c030fbc1f680c71c2917e633a834f200d174e28c87048ba33bdc52b43e38c860f8a2dfcfe708ce3fb22d8d4a509d916261e182830af915ce48d89a926f2236a1ebc8cb2a260f5a29cc5ed04f114be2ad937489bf15742928cf889b742b40c344d7967e04ac6a344d39a8604ac59d44d1a55e458a262c89b194d12f60e4839a8973072437b44938a3a04dc40d89e8878b43ac1e2448f8866236a215d2f90e090f8e323864b0c1d0ec697c83b087a750fc43d43c78cea08fc390831a876b015c03a43b383c62f021d8c515076102de28d80b712a50ec6254870484130aa410443938d7e043495e4023900e008a1b6c32f22920c7c0e64367886e0ec446d4023858a047405181fb2292008c18fc3b7086e236a011d51106360cbc011885504fe364218dc6bf11d50c5628f80ab27a10c2628f80ab279d0c1e0fa81cf2361080e21b80368347179c52841458346080c32381448347147c19781a328e2080a0d1c17503450c162498bd681871e2406142bfa642114a155c7330bb6091401b420388724e820a2d375028a378a0e6c3670c21028e01c80a282db0d94131854a82d3409c2cb8ff48147028c2df816d023a15ac19a80a302da04740b485fd0ac2277c9ba82030922189414281cd0556223c3eb935f185630d43578c208557179c5b18b650d5e2d820e6c16d01460aac44781cc8557179c5ad420382da028c2df94f503ee21c4421865f09b6241414c833d072d05a605185b90b7e05b410182ab09220afc447816918850afe394940512b2131464442ab814616e42df88f4840716e429740a382da0474051814f0eb6179c1088203063e19fa101c16d023a15ac44d8203102e1df440a87d5101605b408e814f061203545ad8b7516f62dcc14c85530ea9080e40b877d102a1f545a280d5169d053e96385ff26ea191c320814f047d028e18d80a30bce0afa051c0a302da0c6c2f3820302da19fc40b877d102a1f5418392ef16ea499c5bb42038a3604741b484a9060a159c0a9c20302a5028e18d82ab298e05b418d867f102e1df440a87d5101a1d642f380a3060e0c541b686ad25de2dc218acad515be2b74568833d06290db69778b448147124408e85170872174484f84510ede0f049be80e92372028c1b3c24505dd0c6e32c865f06350aae33f880d0eb2179c5d18ae916b21ab45b6416d80720aac0b6856b021616fc19ac89b042317fc35e416d8556042c2df867b0ad605b49fc881f0f5905b6155810b002205b49fc85bf219e203440a85e70ae61d643ea830729022d1a0b6c6c7042210e431e863b13be49549ba8853021a05b2155c03905550c7e32e865f11110aae2f18ad705550c265e08b65174e1aec5d942ab85560c2418f85e7066a2b9218fc2ab013a179c18f8ae8861309e404e8308866b4cac5cf431fa6562e8a18dc5e716d90c262f38b588557178c01c82ab04f20c6c8af880d0eb20c249958ad718d50c6e1558af904f2457c4068759061342f456b8a3e854327f415083c6853710e41de829b0dad0aae01c82aa860f2d949338b628557207c2f386c722be202c82a880d0eb21964148830906360c7c79282990d5a15b44018499060e2b5c5cb82ab17310c1e3638306863f4cac56b8b5e86374fe414886c722be202c82a880d0f5e2d3c5a382ab169a0c1c24c84a91dde2d22184c2910d8e457c405905515be2b8c5698ad10aa6539c155849915ba0c1e28b83050c764bea182d37524aa17ac69342ff866e1a12175c2af05d50b6e16d929b05f7148419b860c82db11fc0b642ed824e1b82124c29d04910bae2b483b483b715940ed42ad8ace259a109c2ad04250b8e03286d085c3030426f42df8072466a166c31f28cd0afe5b68ae916b2162452c42ab93fa521c1e9416d8c5245b414780950e0617e40b642a587261dc2151c67510010a862f582cc841308241da42838c8e0a844f441db8556076a13fc24510f5089e2ff81ca813b0cac1a6809c842b06c429c4207850e108444d41ed918a1fd20f3c10d2371071623984710d7104be335812e834710e428b88bf0a1e191c3529374825f4494a2540eb897203aa06ac5490a420bb41b040b5a43a10aa054c6bf091e068a01fd1e3021500e601f94a5007e43e401c403f865a085417d90dd0546071432a803f262a0cd40148733086e180430c92e1031a02a406a403f842a0bec47b832d13c607b40f390dd0546071401f82072122145c2588107016a10d4097403f842a0bec19689e303ce437401f84e8842b0cb401c86bf0f9213a20f7c2eb045d05ae06080868277085413f87f682734d7402a8075015a1134063940c826b19dc107882e825f125c28541158baa189206ac353064500be0178099018254743b7849107a1033601b843d06d902de03a844c80d721b4273405d8446052a01fc32d038a04ec48b85b0807300fc014803f060a0a8c0e280390a3a05ac09c93dd03ce07b405b4039807e0a8c19683050072180c0978d91048a175419681c5060a124446d83c107621e5a01cc1c5060a1ccc28f806b00720b849ee403f819a0c1409a805d131200fa02ec2a3065a0b8c068899d08f211fc4d78031134e0a9201fc13505460cb418286031b22174c02e80d5007e0c141418309026a180c19682a31b22174c02e80d50376175412280cd2092) (ReplayFast.packedGroup 6 0x99e07683f508063f9c0058e4884270ec47a884d50a863fb20d6c0070a7e3b547f6400980123e9c3e4819315ae06ea0ccc4051fdd0026248851b110e1a3c6da9002800f3e9c07681b91f4e001c7f581991b6a00240c98195200500267d380071fd636d4891833327460022077c3ff1fdd02fe1a4815c80133e9c0cc8e49000e3fac89180091dce3f9407783f308261bac7f782331fce1b9c00880bf051e0e1c39d894f08ae0f720ccc0071fd6065e7d380ed20c6107c369929f01cf039c077c4ed09ce435c32189e881cf06ec6d284ec8013001c7f58fa701ce02ac00490731c9100260038feb088a3fa47d380e703163e1c0c88f1501fe06640bd8db502be3d4489181ad04ce3c641ba8fed1fc63f8423184f304c203740044007800e039e1098fa6800f03bc7f3845b000e12047d380ed0322062c0cc8f151f0e039c72484eb02be00f47a881bf035a065a133c15b02ba04442fc8266835b3e9c07681bf035a06ac7f68fe302b605741a7811104cf10ac29f41979c9202346da8f1906ea3f8c7f082611b81039e0038fa70322099c0c581970332039a133c00726420fcc7d3819901de36d41ba80e59f4e3f9c22d8069090218947f0818b1f0e02340cb819101ca0dc47f181ab0ff103967f080e11e2a3e1c07f817b06fa03947f681ad090d03be00380ef082e4c82077c0071f4e03bc78a8191042703b40dc40fb84ce37fa077ce4901de3f9420180df02be3d440ad92f900663e1c07d91ed123636e47f68fe91fe213cc76c88e3104103ee7d38e4902be3d440ae80ef1fca1b5c0ad803301f6001c04980ed07ca084c1b7c835046503ee97c8f871b6a05741f1840320ee47241f682c71fd211ec93e8fed0a26226c2798d010a561212077c0071f4e36d41c890fd1e2a057c7a88411205a057497c83e320ee3cb47f68f870a263fa42798fef000a101c86b8cfe800f1d3c7d384150e9e3e9c1bd80071ea236d407686e51fca03bc724815f1e2a03ec93b81b881f70dbc20a40078dca3f943908e49000e12042758fa701f63b9a390d06b1f4d03ee0768720800f54c478a8ee725f23e1c0be815b01f61b947f28411241a41dc7f680071fd109de13b847923bd1d3e3728fe51f4e41ac119473f81b622f40504721807628a437486f301b602840bd81b888bf117c22e8ff111023fb2372c3a509023e9c07687ff08a9121e24391b50f4903be20e805301de089491946e18072050236bc10f02b503b67d380ed01e608ca368cf8725f23d4235dd43908591ae6328905e8d5f00e460642fd828a00a20f3c8d903cd045e47282fd0ffa477c08b44d3807231045e886b919ba1aec59d86af09a61b2e12a81870b971cb439790ab0ef6172c15e46af97a21abc5e883c90bca478c6d046bb97a21aec21686ae8d83091401440cd82ee033235ec5890b691ae656b86b889b7048426d91508d731ae46a18349192a35a44548ac88d772c246d046b980723102357c5e71b2d1ab624e812b27e10bd629582f50a0515162f585448d4b00e413c469d8992542231dc5e7148908f611e863b07fe0fec718463b9f92101c716462fa4f6162c3c882c526ed17de278853e84df09bc235917d0d3217da0dac1b501a5182e09b87888b9b377c31743e783ba0f9a2e5c25306c9169e94e811c8ac719bc34443c18cca0b54a5890c48703049c39f82d38eb21ebc2d342c78ac60b1c1e085cb193d0716195834d0d82052c3148623070217340e2860b05a5172e1a686c105224984314823b0dc90b1e1e08c9f11ce33bc328898f0d8e0a4420d862903ba172c62c94810ec2205c1958f4f058e0c2c8278cf48b970f041a48c9e87830f045c245a7857218d467643c18782179467943c1878233dc2ff83c119ee239c677898f116e072c91785cb062a2c0a1e0c8e719de0f0467885a70bd617b467985b70b6a2c0c2e5ccf511ce33bc8f183c9265633922dbd25928fe16be22091e28b4f169c10b8c5907821fc44738cef0b5e33d42da8005160619fc4068759057a048454445af8b4e085c2db45a787821fc42d393e90d39169e2d382531709169e19e8c5907821fc4a528cf5000a4f922b2c30b0c9e0cac49c456380722fea1e0c56319de0f042fe938c8ac717141e085fd275a077497983a518b200a458184f919ca00e45fd8299053d0f061e089df20ee158ca3e844125e5158e4738cee87a715844d093fa878300e45fd83c119ea042c1e9938d19de4a747928c5887a733cc0ee93ad07a50f0667983c107a7178c67743c1878233dc7fc8c9f0cde00e45fd8559253a16bc5c28c5903ee0a6484a87650eb252040ee81e3275a33ba1e0c8fd113505ae00d816a80f71b2c03d423d92b638d2107c3c1078a19dc11e4157841e54341c888d902ae234211ec67b07820f1411e92e30b0a172c32385630aca0f4a11ec23d077a0edca8743c5858a047211ec653041e0f1432584a9047a169c8cf43c58a3a5474329864d078a13b22d3d1a523210f0609a802284e3073c24882710c1e0f0402b844f08aa169c59c4271892222d42ad82708a6b14d4210430d80720c3230dd2b522ad0c562969441012e04340e78271062a10b430746078c0e0fdc2028e2c8c1f073c01c81f48c1b0efc2da454593f6140a242c45911c63b62150c80d10161f0482a82a088cf19d42a2445988b212121cac3f50729004e385873b09aa)) (q (ReplayFast.packedGroup 6 0x7469b80050d2e3c7c1248aae803b179469a85e71a62156c69b80050bd649641518d3922be205c3be8365002b0a14283857c802717a401c8c0b152e3474a528c6502a200a416e8b0e801700e4605857f03ba3c942de88b519d1002619e9274800f00941f980091e2a0074724803d0016004c7f48091000e03b420984111fd63fbc7f280df1e12064c008838927121b9c37785750efe1eac7ec87e91db20d4441085c709e23f847f89429211a11f400a8fed1fc6149c07d4025801600240218feb0056011c0128fec805700ac7f2801d03323922023c0091e2a0074724803d000e01fc16380131fd2118c0158fe50712002478a801d1c9200f400386e70dd21dfc38383ab084e15ac299889b1525010e0098fe900563f941c480091e2a0074724803d000e037c2018f0903264e2437386e90ad61dfc023889b1db21f347f6402b80160e441f4847b1fda103c7f590e926f2007472480131fd2001c6da809b00564be40ae83e31f0e144c2798fef080e2a2a015c00b08f63fb42078feb08ae16147a8802b003a392406f8ff100263fa40488fdf25d609a498787cb0be900ae005847b1fda3d440d8801d1c92037c7f8806300263fa4048802b0dce450438f8e371fc60c749898f868057007472480df00123c5401e800700f100760cb800b1f4e004c20b906b2642113a005c01d1f4e002c00480ed02b600ac088810f017e045a00ec00b02b64be4088815d1f4e03b40df85f90ba606b2005c0131fd23f9c1c58fa701da3d44024801d09aa3fb40dc81bf02f6002c049804d264241cc1f98feb1fde039431788811fe1002e7d3906b00123b9c03d800a803b01240048f151ea203f40098fe91fce0e2c23080691f4e024403e8379010e1c343cc86f30dfe10a427885c7003a3fb42798f87016205ec0c58ee70086028406c80a50d9a3f840e08239256a3f7a058cfa707e628e40bc401d9fce004c7f4838b08c23d4403e83e1010e1c343cc84290b8e1bfc27886f30b0a012407680db0fc2039c05880ef01fe3e1c0bc801d00660cac17740ff9f4e002478a8007250a3b9c0268d2281df11fc35894da81cf05ec07780e71f0d03be0bd8fa700123c5404a818b11023b9c7f0804301b20282073c00722dd036e7f380131fd20e2c23080870e1a1e6421485c91fe102c67d380ed0379021e0098fe91fce3d4403e838b08c20f840048f1501fa001c076874502aa3c447f68f871fc60254404819480fb002478a80fd00263fa41c58461000e03b43c5878f0f3241ec214874502aa3c447f68f871fc60254404831d25d501267a88fe700263fa40048f15000e392401e807d010e01241bc40879c9203bc7f3407d9c923d447f384d51fda03bc0048f15007a004c7f48fe708c2001c03e8feb01be4a4a03ecfe700263fa4076906d29ee13c47f786ff00221e6c44b912d129e25b2024c78f0f2641ec37780b129d9011e38387991db20eac278856b113614fa012c47b08260fa48e2908d0a2e0e6c9b484e480273e9c0238ee7088a03b400380991fd6012403e8fe708ea246c0128f5100263f947248f0922823fac72480df00c603b41b78fe3035e08cc22f883f1b923f7a012c15d004a477a03ec00700263f940248e491e121bbc3d580df00260e547f24049808e3b9c0098fe5013203b4026808707e6105c7f38fef070e116c133809b07ba253c23c801500923f8c385807d1fc2038498686db1f0e05ec0d5848680fb026400380ed04ee22047a887451fd901261c387810f4606a2023c01300123c540238f8702fa002c03d804907e641dc97640498012004c78a80471f0e05f4005807b1c923f94024800700f901ee839841f00a2039a023c0131fca002478a800725f23d4407e84891fda011c6fc8fe70b7e1d1426a87150f2647341fb8fee808f4be47a884891fda06c40048f1501fa019404580131fca012400380ed1fd6036c03d845d1fce11d483b87fd07e6105c12d90ff008d01ee1fa845b0e8a135438a87932399004e0048f15000e111c773819b1fce11047f5800b01b605f47d38f8720d63924275807b0dce4be47a8801309123fb204dc0091e2a03f407f86d08017002c04d82131fce1c8420b9077089d084e7f580091e2a010c22d82131fca0fd439f42138e42002e0048f150086001c724800b00f9066e208907680173fac0058e48832b253c7f74025804a08ca0c9cf0922ea1162005c4071fdd002600580091b6a3e9c0ca81930da6400a03ec6ed01ae4592023ce49000e01fa005c00b1f4d002600486e080173fac0cd83f301da002c7f2841d03723fac72480df000e05ec0c88ee70076479a005c19b07e60024076807d1c92002c7f3803908b605040bd81911dce011c39f407d81da06e4003817b032201f20cdc00909cd01f68f48ee6801300247f584b301da36d426484c3098e3f9403e8e4900163f9c7f782670632253c22a8213045a066c8f2421381da12cc0048feb098613247f2828f00fa39240058fef1fce099c18c894f233e11e437e90590d7e084c0d64267870e1e2c89687070f4e06a66d98fd9044a3f84070839480fb099c0038db501be010478486e90dde1c1c3d5807d07520ebc7f3838507123fa47f78099123620842ba8ff11fb248242d281a8851f00247f584c91fca099c259800701da54ac72480411e121ba4383807d07523f9c1c490771fd1) (q (ReplayFast.packedGroup 6 0x2d40ee924f0abe0f0c01c802b0626046400e868d0d26009403c8d4110d902d608082231f7d02c602782510b1102961a480a080d302841a4805f00d202845538a810d0620543ea854924be4c0429082ff158d0286034805f15ae047434192531016205440b8aa714ea2a0482a87d50efa49cc06a8ac681371244012406980d2008a043c4b90103004c19c406980d2179ca45406980be1a0c40687c100d2146c8cf84910e8e108c21c83c7155a411c55b406980be1a0c40a87d50d2e0a6c76a854880bf017c92981a31571017e3928ab917622aec92786410c9215444348589154a1974085867d1016415440987dd157a02a455f85ed08ee4a1c02f905b0b32133453982cb2765017e34b85ed08ee4a1c82d81f715460cdc1d882f680b300e40154051878600fa015c02b005d0136254850d00da08dca1b402f94da01440178a6b0c7629941e492f3007e299c877880b20aa298c31d8a6514da297c49b892b009a21342f58a610a5e09e2017ca6d0d86138c52f8a630c7629941e4802f1b4620b48f18a670c8209e42f6868905ea088ca3440578bfa0f4a029c55b1b45014652e8a630d2e297c49b84e700a215142e0405194be29ac31d8a6500a2299c36e83a5007e478c29c8f1e80a329ac31d8a6514be0534979402f8ab219bc2bf92f30d860ee410c8562803f032406586168027004c3478039005e014402c801f0552439c02985090251014e017805100261a3c02c85170d7e0da402982fd089a114c30f810d0db6015ca518d40805f004c17e85170d7e10e424b802e80b3145c00986bf06d21a3c04383d70d861b1c22140518072014c00982fd00a20202029c0130a2e1afc1b48053076e12a40a982fd00721404028849680a7004c17e85170d7e014c21c802f0142112c439405380261b0c36385170d7e0da4347808707ae0294029806900b2017c228406980a6145c009868f014a00e417e80870d7e0da404d8ddf0ede03a406386252986235c0588035055e082c17790251e7201a2058c0a500260bf428b809b0ede377c07486bf06d21a3c04383d70c4a530c46b80c70d861b1c34584b102ae110a04dc0530a2e004c34786bf06d2021c1eb86c30d8e017e0868d410885014e28b80130d1e029435f8369010e0f5c17e8de700a6183c02f849105f2026c152405f8a2e377c3b786db01d208ba029cde7003e017c02992b5045d029601c80508143145c00986bf06d210e4052836308a1026e28b801305fa1afc24b40878062136203dc94f0cf101a602882fd0a2e01a43b7405180261afc028812880d3004c17e85170d7e1b1c9be950d05763f543f540518862150a017c51700261afc1b48439014a2194122861905c20832009c2fd00d2145c043802f0872029403e860f04e2004c11b80cc805f02fc03d839f00d2145c04380b1002616a4218802f0176026c34a8f4f016a028416f805b00ae017c028822120ee52a41c183988177073c03c407b817e02c401780690a2e021c0098773091a02ec3e4807b0a85033605d8b81089902fe0348517010e02c400981290a021dcc05dc49117020ed422940b180d207a403c851724723dc405884a909cd02c61bb806903e2145c91c951b10aa0f5c0bb8f65065210c446c91b303cd01a628b80690ca215fc2c195130c8e1924320855f2a3607b40bb8f6508621104449407d829e0922034c069014a01f2017c517005d029e43b87a8814b145c21c84250176096412e85df0bba03343238603041a043428580a70b9901f628b807d0052029411d8773021a00be00d8915005d029603e80290a2e0da40528293051a04343b740a58052145c03e83692286188c314810d050208bc36d81ef08a5028609480990c8a0ca446c80a101de188a03ec51700d2021c094850901361a54218809900fa02860f388d91dad026e348863f064d01f628b8087025210c404c869500f653dc8b6407b8476079a034c51700d210e403e807a810f19549a6407d862e142434a8655025101ee034843900f209040ec81d7086a025c28b807b073e01f408686210d621aac19186910c9901f603484390a2e10d403d839f0e0901ee16081290c7a4d3203cc61b048d01a628b80690d2a0c4418b850f1eca12a425780791bbe114c248848d07a2007c03d40798a2e01a407c8695062e143c7b284a9062201e4056876f003e1244246807b80f609f412386f909c901ee7b286430a2e143c35a854280f301a428b869501d212548dc40698a2e18f4285806900f2377a034c63d0a2e142c0348079891a125441f87e10c4501a631e93a10a2e53ac3b740639246153a026c65d079200fc4fc8a270902108c8504049a6020494341404380aa041c0c6813c805700ac0a5816304f100ae02194a5005629aa021c2910092010c5354049804604745328047863616bc1874043868a2912015c8470be6299c32d80050cfe205c3be8291283a296a012c629044a15f482c839d0a690076323857b0995005632d843f0b35004e01a802103e9002e5cc800b195a26ac2b282c51a6d002e00e835d002634dc08e800b1a721afc2ff85e71a62156c3109259088215f2005c039181600741ae8d37023a31942f38d310ab648bc00581dd1a66189c2fe801513bd004e00e8c650072302c0098d390bce17946988d35245e24342db401da94a179469a82a31a72179469a85e71a62) (ReplayFast.packedGroup 6 0x262c4b74009804e00244278039120e05cc0bc81770e5a42ac8a894a5127505de0138009109e00e4483808b02e604840468184804f009c0bb817f8072233a0bbc0271082009c0b98179011a022c090817f0e5a42ac8a894a511a9009e01c817302f205dc015922b294a1cb442590ab0bca179ca408879004e21ba0bbc03902f205dc0c5805d02c61b0c398872f0fb21dec4a5418b82e6023404581210b9605fa0bec5e7014105ce0bb8173112252940bc417382ee00e4445818b113a2214046809102e6094ca408757216a179c91185e5115e229c03e88ba82e705dc442803911160a64045808f02e607740f188af245e05f20c5c1770316064e00988a6831700240bb8895115a05e40c988c703165294448419382f205dc04480910be6138c39488991146148c82384a10cce0f5445c417982f2004c4f5417982ee2304046808b0f7e0234048944913a105dea2088f92882280c0bc896305fa27ac014808d012204d41518729146e198492385250f8a209c2f3869b142e17ac0bb922e82f351040bc944111f200a41979441140600244c28089011a02440a2851f13d6062c51b81930eae42d42f39223142e1af44d94193a9064e3c50b418b867a0234048924722ba547a0c0c12728bd051e093800a81b73e847c485971f3101862cb8ecc80a30234047861310663de2004c0130326002443e8013032600244f580391266065c4d980390326004c00489eb1266022c329926f146e018446084db059a258a004c039011a06640a3805110ae138c42e80090942148c8b187c30f76437c0c04051828e066c02880db09c6065206dc091011a014427d8521208e491c04584e713ae0184967818b11450146362808d0f861f1c3dd873101b63fe439481a903460244250852300a2437c9c189408353024427189a5270601444a241a3934a013c451419b811a0244015891309c6246448784a10a46458c02887c312061eec18090df26d21ca20a3d245033600ac09181471115066e048808d24461f0c3d892450d8a193ca1a812b262a20ea0ccc6c50c9e022c48e88632706253426d9315114d065604680912446411c4d241938026280c4ee89bf011a4e0c0ca89510cda4d2c2908192832b28249c18951032a26fa0cbc12724890656046853303271bc4433418b89b625220c0cff90e5105f62f288ba82f300e4499417780520c540e5416d8a5a04320a9c51f11b61154055815280d70a4436386290656453c1a5910701ea06e443a92e300d5058e915888a82af02d4602415598c232943cf8d1882a70264101414f8072306a0a6c4bd07d104f641a86b6825f07741b54125897204e208bc8f300a213d4097411182e20ab498a80bd05de1a9c2ed410f885a00a2080cad70792478c08e40ff800a19fa07ec0050d0503ee009851b097203ac1e4808102724c1405b40f989c616c2004c8f1007200ac05a803904622a3c47880a1245e0774015800922aa2a42004c231151e23c405080092706478c2ad86c310a6207c148830b21e2418c2d5400984622a3c47880a10bd22a4c3618a7b007252940158a6f001217ac2db40ef866e2882004c6650532085ca0c800903ba209414285830ece0f6c0f7407b84f601ea076c7b30c6d01e6303807881d31d2485e40b18bfa02c2053c24d014d039ea0185c481cb15a410440df812e09fa06dc121030103664808635295d02d62d880a5814202945798805245e156c8f181dd074a004c6d18c5b0d5a315a052c5b50d864362050c0b519d6028465182c3180202949c18c5d01b24fdc54640d98ebe1ecc05280a119460b0c05a8ceb028e004c79392d119f1029668680a119460b0c60080b50eba33aa050c0b519d62e2c2ae80a118ba0aa400980a519f203646868005019a3c7c40694b30bca1d643d787c1065a0cbc8fa8c011e4e119415e84bb03c21e1206cc0a10b290336002915e8143340c050855d17164d7c12980392606300205ac55d15ae328c05a8c5d014a1e7a05ac0b5294a343205acad7194615744cb89990cb200148af880b102a205c82a87d50efa004c67c8d0313fa137c34f834102d9029668180a18aba14ac163409b81360daa03dc23f21ca0e4a02ec0cd17e2029403d80b517fe0284617805d186617a461a86c3294a2f8c06c80db050a305c1ea8f6914c5036e8f184410c51036602e8c33294a2f8c0668bf1014a01ec2ad85e9186a17642f58b7c819b017461989210ac902d602e8c330d8602942f480a1294a02d4148830b0c52107c11a40b580ba30cca528be3186a2fc402e8c3316fa17ac2e040a1814a017461980a1016319bc3619477116102862fe80a480f730b42f38b4e80bb2d3c05a80a5014202c42ad8c2f0bfe089c15188b50e66412440e857f00ba01ea050cb4f016a02848f180a4817f494c2da40b1969e02c405ac5e7185902c649085f301424bca052c3bb169d02865a783bb074a30d432c83c900fa43d4a82409b8d860efca01809a80f33f347e383f91c6901a6455906080bf09540c3405183d6512a012c01d09c6295c2f385e5158a494c566401d803a0144002805f004a4b8c02786bf0e1e1a04405905500d216e41078aa9159629dc9398a8280d32a9c53a8a8124e62b1a012c01d02160144002801100be028c5538a75045617f42f98ac70a561e7c9308a80803b0284034893f1762494c05280b10376))))) (q (q (q (ReplayFast.packedGroup 6 0x26c273410181ca1afc06988970c4609d435a40ff8d7e524c06d84e881cb1afc304886123ed036e023803905e603ea067c0391825000600086d4819b000413140c580020b8a061c0010d9d02fe00085fa815300043c6409180021bea00bc001002d023e00086cc811b000436c408b80021d32044c4f905e608ac27640758e02150a035c49b0a56212202ad369043a0152031c5e928c1015633692830c0a1372028c01900a2018c44d821100320144031889b0e2219b497b866d09c61afc01c80550bc6330c6128d7315620e0469440558072015413c406380c633fc2f48cfd0bca2e1a031c9c701361aa2030c5e51b0101566ba8cc51a560e04559405180a243c4028926100a218740e24053972e179c694405180a2226c35f8211023a0d54173953f0c1223648a140518ca2518c02889c70151014601c899317fa2e1c6508b050be64cac67d8ce70cb60f2401f93e50bca0a140a58cfc809b2c9c9958d2a8063179c6124019807230ac0268c85003236140188d0109c6355455b88a91a5d013600c8d85009a4e0c664404d800200e461580191b0a0b240188d0113de138c55b8d2f1af2049c01387170eee1f440b0836506c2018c2a78549035e098422e8346803300645de804d0bce35fa026c04d165601440908ab680a3014402982bd0ec2205c0ea867e80a700c468083bf007d0146018812f1a0101360268d7f177a19ec2f2842d1b0501362f38bbc8063438c55b8d55006234bc01c8c2b294a22a464240318d8600c2024c30b00d500c66aa8ab7007230aca528c8507be013c5954027824e0b4a00cc0391855005672a8e910b2e3a8a007c47101a500264778009065e1aec153400980122a7c52b8053066100265208039005604ac0098ab525a21ed43b082bd03ba48bc2e840038792160c2be91e305e60ddc026813880030024000880d01fa000c000880d0012414c4a4400380022034827800880030334395800f0002002400185e7002a0064394865b01fe040200cc72b001e000c2f384f9002b48ac457400f801e147432980010012005419793910315005600492d7041e1ca2007c049001219ec05f4003a4562212000c0390002033439588cf001219ec04485e702c61af4492400180120acc06687590092022c047800103ba520400183cb07920c1c307817f088e00147744003819a1d6400081dd057a046437b82b70c6a022428d84cb00da12b438e80028003033428d80490eb200041e5821f16a6003c21c80038f8202340488002801f146c3ac83cb16a61f04046809112a60154036800382e6179c27e88e8800302243ac80cd02ee146c0248653000200d401984ab0e6610dc2b383b70746030c05b844d0b4a104c2b9400181120334004851b0f821f6c02485c7011a024404580e50c6618d414c8015048a1e240008da7003205fc1d28005019e003c00182b50af23b8c76289e10baa0c7427f8ee504de3b82007c51b0112012400a8245003202340488193088e3bf415a8f84800302240248015048a00dc3c48299011a02440988107117e009c87e8075015a1b6c0638f81020a041c3298049001e000404685d50bae496c084817f0cee119c48d872900c2036c02880311f3e3cec7cd8e1d09aa044a030c08d05ca3dea028c08d1eed00c62cb8f7e804f02240248245006e041c329802706ba002433d808d01161fec76585d50bae0c3476885e102121ca4172891b00c23b1a00ac2990c6601240448031018a01443098107017a00dc92d801502fd03160248089011a02440478f8b0bbe041c05e4051809202242198447043e05fc00a80370262041c05680c500a105fe0ca800880630a64319851b001202246d3803102fe111c00c8015032b008c4aa417f8122023c7ed82b51e3500c6045808f1dbe0ad4001401580120014024808900620bac2b481db055607dc39485eb00290396066880b20aa1d640248089057204646d3817f0c8e12b43c482ab048a17ac0728049004e00240118955283202cc50f417f82fe03320c9c447032a0024048930d032600147e74195811a02447c7930d1f7105fe28d87590572046426583bd02fd064e013835d001219ec186417f9be200220bbc64b052e0ae408c86f7040a21520b9c08d012213f44f040cd819a05cc048808d0f82488c024855b0e56002433d857d0c1a48ac0c94173809203342ad872b001219ec2be922b0c1a2272066c173019a05cc2f3817f012202343e0922311d21cac024808b12ba051444241738f82023404889ad2446004c4f040cd8bce2382024c0cd0bc60122066c173009302340248a33004e00241ae811d019a20343e080910026279c4ff41738012042c0b987ef101e1a0a0b9c009004e0d7408e804902e61ca4046809102ee18ac318863301fe20343ac87c1032a4eb40ee84fd056e004c01c891c832b02340488195143d05de004802706ba047402481730e52024404785cf0bd605dc50f8197101a03320cbc08d01221f040cac01313c2491c4fb41778012009c1ae85a682e7024404793d90bca23fa024c009004e0d7408e8355032a1ca40b9880d0fda0024013835d023a19d408586bf2a7e17ac0bb804913fd05de048808f02ed0656004802706ba367408e418ba19e287a0c2c5bd0669009e01382c5001105e6a04808082ef15542e741738012042c3414027811a004c4b8800912ea) (ReplayFast.packedGroup 6 0x144696812b2196354a028c0890089013601886a8808b0184018c0310066014400c80a301fa20543ea925f03f900c6022855b1b46011401880470032433c40a87d5009a4cac68d8548809b011c00c855b116a02448678815161a1ef458c4045806200e407b817901f601345db8039265617945cb83c901d602dc02d804481ef00cc0288019021603dc2f18d51216103de019811d01fa20543ea9446806300e407b80390062156c2be8da3074a046c60440a3806600740518c8081ef4ffc13c403180622d3205dc0270fa101861d08d7c80670b1401980491afa01241d04033858a012436389ed00c20f5ca89841b21e205a401980bb092a123448840619776011c03040d587be497c3e8872b030e4ae45b1405180a202e61aa86852a7e182403dc0130a79014634b801d014604740aa80a3002632044ab85f3042231d4646809107aa1c4c643401d803a0b24051803917e60a6457e865f2a462a0200ec65f0592047400e8051030a19fc40b877d102a1f5401c807b01aa017203dc2c9023a014496385ff003a06140fd93c302320c3c05c831b0882190c45940518592028ca178b37209e20343ac816300a10076a1782c9014600745e6865f007230f4a97915480a300e461e401d80f60b2408e942f01ee11a421182c91c02028c83b83f3003a2cb458e9053101a1f04823843900a1007683b81fb0072197c0928c190532548c00e412583f600e416d805d0b02007207bc0110592028c6cc81250bfe02e40a5831b0c8203dc236883f016501ee16480a30cbe19fc4068759027201ec5989151158101ee164811d0cbe19fc40b877d02ca38cc33991cf00f61da20b2c2c90cbe028c33f880d0eb250bc59b8163a2a22b1a09cc2c9285e00e40518c3d186e047409c805c82ab255c64985f3066a16f464640e182ca009c38b40cd8c9e194c27440b58246432a050c52501c102460508091000602c41cc40a1819a028405a88f481c3127442440b58122000c05080b5120a0284070809102fa0cec36194a50df22d740aa85eb0c4621941428b8927d62e1a0aac33d27d24a92070c09102aa038446f856482ab2dbc070c17d019b000c04840b58122000c44d40918122033407082c9007205542f280b5168d055605a827881c3055404883c4819b02440aa856b078a226c07e88150faa178c6828d1724be0b1a052d0770b5a15841454091814a05540b180a502fa05cc04881550cb203f440b877d102a1f544059055000a23745c48b6f06c24f940098341170e27f4066854a8123029444d815501fa05cc26288170efa20543ea8005058e19744cf8d0906c215249f2854f036614a413080e1012105ce162815482db1274292854682af0cbc190816d06d902960aa856b0072029416480b500ba011c603890b01fa205c3be88150faa202c82a80050692004c5f58bfd13fa1cf41b2854b06820332052c155007215ac02380a50ab615fc0ab81dd22aa0554a178c0682af055401c856b014a055c0b48bea82af156c418857e82ab2e440aa80390592179c0ab4155879a055448481698ab619447a78289089215f20aacb9102d2341c0098cff1a3214940aa4169808e0f620b1c0230141053e0fd8d3d0bd2535209cd30105f642c2097c2af10a10496187810a8237228460a401f8cea195c09282c5023a008c097800b0d0220543ea801f1a3e046c8308d28825f19d40928023058a047401c86570c8204bc24e801f0d0220343d787c1096e17fc2ec842309fa13dc29091a7066e04e4643929b199504e68238c1918ea1a8c095829922de4b12097c675058a04740238675058a047408d80390c72309499586bf262a2c92092c125003e19b43b5401f8cda190400f41258cda0844272411b8c82190c9ba86ab24a9041664c8d6d09ae500204dc3f1040d011692d851b1b4e0f24092401f916a1392001c1050026000c3618540802b011400a40038006007c111836b0006007c111811b0b05007e04d86c322fe1a22001c0030d8618a4209862306ee11cc1f44003803e54cc04c86c30c52110427388cb00720f3c3c4851b000622ca00fc6c322861b0c43f812f278215f431184e701b6007c14180b6825f1b0c314841902370f242734113801e1f4a05cc6bf0c461ad42e186b2803f0a7400f40a5814a2f6a01fcbab02362eac01f8aa9175600e460d8113197a52946ac80b918ed00fe269803f029d044e5d581130237179c6af4113825e2c7c08d80391836044c97b86411b4615f42bf8d21074a077414f412f82261b1419985310d72357a08dc0391836044c14c938318ed044e16284d281730a6405c82b70572520c9fb81dd0232357c6d38d2081731d7c3b087590faa205c3bb904f06c24bbc26983371ad6046ca19403f939219ec08986bd02260f2401f80b918ee3c9413993c28173044c28d83c901fa20346ac87590bca2d4c6b3855b0172353c15080db1ad5044e6908bc3155104264bf816881ff0cbc0e640e7a9b2039c07f8109196903fe02380ff0239039e0738cb1196e044c65a94d929be156c009857d025e16f41df8c9c825f32ac2ad800b22be167c150411380725294625811303ba2fb45b881e30bca32bc9178cb28227002c65b8ca90d862fb40c781f281cf00e45f694dd196602c465a8b710bce32bc9d681dd01ce455462541098212026c65741098bd24e7a082c0db0137)) (q (ReplayFast.packedGroup 6 0x144400240b388720012056c43b0009026e21e8004812f12bc00240958a320012044c515000901f60018088801f02540074065829e34fa000c065000101e600f8111012e03fc2f3801300ba01e403e800500ba025c2ad8da323c605541d2930b0a91025e04b80a28127025c04980a2812f179407f40938126004c2f380fe812710b407e40798a5605a202ac12b2195008603c8090803f025c18d801f012e0c6c35f80db0c9218a40108229044a435c2bf80d480431afc04b831b0052039431480ef01720a4c06d82b100aa02cc0498687015a0f5c010809a81730ba409e40b38d7e025c3148293050a03bc05c831b005202cc86b810102c605c2059c09706361afc31480db0c9236dc06a809700aa044c059809126f208f2059c039012e0c6c01481130fe6036c15886bf0172056431482930c42138c20880b30d6224c444b40b3807202cc00888590e6a16cc42f411381b61afc04b86290c9236dc10380551236113a077c6bf012e18a41ab834d26960a54381811281b7025c35f80e50c522364049809929fa1a4c22840b38d7e225c3594097812e0d64173886d0b61025e04b80b306ae015435f813b005a0432059c0970166007e33680a3003e036c09840978476043404b841f02d5025e04b809501de0b9c9638011018200e401481bd02a60a1430e816302e210bc1258859027e3c4a0b8c0130bce048a0b1c0390006036c0bc817102ee05cc9f6817482a74b1c00d802d007208bc0fa800302c502ce02a90490d7e02cc3208569027501562f992c702a6517402a81638146179409141538c0a1afc311414b8bc6028a098c5e3002503ee806800481d7179c00940a38296058c07d81530262028c01c82790d96046407580d48297028c0a586bd01a9028e098803904f200a407d815302c6061436540138146004a004c0a30011061e05184d2830b028c26b417f81460e3a0bec0a31ab905e6051893482ef028c4b241758146230a0b9c0a3136905c6051898682d3028c60f416581462b9a0b1c0a3167d05560518c1082a7028c670414b814628c20a2c0a3174104e60518bc4826f028c5bf413181462f52092c0a317b1048e05188fa823b028c6b8411b8146364a088c0a31891042e0518b6a820b028c5d740ff81462d5a07ec0a315dd03ee1a486a5014600a456b81051a8d03de2dd809081ab028c3b540cda8ca001205ec4a9000902be0ba8004813b271c272406d80da0012038c50b0009018605780048027004c01c8c3b00e233640308d9f000a362c04e8b3515ae34f40958742813b01c400c8cd880e302f40388b35013a34f409580cc813b004c002807101a9017e090805e80e301840388d9e80c3002401c8c3b00c22cd4090809d019a336204ec09d0ed503be1a681e481db048ca4b92c881ab362c59a8bcb158a2b5c66c812104aa061c26d873119221f6405c92671b3d03363658bca80e300a46c580cd00e2051400283610eee1dd43e090550d421a7c2f5862d28ae141427b4071866e0cf464882a91056059c0388005067a324415483371b1628643b581571a7a127413640cd8a56358a05ec039187502de70984f31d0502ae1438090814f029c65d85e716e5029e0018cc1014707ec00e8df0811b03340884087819a074a031c0cd201501860669462809b033498a4047819a1a5200ec4e3003900d633582d88047523463a401d8026007401180cd077a0c1428d951d262a013426586f70c8e12b401a8029008e03fc15588770d4d00d628d83bd0996192c37b8305065e0c2405581a709164d740d287fd037e090c05340238a360ef400e951d002604c409b80230c1600dc014843706ce02f437a4023819a04dc1de83050a365474197804d006a008c9ae804701fe091409788770221008e197818d025e00a200ec01300c214fc026801d04ca2b5c18681bb1f7900760268023002600148cf8ad708460474929801d190e4ac463a4061807212e41088060809b01348cf8039010e00a4026c4910a360ef4a8e8063089a10cc182804c80c70ef428d844d086e10cc100813507e22cba030c081233d016e237814c80a7372c0464019819a2d52002c0cd000a1b0c00c40518b460242019c49b01da4cba018c299067a1b7a00cd315006100160668031000a006402881fb0a3a0cbc9c84005806201440198005023a10b40298cc3285e3202029c00500460142002c0050b8e00a40184005806200a4018805b00a210b402980050bce00e46128bc315610016018842d176a018419b800480c315ac01882a9065e086c0288321105614b43608171021a054c1d286dd03f900160198b7500a2001439e405b80a2001432c80330062016c197821b055251cc2f38b7501de055a02dc031065e086c15486bd1af600c435e8d7300a23534825833702ad0146018810f00c1013619782a906a60c8412180d2808f122c2474045874e0242018c0390062000c023804d00ba30940318019008a2f844c88c14809b00c4a52804700621b0c001804d00c619b45928d73156232043a59150809b011c00c804d16462bd451e8299067a240458c404d8032013463f8a7118e2048406a404d8032011c81f8ed50f3d011e0198a7d006601146268afb00722fbc1ef8cb8808b5294018c039006201745918d77008a02246b985e717650116995800a806300e40188b291852011402680470032) (q (ReplayFast.packedGroup 6 0x1444948fba80fb018c008900f012641ac7dd4063a6d2002201dc00700320282008c00920ee001c8e288ed132a406a003c0d11cea001c008907700f9004602480391f76001c00880d1033e1e7427381bb263a130c04c81891b6202e2008c00902ba03e427380078092002401c80d1203a00440038fbb03764c7401d819f0322138c208941507e219bc0ff868880770124004950b263a05744418671049e1b5c03140079f760124004900f203a025c2c5901f0b1e001c14080d700224c7436186290076220c7ae4097812e035e02480b783763eea04bc0090092034480e8011267200ec7ae8fbb263a542c2a1815d02b6220c80d80cd049e025a01dc17b01a239d40a4819f1f76064477680d70076459405b40d19f7601244944037818e03442388036801f483400740038012000c6c685e7178d033e07680eb019e012400580e7132203d60048003125d033e00f80eb18de03b455083df019d03b600480ed01de012400480e701ea040481f800300c904060048003153103d600480030d5d03ce181800881df179c5ca40eda94a318a024c049001103aea52800881c31d0478940df8a421494002c095000903563308663007d028e05185f7012a02bc191864b0171034e00493691336404a065c0b501da2fa2064c14700b902de06b8736806f234c02a4029806e032405b80cb01de00a470b40cba05e13cc7ca40b7822203fc05b40c98192044407f8e8681933a6c0779032806f05c41688113006d01f6049807d202502ce057882a815b049c070409d95762b2c295803e80330064a5a8abe803314cc00c407d8222403a03cc0fd01de39c200cc5251549004e0018009801201f400c400fa0ee0152004c01f0012027400980ad01d6049409c925f266a1c62004c019003e02f4004851b01aa02cc03c80b91faa436c007876e813b027406a801f0026179c00c801d020a049406480e50cc61f3c0c3905513be1a7c08d80b281930414092925f027102b62f38104813b027400c801d003e004c2f38137020a049419e80e50216061c09a80d48147436c0e340a18bee406a04ecad7003101e60598055817a055200cc01f00f2004c2f38145020a049409c80130bce006402a40798032007c04e80a30bca05140828139024a01560b2805500f1026626181890296055204bc03f0a660cfa049c093020204c473a409382a639e2002c0af0009023614c8665072d00de7ce904309e64102014ce9509e63a6a00cc10f001303ac00c802902460cbc00f8125006e024c240808d05920aa4004914906da0c7c19b80df064e059c94c817e811b024c2408123005200241979149063e21ec06f808d025d024e00f8139024a00dc29281370126042c95588270faa152a049c1230052007c09c8125006e0aa404981870cc200240ab83370a75024e09a802880130064014842d0026025c00f8029085a004c0498037013202b409b81250a4a00240858665067a0a64981856d0141002600f8125001200a401b832f055204d41918187066e1d4441188270f5e1f043ea816c815b00a421680ea8013024c0148167085a004c04b80090133179c0a24009803e00a42168013006e179c09292c10f861ec4a1a8008812f179c09c4037815e00da049c03902f6024a01bc01f012a00dc04c80c10192032c4468172806f025400f8029012e00dc0568173017211fc3c14097865e14b419383250c923d5a01bc0950052025c197812f01a606843088855006e0c9c0668fd5106d034e069854302e5034e01481b502ea034c07980f500520cbc08a91d30baa24b42774115822a0c9204dc38d0009025e04b809b017105d6197819d0a3a02bc05e80b9025e124c04d887a8297052c80b4173815e025406d4107820e25ca03cc03900f105c674f895f1c3504ae0958fc91fa20404718412b82e204ac0988e3482e338b40888fcc8297406c2798f9080bf052c02f840f002204365ce810c82d33f5c0808c0e82ab0224038414b80be0f24220801313be052a02fc41900be0f240aa405f8832017a06cc52b067a036202fc6c30006007c02f82c9090200e4831817102d205cc0ba8aa7158e250c0178a8115720a6429583c126064d7c0fb935482eb007c0ba8bf3187a017460c833d24e603940a885a1104905d6334801f053205d40538d65067a0e5c2c68b7c82eb007c0a8817505ba013c59b417582ea332c81f804f165905d60a8829907be1db419e804f15f905ce01f8d991b0e30dc5608cd50a560a640a8859082d303dc01f801f02d22b2c62183df009e2cf20b4c169199a017455d815107661b220b4c52b009e15343e887cf0eb241549558a8302d2454457f405fa94a017c8318171861608d202fc17102e61b0c001801f090200e40ba8be5189e324c63a8a750a5615343e8804f0e562bdc02f8b6682eb05c420c80f682e7000c643849101ed05c6a528c89003e325c361803f0a5612040248c510a9a1f3c3ec90550efa140c135836482d300e45fa416394ea03dc53b4155830e03dc00941538256407208ec4711b61046e0be811b0a4604720a7c0b3025104fe1f9848280ff0fcc03f40918812024209ec40b012104ee206809082630fec048412b87fa0242089c403012101de03b80908223101c048410187fe024207fc401012103f61fb809081df101404840e587aa0242002c50d0009036e28780048173) (ReplayFast.packedGroup 6 0x11bc935898107d5001600980010bd61a5c0288623014a0a343108111000a005434c8ffb10223eb200ac2c902023fd2002c013000217ac01885ed0236035c0288623014a000c08880730bde17c42c3800503c2077c0978147014e0a643308585006a00cc3b280151ffa200c03b853709461294061400585320adc3ab8763006a029a000c013067a00c414c85ef0be2198404980670b2607e42c685970116497405590ab0f2a1f9ca4090bd03c202bc9af835f0eee1cac00284cf0362040c06294ed01520004391870d093e129c0b78709025a027c0c14005867a0d7c3bd935f099e06c4290948103c2040c24c90bd207e4fdc0af8b1d01be001425380c3011e005c12b80e30f4a1e1c1d6813f027902be01880ab21562c82055c33d0155022e19e808a81270cf414c909501171d943b387590ef251d2018c0310026024a039c013021d00c6018829900260cf4529806f815a42e2018c013175100be14c80a7067a1984017858d072d00be0538661067a179c2a982990bd602342cb80ad24ba00c41af87770ef21d6440187950572126401780510232029c81f812702be2e5456d851d0c420bc4240813a806317bc0538661067a179c2f8808d00ce02b492e879f0362022c06e829906c21ddc3ac82b90aa6200c01880bf0ef21e542cb806f00e502b63b380ab8ef20d82046c33d011900be00980510d2e029c01c802f154e293c0f18623050a189a001c2290005029610e8002813710840554091812e049c042404d8c2a11ec09b4023800603cc2f38b65000603cc2f3809b00a2008c2f586210c461204142806f0d320dfa011c0030bce03cc523809b0ad600e45a18051009a2b4c0908091050a0d943bb87750eb2415415e85030045024600180510bce03cc314848105ea2d82039c46b099e15dc0488073093a00740054073842a049c00e80ee800703ac001406382d20382001c15d000500ee01480da80670fbc06380a48007004c001400780a212d2001c00700061a5c0318039007601cc05680a701ce054401993310a5602d44fa8f5f02160cdc01e403380ba048c0828553006502b60398039000e02b402e800b019222a40ab85e7174d02b60018073000e036405680ef1a3d02b601c80d90302027660c85e7169501ce0038003007201cc6338c8718ea529c5f24073829219140038003007201cc02e8bdd17be02d45168aeb066e01fe41580b302ce1342039c0030072001c039800b18e6227c17640739112529c07a403b800e018c001803b14ea179c523403b807200ac06a8299007601cc05180798aa6014405380d101ce126c40181f280e700e401581590bce293c2958a50807700e40158073154d001e01c80070056000c01d8aa714ea01ce06b8ab90a56056201dc039000e00ac00e80030d2e018c01d816301ee028c04e815880773efc01d80ec800f001c030c0ed001b01440274007803a018c0068601000e418c7db8fb501fa3efa003c063003a003430080071f6e00740988fbe801b00e400e950306863ed4006800701fe3efa006c039003a540c1a18fb500c6382403c8fbe8007007c006800300c601fc05680e500e6324c07b8fbf00c2404a056c00d0006359407b85e717063d8203fcaad001a000c0728ac701ee0144069407381ca05447ad8f4300c305141f7400d80720074092800d00ba00ac020cc211826032c01d8af0801b007401c8125001a2a8453c8aad28021ce401dc32f02850036020801d0072049401d8c7d1a4a0a6409392d9029249a432280ad066e02cc03980ed001900ee00e81250076324c63782ed03c62db201dc01d024a22a409980648007018c01c8003003a00fc0928d45192e2b2c4548c428007007c00180631595000e031801f192e00fc01c8c4302a20f7c2738f43167a00ec7af800301f501060538041003e02e2020c041003e01fa020c063003e00e40a88061008202bc03a829907be154c0898117012a00cc073801d017a03940388f5a82b30a6419e930326be0f9c1e04157990e50046ab4155a0c60afa038d077238a01c2001c5230a66000a086c0cf162500260868008816302c40044049809240aa02bc0570011054e024894282970124a474149a1ae00220a3c6f900110516024931c828750e400441398092490a09bc42f001104d65ce8008825f17040044125a6720022091c0491999046e0248cd6822b0124629411380922c02053c049014d039e02480e6822301244bd410f809225da085c04915d904160248cca820301241ad40f9809206da076c0490375035e0248a8081a3012453f40cd80922a1205cc049150d02de0248bf2815f01245fc40a380922a0a050c04918a1026e0248b5a81330124627409780922d12049c04916f102160248a48810701245bb407f8092315203ac04919b501860248cde80830124669403b8092260a008c32f015e026a003c0090092004401c93390076001c04180851f764c74a8581bb0ffa150c066809500c2050c9ee40078012529400480492672001c03a80b7007b3f5419780a2800f002400880410842403c99c803b1cea001c01c901b01ae033434e81591e423d7401e81b109aa249c03f40418012004499c803b1cea001c2089009008201fc373877f00a21a24337891b202e0e24049901b08c6109a049c009267201f623d854280a31b0c004401189ce0124031801100fa)))) (q (q (ReplayFast.packedGroup 5 0xc0678b16802b000c0648069001f00f40074011855201fa007c095002100360e18052801342f43af871b02a20582001c0090006003c00e8057001a00e428d84b901021142001c0090006003400d8051116653ac34340098a36003400d80030996112c0079063003a00e402d801f29ee015c094805500c2123424a8009002e04d497e8063004a20f2001c00d001e007401c80030992010c0e484c700ae02042294003803a006400a8887000646e200ac01d0072131c0068015029a132401040158992007400684c7018e54ac0e8801508da114a00cc051098e011a00ac00f003a00e400681c90992026c83b804d238200a400a400f803a00b4007801b110e418c4594017823a0144027806100364be408384cb002e017c00c8fd2805b00740198031005a007c2fb806125f200bc095805f1fa6009400c403380a2266a018c02d003e17dc00e8031135241dc9bc8028806300b400f85f7003a0184017812b0882017c7e98fcf09e63e0a017c01d00430184010402d805a015401c814e805b018403d847b006e0074095401b80a2006c02780ec803712fc00e80390982006c006802d00b60082016c00d003602f400f85f7097e007425684c1013641dc4b9803a803700740019321003e006c25f84c3007212ac32583731032003c07880eb027253e4106808102a9006e32184c3003a12b4260864b005a006c060816b0296021c07c8020804b132400bc12b00be1cd200ad07700fa0152007c051000618a2002c0bb0a910006002801301d6000449e80eb0bd601442c28697001d000601c85eb025e00042f6827900a20b242c286970bd6003e0a386210c4600540528ffd0d32012408440058bd604ba000c02f002e165c2c680010aa60a6416486610b0a001434c82cf001e200c3dc84e1014d003e0128499014e00c4250808900e205747b64005805e001441182990eca029c8a990b901a100160178005001e1b8c41480a722a6020a007c001005e005c2cb858d0bda198414c82d70aa6200c3ac90bd023200d40078025808a039a007c0a7094242e40368025001e00ca022c49b014d00d626780a6805f00042a982990cc20cf4056925d0f3e0d843bb8803099e00ba00bc08d000a000414c8017006a039c02282b30122233201ac001002e03dc2a982990bda19842c280a701ca16743ef87e310061b8c24c84a105aa00d4044869900e200ce81e8147019900c6053849b0061005e00080050aa60a643308017006300740734017814e126c4018765006a0212002c5e700030b242f685850d2e17ac0008013023601443118621051a0294002858d0b2e04bc0a38015207a1a640808108802b) (ReplayFast.packedGroup 4 0x3a019c039000100c605880308007000c064400b8006002a018c00329a900be0288844805b0144311402b8006347a014c00301cd009e001810c804b000c54d401d80062a6200dc00318d1005e0018d48802b000c032400f8006003c07380010032005c07580a3002a028200bc019000602c407380eb0bc6033408a80159152029a007c00f003e01d2007c0d70006039c00c802700a204140f980a68013007c6b240018006009400e801f0032002400780e71542000410b81e31499003e00186690532007c00780790171003e007849b0aa6005424d801f230e296200ac00128f231e2007c01f155a029c000821703c6293a004c003004a007400f80190012049c45493f701d21d7c3d98015066e003c9bf814101da15c47894015a7fa029a004c0030032007414c801f01ce006c692801700de007c00c8337002a0022012c003003a007c00980eb003200a401588a9004900ae6b2801b014d00a656380d702a600045a8402581ce006c03240218006007c07580131926319c53a8c75294e321a00ec00301d6004c00e80990032319c53a8051004e1ddc3e88365050a18a4240854f190d00762f3801f01d6008c5b6401b80022df200cc013000603ac015801f00ba010404e80190056017407580d917ca179c5a14019812e004c2f380b6802f)) (q (ReplayFast.packedGroup 3 0x1c0c08020800f004c007800b000e00aa001c033001a008c01f8011000a00e400981231b0e00640018036800b14ac01c800500310046014802700160364516801b066e0042011c0130066003455d80a3158200940118058801b00cc006801f0fc90036009801f1b31001e295854906fe1f3c14290550ea600b2000c01301d600d401c80190002007c01d8ac115722a9c0a98a75158e21ac058849b0cc614ac00389e505322b0c1e0935f10924c0c025811f04be155c006403b803e00ec0118acb016225e2011c02305320cf433285e7149e14ac003806b0ade4c0a01dc013157602c43934037a8be008a01ac0130072) (q (ReplayFast.packedGroup 2 0x2c0048007000602c400080050bce178c5d6400b800e000c05894068013000c058801f001a002c00480eb1935003600380030162007c4b5400b8072006400180b1003e002456788a9002d00262f180078072004c00f8019001e001c6c68015158e0024017932e800f004c00380010039001e009800f0032) (ReplayFast.packedGroup 0 0x980030062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33177 : (runProg 6 (evenMask 217) (s33177,get4 s33177 0) p33177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h79 h84 h86 h93 h102 h107 h108 h112 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33177 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R (R Z7650 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R Z4666 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1830,Z5357,Z1830,Z1830⟩,⟨(R u120 Z2854 120),(R Z6762 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4046 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1174 71),(R Z4832 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5482,Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6856,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4254,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,Z4990,Z1427,Z1427⟩,⟨Z2323,Z5686,Z2323,Z2323⟩,⟨Z3386,(R Z7069 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4452,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1656,(R Z5246 u86 86),Z1656,Z1656⟩,⟨(R Z2611 u118 118),Z5833,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3632,(R Z7301 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3881,(R (R Z7766 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),Z4695,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1867 u116 116),(R Z5389 u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6780 u16 16),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4086 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u121 Z1265 121),(R Z4867 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z5590,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6882,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z452,(R Z4288 u112 112),Z452,Z452⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5025 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2401,(R Z5756 u107 107),Z2401,Z2401⟩,⟨Z3443,(R Z7132 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z701,Z4510,Z701,Z701⟩,⟨(R u65 Z1704 65),(R Z5275 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z5864,Z2652,Z2652⟩,⟨Z3670,Z7396,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3983 u76 76) u86 86),(R Z7835 u116 116),(R u1 Z39 1)⟩,⟨(R u93 Z1060 93),(R Z4749 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1951 102),Z5410,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2955 121),Z6803,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1336,(R Z4889 u76 76),Z1336,Z1336⟩,⟨(R u108 Z2164 108),(R Z5623 u107 107),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3294 126),(R Z6899 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4323,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1563,Z5053,Z1563,Z1563⟩,⟨(R (R Z2451 u79 79) u112 112),Z5779,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3517,(R Z7191 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z811,(R (R Z4596 u107 107) u112 112),Z811,Z811⟩,⟨(R u102 Z1751 102),(R (R Z5293 u86 86) u112 112),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6716 u16 16),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3735,(R Z7454 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4018 u76 76),Z88,Z88⟩,⟨(R u7 Z1137 7),(R Z4791 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5452,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6826,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4215 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R Z4931 u86 86),Z1373,Z1373⟩,⟨Z2215,Z5648,Z2215,Z2215⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4362,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5213 u86 86) u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z5803 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R (R Z7255 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z881,Z4627,Z881,Z881⟩,⟨Z1791,Z5319,Z1791,Z1791⟩,⟨(R Z2771 u125 125),Z6741,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3789,(R Z7578 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7743 u28 28),(R u1 Z11 1)⟩,⟨(R u84 Z945 84),(R Z4671 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1841,Z5374,Z1841,Z1841⟩,⟨(R u120 Z2859 120),Z6766,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z194,Z4058,Z194,Z194⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4840 u76 76) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),(R Z5489 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3119 u116 116),(R Z6861 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4264,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1435 84),Z4998,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z5692 u112 112),Z2336,Z2336⟩,⟨Z3413,(R Z7073 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z679,Z4466,Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5251 u86 86) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2617,(R Z5839 u112 112),Z2617,Z2617⟩,⟨Z3642,Z7329,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,Z7795,(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),Z4704,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1894 u38 38),Z5395,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6784 u16 16),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u102 Z288 102),Z4092,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z4871 u76 76) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2115 121),(R Z5608 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3247,(R Z6886 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z457,Z4294,Z457,Z457⟩,⟨(R (R u93 Z1499 93) u125 125),Z5034,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2406,Z5762,Z2406,Z2406⟩,⟨Z3451,Z7153,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R Z4562 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u38 38),(R (R Z5279 u86 86) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩,⟨Z3694,(R Z7416 u16 16),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3990 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z4771 u76 76) u86 86),Z1077,Z1077⟩,⟨(R u102 Z1961 102),Z5417,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4120,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z4896 u76 76),Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z5631,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4335 u107 107),Z493,Z493⟩,⟨(R u93 Z1580 93),(R Z5198 u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5785,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3524,(R Z7196 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),(R Z4604 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1755 102),(R Z5298 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u54 Z2722 54),Z6720,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3752,(R Z7469 u16 16),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4024 u76 76) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4795 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6833,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4223 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z4936 u86 86),Z1384,Z1384⟩,⟨(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),(R Z5665 u112 112),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112)⟩,⟨Z3352,(R Z6980 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z620 u29 29),Z4422,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1634,(R Z5218 u86 86),Z1634,Z1634⟩,⟨(R u121 Z2551 121),(R Z5809 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,Z7269,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z894 84),Z4642,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1813 u107 107),Z5326,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u54 (R Z2795 u38 38) 54) u56 56),Z6748,(R (R u54 (R Z2795 u38 38) 54) u56 56),(R (R u54 (R Z2795 u38 38) 54) u56 56)⟩,⟨Z3799,(R Z7591 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7751 u28 28),(R u1 Z15 1)⟩,⟨Z958,Z4677,Z958,Z958⟩,⟨(R u108 Z1846 108),Z5380,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2865,Z6770,Z2865,Z2865⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4063,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4847 u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5497,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u126 Z3206 126),(R Z6867 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4274,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1475 93),Z5015,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2346 u125 125),Z5698,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7079 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z689,Z4482,Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5256 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,(R Z5848 u112 112),Z2625,Z2625⟩,⟨Z3649,(R Z7357 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3939 u107 107),(R Z7806 u116 116),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4716,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1899 102),(R Z5399 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2945 57),(R Z6788 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4877 u76 76),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2128 121),Z5612,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,Z6890,Z3257,Z3257⟩⟩,⟨⟨Z473,Z4306,Z473,Z473⟩,⟨(R u126 Z1539 126),Z5042,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2411,(R Z5768 u112 112),Z2411,Z2411⟩,⟨Z3458,(R Z7170 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4574,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1739 102),(R (R Z5284 u86 86) u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2662 u116 116),(R Z6194 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,(R Z7437 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4002 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R (R Z4777 u76 76) u86 86) u112 112),Z1088,Z1088⟩,⟨(R (R u102 Z1974 102) u118 118),Z5438,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6813,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4192 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z4921 u86 86),Z1361,Z1361⟩,⟨Z2204,(R Z5636 u112 112),Z2204,Z2204⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨Z503,(R Z4343 u112 112),Z503,Z503⟩,⟨Z1588,(R Z5202 u86 86),Z1588,Z1588⟩,⟨Z2507,(R Z5792 u107 107),Z2507,Z2507⟩,⟨Z3547,(R Z7217 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R Z4615 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5305 u86 86),Z1762,Z1762⟩,⟨Z2757,Z6726,Z2757,Z2757⟩,⟨Z3759,(R (R Z7481 u16 16) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4805 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z5473 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z6841 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4234 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1390,Z4951,Z1390,Z1390⟩,⟨Z2295,(R Z5675 u107 107),Z2295,Z2295⟩,⟨Z3372,(R Z7038 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z631 93),Z4439,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1642,(R Z5237 u86 86),Z1642,Z1642⟩,⟨(R u54 Z2572 54),(R Z5816 u107 107),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3612,(R Z7285 u116 116),Z3612,Z3612⟩⟩,⟨⟨(R u84 Z906 84),Z4646,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u107 107),(R Z5345 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2843,Z6752,Z2843,Z2843⟩,⟨Z3817,(R Z7596 u28 28),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R (R Z7757 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),Z4688,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1855 108),(R Z5384 u107 107),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2912 120),Z6776,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4075,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z4862 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5504,Z2083,Z2083⟩,⟨Z3231,(R Z6872 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z440,(R Z4279 u107 107),Z440,Z440⟩,⟨(R u93 Z1484 93),(R Z5021 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2384 126),Z5707,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,(R Z7105 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z693,Z4491,Z693,Z693⟩,⟨(R u65 Z1698 65),(R (R Z5270 u86 86) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z5856,Z2634,Z2634⟩,⟨Z3663,Z7380,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z3974 u76 76),Z7824,Z35⟩,⟨Z1030,Z4732,Z1030,Z1030⟩,⟨(R u102 Z1905 102),Z5404,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2949 121),Z6794,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4106,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4883 u76 76) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5617 u107 107),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3261 u125 125),Z6894,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z485,Z4318,Z485,Z485⟩,⟨Z1558,Z5047,Z1558,Z1558⟩,⟨Z2423,(R Z5773 u112 112),Z2423,Z2423⟩,⟨Z3501,Z7185,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4590 u107 107),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u102 Z1744 102),(R Z5288 u86 86),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2668,(R Z6646 u116 116),Z2668,Z2668⟩,⟨Z3718,(R (R Z7447 u16 16) u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),(R (R Z4783 u76 76) u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5445 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6818,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4202 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z4927 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),Z5641,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3325,(R Z6939 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4349,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1597,(R Z5207 u86 86),Z1597,Z1597⟩,⟨(R u121 Z2535 121),(R (R Z5797 u107 107) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7249 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z4620 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R Z5312 u86 86),Z1782,Z1782⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6733 u16 16),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3764,(R Z7491 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4035 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),(R Z4812 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5477 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u107 107),(R (R Z6846 u28 28) u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z386,(R Z4247 u86 86),Z386,Z386⟩,⟨Z1421,Z4962,Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),Z5681,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,(R Z7051 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z647 u79 79),Z4446,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1651,(R Z5241 u86 86),Z1651,Z1651⟩,⟨(R Z2584 u58 58),(R Z5822 u112 112),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,(R Z7295 u16 16),Z3616,Z3616⟩⟩,⟨⟨Z932,(R Z4654 u112 112),Z932,Z932⟩,⟨Z1822,Z5351,Z1822,Z1822⟩,⟨(R Z2850 u56 56),Z6756,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3823,Z7624,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R Z7690 u28 28),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R Z4667 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z5359,Z1831,Z1831⟩,⟨(R u120 Z2855 120),Z6763,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4054 u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1175 71),(R Z4833 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2051 u38 38) u56 56),Z5486,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6857,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4255,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1429 84),(R Z4993 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2330,(R Z5687 u112 112),Z2330,Z2330⟩,⟨Z3388,(R Z7070 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4462,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1658,(R Z5248 u86 86),Z1658,Z1658⟩,⟨(R (R Z2612 u116 116) u118 118),Z5834,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3633,(R (R Z7305 u16 16) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3882,(R (R Z7768 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u84 Z1007 84),Z4696,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z5390 u112 112),Z1871,Z1871⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6781 u16 16),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4087 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z4868 u76 76) u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2097 57),Z5592,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3243,(R Z6883 u116 116),Z3243,Z3243⟩⟩,⟨⟨Z453,Z4290,Z453,Z453⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5029 u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2402,(R Z5757 u107 107),Z2402,Z2402⟩,⟨Z3445,(R (R Z7135 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z702,(R Z4554 u107 107),Z702,Z702⟩,⟨Z1706,(R Z5276 u86 86),Z1706,Z1706⟩,⟨Z2655,Z5865,Z2655,Z2655⟩,⟨Z3689,(R Z7404 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3984 u76 76) u86 86),(R Z7846 u116 116),(R u1 Z40 1)⟩,⟨(R u93 Z1064 93),(R Z4750 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1952 102),Z5411,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2956 121),Z6805,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1337,(R Z4890 u76 76),Z1337,Z1337⟩,⟨(R u108 Z2166 108),Z5626,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6900,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4330,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1574 u29 29),(R Z5193 u86 86),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z5781,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3519,(R (R Z7192 u16 16) u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4598 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R (R Z5294 u86 86) u112 112),Z1752,Z1752⟩,⟨(R (R Z2689 u20 20) u56 56),Z6717,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3737,(R (R Z7459 u16 16) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4019 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4792 u76 76) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z5464 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6828,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z360 u16 16),(R (R Z4218 u86 86) u107 107),(R Z360 u16 16),(R Z360 u16 16)⟩,⟨Z1375,(R Z4932 u86 86),Z1375,Z1375⟩,⟨(R u108 Z2282 108),Z5649,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3339,Z6953,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4363,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5214 u86 86),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2547 121),(R Z5805 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩,⟨⟨Z882,Z4630,Z882,Z882⟩,⟨Z1794,(R Z5320 u112 112),Z1794,Z1794⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6742,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3792,(R Z7588 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R (R Z7746 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z947 84),Z4674,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1842 u44 44),(R Z5375 u112 112),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2860 120),Z6767,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4059,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4841 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u102 Z2057 102),(R Z5492 u112 112),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3200 126),Z6863,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4265,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1438 84),(R Z5012 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u125 125),Z5694,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,(R Z7074 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z680,Z4474,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5252 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z5841 u112 112),Z2619,Z2619⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3899,Z7798,(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),Z4706,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1895 u38 38),Z5396,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6785 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4094 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u121 Z1276 121),(R (R Z4872 u76 76) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z5609,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3254,Z6887,Z3254,Z3254⟩⟩,⟨⟨Z459,Z4296,Z459,Z459⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5035,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2407,Z5764,Z2407,Z2407⟩,⟨Z3452,(R Z7156 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),(R Z4564 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u38 38),(R (R Z5280 u86 86) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2659,(R Z5990 u28 28),Z2659,Z2659⟩,⟨Z3696,(R Z7420 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3991 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z4772 u76 76) u86 86),Z1079,Z1079⟩,⟨(R u102 Z1963 102),Z5433,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2963 121),Z6809,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4189 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R Z4897 u76 76),Z1352,Z1352⟩,⟨Z2187,(R Z5632 u112 112),Z2187,Z2187⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z497,Z4338,Z497,Z497⟩,⟨(R u93 Z1581 93),(R (R Z5199 u86 86) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5788,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3531,(R Z7199 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z827 1),(R Z4605 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1756 102),(R Z5301 u86 86),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u54 Z2729 54),(R Z6721 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3756,(R Z7471 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4025 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4797 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5469,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6834,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4226 u86 86) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z4937,Z1387,Z1387⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5666,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3353,(R Z6994 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4430,Z621,Z621⟩,⟨Z1637,(R Z5220 u86 86),Z1637,Z1637⟩,⟨Z2560,(R Z5810 u107 107),Z2560,Z2560⟩,⟨Z3609,Z7275,Z3609,Z3609⟩⟩,⟨⟨Z899,Z4643,Z899,Z899⟩,⟨Z1814,Z5340,Z1814,Z1814⟩,⟨Z2825,(R Z6749 u16 16),Z2825,Z2825⟩,⟨Z3800,(R Z7592 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R (R Z7752 u28 28) u116 116),(R u1 Z16 1)⟩,⟨Z961,Z4679,Z961,Z961⟩,⟨(R u108 Z1849 108),Z5381,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2866,Z6771,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4848 u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u102 Z2069 102),Z5498,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3209 126),Z6868,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1476 93),Z5016,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2347 u125 125),Z5701,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R (R Z7080 u16 16) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z690,Z4484,Z690,Z690⟩,⟨(R u65 Z1692 65),(R Z5257 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,(R Z5852 u112 112),Z2626,Z2626⟩,⟨Z3651,Z7367,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3947 u112 112),Z7809,(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4719,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1900 102),(R Z5401 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2946 57),(R Z6790 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4102,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,(R Z4879 u76 76),Z1288,Z1288⟩,⟨Z2136,Z5613,Z2136,Z2136⟩,⟨(R Z3258 u125 125),(R Z6891 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z476,Z4307,Z476,Z476⟩,⟨(R u126 Z1542 126),Z5043,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2413,(R Z5769 u112 112),Z2413,Z2413⟩,⟨Z3491,(R Z7172 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),Z4583,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R (R Z5285 u86 86) u112 112),Z1740,Z1740⟩,⟨(R Z2663 u116 116),Z6202,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,(R (R Z7444 u16 16) u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4004 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1089 54),(R (R Z4778 u76 76) u86 86),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5439,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6815,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4194 u86 86),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1362 u28 28),(R Z4922 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2206,(R Z5637 u112 112),Z2206,Z2206⟩,⟨Z3322,(R Z6934 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z514,Z4346,Z514,Z514⟩,⟨(R u93 Z1590 93),(R Z5203 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2509 57),(R Z5794 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7218,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z4616 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5306 u86 86),Z1765,Z1765⟩,⟨Z2758,Z6728,Z2758,Z2758⟩,⟨Z3760,(R (R Z7486 u16 16) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u76 76),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z4806 u76 76) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R (R Z5474 u107 107) u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),(R Z6842 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4235 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z4954,Z1391,Z1391⟩,⟨Z2310,(R Z5676 u107 107),Z2310,Z2310⟩,⟨Z3373,Z7039,Z3373,Z3373⟩⟩,⟨⟨Z632,(R Z4442 u112 112),Z632,Z632⟩,⟨Z1644,(R (R Z5238 u86 86) u107 107),Z1644,Z1644⟩,⟨(R u54 Z2573 54),(R Z5817 u112 112),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3613,(R Z7290 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z910,(R Z4649 u112 112),Z910,Z910⟩,⟨Z1818,Z5346,Z1818,Z1818⟩,⟨(R Z2847 u56 56),Z6753,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3818,Z7598,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7760 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z999 84),Z4689,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1857,(R Z5385 u107 107),Z1857,Z1857⟩,⟨(R u120 Z2913 120),(R Z6777 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z247,Z4082,Z247,Z247⟩,⟨(R u57 Z1244 57),(R Z4863 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),Z5505,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6875,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z443,Z4282,Z443,Z443⟩,⟨(R u93 Z1485 93),(R (R Z5022 u107 107) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5753 u107 107),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3437,Z7112,Z3437,Z3437⟩⟩,⟨⟨Z695,Z4494,Z695,Z695⟩,⟨(R u65 Z1700 65),(R Z5271 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5858,Z2635,Z2635⟩,⟨Z3665,Z7382,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3975 u76 76),(R Z7825 u116 116),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),(R (R Z4734 u76 76) u86 86),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1911,Z5406,Z1911,Z1911⟩,⟨(R u121 Z2951 121),Z6795,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4884 u76 76) u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5619 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3263 u125 125),Z6895,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z486,Z4319,Z486,Z486⟩,⟨Z1559,Z5049,Z1559,Z1559⟩,⟨Z2427,Z5775,Z2427,Z2427⟩,⟨Z3503,Z7187,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z4592 u107 107),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1746,(R Z5290 u86 86),Z1746,Z1746⟩,⟨Z2669,Z6713,Z2669,Z2669⟩,⟨Z3719,(R (R Z7448 u16 16) u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4014 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z4786 u76 76),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5446,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z6819 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4204 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),(R (R Z4928 u86 86) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2212 u44 44),Z5642,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,(R Z6940 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4350,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R Z1604 u79 79),(R Z5209 u86 86),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u121 Z2538 121),(R (R Z5798 u107 107) u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,(R Z7250 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z859,(R Z4622 u112 112),Z859,Z859⟩,⟨Z1787,Z5315,Z1787,Z1787⟩,⟨(R (R Z2767 u118 118) u125 125),Z6735,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3776,Z7506,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u76 76),Z163,Z163⟩,⟨(R u71 Z1169 71),(R Z4826 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),(R Z5479 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4248 u86 86),Z387,Z387⟩,⟨(R u84 Z1422 84),Z4983,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5682,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,(R Z7053 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z652,Z4448,Z652,Z652⟩,⟨Z1652,(R Z5242 u86 86),Z1652,Z1652⟩,⟨Z2596,Z5824,Z2596,Z2596⟩,⟨Z3618,(R (R Z7297 u16 16) u28 28),Z3618,Z3618⟩⟩,⟨⟨Z935,(R Z4655 u112 112),Z935,Z935⟩,⟨Z1824,(R Z5354 u107 107),Z1824,Z1824⟩,⟨Z2851,Z6757,Z2851,Z2851⟩,⟨Z3824,(R Z7630 u116 116),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R Z7738 u28 28),(R u1 Z6 1)⟩,⟨Z943,(R Z4668 u112 112),Z943,Z943⟩,⟨Z1834,Z5361,Z1834,Z1834⟩,⟨(R u120 Z2856 120),(R Z6764 u16 16),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4055 u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1182,(R Z4834 u76 76),Z1182,Z1182⟩,⟨(R Z2052 u38 38),Z5487,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u108 Z3107 108),Z6858,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4262,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1431 84),Z4994,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R Z5689 u112 112),Z2332,Z2332⟩,⟨Z3390,(R Z7071 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5249 u86 86) u107 107),Z1659,Z1659⟩,⟨Z2613,Z5837,Z2613,Z2613⟩,⟨Z3635,Z7314,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7779,(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),Z4702,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1885,Z5391,Z1885,Z1885⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6782 u16 16),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4088 u107 107),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 Z1270 121),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5596,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3245,Z6884,Z3245,Z3245⟩⟩,⟨⟨Z454,Z4291,Z454,Z454⟩,⟨(R (R u93 Z1497 93) u125 125),Z5030,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2404,(R Z5760 u107 107),Z2404,Z2404⟩,⟨Z3446,Z7145,Z3446,Z3446⟩⟩,⟨⟨Z703,(R Z4555 u107 107),Z703,Z703⟩,⟨Z1712,(R (R Z5277 u86 86) u107 107),Z1712,Z1712⟩,⟨Z2656,Z5871,Z2656,Z2656⟩,⟨Z3690,(R Z7408 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3986 u76 76),(R Z7852 u116 116),(R u1 Z41 1)⟩,⟨(R u93 Z1067 93),(R (R Z4768 u76 76) u86 86),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1954 102),Z5413,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2957 121),Z6806,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1339,(R Z4892 u76 76),Z1339,Z1339⟩,⟨(R u108 Z2173 108),Z5628,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3303 126),Z6918,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z491,Z4331,Z491,Z491⟩,⟨(R Z1577 u29 29),(R Z5195 u86 86),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2453 u79 79) u107 107),Z5782,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3521,(R Z7193 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4602 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R (R Z5296 u86 86) u112 112),Z1753,Z1753⟩,⟨(R (R Z2691 u20 20) u56 56),Z6718,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3739,(R Z7461 u16 16),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4022 u76 76) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4793 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5466 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z6829 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4220 u86 86) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R Z4933 u86 86),Z1376,Z1376⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u112 112),(R Z5663 u107 107),(R (R u108 (R Z2289 u107 107) 108) u112 112),(R (R u108 (R Z2289 u107 107) 108) u112 112)⟩,⟨Z3341,Z6958,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4364,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5215 u86 86) u112 112),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5806 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z7262,Z3574,Z3574⟩⟩,⟨⟨(R Z887 u20 20),Z4631,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1797,Z5321,Z1797,Z1797⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6743,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3793,(R Z7589 u28 28),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R Z7748 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),Z4675,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1843 u44 44),Z5376,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2862,Z6768,Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4843 u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5494,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u126 Z3202 126),Z6864,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1443 u76 76),Z5013,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2344 u125 125),Z5696,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,(R Z7075 u16 16),Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4478 u107 107),Z683,Z683⟩,⟨(R u1 Z1674 1),(R Z5253 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,(R Z5842 u112 112),Z2620,Z2620⟩,⟨Z3645,(R Z7355 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3911,(R Z7801 u116 116),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4707,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1897,(R Z5397 u112 112),Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z6786 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4095 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u121 Z1277 121),(R (R Z4875 u76 76) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z5610 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3255,Z6888,Z3255,Z3255⟩⟩,⟨⟨Z462,Z4298,Z462,Z462⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5036 u112 112),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2408,Z5766,Z2408,Z2408⟩,⟨Z3454,(R Z7161 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4567,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1737 u38 38),(R (R Z5281 u86 86) u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2660 u116 116),Z6002,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3707,(R (R Z7421 u16 16) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3998 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z4774 u76 76) u86 86),Z1082,Z1082⟩,⟨(R (R u102 Z1971 102) u118 118),Z5435,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6811,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4190 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z4899 u76 76),Z1355,Z1355⟩,⟨Z2200,(R Z5633 u112 112),Z2200,Z2200⟩,⟨Z3319,Z6925,Z3319,Z3319⟩⟩,⟨⟨Z499,Z4339,Z499,Z499⟩,⟨(R u93 Z1583 93),(R Z5200 u86 86),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5790 u107 107),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3545,(R (R Z7200 u16 16) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R Z4607 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1757 102),(R Z5302 u86 86),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2735,Z6724,Z2735,Z2735⟩,⟨Z3757,(R (R Z7472 u16 16) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4798 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z5471,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),(R Z6839 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4229 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z4939,Z1388,Z1388⟩,⟨(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),Z5668,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112)⟩,⟨Z3357,(R Z6996 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z623 u29 29),(R Z4434 u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1638,(R Z5221 u86 86),Z1638,Z1638⟩,⟨(R u54 Z2567 54),(R Z5812 u107 107),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3610,(R Z7276 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z904 84),Z4644,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u107 107),Z5342,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2836,Z6750,Z2836,Z2836⟩,⟨Z3803,(R Z7594 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R Z7753 u28 28),(R u1 Z17 1)⟩,⟨Z969,Z4686,Z969,Z969⟩,⟨Z1851,(R Z5382 u107 107),Z1851,Z1851⟩,⟨Z2868,Z6772,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z4859 u76 76) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5501,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6869,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4276,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1479 93),Z5017,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 Z2380 126),Z5703,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z691,(R Z4486 u112 112),Z691,Z691⟩,⟨(R u65 Z1694 65),(R (R Z5268 u86 86) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z5853,Z2629,Z2629⟩,⟨Z3654,Z7372,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3967,(R Z7810 u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4730,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1902 102),(R Z5402 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),(R (R Z6791 u16 16) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1296,(R Z4881 u76 76),Z1296,Z1296⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5615,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3259 u125 125),Z6892,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z483,Z4308,Z483,Z483⟩,⟨(R u126 Z1545 126),Z5045,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2418,(R Z5770 u112 112),Z2418,Z2418⟩,⟨Z3498,(R Z7173 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z798,Z4584,Z798,Z798⟩,⟨Z1741,(R Z5286 u86 86),Z1741,Z1741⟩,⟨(R Z2664 u116 116),(R Z6410 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,(R (R Z7445 u16 16) u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1092 54),(R (R Z4780 u76 76) u86 86),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5442,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z334,(R Z4195 u86 86),Z334,Z334⟩,⟨(R Z1363 u28 28),(R Z4924 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z5638,Z2207,Z2207⟩,⟨Z3323,(R (R Z6936 u16 16) u28 28),Z3323,Z3323⟩⟩,⟨⟨Z515,Z4347,Z515,Z515⟩,⟨(R u93 Z1592 93),(R Z5204 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2518 57),(R Z5795 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z7220,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R Z4618 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R Z5308 u86 86),Z1773,Z1773⟩,⟨Z2761,Z6731,Z2761,Z2761⟩,⟨Z3762,(R Z7487 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z156,(R Z4032 u76 76),Z156,Z156⟩,⟨(R u71 Z1163 71),(R Z4807 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z5475 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3057 121),(R Z6843 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4236 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1392,Z4958,Z1392,Z1392⟩,⟨Z2313,(R Z5678 u107 107),Z2313,Z2313⟩,⟨Z3375,Z7040,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z635 93),(R Z4443 u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1646,(R Z5239 u86 86),Z1646,Z1646⟩,⟨Z2576,(R Z5819 u112 112),Z2576,Z2576⟩,⟨Z3614,(R Z7292 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z915 u86 86),(R Z4650 u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1819,Z5347,Z1819,Z1819⟩,⟨(R Z2848 u56 56),(R Z6754 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3821,(R Z7603 u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R Z7761 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),Z4690,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1859 108),(R Z5386 u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2914 120),Z6778,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z258,Z4083,Z258,Z258⟩,⟨(R u57 Z1245 57),(R Z4864 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z5588,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6876 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z446,Z4283,Z446,Z446⟩,⟨(R u93 Z1487 93),(R Z5023 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2393 126),(R (R Z5754 u107 107) u112 112),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3439,(R Z7116 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z699,Z4506,Z699,Z699⟩,⟨(R u65 Z1701 65),(R Z5272 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,Z5859,Z2637,Z2637⟩,⟨Z3666,(R Z7390 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3976 u76 76),(R Z7830 u116 116),(R u1 Z37 1)⟩,⟨Z1046,(R Z4743 u76 76),Z1046,Z1046⟩,⟨Z1914,Z5407,Z1914,Z1914⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4885 u76 76) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5620 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3291 126),Z6896,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4320,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1560,Z5050,Z1560,Z1560⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z5777,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3505,(R Z7188 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z4594 u107 107) u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R u102 Z1749 102),(R Z5291 u86 86),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2674,Z6714,Z2674,Z2674⟩,⟨Z3722,(R (R Z7450 u16 16) u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4015 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z4789 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5448,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4205 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R Z4929 u86 86),Z1369,Z1369⟩,⟨(R Z2213 u44 44),Z5645,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3327,(R (R Z6944 u16 16) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4351,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1606,(R Z5210 u86 86),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z5800 u107 107) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z7252 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z864,(R Z4623 u112 112),Z864,Z864⟩,⟨Z1788,Z5317,Z1788,Z1788⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6738 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3784,(R Z7524 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4043 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),(R Z4830 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5480 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6850,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4250 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1424,Z4985,Z1424,Z1424⟩,⟨(R (R Z2320 u46 46) u61 61),Z5683,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7062,Z3384,Z3384⟩⟩,⟨⟨Z657,Z4450,Z657,Z657⟩,⟨Z1654,(R Z5243 u86 86),Z1654,Z1654⟩,⟨(R (R Z2607 u116 116) u118 118),Z5826,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3619,(R Z7299 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R Z938 u20 20),(R Z4658 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,Z5355,Z1825,Z1825⟩,⟨(R u120 Z2852 120),Z6758,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3825,Z7631,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R Z7741 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z944 84),(R Z4670 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1837,Z5362,Z1837,Z1837⟩,⟨(R u120 Z2858 120),Z6765,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4056 u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1184,(R Z4837 u76 76),Z1184,Z1184⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5488 u112 112),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u108 Z3116 108),Z6860,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z418 65),Z4263,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1433,Z4996,Z1433,Z1433⟩,⟨Z2334,(R Z5691 u112 112),Z2334,Z2334⟩,⟨Z3397,(R (R Z7072 u16 16) u28 28),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4464,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5250 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2614,(R Z5838 u112 112),Z2614,Z2614⟩,⟨Z3641,(R Z7322 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R Z7780 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),Z4703,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1893 u38 38),Z5393,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z6783 u16 16) u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u102 Z286 102),Z4091,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 Z1271 121),(R (R Z4870 u76 76) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5597,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3246,Z6885,Z3246,Z3246⟩⟩,⟨⟨Z456,Z4292,Z456,Z456⟩,⟨(R (R u93 Z1498 93) u125 125),Z5032,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2405,(R Z5761 u112 112),Z2405,Z2405⟩,⟨Z3449,(R Z7150 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z704,Z4558,Z704,Z704⟩,⟨Z1726,(R (R (R Z5278 u86 86) u107 107) u112 112),Z1726,Z1726⟩,⟨Z2657,Z5958,Z2657,Z2657⟩,⟨Z3691,(R (R Z7413 u16 16) u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3988 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R Z4769 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1957 102),Z5414,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2961 121),Z6807,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1340,(R Z4893 u76 76),Z1340,Z1340⟩,⟨(R u108 Z2175 108),Z5630,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6919,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4334 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1579 u29 29),(R Z5196 u86 86),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5784,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z7195 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z4603 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R (R Z5297 u86 86) u112 112),Z1754,Z1754⟩,⟨Z2719,Z6719,Z2719,Z2719⟩,⟨Z3741,(R (R Z7466 u16 16) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4023 u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4794 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5467,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6832,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4222 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1378,(R Z4935 u86 86),Z1378,Z1378⟩,⟨(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),Z5664,(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112)⟩,⟨Z3351,(R Z6961 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4366,Z599,Z599⟩,⟨Z1633,(R Z5216 u86 86),Z1633,Z1633⟩,⟨(R u121 Z2550 121),(R Z5807 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z7263 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z892 84),Z4635,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1803,Z5323,Z1803,Z1803⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6746 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3795,(R Z7590 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R Z7749 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),Z4676,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,Z5378,Z1845,Z1845⟩,⟨Z2863,(R Z6769 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),(R Z4845 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),Z5495,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3203 126),Z6866,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4267,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1474 93),(R Z5014 u112 112),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2345 u125 125),Z5697,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,(R Z7076 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z684,(R Z4480 u107 107),Z684,Z684⟩,⟨(R u1 Z1675 1),(R Z5254 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2623,(R Z5846 u112 112),Z2623,Z2623⟩,⟨Z3647,(R Z7356 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,Z7803,(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4714,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1898 102),(R Z5398 u112 112),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z2941 57),(R Z6787 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4099,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4876 u76 76) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2126 121),Z5611,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,Z6889,Z3256,Z3256⟩⟩,⟨⟨Z472,Z4300,Z472,Z472⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5038 u112 112),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2409,Z5767,Z2409,Z2409⟩,⟨Z3456,(R Z7165 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1738 u38 38),(R (R Z5283 u86 86) u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2661 u116 116),Z6030,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,(R Z7427 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3999 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u54 Z1086 54),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5437,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6812,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z4900 u76 76),Z1358,Z1358⟩,⟨Z2202,(R Z5634 u112 112),Z2202,Z2202⟩,⟨Z3320,Z6926,Z3320,Z3320⟩⟩,⟨⟨Z500,(R Z4342 u112 112),Z500,Z500⟩,⟨Z1586,(R (R Z5201 u86 86) u112 112),Z1586,Z1586⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z5791 u107 107),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3546,(R Z7201 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),(R Z4614 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5303 u86 86),Z1758,Z1758⟩,⟨(R Z2745 u61 61),Z6725,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3758,(R (R Z7477 u16 16) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4801 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z5472,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z6840 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4231 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,Z4950,Z1389,Z1389⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z5674 u107 107),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3359,(R (R Z6999 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z625 u29 29),(R Z4435 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1640,(R Z5235 u86 86),Z1640,Z1640⟩,⟨Z2570,(R Z5813 u107 107),Z2570,Z2570⟩,⟨Z3611,Z7277,Z3611,Z3611⟩⟩,⟨⟨(R u84 Z905 84),Z4645,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1816 u107 107),Z5344,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2842,Z6751,Z2842,Z2842⟩,⟨Z3805,(R (R Z7595 u28 28) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7754 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),Z4687,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1853 108),(R (R Z5383 u107 107) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2877,Z6774,Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4072,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R (R Z4861 u76 76) u112 112),Z1235,Z1235⟩,⟨(R u120 Z2075 120),Z5502,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3211,Z6871,Z3211,Z3211⟩⟩,⟨⟨Z436,(R Z4278 u107 107),Z436,Z436⟩,⟨(R u93 Z1481 93),Z5020,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5704,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3433,Z7104,Z3433,Z3433⟩⟩,⟨⟨Z692,Z4489,Z692,Z692⟩,⟨(R u65 Z1695 65),(R Z5269 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z5855,Z2632,Z2632⟩,⟨Z3661,(R Z7375 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3971,(R Z7815 u116 116),(R u65 Z34 65)⟩,⟨Z1023,Z4731,Z1023,Z1023⟩,⟨(R u102 Z1903 102),Z5403,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6793,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4104,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4882 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5616,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3260 u125 125),Z6893,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z484,Z4310,Z484,Z484⟩,⟨Z1553,Z5046,Z1553,Z1553⟩,⟨Z2420,(R Z5772 u112 112),Z2420,Z2420⟩,⟨Z3500,Z7179,Z3500,Z3500⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4586,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u102 Z1743 102),(R Z5287 u86 86),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3716,(R (R Z7446 u16 16) u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1095 54),(R (R Z4782 u76 76) u86 86),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1977,Z5444,Z1977,Z1977⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4196 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z4925 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2209,Z5639,Z2209,Z2209⟩,⟨Z3324,(R Z6938 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z519,Z4348,Z519,Z519⟩,⟨(R u93 Z1594 93),(R Z5206 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2524 57),(R (R Z5796 u107 107) u112 112),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R Z4619 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,(R Z5309 u86 86),Z1779,Z1779⟩,⟨Z2764,Z6732,Z2764,Z2764⟩,⟨Z3763,(R (R Z7488 u16 16) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z159,(R Z4034 u76 76),Z159,Z159⟩,⟨(R u71 Z1165 71),(R Z4808 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z5476 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z6845 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4240 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z4960,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5679 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z644 93),Z4445,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1649,(R (R Z5240 u86 86) u112 112),Z1649,Z1649⟩,⟨(R u54 Z2579 54),(R Z5821 u112 112),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3615,(R Z7294 u16 16),Z3615,Z3615⟩⟩,⟨⟨Z917,(R Z4651 u112 112),Z917,Z917⟩,⟨Z1821,Z5348,Z1821,Z1821⟩,⟨(R Z2849 u56 56),Z6755,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3822,Z7615,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7762 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),Z4691,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1862 108),(R Z5388 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2924 120),(R Z6779 u16 16),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z261,Z4084,Z261,Z261⟩,⟨(R u57 Z1251 57),(R Z4866 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2091 57),(R Z5589 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6881 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z450,(R Z4286 u112 112),Z450,Z450⟩,⟨(R u93 Z1490 93),(R Z5024 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5755 u107 107),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3441,(R Z7130 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z700,Z4509,Z700,Z700⟩,⟨(R u65 Z1703 65),(R Z5273 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z5862,Z2651,Z2651⟩,⟨Z3668,Z7391,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3982 u76 76) u86 86),Z7831,(R u1 Z38 1)⟩,⟨(R Z1049 u29 29),(R Z4747 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1923,Z5408,Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z6800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4114,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1328,(R (R Z4888 u76 76) u112 112),Z1328,Z1328⟩,⟨(R u108 Z2163 108),(R Z5621 u107 107),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6898,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4322,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1562,Z5052,Z1562,Z1562⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z5778,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3506,(R Z7189 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z4595 u107 107) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R u102 Z1750 102),(R (R Z5292 u86 86) u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2680,Z6715,Z2680,Z2680⟩,⟨Z3733,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4016 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R Z4790 u76 76) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4208 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R (R Z4930 u86 86) u112 112),Z1372,Z1372⟩,⟨(R Z2214 u44 44),Z5646,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3333,Z6947,Z3333,Z3333⟩⟩,⟨⟨Z548,Z4352,Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5212 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5802 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z7254 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z869,Z4626,Z869,Z869⟩,⟨Z1790,(R Z5318 u107 107),Z1790,Z1790⟩,⟨(R (R Z2770 u118 118) u125 125),Z6740,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3786,(R Z7568 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4044 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z4831 u76 76) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z5481 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6853,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4251 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1425 84),Z4986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2321 u61 61),Z5685,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z7068 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4451,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1655,(R Z5245 u86 86),Z1655,Z1655⟩,⟨(R (R Z2608 u116 116) u118 118),Z5827,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3620,(R Z7300 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R Z940 u20 20),(R Z4659 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,(R Z5356 u112 112),Z1828,Z1828⟩,⟨(R u120 Z2853 120),Z6761,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3830,(R Z7645 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33177 ok33177)
