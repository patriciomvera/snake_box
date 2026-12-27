import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s26448 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128651921014856) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 1117009263874179124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120959836651660) (lf 5682272789415183171592) (lf 120959836651660) (lf 120959836651660)) (node (lf 3277077) (lf 8781541979780278698016) (lf 3277077) (lf 3277077))) (node (node (lf 1138699) (lf 8633850931400998748188) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 8412697187890150195264) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1826911) (lf 999900281473581064) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 118760007991358) (lf 3211591) (lf 3211591))) (node (node (lf 10256777031044682629126) (lf 100059182432296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 1103466580228128776) (lf 105015642841239) (lf 105015642841239)) (node (lf 8121000009) (lf 8781505939988143390732) (lf 8121000009) (lf 8121000009)) (lf 3539325)) (node (node (lf 8117414157133615939732) (lf 8043600165833586163756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 1103475377931894816) (lf 1597507) (lf 1597507)) (node (lf 2007269) (lf 7010510428015306260502) (lf 2007269) (lf 2007269)) (lf 981879282806915083))) (node (node (node (lf 1138823) (lf 119856096297046) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 864791188845625398) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 6272586614173472079880) (lf 14295916739) (lf 14295916739)) (node (lf 3473693) (lf 855785095276511268) (lf 3473693) (lf 3473693))) (node (node (lf 11611119757) (lf 8412535038512355262492) (lf 11611119757) (lf 11611119757)) (node (lf 11879702695) (lf 119852807929928) (lf 11879702695) (lf 11879702695)) (node (lf 2883616) (lf 972888579313844232) (lf 2883616) (lf 2883616)) (node (lf 3359063) (lf 8781541996272953114686) (lf 3359063) (lf 3359063))) (node (node (lf 14563942549) (lf 1035927976698888232) (lf 14563942549) (lf 14563942549)) (node (lf 12819341483) (lf 1103463281961631756) (lf 12819341483) (lf 12819341483)) (node (lf 131407411765419) (lf 7305631310497920057364) (lf 131407411765419) (lf 131407411765419)) (lf 864776894657298443)) (node (node (lf 10805829783) (lf 1053936877918814252) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 134704671277094) (lf 55531042021443) (lf 55531042021443)) (node (lf 206716307161204) (lf 8191246163922941165590) (lf 206716307161204) (lf 206716307161204)) (lf 9060401204))) (node (node (node (lf 1409392645) (lf 1035953267949748324) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8634031089679745056822) (lf 1400875) (lf 1400875)) (node (lf 9003002017000365523092) (lf 8191075019440519381000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260715) (lf 7010555472807673069606) (lf 3260715) (lf 3260715))) (node (node (lf 3288473613) (lf 1053928081825792028) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 1053958868151484500) (lf 12953460911) (lf 12953460911)) (node (lf 7315693605) (lf 7453151215494289850380) (lf 7315693605) (lf 7315693605)) (lf 3424613)) (node (node (lf 85232590831888008332066826) (lf 116554004594728) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 1103472078591655956) (lf 12953559197) (lf 12953559197)) (node (lf 16040943847) (lf 999900282278887444) (lf 16040943847) (lf 16040943847)) (lf 94560953106443)) (node (node (lf 12953329823) (lf 8486529189186280128556) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 1103492972534120516) (lf 56630687899719) (lf 56630687899719)) (node (lf 210014103650366) (lf 972881983451938842) (lf 210014103650366) (lf 210014103650366)) (lf 100064618414134))) (node (node (node (lf 1105927) (lf 85766739132444) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 954868679756546112) (lf 59926672416781) (lf 59926672416781)) (node (lf 1558295504352788506) (lf 8781397851398063046664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 8781541983078813581350) (lf 3359031) (lf 3359031))) (node (node (lf 14161240211) (lf 8486529180390187106332) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1117018059967332438) (lf 1499191) (lf 1499191)) (node (lf 131407143526567) (lf 972865489837752332) (lf 131407143526567) (lf 131407143526567)) (lf 3506547)) (node (node (lf 1279039888305635340) (lf 1117019159478976552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 1103486372377247766) (lf 35738356162593) (lf 35738356162593)) (node (lf 2007267) (lf 8191048005539336503318) (lf 2007267) (lf 2007267)) (lf 125351036780551)) (node (node (lf 12013887651) (lf 1026926274868150324) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 7453115184498247565320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3260681) (lf 828755800662294560) (lf 3260681) (lf 3260681)) (lf 981890277923356683)))) (node (node (node (node (lf 155659) (lf 116554004594699) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 128649974693940) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 6272568599774962565128) (lf 6375989319) (lf 6375989319)) (node (lf 3277079) (lf 6494001601647080685604) (lf 3277079) (lf 3277079))) (node (node (lf 614411) (lf 85766739230748) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8486529200181396406336) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 972881982243979272) (lf 778319) (lf 778319)) (node (lf 3342663) (lf 118760410644548) (lf 3342663) (lf 3342663))) (node (node (lf 12282224791) (lf 5771788328) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 747672312786239496) (lf 135801968320663) (lf 135801968320663)) (node (lf 1621361843396739112) (lf 8191246158425383026700) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3441023)) (node (node (lf 1302559) (lf 864785691287486508) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 1103490771094913056) (lf 6644392003) (lf 6644392003)) (node (lf 8121147479) (lf 8781397859094644441110) (lf 8121147479) (lf 8121147479)) (lf 1035922479140667403))) (node (node (node (lf 1204363) (lf 136348502523990) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8486367065097252634678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981901281160872082) (lf 7231817306008113594376) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277089) (lf 118759605174308) (lf 3277089) (lf 3277089))) (node (node (lf 647185) (lf 864776895194464284) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 136347495612488) (lf 12819226795) (lf 12819226795)) (node (lf 7181492323) (lf 8781650052977196253192) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 8781650082664010203198) (lf 3391835) (lf 3391835))) (node (node (lf 12416458889) (lf 954868679756480552) (lf 12416458889) (lf 12416458889)) (node (lf 12684976283) (lf 1103473177566429196) (lf 12684976283) (lf 12684976283)) (node (lf 129207784521898) (lf 6494001592850987663380) (lf 129207784521898) (lf 129207784521898)) (lf 85767678558219)) (node (node (lf 12819095707) (lf 8486457131592242069548) (lf 12819095707) (lf 12819095707)) (node (lf 11953940559313576148996) (lf 1103489672254357546) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1121531563521802424) (lf 8781650060673777647638) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125353386082356))) (node (node (node (lf 4630814725) (lf 1053968763756265483) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 1035927976699150390) (lf 11611234467) (lf 11611234467)) (node (lf 52232641372183) (lf 828752500516749320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457325) (lf 855785095410728998) (lf 3457325) (lf 3457325))) (node (node (lf 1204243) (lf 8486457122796149047324) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8634058127770183745620) (lf 3691421747) (lf 3691421747)) (node (lf 125909316706469) (lf 5903633720499123699724) (lf 125909316706469) (lf 125909316706469)) (lf 3391851)) (node (node (lf 10537361555) (lf 1053958868151468072) (lf 10537361555) (lf 10537361555)) (node (lf 4362592311) (lf 1103486372243030036) (lf 4362592311) (lf 4362592311)) (node (lf 1958065) (lf 7305793440084505690132) (lf 1958065) (lf 1958065)) (lf 9328558120)) (node (node (lf 2617548835) (lf 9150638997438796218412) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1103512763877933126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 3227907) (lf 6125057710773940551712) (lf 3227907) (lf 3227907)) (lf 100064618528822))) (node (node (node (lf 581639) (lf 1026906483658653724) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 1035933474257174592) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122610245001371) (lf 8191120055436793167880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244351) (lf 1071975469710950438) (lf 3244351) (lf 3244351))) (node (node (lf 10182836931262867980292) (lf 9150620974244193681436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578662) (lf 8486529214475047567450) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108016365720846534) (lf 828753600296828940) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424633)) (node (node (lf 88521223397517) (lf 94562832252972) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 1103503964563554326) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023635) (lf 7231844335302459260950) (lf 2023635) (lf 2023635)) (lf 126452897726504)) (node (node (lf 29139809902627) (lf 116553870278708) (lf 29139809902627) (lf 29139809902627)) (node (lf 15772377291) (lf 5534689829625983565832) (lf 15772377291) (lf 15772377291)) (node (lf 3195149) (lf 8191120068630932701216) (lf 3195149) (lf 3195149)) (lf 1035933476740448320)))) (node (node (node (node (lf 548883) (lf 1035944471588290644) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1053962166686400564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 7231799291609604079624) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 8191102056431446442020) (lf 3195163) (lf 3195163))) (node (node (lf 1663115) (lf 1026906483658752028) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 9150620994035402981440) (lf 7449485359) (lf 7449485359)) (node (lf 14967062686) (lf 7453367386077380771848) (lf 14967062686) (lf 14967062686)) (node (lf 3260747) (lf 999907981276201030) (lf 3260747) (lf 3260747))) (node (node (lf 14563860629) (lf 128649974415400) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 1103486371437723656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930565173323) (lf 7010438369321756573716) (lf 59930565173323) (lf 59930565173323)) (lf 85770966990876)) (node (node (lf 6375612447) (lf 8412580083304722071596) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 134702523777060) (lf 15235326147) (lf 15235326147)) (node (lf 974903) (lf 7305703369191469744150) (lf 974903) (lf 974903)) (lf 100064618266676))) (node (node (node (lf 1597587) (lf 1026940568519524363) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 981884780365283382) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287650685304852) (lf 6125039683181291503624) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227943) (lf 7305766427282834440228) (lf 3227943) (lf 3227943))) (node (node (lf 1302667) (lf 8486367050803601473564) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 1035953265466703944) (lf 16040583343) (lf 16040583343)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 972888583474593862) (lf 3539291) (lf 3539291))) (node (node (lf 828750302433935496) (lf 1035933474257109032) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104466222563482) (lf 891789699885613068) (lf 104466222563482) (lf 104466222563482)) (node (lf 1639370194860933164) (lf 8191102047635353419796) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 1035913685262712860)) (node (node (lf 14966841503) (lf 1026915279752052780) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 134703329247300) (lf 15369674949) (lf 15369674949)) (node (lf 2007229) (lf 7305631313796454940698) (lf 2007229) (lf 2007229)) (lf 126450682724363))) (node (node (node (lf 13221568645) (lf 1117019160754192486) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 8486484158687564480566) (lf 15771984035) (lf 15771984035)) (node (lf 16711885013) (lf 6494001586253917896712) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 118759605190694) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 1026906483659030556) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (node (lf 134155788124324) (lf 828747003226963980) (lf 134155788124324) (lf 134155788124324)) (lf 3195245)) (node (node (lf 14698111123) (lf 126450683002920) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 134704671129620) (lf 12953575599) (lf 12953575599)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947)) (lf 105557411561483)) (node (node (lf 6644097059) (lf 981884780365135924) (lf 6644097059) (lf 6644097059)) (node (lf 126457193447558) (lf 5682227753418909384712) (lf 126457193447558) (lf 126457193447558)) (node (lf 3318163) (lf 7010501426313609642016) (lf 3318163) (lf 3318163)) (lf 1035927976698888203))) (node (node (node (lf 1630343) (lf 774704901304713244) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 8486457142587358347328) (lf 103915728511147) (lf 103915728511147)) (node (lf 990912328639266970) (lf 7305703361494888349704) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408193) (lf 7453340383171314171946) (lf 3408193) (lf 3408193))) (node (node (lf 10537312389) (lf 864785690750451752) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 9150639022727563657306) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108016365720617126) (lf 7010528436916257636364) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3187075)) (node (node (lf 121506572230797) (lf 1026915279751774252) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171377) (lf 1103473178505953306) (lf 106115557171377) (lf 106115557171377)) (node (lf 1728691) (lf 6272631657866327261206) (lf 1728691) (lf 1728691)) (lf 136347495235595)) (node (node (lf 29140078338053) (lf 126450682888244) (lf 29140078338053) (lf 29140078338053)) (node (lf 1810635) (lf 6493920521460625080328) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 855785095008075808) (lf 3162383) (lf 3162383)) (lf 116557292929096)))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1117018059967332404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 8191029983444245594120) (lf 6107619411) (lf 6107619411)) (node (lf 3326235) (lf 972870989006585892) (lf 3326235) (lf 3326235))) (node (node (lf 9887580933094851559428) (lf 819740898920677404) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 1026937269984591944) (lf 4228243495) (lf 4228243495)) (node (lf 2883678) (lf 7453376393276635529224) (lf 2883678) (lf 2883678)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829))) (node (node (lf 12416376969) (lf 954863182198259752) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 1103492968507588616) (lf 136902151184567) (lf 136902151184567)) (node (lf 13355938164705535475754) (lf 7010456383720266088468) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85770967089180)) (node (node (lf 4228112407) (lf 954857684640268332) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 134704671260708) (lf 14161633475) (lf 14161633475)) (node (lf 16712130791) (lf 8191210135125922136086) (lf 16712130791) (lf 16712130791)) (lf 9060286516))) (node (node (node (lf 872488965) (lf 1117012562409111563) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 1116992771199664182) (lf 3288670245) (lf 3288670245)) (node (lf 119311307415701) (lf 7010483398720960593928) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457321) (lf 999917875538673700) (lf 3457321) (lf 3457321))) (node (node (lf 1433759) (lf 85767678918684) (lf 1433759) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 1117021358502264904) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15772442819) (lf 828743704692031500) (lf 15772442819) (lf 15772442819)) (node (lf 3440993) (lf 999917878088810570) (lf 3440993) (lf 3440993))) (node (node (lf 972878685320429704) (lf 5771952168) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581245) (lf 1103503963892465676) (lf 1581245) (lf 1581245)) (node (lf 7449960495) (lf 8191120062033862934548) (lf 7449960495) (lf 7449960495)) (lf 1053928081825431563)) (node (node (lf 35736342732817) (lf 8412697176895033917484) (lf 35736342732817) (lf 35736342732817)) (node (lf 1026937276495052932) (lf 134705074077790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449862207) (lf 7010501423015074758682) (lf 7449862207) (lf 7449862207)) (lf 136348502523956))) (node (node (node (lf 11074183301) (lf 774704900767809564) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8634103147273783115830) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033349713947) (lf 7305658325498614562824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424565) (lf 972881984257245222) (lf 3424565) (lf 3424565))) (node (node (lf 12013707411) (lf 8412697168098940895260) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 1035947767908483158) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6912794663) (lf 828750301761896460) (lf 6912794663) (lf 6912794663)) (lf 3482023)) (node (node (lf 18143888236557) (lf 1035953265466703912) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 1103472078725873686) (lf 12819292335) (lf 12819292335)) (node (lf 811059) (lf 8781650059574266019860) (lf 811059) (lf 811059)) (lf 116557292929064)) (node (node (lf 15235063971) (lf 105557948629044) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 6493884492663606050824) (lf 40136939708425) (lf 40136939708425)) (node (lf 3383707) (lf 828753601639006240) (lf 3383707) (lf 3383707)) (lf 1116992772475125814))) (node (node (node (lf 79791760605864921497911300) (lf 7822194192156302082076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 1026926274868330560) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832853149) (lf 882806691161735176) (lf 14832853149) (lf 14832853149)) (node (lf 3522881) (lf 972881984928333872) (lf 3522881) (lf 3522881))) (node (node (lf 954848892909928580) (lf 1026915279751708712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 9150639029324633423974) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040425) (lf 972874285930905612) (lf 6913040425) (lf 6913040425)) (lf 3416479)) (node (node (lf 103914386137229) (lf 7084369473998944649260) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 1103489671180615706) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 958565) (lf 7305649325995941199894) (lf 958565) (lf 958565)) (lf 864785690750451723)) (node (node (lf 125905692565637) (lf 981901273039798324) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832722061) (lf 7453151213295266594824) (lf 14832722061) (lf 14832722061)) (node (lf 3293455) (lf 7305793446681575456800) (lf 3293455) (lf 3293455)) (lf 125351037042699))))) (node (node (node (node (node (lf 155653) (lf 136348502523976) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 119852807929908) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 5903633718300100444168) (lf 5302214727) (lf 5302214727)) (node (lf 3162391) (lf 8781559994178788212768) (lf 3162391) (lf 3162391))) (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 846773498580123788) (lf 8486484164185122619456) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376087639) (lf 7231979435594699227144) (lf 6376087639) (lf 6376087639)) (node (lf 3227975) (lf 999903583229689918) (lf 3227975) (lf 3227975))) (node (node (lf 10256777044239291965446) (lf 105557411659816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 720650715021967368) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120999977) (lf 7305793435686459179020) (lf 8120999977) (lf 8120999977)) (lf 3359103)) (node (node (lf 8117414157133615939724) (lf 8412535047308448284716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 134702523744288) (lf 4765294659) (lf 4765294659)) (node (lf 2007253) (lf 7305658333195195957270) (lf 2007253) (lf 2007253)) (lf 1026915282100977708))) (node (node (node (lf 1204359) (lf 126452897726550) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 864791189785149494) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 6493947543058389352456) (lf 14295916691) (lf 14295916691)) (node (lf 3490077) (lf 882806693040783396) (lf 3490077) (lf 3490077))) (node (node (lf 774704907278172292) (lf 8486322014807327686684) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 125351037157448) (lf 12819243183) (lf 12819243183)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 972888582937722942) (lf 3424599) (lf 3424599))) (node (node (lf 12416360585) (lf 1053942375476805672) (lf 12416360585) (lf 12416360585)) (node (lf 12819341467) (lf 1103464381473275916) (lf 12819341467) (lf 12819341467)) (node (lf 130857656139978) (lf 972865490374623252) (lf 130857656139978) (lf 130857656139978)) (lf 85770967253020)) (node (node (lf 12819112095) (lf 1116987273641525292) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 1103503965637296166) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905775325369) (lf 8781541974282720559126) (lf 136905775325369) (lf 136905775325369)) (lf 5771788299))) (node (node (node (lf 2483134469) (lf 1117018060974129252) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 9150539923744552026166) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9003002018649834291348) (lf 8781370829800298774536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309867) (lf 7305703377987562766374) (lf 3309867) (lf 3309867))) (node (node (lf 2214731785) (lf 1116978477548503068) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 1117009263874195540) (lf 12953460909) (lf 12953460909)) (node (lf 6778560549) (lf 972858892767887372) (lf 6778560549) (lf 6778560549)) (lf 3457381)) (node (node (lf 10404368998033204142090) (lf 981901273039798312) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 1103473178103300116) (lf 12684992669) (lf 12684992669)) (node (lf 16040943791) (lf 7305766418486741418004) (lf 16040943791) (lf 16040943791)) (lf 94567328481320)) (node (node (lf 12953329821) (lf 8634103141776224976940) (lf 12953329821) (lf 12953329821)) (node (lf 56630687883331) (lf 134704671522884) (lf 56630687883331) (lf 56630687883331)) (node (lf 3162371) (lf 8191210137324945391642) (lf 3162371) (lf 3162371)) (lf 100064886849590))) (node (node (node (lf 73735) (lf 954848888546983964) (lf 73735) (lf 73735)) (node (lf 59926403915789) (lf 105558888218688) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 828755799051681800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408183) (lf 8191264187117543702566) (lf 3408183) (lf 3408183))) (node (node (lf 7748434236364146507923) (lf 8634103132980131954716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1053968763756265558) (lf 30239992635415) (lf 30239992635415)) (node (lf 135805726941351) (lf 6493992581253686394892) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 1117021358502264872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1103489670912180246) (lf 175926223028272) (lf 175926223028272)) (node (lf 2007251) (lf 6051252714582900473878) (lf 2007251) (lf 2007251)) (lf 125353386082344)) (node (node (lf 15235113123) (lf 1035933474257109044) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 972854494452875272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3293449) (lf 7010528447911373914144) (lf 3293449) (lf 3293449)) (lf 1026926274868150283)))) (node (node (node (node (lf 286731) (lf 981901273039798283) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 136347495612468) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 3293463) (lf 828753601907441700) (lf 3293463) (lf 3293463))) (node (node (lf 1155211) (lf 954848888547082268) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8634103152771341254720) (lf 3288719403) (lf 3288719403)) (node (lf 778271) (lf 8191210127429340741640) (lf 778271) (lf 778271)) (node (lf 3162443) (lf 999906881764573252) (lf 3162443) (lf 3162443))) (node (node (lf 100615985488019) (lf 119852807651368) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 1103473177297993736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925227) (lf 8781541968785162420236) (lf 1925227) (lf 1925227)) (lf 3473791)) (node (node (lf 2214846491) (lf 7822284272944942678060) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 134704671227936) (lf 13356277955) (lf 13356277955)) (node (lf 8121147447) (lf 7010528442413815775254) (lf 8121147447) (lf 8121147447)) (lf 1035922481624170540))) (node (node (node (lf 1335435) (lf 136347495612427) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 8633941017687197483062) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 7453178234893030866952) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 999900283352629284) (lf 3195173) (lf 3195173))) (node (node (lf 385055) (lf 864776896133988380) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 1026940568519524424) (lf 16040452267) (lf 16040452267)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 972886384317087812) (lf 3440987) (lf 3440987))) (node (node (lf 14563942537) (lf 105558888153128) (lf 14563942537) (lf 14563942537)) (node (lf 12819194011) (lf 134702523580428) (lf 12819194011) (lf 12819194011)) (node (lf 7315742821) (lf 828753600833699860) (lf 7315742821) (lf 7315742821)) (lf 981870486713761803)) (node (node (lf 14966579355) (lf 8634031084182186917932) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 1103490771766001706) (lf 14295802051) (lf 14295802051)) (node (lf 136905573990584) (lf 6051252716781923729434) (lf 136905573990584) (lf 136905573990584)) (lf 125351036878859))) (node (node (node (lf 9463472261) (lf 1053968765970890854) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1053942375477067830) (lf 15772000427) (lf 15772000427)) (node (lf 65426780905495) (lf 7010501413119470108680) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522861) (lf 882806693175001126) (lf 3522861) (lf 3522861))) (node (node (lf 1543675923) (lf 8634031075386093895708) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 9150566961834990714964) (lf 3557187603) (lf 3557187603)) (node (lf 134155788370116) (lf 6493929530858903093260) (lf 134155788370116) (lf 134155788370116)) (lf 3441003)) (node (node (lf 14698127515) (lf 1117009263874179112) (lf 14698127515) (lf 14698127515)) (node (lf 4228309039) (lf 1103489670777962516) (lf 4228309039) (lf 4228309039)) (node (lf 1949872) (lf 972885281584218132) (lf 1949872) (lf 1949872)) (lf 100064618266664)) (node (node (lf 2885984291) (lf 100060390408244) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 134705074339934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3252619) (lf 6272631663363885400096) (lf 3252619) (lf 3252619)) (lf 981884780365135883))) (node (node (node (lf 1122439) (lf 1035913683047612444) (lf 1122439) (lf 1122439)) (node (lf 11068532857727317475340) (lf 1053947873035092032) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 999920078253867210) (lf 828759097586614280) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309887) (lf 8781650069469870669862) (lf 3309887) (lf 3309887))) (node (node (lf 10182981046450943836164) (lf 9150638988642703196188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 8634103167064992415834) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108016365720846502) (lf 7305658327697637818380) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 86322065875085) (lf 954857684640104492) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421873) (lf 1103512760656707606) (lf 106115691421873) (lf 106115691421873)) (node (lf 2023603) (lf 7305631311597431685142) (lf 2023603) (lf 2023603)) (lf 126450682626059)) (node (node (lf 29140078370853) (lf 5771952180) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 5682263782215928414216) (lf 129207314768067) (lf 129207314768067)) (node (lf 3244301) (lf 828759099197227040) (lf 3244301) (lf 3244301)) (lf 1116998269764829248)))) (node (node (node (node (lf 548899) (lf 1035944469373550603) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1117012562409111604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 7305586267904576503816) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 6494019616045590200356) (lf 3244315) (lf 3244315))) (node (node (lf 1155085) (lf 1035913683047710748) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 9150639008433912496192) (lf 3154468903) (lf 3154468903)) (node (lf 14967062686) (lf 972885280778911752) (lf 14967062686) (lf 14967062686)) (node (lf 3293515) (lf 1071965575314260038) (lf 3293515) (lf 3293515))) (node (node (lf 10805764233) (lf 136347495333928) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651826838) (lf 1103489669972656136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61030076801099) (lf 7305586274501646270484) (lf 61030076801099) (lf 61030076801099)) (lf 85764591550475)) (node (node (lf 2080595991) (lf 8486367059599694495788) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1103489671851704356) (lf 13624729795) (lf 13624729795)) (node (lf 7986798679) (lf 118759605059606) (lf 7986798679) (lf 7986798679)) (lf 105562176487476))) (node (node (node (lf 1597603) (lf 1035947767908483083) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1026920777310076982) (lf 3288670247) (lf 3288670247)) (node (lf 12544308434414017740820) (lf 6272613635771236352008) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260711) (lf 7453340379872779288612) (lf 3260711) (lf 3260711))) (node (node (lf 1433739) (lf 8633941003393546321948) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1053967664244621384) (lf 1450033) (lf 1450033)) (node (lf 15772475619) (lf 6124985642184786214924) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 999917877820375110) (lf 3318163) (lf 3318163))) (node (node (lf 972865490509791368) (lf 1053947873035026472) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104466222497946) (lf 1103490769752735756) (lf 104466222497946) (lf 104466222497946)) (node (lf 1957999) (lf 8781397857995132813332) (lf 1957999) (lf 1957999)) (lf 1035913683047514123)) (node (node (lf 8191210140627843104918) (lf 1035922479141011500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 134703463465030) (lf 14295801989) (lf 14295801989)) (node (lf 1810621) (lf 6125057707475405668378) (lf 1810621) (lf 1810621)) (lf 126453166161972))) (node (node (node (lf 10000375941) (lf 1117021359509012586) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 8634058111277509328950) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16644776148) (lf 828753600028393480) (lf 16644776148) (lf 16644776148)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873))) (node (node (lf 5570224147) (lf 1035913683047989276) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 9150621005030519259220) (lf 12282388627) (lf 12282388627)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 136347495612456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1103503964429336596) (lf 12953575583) (lf 12953575583)) (node (lf 974931) (lf 8781541973183208931348) (lf 974931) (lf 974931)) (lf 105562444922920)) (node (node (lf 11208532131) (lf 1026920777309929524) (lf 11208532131) (lf 11208532131)) (node (lf 15436669062) (lf 5903588682303826657288) (lf 15436669062) (lf 15436669062)) (node (lf 3326211) (lf 7305649331493499338784) (lf 3326211) (lf 3326211)) (lf 1035927979182309430))) (node (node (node (lf 1122313) (lf 6715389547731715719196) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8634031095177303195712) (lf 97318390292621) (lf 97318390292621)) (node (lf 999919527894007962) (lf 972874285662470152) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440961) (lf 8191210146121038413866) (lf 3440961) (lf 3440961))) (node (node (lf 14295474325) (lf 94562832187432) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 8634112179761805312100) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076870067985174806694) (lf 7305676342096147333132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 88521223348365) (lf 1035922479140732972) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 1103475377529241626) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108019663920054450) (lf 6493992586751244533782) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136348770959400)) (node (node (lf 55528894341157) (lf 128649974579252) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663117) (lf 828743704423596040) (lf 1663117) (lf 1663117)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535)) (lf 9060401224)))) (node (node (node (node (lf 1204357) (lf 1117009265149542484) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 1053968763756265524) (lf 100617059360931) (lf 100617059360931)) (node (lf 5839151171) (lf 8781325793804024987656) (lf 5839151171) (lf 5839151171)) (node (lf 3375389) (lf 828759099465662500) (lf 3375389) (lf 3375389))) (node (node (lf 9887652990688889487364) (lf 7822239228152575868956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 1035944469373550664) (lf 7449468967) (lf 7449468967)) (node (lf 23623090208) (lf 972886380290555912) (lf 23623090208) (lf 23623090208)) (node (lf 3424597) (lf 972885284402790462) (lf 3424597) (lf 3424597))) (node (node (lf 14563860617) (lf 100061329932328) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 134704671031304) (lf 16711622839) (lf 16711622839)) (node (lf 13355938164705535279146) (lf 7305604288900155785236) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 85765396856843)) (node (node (lf 6375596055) (lf 94563771940908) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1103512761596231716) (lf 15235375299) (lf 15235375299)) (node (lf 16712130743) (lf 7305793441184017317910) (lf 16712130743) (lf 16712130743)) (lf 4832264203))) (node (node (node (lf 1409359877) (lf 1117012563684425818) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 8043735279319965663286) (lf 2751766537) (lf 2751766537)) (node (lf 121510330671253) (lf 7231844327605877866504) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162411) (lf 828755801064947750) (lf 3162411) (lf 3162411))) (node (node (lf 95668115947654) (lf 981870486714122268) (lf 95668115947654) (lf 95668115947654)) (node (lf 11215841098488869093392) (lf 981901273039814740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15772442787) (lf 7010429357724455305228) (lf 15772442787) (lf 15772442787)) (node (lf 3490145) (lf 1071975472126869578) (lf 3490145) (lf 3490145))) (node (node (lf 972878685320413320) (lf 125351037042728) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1548461) (lf 1103512759985618956) (lf 1548461) (lf 1548461)) (node (lf 7449927759) (lf 972874286467776532) (lf 7449927759) (lf 7449927759)) (lf 1116978478555529244)) (node (node (lf 4362346525) (lf 8486484153190006341676) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 1103489673596534846) (lf 1630279) (lf 1630279)) (node (lf 210014640652382) (lf 828753601236353050) (lf 210014640652382) (lf 210014640652382)) (lf 136347495333899))) (node (node (node (lf 13221666949) (lf 85765396955164) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150611981338590085174) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224275530) (lf 7453232278088559411208) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473717) (lf 7453376409769309945894) (lf 3473717) (lf 3473717))) (node (node (lf 14161191059) (lf 8486484144393913319452) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 1117012562409111638) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 61029808365639) (lf 7010483400919983849484) (lf 61029808365639) (lf 61029808365639)) (lf 3359091)) (node (node (lf 15944730714125) (lf 1053967664244621352) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 1103473178237517846) (lf 12819292319) (lf 12819292319)) (node (lf 679987) (lf 6051225692985136201750) (lf 679987) (lf 679987)) (lf 116553870016523)) (node (node (lf 11476983971) (lf 954868679756480564) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 828739306377019400) (lf 4899528713) (lf 4899528713)) (node (lf 3178761) (lf 7305658338692754096160) (lf 3178761) (lf 3178761)) (lf 105562176553024))) (node (node (node (lf 9740205152082650513412) (lf 774704903586414620) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 1035933474257289280) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810645) (lf 891813890416492552) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 972885283463266352) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1035922479140667432) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1103458883646619656) (lf 135802102669479) (lf 135802102669479)) (node (lf 8121016393) (lf 891813890684928012) (lf 8121016393) (lf 8121016393)) (lf 3441021)) (node (node (lf 121506572181645) (lf 819749695013699628) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305052832) (lf 134704671178778) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 958549) (lf 6272640665065582018582) (lf 958549) (lf 958549)) (lf 954857688062918700)) (node (node (lf 94569074278532) (lf 1026937269984591924) (lf 94569074278532) (lf 94569074278532)) (node (lf 1810629) (lf 972858892499451912) (lf 1810629) (lf 1810629)) (node (lf 3326223) (lf 7453376406470775062560) (lf 3326223) (lf 3326223)) (lf 125353654517832))))) (node (node (node (node (node (lf 286725) (lf 136348770959432) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 125351037157428) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 6051207670890045292552) (lf 6375989323) (lf 6375989323)) (node (lf 3211543) (lf 999917875270238240) (lf 3211543) (lf 3211543))) (node (node (lf 221195) (lf 819740897712701468) (lf 221195) (lf 221195)) (node (lf 846771849111306380) (lf 8634058116775067467840) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 778331) (lf 7305766411889671651336) (lf 778331) (lf 778331)) (node (lf 3260743) (lf 891820490707484740) (lf 3260743) (lf 3260743))) (node (node (lf 10671546515) (lf 4832264232) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 1103469878763061256) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778593321) (lf 7453376395475658784780) (lf 6778593321) (lf 6778593321)) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 8633895976193365557292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 1103486373048336416) (lf 5033730115) (lf 5033730115)) (node (lf 2023543) (lf 7453232285785140805654) (lf 2023543) (lf 2023543)) (lf 1026915279751708683))) (node (node (node (lf 1335431) (lf 126450683002891) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 8043645207327418089526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698569923) (lf 828747002958528520) (lf 14698569923) (lf 14698569923)) (node (lf 3522845) (lf 891813892295540772) (lf 3522845) (lf 3522845))) (node (node (lf 253969) (lf 8633895967397272535068) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 126450683002952) (lf 16040468655) (lf 16040468655)) (node (lf 6913040483) (lf 999917873659625480) (lf 6913040483) (lf 6913040483)) (node (lf 3490135) (lf 8781560010671462629438) (lf 3490135) (lf 3490135))) (node (node (lf 14563844233) (lf 1116992771199516712) (lf 14563844233) (lf 14563844233)) (node (lf 12685041835) (lf 1103469879031496716) (lf 12685041835) (lf 12685041835)) (node (lf 130857656139946) (lf 828752501322055700) (lf 130857656139946) (lf 130857656139946)) (lf 85771235688476)) (node (node (lf 14966595743) (lf 954857684774584364) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 1103512761730449446) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905708437720) (lf 8191264178321450680342) (lf 136905708437720) (lf 136905708437720)) (lf 119855827861556))) (node (node (node (lf 4630618117) (lf 1117018059967332363) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 981884780365398070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641470487) (lf 6125057697579801018376) (lf 52232641470487) (lf 52232641470487)) (node (lf 3391789) (lf 972874287675736102) (lf 3391789) (lf 3391789))) (node (node (lf 3288473609) (lf 954848888681562140) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 8412697198885266473044) (lf 105564995961004) (lf 105564995961004)) (node (lf 59930162274341) (lf 8191020978444014092300) (lf 59930162274341) (lf 59930162274341)) (lf 3211625)) (node (node (lf 10404368998033136959498) (lf 1026937269984591912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1103475377126588436) (lf 1564735) (lf 1564735)) (node (lf 16040911023) (lf 7453340371076686266388) (lf 16040911023) (lf 16040911023)) (lf 9060122664)) (node (node (lf 105563922088092) (lf 9150611975841031946284) (lf 105563922088092) (lf 105563922088092)) (node (lf 98530627489893313900199942) (lf 1103512763743715396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3187075) (lf 7305793443383040573466) (lf 3187075) (lf 3187075)) (lf 954863185621057590))) (node (node (node (lf 188423) (lf 85767678656540) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 981890277923422272) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122610245066955) (lf 7305676339897124077576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 8781559997477323096102) (lf 3424567) (lf 3424567))) (node (node (lf 1220629) (lf 9150611967044938924060) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1117019159478976598) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407143297191) (lf 828752500785184780) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 1279039888305586188) (lf 819749693805723692) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 1103490770423824406) (lf 175926223028256) (lf 175926223028256)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219)) (lf 125351036780555)) (node (node (lf 8338730055520019054755) (lf 1053947873035026484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 8190984947447971807240) (lf 14698504387) (lf 14698504387)) (node (lf 3326217) (lf 7305676353091263610912) (lf 3326217) (lf 3326217)) (lf 1026926277485690944)))) (node (node (node (node (lf 548875) (lf 1026937272333533268) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 1026940568519524404) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 828744803935240200) (lf 7449862223) (lf 7449862223)) (node (lf 3326231) (lf 7305658340891777351716) (lf 3326231) (lf 3326231))) (node (node (lf 1269899) (lf 85767678754844) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 9150611986836148224064) (lf 3288719399) (lf 3288719399)) (node (lf 6376087639) (lf 8781505937789120135176) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 909835988728627270) (lf 3195211) (lf 3195211))) (node (node (lf 819742003734659206) (lf 125351036878888) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 1103475376321282056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61030211084387) (lf 999917873928060940) (lf 61030211084387) (lf 61030211084387)) (lf 3506559)) (node (node (lf 2214846487) (lf 864785692227010604) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1103473179177041956) (lf 13624713411) (lf 13624713411)) (node (lf 974951) (lf 7305676347593705472022) (lf 974951) (lf 974951)) (lf 1116987273641295883))) (node (node (node (lf 1597579) (lf 136348770959446) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 954863182198407222) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 8191047997842755108872) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162407) (lf 1071957877390688292) (lf 3162407) (lf 3162407))) (node (node (lf 647215) (lf 8043645193033766928412) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 1035947767908483144) (lf 12819226791) (lf 12819226791)) (node (lf 15772459235) (lf 5682263784414951669772) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 999917877686157380) (lf 3473755) (lf 3473755))) (node (node (lf 14564139169) (lf 981890277923356712) (lf 14564139169) (lf 14564139169)) (node (lf 12013887643) (lf 1103486371706159116) (lf 12013887643) (lf 12013887643)) (node (lf 7315742765) (lf 7010510426915794632724) (lf 7315742765) (lf 7315742765)) (lf 1026906486007955484)) (node (node (lf 12819095703) (lf 9150539918246993887276) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 134704671309866) (lf 15369543875) (lf 15369543875)) (node (lf 25502318700) (lf 828750302701420570) (lf 25502318700) (lf 25502318700)) (lf 125353654517812))) (node (node (node (lf 10000343173) (lf 1117019160485757030) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 1116992771199778870) (lf 11745452195) (lf 11745452195)) (node (lf 12618104422856248672326) (lf 7305649318299359805448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801))) (node (node (lf 1812111379) (lf 9150539909450900865052) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 8486529211176512684116) (lf 3691405347) (lf 3691405347)) (node (lf 134155788370084) (lf 7305586270103599759372) (lf 134155788370084) (lf 134155788370084)) (lf 3457387)) (node (node (lf 10671579283) (lf 119852807929896) (lf 10671579283) (lf 10671579283)) (node (lf 11732417495893667069982) (lf 1103490770289606676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 958563) (lf 7453376399873705295892) (lf 958563) (lf 958563)) (lf 100059182333963)) (node (node (lf 2886000675) (lf 954863182198259764) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 5460866824533992112136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3260675) (lf 6493992592248802672672) (lf 3260675) (lf 3260675)) (lf 1026920777309929483))) (node (node (node (lf 1237127) (lf 1053928081825529884) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1116998268757803072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 999920078253867162) (lf 7010555456314998652936) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 999900283755282474) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 94561490010152) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 9150612001129799385178) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1071983720075411622) (lf 8191102043237306908684) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506553)) (node (node (lf 103914386186389) (lf 94563771777068) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691389105) (lf 1103469879971020826) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859795) (lf 972865490508840982) (lf 1859795) (lf 1859795)) (lf 126453166161960)) (node (node (lf 55528357437477) (lf 119852807815220) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173196812426) (lf 5903624711100845686792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3260685) (lf 7305703374689027883040) (lf 3260685) (lf 3260685)) (lf 1116998268757737483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958870097805396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1035953265466703924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933443) (lf 7453160220494521352200) (lf 5704933443) (lf 5704933443)) (node (lf 3277083) (lf 828755800930730020) (lf 3277083) (lf 3277083))) (node (node (lf 24740957921293) (lf 1053928081825628188) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243499) (lf 116554004594760) (lf 4228243499) (lf 4228243499)) (node (lf 1826974) (lf 8191237149027105013768) (lf 1826974) (lf 1826974)) (node (lf 3342667) (lf 122060287705182) (lf 3342667) (lf 3342667))) (node (node (lf 12416458903) (lf 864791188308672552) (lf 12416458903) (lf 12416458903)) (node (lf 9076653868811560468630) (lf 891787500862357512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61030076604459) (lf 8781325800401094754324) (lf 61030076604459) (lf 61030076604459)) (lf 85771235426332)) (node (node (lf 4228112411) (lf 8633941012189639344172) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1103490771363348516) (lf 14161600707) (lf 14161600707)) (node (lf 7986798647) (lf 999900282413105174) (lf 7986798647) (lf 7986798647)) (lf 105557411659787))) (node (node (node (lf 7158066364012550996100) (lf 1053962166686400523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1035927976699035702) (lf 2751782921) (lf 2751782921)) (node (lf 1531287650685190164) (lf 6493974564656153624584) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3309863) (lf 8191210142822503530532) (lf 3309863) (lf 3309863))) (node (node (lf 1302663) (lf 9150449837458353291292) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1117018059967332424) (lf 35737416605737) (lf 35737416605737)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (node (lf 3375457) (lf 1071975471858434118) (lf 3375457) (lf 3375457))) (node (node (lf 972878685320429716) (lf 1116998268757737512) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 103366039781530) (lf 1103492968776024076) (lf 103366039781530) (lf 103366039781530)) (node (lf 7449960551) (lf 7010528441314304147476) (lf 7449960551) (lf 7449960551)) (lf 1035913685531148316)) (node (node (lf 1318945) (lf 1053936877918928940) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 134703731900490) (lf 15369543813) (lf 15369543813)) (node (lf 16376365244) (lf 6493992588950267789338) (lf 16376365244) (lf 16376365244)) (lf 128651921014836))) (node (node (node (lf 11074117765) (lf 1117021358502264843) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9150566945342316298294) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 7010510420318724866056) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 1071957877524906022) (lf 3375413) (lf 3375413))) (node (node (lf 10134659219) (lf 1053928081825906716) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 9150639019429028773972) (lf 1466531) (lf 1466531)) (node (lf 7449927751) (lf 7305604284502109274124) (lf 7449927751) (lf 7449927751)) (lf 3309935)) (node (node (lf 1286173) (lf 1053962166686400552) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 1103512760522489876) (lf 106115691372719) (lf 106115691372719)) (node (lf 974899) (lf 8191264177221939052564) (lf 974899) (lf 974899)) (lf 9060286504)) (node (node (lf 11476967587) (lf 1053942375476805684) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 6124949611188743929864) (lf 126457193447558) (lf 126457193447558)) (node (lf 3449251) (lf 8191093047033168429088) (lf 3449251) (lf 3449251)) (lf 1116992772206690358))) (node (node (node (lf 9740061023700435124228) (lf 7084324429206577840156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460059301) (lf 9150539929242110165056) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832853205) (lf 8191147077034557440008) (lf 14832853205) (lf 14832853205)) (node (lf 3473729) (lf 972886382572257322) (lf 3473729) (lf 3473729))) (node (node (lf 14295408773) (lf 954857684640038952) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 9150621013826612281444) (lf 105015777091735) (lf 105015777091735)) (node (lf 8121016421) (lf 7453250294686092181516) (lf 8121016421) (lf 8121016421)) (lf 3375485)) (node (node (lf 103914654638229) (lf 1053936877918650412) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 134702523695130) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007157) (lf 828752501456273430) (lf 2007157) (lf 2007157)) (lf 94561490010123)) (node (node (lf 88255274378863047984037892) (lf 136347495497780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832722117) (lf 7231790284410349322248) (lf 14832722117) (lf 14832722117)) (node (lf 3244303) (lf 7305766425083811184672) (lf 3244303) (lf 3244303)) (lf 9328836680)))) (node (node (node (node (lf 1335429) (lf 119855827861590) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 1117019159478976564) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107586627) (lf 5903651732698609958920) (lf 6107586627) (lf 6107586627)) (node (lf 3391773) (lf 7010555471708161441828) (lf 3391773) (lf 3391773))) (node (node (lf 10537246853) (lf 819740899860201500) (lf 10537246853) (lf 10537246853)) (node (lf 7449600047) (lf 1053958868151468104) (lf 7449600047) (lf 7449600047)) (node (lf 23623090208) (lf 8191246156226359771144) (lf 23623090208) (lf 23623090208)) (node (lf 3490133) (lf 972886383914434622) (lf 3490133) (lf 3490133))) (node (node (lf 14564139159) (lf 981884780365135912) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 1103503963624030216) (lf 16711688377) (lf 16711688377)) (node (lf 13355929156955920744490) (lf 828750302298767380) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 819740903148535836)) (node (node (lf 6375858207) (lf 1026915279751938092) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 134702523793446) (lf 1613893) (lf 1613893)) (node (lf 16577781943) (lf 7453376400973216923670) (lf 16577781943) (lf 16577781943)) (lf 116557292929076))) (node (node (node (lf 2483101701) (lf 1035953267681312868) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 8412670160794827784246) (lf 3288670217) (lf 3288670217)) (node (lf 9003002018649834406084) (lf 7305631303900850290696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195179) (lf 8191120071929467584550) (lf 3195179) (lf 3195179))) (node (node (lf 1140957193) (lf 1026906483658915868) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 1026937269984608340) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 1269787) (lf 126450682888232) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 1103466581033435156) (lf 1548445) (lf 1548445)) (node (lf 7449927727) (lf 882806691967041556) (lf 7449927727) (lf 7449927727)) (lf 1116978477548142603)) (node (node (lf 10625612834976808796176) (lf 8634058105779951190060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 134704671473726) (lf 47833655337027) (lf 47833655337027)) (node (lf 210014640652350) (lf 882806692369694746) (lf 210014640652350) (lf 210014640652350)) (lf 136348770959412))) (node (node (node (lf 13221798021) (lf 819740897712603164) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9150620988537844842550) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558297154224275482) (lf 972868788104249352) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 972886382303821862) (lf 3506485) (lf 3506485))) (node (node (lf 10403111059) (lf 8634058096983858167836) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 1035953265466703958) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61029808365607) (lf 7305631306099873546252) (lf 61029808365607) (lf 61029808365607)) (lf 3391859)) (node (node (lf 18143888187405) (lf 1117018059967332392) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 1103475377260806166) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13651122103079349665842) (lf 7010456384819777716246) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 9060401192)) (node (node (lf 12013854883) (lf 105558888153140) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 7231754255613330292744) (lf 4899512329) (lf 4899512329)) (node (lf 3211529) (lf 972868789714862112) (lf 3211529) (lf 3211529)) (lf 954868679756480523))) (node (node (node (lf 9740205152083120300038) (lf 8412490002516081475612) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 103915728511117) (lf 1053947873035206720) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832803997) (lf 909828288926007304) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 972886382974910512) (lf 3195205) (lf 3195205))) (node (node (lf 47832446984211) (lf 1053936877918584872) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669463) (lf 1103463281693196296) (lf 135802102669463) (lf 135802102669463)) (node (lf 8121016361) (lf 7305766414088694906892) (lf 8121016361) (lf 8121016361)) (lf 3473789)) (node (node (lf 6936696433977169445004) (lf 7822239236948668891180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194036617376) (lf 1103472079396962336) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 958517) (lf 6494001593950499291158) (lf 958517) (lf 958517)) (lf 954857684640038923)) (node (node (lf 125355869642914) (lf 1035944469373550644) (lf 125355869642914) (lf 125355869642914)) (node (lf 1613965) (lf 8191020976244990836744) (lf 1613965) (lf 1613965)) (node (lf 3195157) (lf 972886381901168672) (lf 3195157) (lf 3195157)) (lf 126452897726536))))) (node (node (node (node (node (lf 548869) (lf 116557292945492) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 126450683002932) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 6124994647185017716744) (lf 7449731147) (lf 7449731147)) (node (lf 3227927) (lf 8781650066171335786528) (lf 3227927) (lf 3227927))) (node (node (lf 352267) (lf 864776894657495068) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 9150566950839874437184) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 778327) (lf 7453340364479616499720) (lf 778327) (lf 778327)) (node (lf 3293511) (lf 909834889216999492) (lf 3293511) (lf 3293511))) (node (node (lf 12282159251) (lf 116553870114856) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 1103472077786349576) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120770601) (lf 972886380558991372) (lf 8120770601) (lf 8120770601)) (lf 3408255)) (node (node (lf 8117414157133615890572) (lf 9150404810258172526636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 1103489671583268896) (lf 5033746499) (lf 5033746499)) (node (lf 991351) (lf 8191102048734865047574) (lf 991351) (lf 991351)) (lf 1026915282369413164))) (node (node (node (lf 1597575) (lf 128651921014870) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 8412580088802280210486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569875) (lf 7010456377123196321800) (lf 14698569875) (lf 14698569875)) (node (lf 3211553) (lf 909828290805055524) (lf 3211553) (lf 3211553))) (node (node (lf 385041) (lf 9150404801462079504412) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 128649974693960) (lf 11745452199) (lf 11745452199)) (node (lf 7181475939) (lf 1071975467697684488) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 999917877283504190) (lf 3359067) (lf 3359067))) (node (node (lf 14564139157) (lf 105557948629032) (lf 14564139157) (lf 14564139157)) (node (lf 12685041819) (lf 1103472078054785036) (lf 12685041819) (lf 12685041819)) (node (lf 130857655943338) (lf 7305649324896429572116) (lf 130857655943338) (lf 130857655943338)) (lf 85770967367708)) (node (node (lf 10671579287) (lf 8412670155297269645356) (lf 10671579287) (lf 10671579287)) (node (lf 11953868501719538221060) (lf 134702523826218) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136905708437688) (lf 999917874599149590) (lf 136905708437688) (lf 136905708437688)) (lf 119852807651339))) (node (node (node (lf 4630683653) (lf 1117018061242564708) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1026920777310191670) (lf 11745468587) (lf 11745468587)) (node (lf 47834326425623) (lf 6493992579054663139336) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440941) (lf 8191147093527231856678) (lf 3440941) (lf 3440941))) (node (node (lf 3288604689) (lf 8412670146501176623132) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 8486484175180238897236) (lf 1466419) (lf 1466419)) (node (lf 107598678076771388835266596) (lf 8781316788803793485836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 10671595675) (lf 1035944469373550632) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211759) (lf 134702523645972) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407344877742) (lf 8781505944386189901844) (lf 131407344877742) (lf 131407344877742)) (lf 3489988619)) (node (node (lf 1335331) (lf 9150620983040286703660) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 134704671539270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3195139) (lf 999917874867585050) (lf 3195139) (lf 3195139)) (lf 954863182198259723))) (node (node (node (lf 319495) (lf 981870486713860124) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 1026926274868215872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610245066907) (lf 7453250292487068925960) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522871) (lf 999917875672891430) (lf 3522871) (lf 3522871))) (node (node (lf 46732801187861) (lf 8634112140179386712092) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 1117021358502264918) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135805189808295) (lf 972867688861040652) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 88521223397525) (lf 864785690750517292) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 134704671146006) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2023651) (lf 828750302432985110) (lf 2023651) (lf 2023651)) (lf 125353654517800)) (node (node (lf 1351717) (lf 1116998268757737524) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 8781280757807751200776) (lf 15772246211) (lf 15772246211)) (node (lf 3178765) (lf 972870988738150432) (lf 3178765) (lf 3178765)) (lf 1035933476472012864)))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1035947767908483124) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 7010438362724686807048) (lf 1728595) (lf 1728595)) (node (lf 3162395) (lf 7453232293481722200100) (lf 3162395) (lf 3162395))) (node (node (lf 1400971) (lf 981870486713958428) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 8634112159970596012096) (lf 4228259887) (lf 4228259887)) (node (lf 1827034) (lf 7305793433487435923464) (lf 1827034) (lf 1827034)) (node (lf 3244363) (lf 118760544862278) (lf 3244363) (lf 3244363))) (node (node (lf 12416376981) (lf 126450682724392) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 134702523547656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61030211084363) (lf 8781650055176219508748) (lf 61030211084363) (lf 61030211084363)) (lf 3539327)) (node (node (lf 4228128799) (lf 8043645201829859950636) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1103475378200330276) (lf 14161584323) (lf 14161584323)) (node (lf 974935) (lf 8191120063133374562326) (lf 974935) (lf 974935)) (lf 1116987274916986924))) (node (node (node (lf 1335443) (lf 1026940570868416602) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 100061330079798) (lf 2751782949) (lf 2751782949)) (node (lf 1531287650685304900) (lf 6051252706886319079432) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3211559) (lf 7231979450987862016036) (lf 3211559) (lf 3211559))) (node (node (lf 81605370723245044590002182) (lf 8412580074508629049372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1117012562409111624) (lf 16040452263) (lf 16040452263)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 1071975471724216388) (lf 3490139) (lf 3490139))) (node (node (lf 14564139145) (lf 1026926274868150312) (lf 14564139145) (lf 14564139145)) (node (lf 104466222563498) (lf 1103489670241091596) (lf 104466222563498) (lf 104466222563498)) (node (lf 7315693613) (lf 7305658332095684329492) (lf 7315693613) (lf 7315693613)) (lf 1026906483658555403)) (node (node (lf 14966579351) (lf 981879282807259180) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 134702926594110) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007261) (lf 7010483408616565243930) (lf 2007261) (lf 2007261)) (lf 126452897726516))) (node (node (node (lf 11074084997) (lf 1117019159478976523) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 8412697182392592056374) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672278) (lf 6272640657369000624136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569))) (node (node (lf 5570207763) (lf 981870486714236956) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 8634103163766457532500) (lf 1499315) (lf 1499315)) (node (lf 1099004218327990436) (lf 8781325796003048243212) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506539)) (node (node (lf 14698143899) (lf 125351037157416) (lf 14698143899) (lf 14698143899)) (node (lf 12953575607) (lf 1103492969312894996) (lf 12953575607) (lf 12953575607)) (node (lf 958547) (lf 972886381095862292) (lf 958547) (lf 958547)) (lf 100064886702120)) (node (node (lf 3422871587) (lf 100061329932340) (lf 3422871587) (lf 3422871587)) (node (lf 13356253318) (lf 5534653800828964536328) (lf 13356253318) (lf 13356253318)) (node (lf 3285391) (lf 828752502127362080) (lf 3285391) (lf 3285391)) (lf 1035927978913873974))) (node (node (node (lf 1368199) (lf 1116978477548240924) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 8412670166292385923136) (lf 97318390292645) (lf 97318390292645)) (node (lf 999920078253801626) (lf 7231916385199915925512) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375425) (lf 7305766430581369323562) (lf 3375425) (lf 3375425))) (node (node (lf 117108525670547) (lf 819749693805658152) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503480342) (lf 9150621008329054142554) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108012517094375590) (lf 8781397853597086302220) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321)) (node (node (lf 103914386186381) (lf 981879282806980652) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389089) (lf 1103472078994309146) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763)) (lf 136348502523944)) (node (node (lf 55528894308389) (lf 125351037042740) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663173) (lf 6124985639985762959368) (lf 1663173) (lf 1663173)) (node (lf 3293453) (lf 972874287273082912) (lf 3293453) (lf 3293453)) (lf 1116998270033264704)))) (node (node (node (node (lf 1106053) (lf 1053958868151468043) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 1053967664244621364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 972859992011096072) (lf 5704933395) (lf 5704933395)) (node (lf 3293467) (lf 7305676355290286866468) (lf 3293467) (lf 3293467))) (node (node (lf 80999653353768227677749252) (lf 1116978477548339228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 981901273039798344) (lf 7449468971) (lf 7449468971)) (node (lf 14967062686) (lf 8781532959386884407304) (lf 14967062686) (lf 14967062686)) (node (lf 3375445) (lf 130856380727406) (lf 3375445) (lf 3375445))) (node (node (lf 14563942551) (lf 100060390408232) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 1103490769484300296) (lf 12953526455) (lf 12953526455)) (node (lf 13355938164705535475786) (lf 828747003763834900) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 774704900767711243)) (node (node (lf 6375596059) (lf 9150449846254446313516) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1103492970386636836) (lf 15235342531) (lf 15235342531)) (node (lf 7986667575) (lf 7305766419586253045782) (lf 7986667575) (lf 7986667575)) (lf 4832264199))) (node (node (node (lf 1089541) (lf 1117012563415990362) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 1053942375476953142) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307530437) (lf 828750301493461000) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326247) (lf 972886382169604132) (lf 3326247) (lf 3326247))) (node (node (lf 1433735) (lf 954848888547246108) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 1117019159478976584) (lf 35737416605713) (lf 35737416605713)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 8781650087062056714310) (lf 3408225) (lf 3408225))) (node (node (lf 972878684649324680) (lf 116553870278696) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104465551409306) (lf 134704671064076) (lf 104465551409306) (lf 104465551409306)) (node (lf 7449960527) (lf 972870987932844052) (lf 7449960527) (lf 7449960527)) (lf 1053928083772227612)) (node (node (lf 35736342749213) (lf 1116987273641639980) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 16443441336) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986864223) (lf 828752501724708890) (lf 7986864223) (lf 7986864223)) (lf 136347495333895))) (node (node (node (lf 13221601413) (lf 1117021359777448042) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232909840411) (lf 7231871349203642138632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 7305766428382346068006) (lf 3391797) (lf 3391797))) (node (node (lf 10403094675) (lf 1116978477548617756) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 1026940568519524438) (lf 1466515) (lf 1466515)) (node (lf 7449927719) (lf 6051252709085342334988) (lf 7449927719) (lf 7449927719)) (lf 3342703)) (node (node (lf 18143888236565) (lf 1117012562409111592) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 1103469879702585366) (lf 106115691372703) (lf 106115691372703)) (node (lf 811091) (lf 999917874464931860) (lf 811091) (lf 811091)) (lf 9328721960)) (node (node (lf 12013838499) (lf 1116992771199516724) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 6272523563778688778248) (lf 4899528773) (lf 4899528773)) (node (lf 3547567) (lf 6494001599448057430048) (lf 3547567) (lf 3547567)) (lf 1116992771199516683))) (node (node (node (lf 9740205138888510980100) (lf 774704902646890524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 981890277923536960) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810651) (lf 855785093397463048) (lf 1810651) (lf 1810651)) (node (lf 3506497) (lf 7305766433879904206896) (lf 3506497) (lf 3506497))) (node (node (lf 117108525670533) (lf 94563771711528) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 9150639028225121796196) (lf 135802505339063) (lf 135802505339063)) (node (lf 6913040457) (lf 8191120057635816423436) (lf 6913040457) (lf 6913040457)) (lf 3391869)) (node (node (lf 103914654638221) (lf 1116987273641361452) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118384) (lf 1103486372645683226) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 991349) (lf 7010501420816051503126) (lf 991349) (lf 991349)) (lf 819749693805658123)) (node (node (lf 125905692565667) (lf 116554004594740) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 7305577260705321746440) (lf 13624713357) (lf 13624713357)) (node (lf 3260687) (lf 972881983854592032) (lf 3260687) (lf 3260687)) (lf 125353386082376)))) (node (node (node (node (lf 1597573) (lf 119852807929867) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1117021358502264884) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 6125012661583527231496) (lf 14698586323) (lf 14698586323)) (node (lf 3440925) (lf 7305703376888051138596) (lf 3440925) (lf 3440925))) (node (node (lf 11610988677) (lf 8043600157037493141532) (lf 11610988677) (lf 11610988677)) (node (lf 11879702699) (lf 1117009263874179144) (lf 11879702699) (lf 11879702699)) (node (lf 23623090208) (lf 8781541966586139164680) (lf 23623090208) (lf 23623090208)) (node (lf 3539285) (lf 8191246185913173721150) (lf 3539285) (lf 3539285))) (node (node (lf 12416458901) (lf 1026920777309929512) (lf 12416458901) (lf 12416458901)) (node (lf 136352328261814) (lf 1103512759717183496) (lf 136352328261814) (lf 136352328261814)) (node (lf 13355938164155175485482) (lf 7010483405318030360596) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819740897712504843)) (node (node (lf 10805829787) (lf 1035922479140896812) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 1103490771497566246) (lf 46734143692867) (lf 46734143692867)) (node (lf 2039929) (lf 972886381230080022) (lf 2039929) (lf 2039929)) (lf 116553870114827))) (node (node (node (lf 4630585349) (lf 1035953265466703883) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 8486457137089800208438) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 9003002018649834406036) (lf 7453205256490795139080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331))) (node (node (lf 2214731789) (lf 1035913683047874588) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1035944469373567060) (lf 11879702701) (lf 11879702701)) (node (lf 7315693637) (lf 7305577262904345001996) (lf 7315693637) (lf 7315693637)) (lf 3539297)) (node (node (lf 10404098780955983101962) (lf 136347495497768) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 1103469879568367636) (lf 12953559213) (lf 12953559213)) (node (lf 13503516619794991923246) (lf 891813891221798932) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116978478823964700)) (node (node (lf 10805829789) (lf 9150566939844758159404) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 1103490773510832196) (lf 47834058006599) (lf 47834058006599)) (node (lf 210014640521278) (lf 891813891624452122) (lf 210014640521278) (lf 210014640521278)) (lf 864791188308672523))) (node (node (node (lf 7231862348606289805445) (lf 864776894657396764) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 9150639002936354357302) (lf 59926672416805) (lf 59926672416805)) (node (lf 1558297154224209946) (lf 8191102041038283653128) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 8191246172719034187814) (lf 3522869) (lf 3522869))) (node (node (lf 14161207443) (lf 9150566931048665137180) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 1053967664244621398) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 1279039888305635348) (lf 1053968763756265512) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 134702523662358) (lf 1581121) (lf 1581121)) (node (lf 2023669) (lf 7305604289999667413014) (lf 2023669) (lf 2023669)) (lf 119855827861544)) (node (node (lf 15235080355) (lf 981890277923356724) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 7305541231908302716936) (lf 1663051) (lf 1663051)) (node (lf 3227913) (lf 8191102054232423186464) (lf 3227913) (lf 3227913)) (lf 105562176667712))) (node (node (node (lf 9195012228) (lf 8486276978811053899804) (lf 9195012228) (lf 9195012228)) (node (lf 103915460010125) (lf 1116998268757917760) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810589) (lf 118759604944904) (lf 1810589) (lf 1810589)) (node (lf 3162439) (lf 999917876343980080) (lf 3162439) (lf 3162439))) (node (node (lf 10256632915856606773254) (lf 1116987273641295912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 1103464381204840456) (lf 105015642841255) (lf 105015642841255)) (node (lf 6912811049) (lf 972881982512414732) (lf 6912811049) (lf 6912811049)) (lf 3506557)) (node (node (lf 8117288054694580748428) (lf 819749695953223724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869298094524989600) (lf 1103473178908606496) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2040053) (lf 828753600967917590) (lf 2040053) (lf 2040053)) (lf 94563771711499)) (node (node (lf 125355399856260) (lf 1053958868151468084) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810573) (lf 8781316786604770230280) (lf 1810573) (lf 1810573)) (node (lf 3227925) (lf 8191246169420499304480) (lf 3227925) (lf 3227925)) (lf 126450682888203))))))
set_option maxRecDepth 524288 in
private def p26448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x562e980148b9b173400a45c98b9200522e3c5c70029170e2e180149ea3019c7a84f5f81a201947af4fef83163fba7ccc06f1f313c260478f089e07023c78144cd8b021332766c06f1d9908860378220845301bc114422580de0892111c06f0445089e037822684a7023c129443f8b0610fa086c06d0219028e04580a289a3160426844cf8b02133a221c583088510f62c1843c8883160c22045a78afe169a2d4c57f0b51054e046815287a701c41e94ff38b3216927f8c3931dd53afe0378ebe9fdf02140668157027d3fb625c80349fd7196c324c6d90c913dfe0628f7e82ff0cfc140417d82fe16cc0be4fe9851e031c1b082b88c0f18fc37186071f53065403382e51f510f5603883d48cd33da43344fe7834a1252320c33b0665185632086148cd71acc3354fe5890e26ba34ac66d0d29183e378860e9fc7032c07f4fe1811a06ac05d4fc78556151a22cc4591da13ede04580ba9ecf02fc7b3462d80ce3eda03fc025003a01fa300c62d013517d63698600815f018c05780630bea1b8c3038fc701fd3f7e12a82ba9fbb023405d4fdb890e2b627ecc67f0bb53f5e30886809fab0fcc1414f5185263d427e8c6810d1b1bcc3464683853e3f422fbc0af0bee04022f8c0af0be217d437886e30bb61a0c03b800707893e960378fa48c6b0b9431a4fd38072026a7e2c0c5081213647e24fd1811e02ea7e7c0911f9b0ac405d4fcb811e0aac05d45fb8bf602ba7e4c06302013f1e17082209f8b08f41ed85cb80c6172a7e1c5f1015d080e10182128dbb1be436e855c9f83018c116803d00e93efe161837a8ca3177c3284fbd818608c414686349f77018c01f83dd00ed3d661b082bc8c6b018c7b786b30c6a084400780051eb13dbe03185e30c163dba7dcc25505893ede0688193010e0b9409f8fa91ed2184a321c6b30c851a2633686888c5b18b40574fb580aa09dc7d9c1d503f517ce2f980ae9f633e6c1b44faf85860a0a7b1c1d31ec53eb603180bd012e01dc7d5c5df0bd53ea606880fe9f4f1064241845c9e9301bc7a44243810e090a7d2c2a101753e8e15a83688c831b4c3204fa180d6013403f43cf80e20e2c1e74f9f8c861acc2f74f9d84f60b127bdc08b04f63dea7cdc6e90ce53e6615082209f2f16b437386f90ded18e636c86389e930a847a44f959dfe126a7c9c7070d531be43544f91891a28227c7caf1091a2b9a7c6c5330a953e2e18b830e8dd31bac37445f98bf202ba7c4c6a50d7a1c3234cc6f90d313e1e2c784870b7d1c0e38287031e6d3e1600c8ee49f07074c0fd4f4b81623d2a31dc6f10c7518c637186308bbf1b8c2ef4f8182ae06f27bfc067046200ec03a45e98de617a27a7cf4f05753b462ae85ad1da21b6a2ecc5d90b7d3df62bb85d91e6d3dee02a80a28c5f18bc31ec6f30c793dce0338f729ecf062c0ac80af013218b62f886f10bcd1746060825d0575012e045804b0145171631686350b8a17442ed86871ecd3de62fa80ae8b9702bc2f885f50b8a172c2ed86831ecf3d9c03c4f778dc61a0a7bac6350d661a1a7b9c1cd04253dc61c3844907993dbe03a800301fd3db60278ee48c9f17a4379864e9ed7024405d45cf8b9e02ba7b4c6e30c0d17de30386e30be9173e2e785f68ca717443294f67800e0f1a301c6f10c053d96032803d01863d3603a80af1e9a176a7b1c2ad00de0bcc1104f618da61852304c06b009601fa2e7c5cf0c1203fa7aacf550c593d7e0c980fe9ebb1bc431646118de6184233fc6f10cfd3d6e30486d30c653d6607f80751eaf180c7aac6f10bb517f637985fc87db02441f64f538ba218d2364c6f90d91080e31a80af0ba217e20fec1fd003a080a7a8c1cd04213d3e057864d1e9b1bc42f84f4b80a6028a7a4c1d304413d1e24284989e8b007c01981fa9e8701447724f418b7a176638185d90deb1bd42d64f3f8362125a333c2b10a8d175e2eb86669e7b07740ef85729e7715fc18e85a89e73160c2da4f378b0e16fa32bc6f90cad3cd615983629e67164c1e0844c8cb315fc18d85a8893b16b424e86590ded16962bf85a49e63076401a4f2f83621252796c5910b7d3cae33786618e0a1982794c47d0b693b5e19e8ed69e4f0cf4792c57f1dad3c8e23c85b49e43126478fc6990cb31be435b45d58cb20d942ea86729e3b1c0c38286549e370b6c776c5ad1dda19622d0c5770b413c662478f1788ee16d236fc6df0ab91a6e375869a8d4f1a9c382861a9e2b1a5c789c7050d4d3c4622686970d431c143504f0f86620ccc16a82529e1b1bac32c4f0b858202ea784c1e30556094a783c5611db13c161a085b49e070a9c1294f0189323bfe37486eb0d71132e2c084ca9dfb16441a482e89df715ec208842e9df30cc419a808f03aa0aa41294ef781220e4c1f64ef586760cd2779c33f0b693bc63428eef8da61822776c6eb0df507660eb81d90ae53bae03883ce9dd302d40e245ab8afe16aa773c0b903890f46038838b07a13b96035807e9dc706942494ee18b5a0d8c37b86f90ce13b7e2b18edd88fe3b6e1a185b49db30d0476bc47f0b693b5622d8ed38b5a1a9c768c7050de93b3e13385ad0c921b6437e4ecd89ca3afa765c5bd1d931b94763c7050e053b162b6856909de13a415782209d8715dc2c585a08847108421180349d8315dc2d0855505b13afe0ed82a704513af6241841908b5) (q (ReplayFast.packedGroup 6 0x21c041857b0db619243b547d1966a213c297852d107e212425685a5099613342cd839d03ce20943e88efb0f621a7c85bc2c90cbe0b62856c69d0ded428e2bf909b867a16d282dc0850112426c81d905aa137416c355869b166a213c209842f073a0e8c41f84cb0ace1692841c47b20fa20cc044808308862094246848f1d720fdc686507f890a126a83ec475083e10fa59acb35214d414e2959052966b1aa40428089166a11dc8414b35a15a41fc41f852f0f120cec354907d0112020c8518833213642dc40985b5169e2cd43d880a101ce1cca85bd0ad20fe20fc29787891e730cec79c50a3810a022481d90a2a163052c6b050ad8aee1af2835c0a120d541fe856839d20e61b9c2bb86bd20fe1e24296901d109141fe04490730dce1aa4042907d20fe204c81d88330c3a0cec85b90b10e6542de04280832087410c0b150ad811241cc37386a9010a41f483f8813207620cc3728ec70d921a642c08087085e103c2ab8477215a212428e852d216b41943c450b188ee02840a58184a15b11dc2c384ad07d211ac8568522a0ff0214044907f210220cc23a90b0a167107c858c3b1088142be243849aa15b14cc24085baa1570b241a482eaa1531b6c366851ca14f1b9c83950a58762133a851cf39102542861258ef4a13f41ec218509b8a56426a84ec4ad0a45426e1f48848a13315942da508d868a0cc283ed08d20fa204a84bc47707d211aa843c479210d425631186f6a1271a64848c487211f1adc24c508d81ca021404180f30e66058c30f908b8dd241ca844c39d0879421e0a5846ca10b12c401a508390664206242845ea0ff0214044840f083e1184419507d81ca41f42188411104941f62c3907b8d3a1bb42d05079882641de35590758d3610c2839c5870b4141c637385a081ef03dc220506f896212bc01a506d88620394835c187036a1282834c41f08d5419e15f80baa0cb0cec2da50639df620927cdcf9b06c94186079843ea0bf039c0b1505d864616d282dc477106541661258524a0af12b4266505584960cba829c089010e40f23b5c26b03da1daa828cf970b41413e81f861ea09b06d41bd504b810a020c824c1bb02c1411e7d39045a07e1aaa821c0e70f6141060da8378a07f1ba42d0503d894e147281dc41308c1002e03386871eee3d4c7bc800b0425370e04484070d15366600d81fa9ac311dc2384d5d9aba064c6cc4d5d9ac235740cd8dc29ac306640ca819d1ac136660cb81951b313f661c383db00f30f1c7ec8078a073069405d50358082019405f90350dc640de30185e6a06b057404b50338b0207fa818c03f018a08f41ee8078a05f12cc291502d807e0f641e3902b9fb201da73dce7d07b239ea66fd02b187e02f466f502b818602fc5f04fed83320b9407f44bb89763fb2248c45509210e5e1cb83950ae53d561ed84d900f63d541094fa985ca3ea47ad8210a0530b940658f511eb603fa813c2a3204b068c05d50239ec217b404c502183923f047aa82109eeb3dd410a501f86e216d280ec4ad0995403e1ae833d201d406e15282c4a03311540a245ef8c8617bc36b501781a204fa80ac06d035a02ea809c195027d404613e85b4a01f0b3c19a4fcd83623f32806c1ad00da3f32183c39107710c0618383010ae5402e25685289eeb3dd41e550098bfe17aa803c5eb0131401601981fea0070b6432b867106c540067ad82189fff040477785cc84ff09fc2da4ffd8afe16d22fac5f50b990af632982bc9ff711ec2da47018ba6195231fc7010c7d3fe658c85b48d4b1a942ae4ff787fe16d27fac0d103163f4e7e985e69fc70e2c1dc4fd38c1e04fa7e4c5ad0cf20d921c8c391071e15ca7e2c0751f873d5c7af4fbd834607127d6c2d905d23dc633086549ecb1bdc7acc6bb09311c162ee85e901311c063188f508dff11fc0bb85b486273d443198eef1ebd0c2e185856b06251bf610b8f75078d02be03780ae8c03020c300420380ce080a37dc28d1f89171603485c48df306347b246f3851e3d62378c4051ee11bae0418fac8dc706347f146e180e202ea36fc18d1f911b660c68fbc8daf020c7e946d580b207ea03cc06300f101d6031807480f7018c03d407780c601da03ec06300f9131e2bc84c6827f021409f421180ce084204dc083013505060428140828b02140a243c980d20f221e3c069078d025e041809687c702241f143c580d20f121e6c06907990f2e03483ca828702140a1421580ce085210cc0670431084e0338212842f019c10b410180ca0402081c065020503fe03280fe87c302241f040998106026216ec57d05b90b6e2be82da85bf15f416f44358af610d2219c57b086510c62bd843085b315f416c4245810e0912217c57b085d1b4e37586de8d471bac35146658dd61992360c6eb0d811af637c86e08c8b1be4322461d8df218722e4c6e30b9117fe37185fe8d171bc47e145c38de2170a33dc6f10d1519e633d86788cbf19ec32f464b8cf6192a312c67b0c491aee35e86ba8d5f1af435746a58d7a1a9234ec6bd0d39188e35e86228d9b1b6436646c38db21b0a2e9c7050ba51b1e38286c68cdb19b436b46b38d661b52314c6d30c5114c637985308b8f1bcc2e3467d8de619f2315c6f30c5516b638085ac8def1bfc2d646e18dee16b236dc6fd0b591b4637d85ac8abb1b842ae45d38db61572298c6d10a61) (ReplayFast.packedGroup 6 0x45f62c385baa2f70fa4291427d84fa0b128bcc72308a545de7e883e0a2eb0e1c1f05173816a008c8b8ced702a545be209842f0d2e3c4c7f7845ca2db1b9c8afc65705b12fb660e8bed179a05645f54c1da2be2f4c0ad8c1ca2bf05740ab8bd0a013026480480ea80f3004c0028078a2ab06d40985153867a457a8a8c4111e650dfe19f82c306fd0c662cd83190b4d400e1649002a05b0e0c8164ca780e201bc0358c591c1a08dc72147238f9e1c8a408c07100d6329c26f8c9a8e47204418e872300de399c0368da71d6e204405b80b5063608d43a582e506ba3a9a75bc06b194920463918e950f9f02d424a47598eb2397c26a8e6a8eb3136426b8eb68e4701c403784510e46168c18d875922a61f3c8aa84f10a6616448b485ba8f9f01c403787c90f9e163c27887db893214cc3d7d0410d691c8e2288733222e1c8c8a887ce8e47445c39980b5092a02dc8b7872306ba3a0c3d787db0b2a0f048b847db86921f6a3d7c3490fcd1c8e05a849522de11442d385850b3245b48b887230782204424c83390d6e0de434c81c3109e1cc407387ae8e4711443f8849906721adc1bc86990386213c39180e70f3145c641184990d6a3b1c26a85baa2db0d148b6516f80e23a428b6c58522d716fc8b4cf590e19459e1a48f2d22cb0d8c8b1c6790e1d45861a180a1050d410e1a19042a2bf11e40a58180988f08cc623515d986208cc61a4dd7846a08f46eb515b88f244ba5f8cbf1046a34a28accf21085d455e118822d1c3545568a987fd1022208c3e784110b2e126435b86b90d321a8c21783d70899454e8a984ff0fe5454e27f87f10932104435b86b90cae1a64351842f1e660e743e0879905920b640f381ef09a21fda8a8c7c10f92452c3e2514f80e201bc8a6475980e201bc3ae87550eb2104424c86b70d721a643518efb1e660e8c3b48763229b12ac27746a58b261a94799514b88223ccc8a4c4990d421ad27ecc5b11fb1451e146800aa28b0a3410145c58b8a084a8a1c56d0ae207928a0c2cf227f0cec198513d819a056c0a046179e7a08822f6c3e30a7e1acc349409784b2025c09f8003001e3e7a04bc6171ec2190c2f68243000a025a89dced7014544e622b81449f3f0a2c7cf45f980ca066c2fc5137873615ca10cc293043144d631b866d0a7d441e883853ea2671b6c3668516a2631b34356505b8672416a3a2c7450ec607ac3d4474583e607b43a2512f867216d2880c5530aaa4402896c1a3219910b62ab842d098d44ae1f48400a253121422d51278686028414151258a5e07b415a826ca2470d241b2512198a6392c1ec8e4ca23f1b4478682d8a23b15dc828511b8d42113a410c48510414466048808d08f211ba88bc5990b4d4456059911380560882853d0ad109d15762ae869d085d347635e90a69a2f347468b81591971444616d910f8cbe1bbc2d0510d83fe0a1266dc33f19b5442e16482daa21303940c251078d6617e2882c5810b691eb63d681eb03e61d9a3d6c74903da1eb2881c413086143de048808d08ea43da880c43121ff0b6c87ec65f0d3d43de20f84709b67006401581fa9ab736cc1728d5aa06702c4014810c9fb340cc1424faf88063f626d7c2851a3f006401581fe99b7022c0478fae99a7334c87b8d1f02b6336a669ccd31b5d3706242845c99ff37046fb815919fd3eae01c80771f561b5a87dc1c306f143e63698708a0eb41d43684d19a15a10ba669cd1902ba334a87bc15702b232ea87ac2a703b6088a879c3dd0476130c49d50f19f7643be7ab80fea1db0a8487342638afa195c35e826305bd43ae0f081e30ae543a675e84830d521adc24d50e783a6088a872c0670392170a871c3750589438604484050d15437e06080c717a543762c685bc9d830d9433886730cae1ba476047038e061b9286dc4a7098d436686680bb011a0cd27cbcf971d8540ae81583c485df3e4c22e40158d2a0052173c2e70aaa0bba86bc45707c13e7e12c80971f3e090a80bc193202d435615182c4a1a719e435850d18d761bda867c0bd007207140aa8098a19b023c15480baa1970fbc66050c9855a0882863c0cb01a232b22fbc0650bed431612c81cd0485430e02e8034a183072c12d8242a17f12d485ec59d0ae542ee20584d5078d42e60d380dd021942d628c9083868a090419745518aa216ea831cf0d0ce5416e1a782cf065d410e23f80a1030d410676385ba966b0d14820484f882210c23b5c4110ed520fe2438f87104b126c409c6bb0e191dae7c384310d361c22399c59b0b4d058e0b188130ed61ccc04280832086189435f88251067121c24c4163966a213c22881628fff187435b476b8ed620cc0428089090a1f4684087b18d52423a3c4c2a906b91dae19e8479217510ee1c983d482c7420c07287ff010a0224041843b20b6204c23e84750e6620cc84086b10c4a058a21dcb35109e15fc85a843b0ed6204c21e8569166a1694427443ba1062cd4427857f0f621e243e88813087641923e8c7b10f1242e43ff47b1a1060e743d888130fa215ec85690628f630e7407283b1107e1ec42978083010e07cc13586471e1a1b0416e8559098d3b6e2bf8edaa1730cec82d90baa1071ffc841881320b642e419d90bb966a3ff442750b9a106204c3c4876b8af62cd44278083010e1f4436d864904d6079c3b5883f109316942b384cc8ed7))) (q (q (ReplayFast.packedGroup 6 0x376c0e68293017a17bc12142bb82da01c403681bd1ad6032c0378ddb041e3dfc14685db0c76180c7f68df505760b8c66e8db1065643146f242e382da083c0de8071057605540378ddb1efe178c329828d0462031400b8fdf01450aee038806d1ad6032c0378ddb1efe176c2ee85fd0bd2031401d806101d60aec6fc839f0132348466e8de51f6a374c872808907e637ea15dc07107fa026466e427d802e05bc15d41bd80e201b40de818d0316063c6af8d97064606f40c6806d00e2062c6af806d00e22d948bf85b4837b083c0b680c3007602d40388023037a09f417185b508fe11dc1fd81531b620f74038806d1a06366c6e28ff51a250b8e072807100da16042d7918516ca2efc59981870196057480483a30e5909f603883ff0b6a160c2bf8453178d06f610783dd037a083c0b680c3007601c4037806d00c209f46c18ceb0196057468990090bd6177c2ff8f6900ea03a436f86e304760b2416c90fd1df509f60de820f02da030c01d8071046a01d42ed85dd0c1e17a468982e31a060fbc13e42e380e20ca47f78cd484fb030c01d807100da018403a85db0bba180c7ae85e91a2633345988d0519e6032c36f86e3052634847b982e321c2106c1c486a4837b083c0b680c300762fec63d85e10c5206f41af8bfb04fa20bc19e8710905f16cc2d8882f191d09f605b827c991f468c0388ca7045a387a63dc5b30b6202dc03a9187105e31ec80f827c98f7468c0388ca71f82387a61ec0b7203e0b125fdc155002e0aee19d80a2841f01ac038806d182605b463d820f17f630f40c680cb0202182c329860500d601c461e8d49057601040238bdf07fa323a15dc5e900d601c40368c13019601bc62c80611a262f7c1fe8c8f07e60aec64c8c65070a348215dc01701460954037807100d631646a58273189a31c4115828d018e0aea689c15d1a25352e00b827784ee028a6a4c06b00e22c5c76b4d21810e07342e34d1b8082344e05f809897f701c4035812d19352fe6020815b01d520be00b802504fe07ea3b1c0bf2011083e03580711936083c229882f0ec52fd62658beb8ada11023b7c52d20a11d8e3b7850109f61d8c3b48be3876205d2417c07100d601bc62c850709fe08cc4268c7104f31524276420f890e1c8a0b6c07100d609e40b6820f17c620bc03583d7024e2fd25f1c20f02da01c403581d118f520be0938bf6841f0f7410746d985ca1b623a5c25d0135083e038816d07b63a1413c81271a9105d625584ca82db05b413c812702ea083c0b6827907b61d2a3afc0b7203e4044162474b80d6102405a806f00da01840118be917de0fec1f783fd17f20e1c26c86f10d021a341f0845508ae2fac2d18153025a061a2d1c0b5004610de19e8152841f09e40ba848102da01c409383ef1a9a1014107918507f610dc23584510762168c4178501106d168e038845722e6346a107c06b00e2049c5fb83fd197e02f401c8083004e005c1dc84530b46453c035807117ee01bc697823500da344c096831b1a421da43a5820f232505b68c2817500e20fec5f183ef17f634fc0b6806b00e231ec8c38e8d090236fc23784570ebd328632f82de97f72f8c1fd806b02ea0f6c5f9806b07de31f48c2838700d601b4606806f18a6102403084d90de21a0434683e108ae30940b6c16d0b692f8e035827900e210e48c58bf2904716242d0427984f20fec411807100d62fec6a783d91a95208e8cd82788e8b06ec250427984f205d43a283db00e201bc03680611cfa367c72e8eab018a066c118828d07de0ff47588d0721c200e4408c5db00e91d1613c817500e201bc036806b00c231cc64d8c1718ba10240cd83d709b208cc64983ef07fa32845f186f10182451a13cc06b04f22fec13c83db00e2353a13cc175233e01c4408918d004a09e408f854907b601c4037806d1d560fbc71b8dfd1b3e397475a8eb1081a0a6c1168744902301c40358549193601bc03884ed00da01ac60b8c5d102211244114eab87ba3aaa8cfc0710b6a467c8d3c3db178d46960e68202a1830a4c86046d585263dca13cc2790da940861169020a3470acc1188ca6a343066431a519f80d62c6a8a2c22b22894616013801718f3160c2c083b88f9f052c167833083a30f5c63c41cf83a2073c2e9417580d605d48c287cf17f920f626c883d109946160ba807100d6461463d81271935325e1eb8c96a30b46140ba806b024e1f3c652518580d605d463f872307ae461463c519d8956133241ec4fb0a0220f28cdc023002e11ec23f80f88fd71cec0dd87eaa33311ec8cbc583225d3d9e0428f66a32b03cc38c474581121be2278c2990c6905d6278817500e20f6c3a28127023e37f23a2c12701860f74038806f1cba3aac11a83fd1a0e00e403a85dd0bd2026436b81550046005c07c825500e2005c01283b104021d1471b44f187b613c28c9c061031a3d328c8c65705bd13c605a8071092a3542276c4f10ace13b28c7c0391e9905d6038817523170f6c69f4175a316048405a8071176e3a3c1ec8e8907f616d40ba8339038946361ed8e8ea31701b403581390e4601c4229843923130f741ed8e84a30f01c403782351c9905b6011801702da03e28c2c43908a5460e2358152a01305748044db1a30636c40ad8cdca30705740ab8cd482ef16d40aa81770132341a8c0c55b0aaa11328bfc47722e5) (ReplayFast.packedGroup 6 0x10c3a54c6f87b63aaa631c1972271310e23b912a987f0a5412146f3818e1bca378c0690de11bae01c86ea986311e4618482f88ea20ba396c1ab0e59171e0d585c6987b01046894c3b8a56436a61cc0c521bd30de1a48f2c986b06940e246e380ca1b8a36bc0bd0dad30ce2ab84609863052c2374c1d8296303623685710669300e0f9826a97f7039416f482f829620ba5f0c1d304412f76167830c97b715a42d24bd98542089a5ebc02f003607fa2f8c5f1000200348154bd586620cdc19d8f0886eb0dd40e24bd38ade13ba5c4cf5700ed171612b8fe880f301e42e24219839a08625b2c05901f12d8e2ce84ab09d12cce4f78a9901ce22f2598c0e70ed52c0e7ad8102907b072414c8210905f107c23647e7896e00d23e2c35d06720cd2398c1db1e051cb623484928d4b12e41f385228b47168c352887103de21f2352c1eb03da22422d1c85910d207cc42d427d84960a020bbc2a1044505b61648ed0813705dc13e809b07b601b40358c16813701b4035827d013605dc2d1816d0d4a04b460146a587b21a94036812d07f635a20b6c17707b605b2352c3d90d4a16d20b6c16d04fa01b40358731179e05740208aff0b46344c2f3860f0f8a11dc8b9872c8f8b01ac0368aff0b691d8e23f81868e6309f42d1806b00da2bfc7fb45a382ee0f5c04d812d00da01ac13e817702da0f6c6018c1107fa0fbc5e78c150082057420183871a26179c307867b07c211542d1872d980203340c5813e8d4b01b48c28b62892311ec22043e3882610ba1dfc6990d6e12821dec5bb05c73b242d042bb8392451213ec2e302da026c0bb82bb04fa1a9409683e3004e005c1dc84510922005c01383b90856032c037806b00820ef43b18c30877b024c05a806b00c20ef461f8403070e1cb43988c3521be0efc0cd849518811cc6038806f0a9213b441e472d851a0a6c61a854918850f8e3989185073a04b4035806107f60ec41f185490b6a1cb41de8b03187e310c201838709b20a6c2f6850f0ebf4344250472d80de01c4276806b186231840ae84d50e590f8e02080cb00de01ac3af8c3118b602fc1f1475f812601ac03083bd186a30fc86f828d08060e1c1df819b22f10efe03083bd0082024c04180cb00d6173c1df82e50bd2348461c809918660cac60e43bd8082020c065818d017e0ef46894731825a124606580b500de01ac03083fd17c22f4c5ea808908060e1c0c6873117b2031c1468711077e11243468be509220f82398c3fb00d601bc1fe8bd5025a2f4c8c28071203e15242da84d909da1f9c0dd872d867a1cc2352c3ef04f90ef62f585e91ed20efc08080ad077a082a2e3c46902a509f615d82e3013604b40b680cb02ee01bc03580610b8e09f4352872d031a0fcc1eb8c5718de2f7414680c702ba346c2f483be8e5b01ac1eb8c3a8d4b1a9439685b1002e0cec89d472d8b661002388c18d018e17da36fc1fb099d1a960bb809b05c60aec096816d00d61a9420085af08fe11dc23d9173183a1b7c39184490e4d1b7e22982e28d4b0ffc2da866b8b0615fc229427d8cd609f4044806b07fe0fcc7fc466b84fa0224041806b15f62f84314c3f10b6909f60428083010e01ac13e8bd106522f5a13ec085011201ac13e83f318550efe30283bf0be517be23b8152877f0efc08045c785760b8c04d817702da04b4038806f00d6171c2a484ed192e17bc2d98f1722e611fc1ff8c1d09aa1cc22f7c06b0b8e16d403585c7067630f22e3c3d716250f8e689900908060e1c2f585e71ed2183c33d820f22de0f82171c2bb05c50e7e37681b506e71aec250436f86921f22171c16d01ca01b4035813300d62c6c0378c5d013605b4171836f06e632242da82e5062e070c23d87c50e3a039c3c842e380d602d40e282e31636426a1c4c36909421aec33b41d18ad215c418a409b82ee01ac04d82bb03a1026e0b6806b00da0aec60680cb00de314c587817707fa2f6c02083ef07f631f42018387013618147f6838918ee064c82e8c248137020c037806b18a602dc03080250d1a17a42e38d2107c60724631850b1892094c12a826f013603046354389857601ac030816d00de314c0368c0d161e0ff45ed817707de31f42018387041630dc0658fed020231dc2248c7f19021c8c7718453083e35841918f168417010404180cb031a344c05f85eb0bce3da42e4868b041603fa15dc3db02ed083e0cd81bd889204020bbc071041e05dc8c4820f02da01c40bb806f1c9a2ecc0de803b046a0fec1fe8cfb017a01d42ee85e9013205548978ee882ef06f4107807105760e7c73e839f02ee06f40b6820f07fa01c468380b500e201bc72e83891efe0dbc2ee85e9219d0e7e09681bc82ef06f4107816d057605dc1b78071025a39ec1c4c0c500e201bc0368d9f1cba3a74118828d234105de15d803b00e201bc0968e7b018a2f1c72e8f7f0bba17a40388ee905c605da15dc2bb06ea0b8c05a85b5038a0d0c05b90e285c702d423f81c4857701c48c283dd177d06f6107816d00e206f46f982bb1bda0b8c0388b8907fe1d7a171c0710076337405e82e3200e01c466e80bd00de376c01d85df046a01d2171c07119ba02f40368d6b019601bc6ed80b71b620e246fa819905320b947f686350c1608b43358dd3069a0d7c162825504de0b8c6f24389816e01c41b6832b1bca3ee4171c06f00e2)) (q (ReplayFast.packedGroup 6 0x44da650cca10b59470629691bf8db646f636691b0a377079c8ce51b9932227148dbc3391ff946d6207813d08d946ce0f982de8dbf00cc00f86dea36312a429a8516a35f46844f051ad867a052c23691ab8ac616d285bd0b70b5946a619c82cf069e0cc236fc39b071a1b7a8d1c0e71fbd46860dd8fc8a33f0d247e451018a5616b27efd1011fbd466e29a89e29f6b0d247da43678c4a19e40dd833b1dea0cbc09e834520920d9c04982b30505464e2bd8d1ca32314d4899518d884e05442364f5583de3d528c5c093050d33ce6798432a31315f482850ada15a10d28c3c2cf217d4616243849ca2ff28646818a1e915322bc1d188a887f30fc41fc5179869228ea22fc13d08bd27364fc89fb13b6273450089ff090a14ac1a48f7ca2e714cc8994955859e0d6c19743f987f20cec0308955035245ca4aac33b12aa0cba1fcc33b00c20fe48b9c33512ab159483243f99faa25540a9427f86760b0c140828307f209fc1f6856500623bd419781a902a53f5623b8fd522df1604832510da0ce45bc0fb82809fab018419d8fd507e6005c012910ca2db0b248b64fd580c20cec0488477181a053c8338fd4a2df419c01a914f813e0a0a899c4a70a5644ca8a3c47b07de10f4210841f07d9451628384fb12b144ee0dd8e049e073c0c2d040ef8122108c21e843f071a03bc01a513981220e3421c803502920612898c58f091a176286fd0df11c544ae35e87071f0d43962438ad6a1bf2a2c6fd8adea1b70e3486840f788f60ecc07b50d3867e3ff2868c4510879433e2bb8579143137966f285a0a13f11ec79c48038136200a814c1bb1a9b0d246a6480181362002588c5770afa1ee2564c58920a1255601883ec8a9f0d142df406180c22c442a78241209e2554564904520513ec67d885a0a08b161c050834308fe0f7c24285a10dce1bb435486bb2102126c09e81b5030540a61a1847f1ffa15f41ef902919d62b4281ec52b20792b261238c33209e15f412083df213e2b246758ac49593161c2be80a1068609041ef8ceb150241ac2d081e70dce1bbc82282870cae19e42ad82b305b62b241b44c339866009e01383eca13f0d0c23f8ffd0afa0f7c6758aec92ab0184588847f0686413c7fe8955205241e656a9079159d426e35d907ea0f3140c4a4506d827a40ea564c1b501ca410a4aac47f068602848278ffd0a9e2b245758af10b0e2554835c5a10dce411432b855b05b125560f78954a0bb16441a485bc8a9f153c827c47f06864412822c47f0dce1bb434c86bb20d9153e12083df0a9e3412815c41308fe3bfc35586a90d361adc836454f87be09042bd854f20530f7c6f6c34308fe3bfc7cd86a901ca1adc8354c3388fe02446f681470175153e5088ceb14191536619854d0a9e1474898846098671bd48548f131865407e0f181d5099940262c390451dfd401e1ce84ca9ff30c3c7fac1a701ba054a7f4c34913a93f7e2d086e70cae1a6467d4fc1a1fa10c278acebd1e2a213a7dcd04f16453ed62ea910a910b3b0c4424fa989563d6a7cfc1bb02c93e6e83c8efe9eff42b42194f739da63bfa7adc59909d13d660738d409eab3c3416f4f218caa0b6255dc485090e2aea784caed08260da486991289e0746443734eff882644a2779c0e71dfd387e02e81fe962301845888e1f07e23bca77fc1bb2216418c1b44ef387da009c04890670062007c07c8d6b0676091c7fe85b50aca3b9489f835b225a40546f94b1180c20fb4018801f01f20cec0a981a7033e39ec5884edf91d621b427e88e692672a4c54784fd12653aae4888a1b1d0b13f450f4e7b87e23ff270fc06104920cec1f982871c3e16043144e1f9bf20fb26fecf130d6937ee0dd90e89bf3007c0ff4df3863e04c26b5c33b048e024416183ed004e00c46b583f11bdb02ec77983530aca44fa6b5c32b02a6067c1bd40619ad601826f2ceff094135ae23b814b1dbe11b2030c0611ad51c0e38185a09b8b1c3c7c3451f895214d428f4db19d8e174c37b850d0b75367e2438f21109d366e073884e9b07039c0dd83bf877e213a6b5c47708da158c8324d698b12427a6afc69f0cbe442a6a7c5870b1e282a385c70b1f0d35367cd8ec29a970ed40fc84ce9a93156416d4d2396a62d242dc8b549a4315dc2bd8a009a37067c05d4d1383ce0b7a64cc31706151e6604d8798969b121c5044b4b81ce2ca621a90fd05bd1fc604d87f0964706ec0af4b1188a63b9409948279dca04c240ac45302652036155854a8f6b06ec25087ff02bd1cde07381bb1a451b3e06b80f88aeb067c0e2406187e611dc120809104aa0cec0a8832d065616d468385810abe15fc2ba83df002e01b403780f9062a0fbc3678737101a01c4037806b00c21ed441380e701362052413cb5316922d2c5a18b4d15fa06740228299081202f430047b580de01b45968b2116462ca407382e50e391b3e3d48c990f6a1e84253851d090e3d64367480d903220342c3852b20a12056037806d00d61bac38e8b1116160b9457f4737902a1cdc41380e7090e2d4a683c247029e02ea682c9fb13fe340e2bc8ceb8a5633aa67dc43119e7156c16d4ceb894e42a266eca190a56287a66ac31f176d329e0dd875e99331ea429587b48bdb101c2f64097851e025a64bc2351ea9323e0608f9e98f706648144bf985323ea25eac56f17a91d2e0668bf88087) (ReplayFast.packedGroup 6 0x21c444388ab159e2b5429788749157221c2be88a58a5a329a443c9a7135626b443dc52b10eb161c8c4487192d627ec690852f194d14e636491b085d73f5417587a908ee14e42c0912f0af621c445988750a5a1bdc41988aa90e321c41758539110e3f543d483df110a21ec51588d5131a2292515c57b0a5a16b437b86db0cbe1b348d88833113a234c8dd91c290f721ec439898d890e30dc4bfc70d10671aec419496d890e1762443c8711faa0bac3d48539110e15ec1ef88eb110614b437b86db0d3a1b348d888e90956132c1ce8efb11ad221e2c385a10dda1aec8c488870a5a20cc46a48878b0e168437686bb106621ea438c2eb0a723f543d48871112a14b42bd83df0db61b348d888a911251ea619e847702963074236856d0ae23be419884cf05520fdc1298183004a44b229cc47705d6160489785390f52039c44383df12da25fc23b8581225e0f7c0738885131a0b245158a7d1497357c4274a2b8af614b42d686f70db6197c34e86cd05ba213c8d881e7233a29ea4c6c57b1456288c29690a692ff15ec549852d0b5a1bdc36d865f0d3a1b3421891b10ab62a448dd82dc92db039c7ea84770b0244bc4ca89970af6263444284110b1e121c42789790d2e1a741648db0910f1ea429c80e71faa11dc0dd8fb512da25fc23b80e703763ed444383bf110a292a4bfc1bb110e0efc573496d8376039c4b681bb01ce0efc442897e92db0efc4db48878af614b42d686f70c4a1a740af91b508611ea67ea847705d61604897857b07be1ea44b389e50a5a1bdc36d869d0d9a46c44f18175073a47723d4cfd50a721ea40dd8887143e22147f4883f1411221e2bd852d0ebd1ea64bb81bb110a25941a4883f12d914e68d182eb1faa1ea44438539115312ac1f784ca910f14b48c947a98b3e25a42298ff112da121c1f7873b9d660f5c756453993e613ec50d451b8af63462175c7a90a3611dc7ea82eb0a721cec8d690a88e7711dc8d684770a7214ac2bd8887214607cc39d857f225e1b6c36188a918751cee2bd809107be1cec45a91afa25e158c899846d0a664782851c883236e21d2443c897236e221a29cd1ad115e46dc47242eb8f52146c2bd84771faa0bac85190a9067a052c7fe846d15ce27242b8858f090e14bc29c50a9912a22040f9852f238e0e8c46050a395ee428c47142eb8f52146c23b8fd507be0bac8d7884290b33e1c5054843908621640f9852b0af616b436d865f0d86470c61d83a311862264442c59b239d216643b850510b1210e444850510b50bae2bd82eb067a052c7fe846d15c227142b8858f090e14b429cc331068a1762175c57b11222394397887d0a5a16b436d86f50cf2197c2eb86cd1d8e46c447085990b4e0c6c45082c90b220d24891905d05d60b6c1b18f870a7214dc06587108f53146c7ea87a9108611dc854888523c545b68b68ec2a3c722042979192a153238c2c3833d029616842368adf0dca15c42438ec706620d1479b48438f52146c7ea90a9108546be60e82411a0542a62959192908711dc4218885829630742368571067a0cc41548253004a44b40c080e51fbd210e2bd876f10f91ea628d84770f5246b444a47a98a3611dc1ef87a91086129c295857b0da242a43748241183a2212421d1ad11211ea63d4857b094e14ac85482410a02307444447a9859e22443d4833d0296307419882a906b6436228dcfd50a36210c8d191aea3a707cc29780e705be47362bd8eeca35f039c2bd8477235e47348dc89c9236e26528e6caf7236e2a2a8d7c0e70af641348d791b983e614bc65051af81ce23f40f782df0cba1a7442789b4a09b270c0dd895b03d63e8c83182de99f71cc45ee48439faa146c073857b235e210c67d852b0da23c3434d91b301ce442c826897a99f7210c073857b08ee46e42968cfb0da146e64c191b911e706ec7da484381ce15ec1ef88430a5633ac36882411e1a416c47991b311e214144c448f38af614ac368869b1e1a0b3c07391cd05be0b6c0f7855b11e60e8c21950af934641361d184349087039c2bd8477012242bc8dc852d0da216b4786862523a60ce48d4834f1ffa04f40a7884302be3c2c82651d3925e07ac16f50af859e0f7c85791cd8af614b42d686250da23c3407382df05b61564854824104b6095c82f8ee1027a0d1419b50af81ce42bc67dcf0d0d3633ea857c1bb0d7242bc4d851af9faa468c28dc57b0a3625d450b852f0da21a6c4f983a31df62822606c1b506d1146e8e691af0a3614ac2bd847701220f7c8e98ceb22661b4412085330d36477c19c8ffd181a1ee48f0c14f1e16152a8efc9d90746477677d89dca3b7475c2bf912f2335474e295857b21071b4437485011d86272a28dc3df235e15ec23b80910f5225c44e989e10a5a164419c912f0ac61594236814f0d7a1b6c78587070d9a152c299851b210616f28d7d1d3235d47662b88336a3af14d450e51af86be15ec4b889d3069214b48d751cd88ee0f7c8e691d70af633ac120905b13b2141448151d793c2416c1a7912f0e62157c8eac31717b947368e691d38a5647462bd8ca6a39b15ec1ef89710a5a1b6c36691b1142a16748e68a19239f0c6c2d351cd8b3e15ec50c89710edf161c3b751cb8a66145a8e4c50311e9471e2bd86f70da21a7436084c70aae10ba8e2c1f323870b2416c4c1d88f20cf460e51378732)))) (q (q (ReplayFast.packedGroup 6 0x22942cc8f5b09de151411048a58afe3b5c2be83df116614b437a86c7236229c445288c8934b29cc13f454d867239ea22fc06104fe09b44fd85791dee0f7c1f6839b08be45cc7ad445f80c227ec4fe857907be46421f8c57f059e166c2b9427f84da273422f806104da0f7c5fd857d04fe2b2c568852b152d09fe136827f004e02442a683ed006600c457483f1134a15948974ae9867202e41a882ab065e0ccc2b29170958315ac277454d84da09fc19c8061004e3bdc04883df07e20fb48978033073615942af89a506a20cbc19882410e6204f42798ae9158214b42a649a5867202ec1298353065d09fe4d28d6b04fd269616189a497f7018450089fb0a0227a2574c9a709ea26a2560cac509ea2b1a22fc26d08be27362c083f113170fb483286de88bf018422f826d131614ac2be83df139a2b2c54bc6f70d5e3af45614a2b859e0cda4e6c3df139a14ac2be86f70d5e3af42808a9493b70d2480149cd8a022a5a4c5c26d00c2117c5628ad110ea14b44d3904507f125561598c0c88bf09b428b806104da27e42428a010b0e34841ef89fb0a56176467589cd0dee0d1412082cf0d5e117c19b48f18a5e1af246ecae71d7a2bc2421c1f303de23c2105c0670415018613680610a2f276c43c406184da210c4aa857f0a2e0f7c0308ed70af6237444088e31dfe14bc7694955908609b4030887907be255477f84850f6125562bd89bd15d62bc4465c52f1a39018619d826d004e0244515898b00c20fe48328565066a051c83348439196145c1368ac110f215fc2cf83df1dae210c2bd88d912aa21f2560c8cb14e715fc8328a2b88fe0fe24fbc05d0771232e13688cb10f2232c4edd04f07f125ae16486dd20e1232e465826d07be27dc4ed857b201225ac2958f72885b10b476849db87be28ac4ed896a945721ec3b789b893ef27dc175857b1ee527de175857b1a3a284a465c8cb0586262a4d2d127048e30ca4c5c3f900c2449a465c8cb13160cec2bd826d07be0fe403080a1224e0a1415981e7134a14ac7b989db92ae141455749a5951a2bb47848eff036a1aac8218f0d17f5262e2c3833b07f20184050828503ce41aa465c26d07be0fe44658ded1425232e19d826d07be0fe4050902b141a140c485451784da262c43c898b0a2e09b446589a49377413454548cb81ce0f7c465857b23723e6c4de49a58af60f7c5088a1712ea104c29786f51e263e4422d498b82aa0fe2465cf9b15d521c609e83328a2f05541fc826d10f2232c0aa83f910e209b4073857b07be145c29591330da214cc29a8f0d0d3646cc77b83df215e0fb41cd8f5b1f3626ea28bc57b1dee0f7c4b583ed0736262c29686d10dea3c3436391b1134a14cc6a48516934b3d6c7cd8ae8931726e478a89b092d715ec4e28aed12ab14b47b948cba34621c2455c2cf066a25540a948a98a5a2642438c15504da3bdc45583f910e222a41af857b07be44cc29983f1225e476c445c55f0ac213a2438c57b07be222c36886f50d363c4c43c887123a2477a455c15504da0f7c465833907f2222c45484a70af633ac36886f504823c4c2808587115627b48368334919722a4295850123a22762455c57b058e1b4c20989ec915305542bd826d07be0fe444586f51e2621e4438ca0d082621c422d488b85d621e636f83ec90e3123450247f1889233123d4c57d223d1dee0f589448ebf43fc21a470b90661bda365c4870b7514e616485950ba50bae295852d12e109b67ea82eb04da14e43d488b707de05d446484ff10c514e613682eb08ee3f541ef85390e1646b443c88cb118e14b40f988b707be129c4628ff1090e1d7c3658f0d0d821a8c16c8c3b07ae46023afd1b10a2e232429985990a9613b427485a70542077c18d82208e170bac1368477235a231c4668501116d14e64ff888b13f60cf40a58c1d08da27dc1208571207a0cc436683450e1509b617584770ebe16048978fd5231a0f7c438826d13b629cc4c5857d0a5a1b6c36691b1115229c2136c5390ef609b40dd84a111561afa136c3df0a721dec04883e50fe2357c0f3852d0afa16b436d865f04da1b3416c82b30ab2472c2a5477b81220f943bd8d5f03ce06ec1f784a109961adc2b386570b4e470c18d897c8a7325ac4ff852d03760f7c1f784a102ea1adc29c89fc90e311dc3af8581225e0bac7ea89a514ea29cc438898a934b1d7c1758fd51a0a15f44d28a2b15aa14b40dd85ad0cf23e8c4a54a2b9faa26942c38a2b0376168437686bb0936121c5604a2b812211dc8c687f107ca0f7c6af81e707de132c255852d0afa16b436d826d0d9a0ad48d8894684db19e4325865f06d228ac1364d5f89a213341da90849a330d1479a49a5935a161c0dd85a10dda1aec24d8487134934161758fd512d627fc50088718a5a1e762c3911c8ebf0bac23b8fd507be1e742bf912f10e2276c5398a6f131615f429781f30b5a44cc325865f0a66152c159826d0ebe28ae0ae82de90e3229443848b3934e46444d448a58afa22944d58acf0a5e06ec2d688ab8cf23e8c4a448a58afa22944d3852b194d21c64b589ff13f614b42bc8ca68f3b3f5417588710f3a22ac83c857d08ee02441ef876f15a220648d78a748edf15f43b748ab934e47244d6479d87be3f54175847710e202443ce89db067244bc68285630aca0904236832f029e221e1a880ba90e3) (q (ReplayFast.packedGroup 6 0x39ea787cdfb065d079601281e5049a02ea784ceeb09d93b7e046802b05d51ec67d384830f613b4e243848514053aae0d181809cf70cc4199808f1bf538de046808f066537ee16a82d7006937b62be8f1a9b630fb42004d49853e094a689c4510b570c742d54d0589061ec475e44a9895214d485a90dc90e309044384cfb827a0cc2606d1650b792bce1a791d495d307ac16c49bb81ca344a4c5ceeb09dd191e05c81b11e1d155e2c08ed68a3b1bd478986db0d9a12148409129027a155c2a9851d0bb209045744461827a1182134c33d0c8e19cc1b18369068a06d419781870482024c13448fd81ce2c8a473c4791f6e0612135c57d0da21b6c786864905ba09ac049910891bb03940da818091ab07ac8e148818b16462243cc6bd105f19c41b446c1a0b60d3c67d425d84ba0b7a2acc6a30d5515362c49188898f12142ec43f987f2009c030858307be11ec6a484c70a9a284450b90cf0ab241944ba45598a5e1bd47898ebd141115362a684c7004e01841fc8d49181a15f41ef86c11392156457b46c1a3320f7c43a86c10a5e26544de88811bf626d2360d0df15d5156629786f51e262372263c06107f211ec2c1898a87f30fe40308475105e009c2c1919910f2419426389e5112a25d450b81bb0a5e15e48c28a08898f0fe40308475105e009c2c1906510f2131c471888103e611444608ff30876239c46a81fd078238da263d19908ea107c236858320ca04f426385590a5e2bcc4ca8b230c3e3d5447e455995e626ea263c57d0da23c343608d0508ea107c5458af3132a07cc16e8559098e11448444d058afa1bdc3118b2315e70394228907c926715f484a48018a5e2a5a3dac8e30a5e22021fcc06108ea107c2368027233220bc84f83ef0882039409e880102ea0fe44f287b511290fe61fc87b515262a2c2808a6a87f3238c44083f911d52006030841f08ea0fbc22080e5004e4664417846d100202440a780bb228e0f948c685831a0a03d40938111006a41946d88eab15e615f44994db184360d64185493392663b7c0dd8ca71f6a14bc4c24af395ee2bcc27d8ab29a0b107c23a84411002463407a80350962132a013c02700c234146a44d6b890a43926a4c47b07da0e6486d4d0580c2009c1f78d049a0f0d247c346598b36114432c4d0588ea107c8684cdd8a8a13b44c9c2a10a9521e623a841f0762434212dc9bf238a2952013c06108f6160c83280271326096c4bb852d14260f7c43c90cf0dea3c4c75e8a0a932701842c18ed7132530ce52a8349150d2fee2428c36952f07cc45249cd8b3a12dc2b9499380c2009c12d89cd152e15f429586d11e1a1af435b899307de11ec22080e51e8e442c52a49938afa14ac4c94a7383e607bc47f4993859e466437a8f130b060f7c1f690bf1326329c46f8ebd11ad2736030909f0afa009c12d83df10f22bb44e2852d0dea3c4c75e8ae091571cc419748a98b063b5a43dc56d0ad22fea013c061213e009a3b7c2cf1156035c19a402780c2096c606802685d70cd419882a904a5009e013825b10f20bac43d83df10f21dbc2bb908290f70f7c0309199004e096c43c82eb0ede15dc89986f70d76160c1f68399230e13d48cd874511251dbe2bb86f51e26283475e8a04804f01848cc802687f3161c0f98f02804f21ec01340ef8a02249a013c061213e096c4548a73067a018423d802707be273461983b307ee03bc16a876f0b0e26e481f83f894e7018423d858320ca21e45394c0d981a30ce54b847b01e61102606c38d07d92fee10e84f281df0cf489c80ee915321ec4544ae9868a0cca54bc42107d922a612d80610b0611ec83288a8948315bc19748a987be21e43ce852d115226e40dd90e91361096e030858308ea44bc12d4993a37e2a4212dc99304b6018420f847508da04f48c6882f01220f7c1f283b1088205d40728a970f72279c44b8a1d148225dc2968b23237a188254bc061083e11d423683e51326096c8c68091152e200c5204a978afa0ec40ba882f07be2ba454b8883238223a2574c3b10afa05d44cb91c115212a5e23a83b1083e11042be80e508da04f459181bb0c4a1afc2d6849b0a5a121c4db499393261e72520c14f0676341c886499384b601841d881750a5a29042a6898909f6264a520c52d00c2107c23a882f08da096c1d881750882039409e854d148221fc27d88769483161c7dc49a59fe213b212dc061105e153420f847508da269412d8a41152e230c282886e952f14ac2be8a970dee1aec24c848714fd2a5e295857d194d2906030882f0a9a107c23a846d134a096c4e2852d151a20bc472857d03764614570425b827a0f7c4bb88971432279c66e90cf0da21bdc8bf81bb0d82188c0af816101ca096c220839d187526962a689a5148201844178a7390ea21f6295852d10f92906520879d115314ac4544a418376161c6f249a580c220bc4d288910a0222224d2c54d05d626944ffc9d90a0227824d2c577194d22ce1678359065d153684f80608a2f031c15d426d8376448a030c26d0a2e01821fcc4850d561c24840839b9e6e09fe09e908c80c3018413f89ff04da2b3c459857f1dae0fe44d581f30a5e15f41f6839907360fc42a648b380c209fc83c48a58afa42da2a6d0b71481117e1a48ee084ff09b44d2887904fe153422f89a504fe01841368ef707da00cc1cc839b07e2) (ReplayFast.packedGroup 6 0xb8e37386e50d523b1c1cd845c84b7161c38140e98a5610b40f2406180c2466403081e504b6123c17180e908b3416c3988af30abe3b5a216c5791a390b8e76982e320b61cc4579859d09ea283a171ca11094e25bc2978587067a274421690b905c6429c1a2832f0e623b5c5d182e516d110b64e889f9140610442bc833d0b810e86842856322b509a67c3908b0e11096e12d908480c307941d0858700c2078c22c83a103e614bc03081e308fa07942c3842d0b423c0c37286ed0dd214040728ec70d7609a455084871f0e0d8424f442d8a022992030c1e50b0e0e84030842d08b326f42959188885b14bc5ee406183ca161c19e814b08f20cc41a2806110ea14ac4ca84c11d82237478140618a5e11e40a585870af217642408060874b446c37243a1874207942bc83a5119625ba1d2c33d02960cc41ac835b067a052c175802521b20cc21d0c3a103ca0e940f180e9885a26f429580e8885b14042ac8a30874b07942bc826b1eaa26f44d7852b15910e860f285790742078c4b789d10a5e3e5a1d0c1e504d63d544b7426b867a052c23c87891e360182074c0e923110796454802683c7107c84240e98b12162c5224027a15e009c793855715a215ec57b89c50a5a0cf435e870701d22bb428e85510a26116457040e9867a052c19883451f0e2b82013cf2720a226ac2bc802701d225dc4e484a7215e3c9c4e4833d03c626fc209848503ca04f46e086ab0d5a1abc366870d0952271c1338987069e0c5c2ce88aa84cf0b242c886d283cb46a41988987068a0b242c890f91e59078e793833d029646a44c39085136e103c24385c081d342bc01389ab1e4e41442bc833d03c603a457884850d7a1bd43838f131b8204f48d4833114be0d1479640e99e4e41440aa84a701d2416c120873103ca46a409e905b0482284c6e086ad0d9a14648eb859d15e503a62538f2720a215e419e815501d207cc2d686f50db6197c78986c303ca09042a98a550592164421682dc83cb07cc2bc86db0d8630ec1d283a10dea1b1c78985ad0cbe192c2538ceb0a32300c1338537018202642f3860f0cf60f842428dc1093a3fbc16f40e99e4e0cf40aa89d71426079409e80e883cb121419883451e5a1c1c34c908313e9078e19e814b066a1cc41758ef91dbe052c19e833503c60cc41a981e484b7158c76b40279e4e41442bc833d004e096c4e489bf094e147422c89b684b7009c79389ab20a215e42d6865f0a120b1c167896b04b615e437a8f131b8204f4209833d094e3b4423f851d0aa2164428a826b13ad142679390510af226ac37a8f130b5a197c35e8707004e0cf42848a1f15e247142428dc114be04f47db4509867a3c9c4d59051004e15e437a86c70d7a1c1c25486db0d863c4c2d6864b02aa216409e8dc114262a1c0f98c3b07460e942848241065e0d14362cf8715b514260f988711806099c28480c1013217a436248599e4e009c8288579067a0cd412086bd0e0e0cc41a28f8708fe2b6c24285d90aaa09ac42c40279e4e41442bc833d0296191c1988027068a1af43838f87136d191e2b89084804f3c9c2bc90510b5a192c0a5833d066a09040138a1f152621c44b14027867a3b7c0a58331066a0bac0f187311df2009c1ad81e4804f0cf476f847902961e24323802708dd4146297852b139126ae2bc8f270aae26ac4d69051140207cc54b8a4320b6090439885ad03fa252c3258ed704ce08cc5c650af8aca3b5a443c353110d41467938ad5094e26ac2bc833d20a22b2c28e8459158541467938a0114ea2b542538819135a0cf40a5905114860b3c198833506b64332828c1f30af247141648591212619542e98481081e421a2a6c5770a5a3e5c4e9854d148d3e4615a895c9eab14bc2bc8f9103e63d527c8cf9713a125ae50f91c514bd096e297857914263bb412d47b78cf6179a2acc52f110103f62c5896a81d315e45058a130f761edc50f89d70822120c7d384a70b2e3e442ac86ab07420e9407e869b0da603a442749ab8a5e14ac4d54bdd8af24142219d0fd08651c0638082dc8ab3156422e48ab859e22ac5ee47638b1e106424682ef0b7d027604e87628b831af438385911e5a3b441a285c0a15311f48974825904a16fa853cf871e5a2912438c1f3056a099a22cc6f51e261af4383858f1f0e3e9c4388458a14716648e74871868a04f42e0c2c70661154e242832f066a0d1409e85d90aa611722a8c4850af61af42e087070aa1170624286bd0dea1c1c78986c70b82370428c834510e11ebe3d7849a84d707cc1354fe5890a3f92849cc371e3b3c748e1508d81e6114421f406180c211ba844d12b157942160a5833d210e3c6c24a508387460f8a2acc559089d411689b83ec9f2341147c8507d83d6256a83cd1c303d624ea838c39707a941b61578616a0d7132c02e81fa9d973b2c2d050478b12411a827cf1308b941368498efaa08b1aac34d83e28f130cd43c48330a07f1634552502b805e00cc2145003856a459a2fac1d309dd0b3635e87070b7503a616685f501d13fa615782209fab0b246f64fb793920b3c19883450b7e155416c81eb12c53e6e0ea8d489e033c042d04f91882611727b9c581095642f27aac5ad0cbe0b642aa90509b83104c6e04f479e8e13ec27e89369e8f2a6c28389469e6f0b242c582e89e6b0ad41b14f1b8162191a78ac08d0042))) (q (q (ReplayFast.packedGroup 6 0x54c6e38f5f0c163d4c12d8f03045a20f209fc58f00de399c0368da700e23acc22383a5016a008c07981531b8e064c0688f5f0c0a184409f434d8b1e1c8c03787b90f4a106473383a50f22465405a802302aa054c8d4834c859702d424a807100de01b420f8f1d0e46153c2c782cb0f723acc7338da7088e0e943c890610e323e5c1a6cee922761e4a165c84d1006163c20f847508da04f4072807100de01b47598e671b4e111c1d2871d1f72444412d82cb053206647f6866906991c76037841f00da418438e82cf209e0c522a7c723083e213441487270b0e107c3d0847508da04f4072806f00da465c3ef81bb16463ed482a861b0f920b1c763854f0629415616d87270cba188c591484d909a379678e88038e46200a426c84d1bca415424387de9bcb379440e90549bcb41546f281bb0902121c2b48727a10e1c9a6f2c5851bc90dbe1b787dea10b0cf4198507d87be148a830c47d20c141ae037806d1cce0b946d3504f868a096a7cbc34f209d21367cb884d20ab1614780504f80de01b464c4ca980e201ac64e84df19514026073910a8fe7026c3f94fef882211327f2c53307790e9612d82e5074a208a7aac06d05ca3652426cf551fca02d424a8f1b08a601c4037806d1cce369c75991690b0a16fc2dd82e509be1f542ce884c9fcb3e5c3914fb788f23ff27cbc81d0abe3e2623b912e903b121c242881c9e3b026c78e4f5590061c8c243855f090a207423a912e9e3b121c3f94f1b890e20a278ac2c30a953b7e3738ed38d323bea768c33b20a92fae5f584ce9d9741641258a409d83139437445198142146275dc47d211909f619d827c808703040214eb98afa433a0b6c57d02d9173e03285ce905f06344de4263809e3cc212ec25d04c30984131882e84bb1af436886711e1a09741b448f18af223c2757c57b21593ab625a8eea9d4706ec24d4e9b890a3cb2649c08b01221002637c08d012211c2473cc6f11ce324a74bceb307b63292716c2f70ae538a619e808d011e02c4059900f1e29389e25783af0995025e06080969b3329a429a8a6a9afb15bc2b3830e9aeb18442ee4d698b0e0e82690c4e30ae534762ce84ee99f712c40fb84cc99d7036c0c24c9b806a052473d4c75875e10842204c6b8a82149261dc08d011e0cd2579caf31d350e36048838c97f706c41984bdd9d723aec2dc8ea2974702cc1624af39d5a16e47574aeb8082325a56fc49508dd299614f82a50a491f9e25684cd0fce291602e84ca942302e416241d78ade075c83549c3805e36621c6c38d006926f6065810093730b0c14349b5890a121c56d4957856a255a2eac5d505b126be2be8d208743163c1d049ab861a047418a4995855a088a4b7c0b9092925ae2c890aa929b1ab4324826491cf0f5c64d48dd9d023a542dc8e969197470c7b890aa915716741698572910300ec03b4875870e1354438c5150bd915462a88c4922ae382a42cc1eb056a09923f3c4ad0a523ecc26642d385a20b4a323c10702651546323855085a70b4c01a47839c8611246be47038e06391c11e8c5e8e0708cc11a8c748dd30abc11146c78b0e3b2a361c0b90a8d0ef62c383bc8c973944714822d18fd191e11b822b18a517c627d89048b83042409945598ae20c322a9c487090a25322a8ce3f22ae31aa2a6c0690be114de332870881b3036406d8572889f113c71f823518d5146623f84008a233c7482e445984123bf2227c233047a314a216c41303c50e862c68ae48737385471685151c4d0bbe6248d751c16386c71086d91b9d0bae208894c85c70a8c1ae426b86920d8a0f1d04f0de903de2c780e90b7501862c7848d08320bbc2dd40279152155c7938061004e2bdc2c38acf067a2b7c208848701ee0b3c0f1839b15d5078e07b82cf004e01842ab8acf15be10447938af7067a052c23c8331068a20fc46e8d6881ef155c7938061004e2bdc4e18a59142e41f48b6402781ee009c2b28ed8804f009c2c190a901ed009e07b845903c6155c03080270aee09ac030855703c6009c6b58577067a0bac1718587067a27ec502841107350bae527888114190b8e4408519148d078e1d080f7804e01842ab81e30c8e0b3c2b882e308fa154429687830f0e03dc07981e51bf50b8e2bb879d04d7153429689a7130626c44dc84112012144407e41e3804e01842ab833d04d6078c171852d136226e47f2858708590b8e3ce802684d7009c0308557067a09ac3ce852d134e26c44dc84110b0e3f941cd426b8aae018419e814b08f20cc41a2826b0a5a269c4d8876b11ba20fa135c33d02960bac012826b06620d6c1ac8345210a103c2ab8061004e15dc37b90890d3a10c407288e684d709ac0f1802700c2155c19e844f0a5a260c4d889b9090e10641718ec2889f15dc35e85370e0e2b5c53c8bfb148d09ae2ab8061004e0cf4135879d0a5a269c4c189b1137210442278ec28aa30b3c2a685371102291a2a6c54d12e114de2bb8ac8804f009c8cc80611e4e155c4e28a190afa14b45468537059e296c2c883490c8e131c576453780c23c9c2ab89c5143215f42968027067a078c57684850a322b82030d0af00c1147625a87e68a33106437b91310d5e0d1467d845c893f052c198444f891a0b8a0f2c3ab088103a67c4844e80c301840f280e9090a161c19e849f0a1315e4465449f936a10b620c839b8b42) (ReplayFast.packedGroup 6 0xa41e6868707c21a3c7bb8631078e0f5c08682e1060a086462b4687870e100c26980b10052023408686930c6e1a241e383d71852115c64a43cd8c5e050c26986910286134c31780b1005202341e686871ea61a4c08643cd870e100c26980b100520f3408682f5090e3202349c2e1060a086460f845718bd1a461c38403016200b4014801907c21a3c318810d07720b8418290f704323174228883a8c87134c3178091011600b400c808d18022f3c60c8c1508ae10240cb838707c21a3c3488f771ec20f1c89e83d717d2305c60884390771050e31780690122022c040808f011a31dc8519033181e382c6ae86f118022f3c6048c19182a115c204838707c20a5422b86930d221a543218f610bf6318c0a18095001e30fa378d0a3222e40cc607819909a601a4048808b0102023c04686f119462f946168c6908060a5441086811eee18447bc9017017e056c620811f17f920860488ca3070e100c0168019078e0f5c74b8c9508a20ee2378c4d3012200b400c840908921bc45e883cd070632441dc90f710412f460468091185603443428eef041d1bc6269808b011a1bc4340861118ca308c5e880d118c53196047808d184203446324c2389a61bc47bb8409033201a4040808d052a37dc7bc80c11846309e88a8278981f134c048808d190e309c7058c0f1bee322a705c0b1092937de1c3840308ae45dc3784c7798ee02340478a2a98ef31dc6f2831e98ef023c0468a2b0fb231dc6f287ee98ef0d2463b4de5811e023464e4641811e02343204c9d86720cca632c08f011a30846048c690de23f5c631462f9bee18bc64e44978162125a5efc0b30162023c04682f30f8918be2cc85a70636134c059802b0442316400c8de5011e31941178bdf0c5e1b525efc08f18ca022c8608bde9bef382c6fb84f909ee1d5a6fbc0b3003200ac6fb8766993b02c424a8c9d090e20b264fcc9f09ae3162705c76d016600640158df7844631641178de583fe31325f5c47b07622faa6e3c33b04e60a8c19a81a9017536b604780912015361e25881f7214932a62c08ca89aeb039c42e4d1b88d23b8a10ac1c9045a0852668c05d200a0ee2654c27b03f931ae0ae85a2982717a461e4b11962228125fdc57f0b062a7c4fa80e711852f661fc846a971316042c18fe29623039c4684965920a039c43048cb8a8a152a429c68d07c1213623d8ffc907b19a45ec854a906f160c1a18f2888cb0e6423283ec9053036401a481d85fe088240cc1ab17f51c66031806500d2304a15cc0330056009400e833d1e1d08de38c82370571201e2c184750b69200e242917c81d310442c78f87090e03a23fecefb0fe7104478847a5896631aa3d0c7f30f421e923fbc541205d1fce0ae87a48fd70a6410b45598ad2156237ec4d905321bf23efc7df047208bc71f47df9c3608cc70547d588f6110a3e4d16322451f062bd86bc8f733bac00f8ee48f4b33640ab8cd08f43056c6d6479992ba244c0f988fe8f2707ac0f68a188f231e444e981eb13051e460f781ed12c91d7688980ba8e3300f438c4755807a01da393c22704460bec79e472381a2040238ec0d1028119461a081828573194415c4719846e01d22e4c23509b201e2153c03900ed00360ed82a70441002e00583c7001a004c10142ed80ca019c176441b9ed2172420d89bc8db30fa46b04669855e089a07ec57d01f917b67b891c28b9b08740fd454fa1f216fa1bec1c106ae0df2279c3390666346c1bd44db867e3efa245cedf20e51226039844e86df1644465434d88ae36ea165c19f1fb9081e1c384d50bd901261c280490b99073e01d80cd02ae030c0a08d7500ed059e2018387078904fe066818b028103ce61e90370dc5026e2568524802f1e644268de50fe6005c04d8487077a14cc09f401782ce005c6f287f301e602d424a8127025a121c7f2809b00de01b40358487077a081c6c38ddf18be073c698420780e201b426f8ca91bfe36846a881cf81861b8c01d8b8882cf21346f287f310461b94763809b0b1215dc05a849500e201b416484871f0e0ef4299813f02ce0b9426f8da082cf01c4037806d1cbe361c26d84470ba504fe038806f0eaa1ff427984ab0a061fda079c8230dca3b1c05a849501e6208c3728ec7013601bc0368f87068a0c2c3e040f380de121c09f8f86816f12cc82c4017802e02d424a807100de01b46f285770b0e41cc3728ec70fe6121c7c38eb31cce369c6ab906b0532111c26c80cb033203fc0e79000802f039405a849500de01b40118017004a03cc07c8155016e121c75b87231cce369c74a811f01363814061816720d60a6436c90211cfe38e40fd825504f61bac6864167890e096c3b58818816f008c00b80f301f2039405a8495109a1e84403834d0596122c2448fdf1e363cec05b80b500e201bc03581670636047c04d87c906ba0dbc3ae8df71d3a39646448207074b030c2a6416788f202dc05a806f00da01ac09c816708da15c4188835d06de3a021a6c81d05971c8c7ef882881e703cc3f9413f9eaa394a079c2cb103a1c8c58880b5092a0d3409f8837016a125474a84190b1e1c8c07280f3074a1f54164910b0caa3b1c78985d30b763af425185130a660f7c2918852874b1c8c05a8495023e0c5c3f58e04827f0d3475b858f01ca02d4038806f00da008c7598e671b4e111c1d2813f02aa)) (q (ReplayFast.packedGroup 6 0xb0c3a78057045215842af85650b6215242748601177e0f6c5e18b13025e182408d868f0621180602b8f430afe160c22986008daf16042d88583050a1cfc4fb468fa1ea43b41424601978e0f6c58d42298afe0c7c5d98bb107b63d0c58740578e9e15842af857f057e0b0c2a48057063e2ec45c483d1003a08a202bc7b90e9e16042b0857f0a921804139827b00ae14945d48b9316262f147f8823b178214544ad850112c518063dc874f0c020f3c589460185c21d3c1e78ff1165e2f0430082bf00421b843a7901503521b5c34783cf1ebe2de2300c2bf0a921d3c12a8601079e2f12300c039017a018c01086e10312101c300829d079e2eea3a7c3dd0e9d1d4e20686f88e9f15fc16183d70e9e0c7c5d987b9161d1d3e1eb85610abe15942d8874f162e2f1c2a4812f1eda182408d84e9062243d4142474f8afe160c3dc845316351cfe019801f1fb11b5e3358b668d1f15fc2c182550dae1a3c02b845317851b5e30285e90dad1a3e3358b36878b2ce42dc8b2c80af015c5c4401180220f1233acef503520cba138c57f04e23c62318cdd722b9124e0eb81fc84eb104c83b845a84e3221413885410a6609d424091690b7616342c8892086e3124c33a80ba84e31a3c2d382710a9509d634785a704ea0dc42a58541063620f213ac68f0b4a169c097827506e31524138c371091e0fa424a852704e2284213ac44b091e12540d583e90db215b429482750fce07f2317cbf10c5e08cc5f7444b8e7e112c31847439206210c497473f847208ec1178c508e6b1064226469194ca150c2a5468f8ad2123c24a81ab0db117b62c7903e840303447e940218056006405980210b3e1cd46d6873f0bda1a4412a82c50d1e1db4111820103f60c7c3ef468f8d221cd412a801900561a3a348c5ed0d2202cc058821906ba1902348c019005607ec34845ed99b61cd400c802b0bda122239fc02109fa13ec3ab473580421cd428185010ead1cd601087670a0e1fea38ac0e71bd91bc623d83b119251a4e2c38f408d2300843a1850309fa1e1c8ce878a8d1f07ec8ce46878f9230da33ac0b10122023456f463999260e748ac462f846a08f46944021805a3bac0104489867230ea114c22109d5050e2b5856f09d100860a18229110a122405980b10c5e18e43a9874f0c861c54010835d0692022c047808d066e334c2b5812d0b490086072874f0ea6008405880b30eba1d2416482db0caa3b1c330905d1dfa14cc26b84ed0ed9190e01680191c5118e601080b101661d74244801900560d7432082c503f6112a317c0b101661224047808d06ba169c2b58336891302c40598319011e02346f287c50ad61a1a225c235047a08ec704422982861dcc11d823d046a02cc00c808f0056023431782291456086416281fb1c120bcc70d422982861dcc11a823b0c5e02cc05880210eba0c7c24482c5089608a4320462f8f7a02348d48de50fb20d1416485911f59125e20c845c86d706ec43c423f817a3eaa100c08f011a28ac333854a8287080444281428433023c04682cf1de9050e3b9814310a213fc402414382860064015919d03f6050c8ce81e7040212ac68e821905660814047808d19b6428c3b987ef047e18e433a8363068a28aa10cd19d043236ca100c201184e08040a1849701660064047802b011a0b146f2836b066a17b60fd856f0999125e7c2844b092e022c04685a50b4e049c096817d17da190a225c08b011e1f6442887730f7a165410482c90c820cec1a2828505d2079c2f642019f0a080210cc08b011e18ba100c44b040202cc058808f011a0d743e282190ad61a1c428444b840202cc0158221045302cc058808f011a112c3e2420182863e1434882291b5a02cc34782008453050c6d688570fb202cc047802b011a21441148693066e19043de856f0f1e133429681e7216d1a4e58a84d916111a460a18dad01661a442a3854a843302cc0a18dad0a8e00ac1148219193d1a4605986908433136410c469189561664277868f97c24672321c7150e6a13fc392462f86760a0a225c56b17a50806276808f011a0cdc5ea8ac082873e1422581430c5e02cc00c808f005602341678ef50402190c26c868f0f0e1eb41118c448d1f18bc26c8019005608040a184f9016600ac11187490e8607cc6224643803200ac047808d059e3bd4100905b016621043d9878b03e6088c3b682c50c63311c622444b828618bc05980b1092e086426c884110a21f4c2258631109614ac321835d0d0f0c742d346438f66190454b878a8c6302440478526889702cc058808f011a112a10cc0b30162023c04682190897151c1e6856f08950866059802b0452024462d808f0432318426a85271095125e2b580b30162023c046844b8f8a0cda1e6c091011e14a210ccc4f0a2a31820a1c0b30162023c0468143043215ac2ce87c4843308640a183450c5e02cc058808f011a0f342b787c5239e20b4225844922d50f360a180b3005613bc40e84ef02862f7c2d383cd092e20ec2428c80879b050c1a28091011a43dc7058473223215a42b6857109de2f7c2d3882d10361cfc59887bc843302c424a81430122023c04682191842319c6048c6908ae0f3210cc643028602c40148219021a024417a8c7c879b02c4014810d012202342ce82f5060a34742b684730b4e20ea10cc62f070e100c0a184d30162) (ReplayFast.packedGroup 6 0x1594161804900ae0c44055c6090c01015e2b2827b04e6022c011855f0afe0afc161831f062a015c37081a90c122bfc5868b01045e0c4a02bc609160d01262a4805703d1008e05580c302d20b0c2bf831f021e0bd417982e1020a09cc024803d0046095402b87550bb617743018f5d0c5605ac10a822d09a607247a881f509b2130c5d583d1175105ae2c18b5b0dc63d7c5a18b7102d608a2055c169058615fc18f810f05e602ac170810504e6012401e8b8116fe08b47a88f5d0bb608fa087c0ab058615fc0b4831f05c2012401e810f023a049c0b98b85167e2d5c0cc80cb01fe3bbc2f080570eb905ce0b98169021e04740cb8b61018601240e58255037d065e061804902e6072c0b4810f024e09540cb8b49037f0a5402b87550bb618ec121419781860124161857f02d20c7c170803d0ece1b8a0b9c2c30afe05a418f810f023a049c05582e1020a09cc024803d16ba2d145c087730dc5043e05582c30afe05a418f82e1020a09cc024803d00e6008c2c181bf021e04cc114816b02e608ec0cb4173820a01cc2bf82c302d202ac0248273063e06fc08781330b06008c114816b05c209540e5817301860dd20b9cb8516ae05cc5b64375820a01cc2bf82c302d202ac0248273063e06fc08781330b06008c114816b05c200f41ba8b6116ee08ec7e243758092072c08280730afe0b0c0b480ab0266160c011822902d60c7c170825516ce2dec0b9c1731ebd043e170810f05f22cfc5a28b491686030c14a9020837f02ac161857f02d20c7c03980e50266170403680c8815705a4096811f01562d420b9c6050c7a30fa055c1690afe0b0c08a812d063e0b840828273009209545d68b670396032c05580ff0c0a18f40508375034630fc5de41698b06008c08283c502e609cc02482bf058609545d381cb168e170c0aa8169037e2dd4066900f175e30fc30a90128b87160c0118105078a05cc5a380d580ae03520b9c17304510f16024823b1706030c024810504e62e9c0e5803d04aa01d42ee862b03ea130c1fe8bb0847f015c03d419796e62d745c080c31f89041602b80490046160c12a8105032e03e402d823f0b0243cc597419782aa1bac5958127166d041602b85b10092079c142806300460b0c12a81051642152404180bd0dd60a9c5aa81550bb60f1459f8c3516a610342e18b3d032e1a2c14e8fbd1691170e61a832b1a450f160aa808302b22cf41958b49031e0a743458dc3081a2d3c2e38b52820b015c2d8804903ce0a142d78105030e03520f4c5610abe13a40f441058a92023c2b0855f0b620afc08286e109d21a3c0f441058aca067c0d1913e8093015c02485c3020a1a042a485610b02347c2af82bf078a1b8427490ed03d10f1659d81a3034a0f12340c255047d170e0248255164e02f402b8faa8453014c07c40d58b02160c5fd8b330a0608a2024c68104f609cc5c782bf04aa1524024805717360a5c06a8273011615942d885c28d0309ec1398b8f011615942d882bf04aa029c02b83fd01aa170e33a86e081ab2e4c2a48b9b0ac2157c5ca84e9070642ec06a8681044618f40e38242820b0afc1618105018602f45be8f9d164911b602d80f8820b01242a485610abe041426984e90b5e16047758ff10066007c0ff8b9308da09cc200446d973616c41428b8f052e0fcc5cb838510e1041602b85490b0215fc15f846d21da088c5cd803307aa2e5426a810488db015c2a482bf058603547ce826f0e7e0f540f4c5810afe07a4082cab7127a140c55840d597362e3426b8235127903262c085b120ce1a0c0458dae8093015c12a83fd0dae09bc7d58b26804716042bf82c301922f5c024810501aa035c011831f023e0b842368b5916de2df40c98f5f01863bbc2f08057054e43c459383fd172511b6018801b0b02160c1dc80490046041408f858117ae170c061846c8b870b0c2bf8023063e0b84082812701ae03540248b7b00ae2d9c7e1875488db16045be90f3170d008e011802920ce041406a8b5f01ae2dd42c08bd7172201240118029005e16bc2b182bf0e9e06c48138bb908da2e0c061875717621e1c2e185db0392180c5ce8f5f05c23e623abc031003631e22e1c049004600a415f802f020a03542c08bd71722035c5ba874f204e2e0c0618b5f010a00f403180c900621e1c2ed85e10c06170c3ab820f070a05645d98bb516560f5477b82730f491e1e02b87548eaf064c7778f610202120c0a0474f96be157c2b2830f175e08845ce822d03922fe2082c04900e616045eb80c90aca15fc2b182c30e9e062408280e3033e04c418f82e10eae2d045ac8b7d007603fc3b9c0c30ecf3bbc2f0805700ed1d5e3a785650ac6041407181a9058615fc0248073033e04c418f82e10356032401e854900ae1d5c2ed875d847601ea3abc1890c0603fc5b58b610b722da23a7c0230052419a055c2e1015602940cc9021177a0bcc5d045b78afe3352024c01b1dca01220f4c1e909ae13645e441e9974a13545cf404981920b0c00d8601020e2bfc17082bf00ae16dc582818d01fe3bbc2a480650b022f5c58380310ac2157c2bf858307722c4c26189ef156a24ec3fc81e909fa01245588b191fe213a22dbc549163e16045eb8b07003600c401180290afe160c15981b520722c741dc8b130986299c55a85b71f6118062bf831f161d08a64b2893680af))))) (q (q (q (ReplayFast.packedGroup 6 0x94a009c4e11a41002e89f8731066d0026168887b1399001e15280ba800b0b9458187ea800300040df8bcc8003000465982350016030c65781a1033e068c6558cad19760b940038bf90c163bbc0028f530bc2002426987ea801f0b9411a84d907b6112437e80131ee9002e0078001196608d40c48057197e13641ed800b053232ec0128f5700f9015e7f88cc101120004659823500ea331400781890b8e331c02b8fbb00ff0f3c65e4057800232cc03381890bb6438414681b2801f00046598235015201d466284051982003c1ee8172801f015c66380a900ea33142048cbf001e176c03e4075800232cc0c481af036232ac2788cba80af02a40568001196606242068cc5035e06c40878cba801f3d7430780ad000232cc02b84d30daa084c10b8cb5001e01d465582e5197606c4662840502d101d60c481a7035e32b4662840519820e4c290901907d9015e05480011966062403a8cbb00ae33140d784f1195501d60d88cc500af101421d8cc0807b031c0628caf03922f32012c189035a06a40d88cab218e06f4662400980f60f741ed8cbd07a232fa003c1a1033e085465540018002001c5e6822f00fd001e0038001034232bc0618063035e33140d68cbb032e062405c80750bc6177c3298009044200340e98cb5196217141898cb7081a15246634009845e0002003c001017202d40588b21007a00fc6588cbd03a6088c110859d0606042c13d4001837e32ac0008caf034632ec0d28cc5032e002400385b9198d002665781a3033e07740ed833680032f340cb80c30002331c00381d3196200f403a85db0c06015c0c481a9004a431c0804001979a030c0cb818902d602bc0048001000600f42e78cb10522015c3008cb68013065c05780c3031208dc03a800921dd08de03181970312030c0578fc51e9a32b414e81a9197501fe05c807f0441065e11c8237032d08e605c8221003a3b940cb42378b8232dc11c83c4832f2f340c480b91642065c11d823d198a32c465c8cb717c2439c17c82f305e20b8417d8cab00ae32bc0cf90e3195a431c1378f5f0f4a18143088c63028a330422a9044800f3b0465f80071985040e7788102832f06bc0d881a51956015c6574007817208840848cab000e112466281b1034a32bc0cb8056800f02e4110810919560b8411184d30312040c3068eef0d1217840cb8bcd07b601ec00383c883bf11241e540af85c202e4110800d03a632d46588087052e02bc2e1807f179902be17080b9044200747728057979a030c65d8189017202bc663823700ae08ec6588be121da08fc17084d3197e0f6c0ef8cc5035632b48638f5f21e218347778cbd0d12178403b8007078e100c8654057846e02bc6638bcd018632ec0c480b900c62c8402b82e11e9232c401e86690442003403a84d309c613940e38cb50bb6177c79e8cbf052a0c4c31d8faf0812330466284650a16091202bc0af198e2f34061818904ae32c401e8fc500ea32b42ed81ab0c063314081844900ae32fa12bc0af198e2f340618cbb047e32fc1ed81df00fa33142ed81ab0c06085211bc0af198e2f340618cbb031202e465b828f06c208f411b82e1057a3dba11bcbcd047a32ec1b0828f01862f84658803d046e095412b8cb503b63b3475f8253197e134c2908faf198102be5e680c3197602bc65681ab0b72331211fc0b909ca439a0efc0c303120f6c22484090a9a0a741478cc70367152465b40af8c2a06245e68085036632fc26a840b07b6172c057823b03a632c20d9c1b501f604f40d980850c2a14cc5e68b210c6a00cc0ef81d303b632c41ea823b09ce1be479e8407047e330231ac615179a02bc315c40702d102be0688085031202e4057461581722f340538297053a0a4465a8cbb196e076c0d681a9195632b43008cb1007a08ec7e282e1044118061ad8f488b8f018c14d84d70407080c34580051021170e0d181b1195e1d4c662423f8a4a1192012c02b004a170c272823e8b8700cc015802507aa08fe11f8cbe8b830a840378cb905e60bc42e043a98cfa0ea22e0ccbb062e0b142a48cc70b7233147f0913e8b6f0f742afc3d5071632f2261c2af198e02e42dc81ca878b3db46584375831e0a3c3454313810e0a547bc42f5872e3baa13dc3912185090e08b8cc2847f3f343f8422f85f232e2116cff1197d08567af8cac83eb021c8d241e9831206440e5c495198907260948cb8837f330c0cbc12f197105ce1f78cbc82d7102c2038cbf02d33fc4660411980fa2f32087c6351955035665c811d1985032679a906315d102ae3d08d1680db0cec33a404994ea22d407389e68047008c024806d160a02ac0968b1a8157008c587806d809201b4094812f171501b60248b8302562eda024c0230586012417086011f420b0c02482e10afe0c7c0da85af0b622d1c036818701a901b6161804905c2008c05540498cd601240118b1a809301242b0855f0b6215243dc84e90c121a3a02bcec109ca00cc1ea4049804601245858ba1025e2e72024c04900ae01b416180230c02042406440578092046c08c8bb680930954024810f00ae05a40978b5f206a04940978b4682d304bc5954057821e012416182550abe15942db805702460c42087c0490046157c2b282c304aa180457f8afb062240d457e812716350416772801f07a9015e59b8b67206a2d42024c0230abe) (q (ReplayFast.packedGroup 6 0x2ada303c4ff09f22ad2277c93f12ba13dc4b041438ade15ac2b884ef20da050a300c3b108f62fd22f8d1cd05b6156c7bf45e388a221222e8c4b103a613322e7c8e323462b3a2e5c159012d077e2428aec8207066c224810303bd171e19d832e87530ea430245c58af215ec56845c3810e020c0448cf48b83108c22045b78b6e35940608cc88b6f031c05f8cca8abf157c6ce84051b41157e20484031b4915762b9854d884e109401a40db81b62d92292cb6508da133a0ffc05503fd066619d824b050505de0bb8336800f06641728b03000d13c62c18ffa89cf0ce419744e59d863b2482e431387f20c4a035c06b009a20a2271c0011a6e096469d44e185a638b2261c37d1fa2059a25dc24b0135116e84a8b22886f41444e2852d15ed10b62c684850b7d08b61168364880f43f488140438086193c2e843c9879227c4283890e879722fc27e8860879313f42f840f98062007c07c40ef81de140c2838a6681df03bc497427581ce09d21e3c933047500160cc8004878b06ec24e4395912206ec4f0429981ce23ca07ad0fd05b903b607680f500690a3614690c4839f062c0e740078532001a0efc40903bd0e262c786ca812f065404b437d880645d2132c56104c9079623d81e4854f02f4153417f858605fa09fc157027d0cb618b837c862711d4834426380d6098a188c57b15910c3e2bd855c86130cf464d42678afa099a183c52f18050c0e19f89b885f714048a242f987160e5422042d1890e2a8215ec5770afa284a157c0591e61064e0c9872284f30c0c184839684e711a41f642658ace15bc8384243969a28241328a1f04f227cc12189e5037622541328272855b06ec1c442a5890e45aa150c45117b63aea132c57f1dae225412189e5141209942cd89d5050b121c68388131d4509961328a08848b0cb48a78dfa8487282412189d50b220914299897f0d95090e18c8a1f048627ca122c245142e0a141508a1b12220c6474242a182ea4674255859d00ba3c547c184ea850b091450b828502ea46742a58f49053b0f3c27642859222286c27f89f2848b0a1450f8a09090e09144ba88f121210a161428297863a445a142c28514350a561e08293890e1ff2142c4f9122109162c3824484f33e5441142778b323ea48a6919d055e2f82139ca1f0aae140450b42658b4e221418e89d5131a2792101c3410405095e0dd8686848b1f6c78a42438a0e244208cc33f023108fe07384348477039c0af42398106018c05e918e846f270c5b2410f861e0c44156810e845f15ec83a422d9e560ba2110c0a90ada1b6210bc70f0b7d085603e84ea84273c2c02b4211897614a203ac4ad015201d4621805504ed016e02d830684070c5c87d41f5895a1334265805d1f6507a620290d68303060c029818083bb07343038c3e83b73f1c333832e83970cfc40341c9890a1eba0dfc49b1bfa116a0a0c57b0e15011602280bf02b2408c0a041bd84960cec14241b38afa3b8205bc541016d06b62a180ba832f0ecc248418980b2013c09b4177886e0cba0b9c33906f105ae2b48571061d05a6374852482330b0c1bb406f81060a2c12c8f4e800701bc001410b852607d2080c2651fd60b6206aceed11a902d640c8494815b092c29440a987d214a203fc57b085901f62b78567061901ee158902480f33dec23f8f051f3901c6063810080af0d041bd403d8002003413982a1059e00f42ce8f8b058900f60ed8176800f0b94108400383a609ea000c07b00ae32fc0388003000e32cc14681bf179a08c401e8063000201f401080bb055632d404380791ef207d42ef84d32062157a03ec057197e02b403e8cc1198e015c65f800100e202a403f90cd196a14540038cb300f6000c14681bf179a08c489a86d4815301f466080890152015c65f80ad89a60f4a054c07b0006001c659828d037e2f34118803d00c6080a03fccbb000206740e5407d80ae08b203dc057197e01ec3158cc680f701f46628003000e32cc146803d037e2f3411880d500f632ec02b8cbf00e200847e6407d8006001c659828d007a06fc5e6823101aa01ec65d8057197e01c4000840d080a331c7e78cc080af015c03cccc303d232bc08b8cab03363f9c66240578006001c659828d037e2f34118803d00fa134c03c840900ad01f60018007196606fc5e684d902c61bec02bc0ad1989001e054806f0002008405d4003996e008408c80030042000426b84d9198e32fc15286e0800706fc5e6800300de32cc11a8769000601c40378278800700840df8bcd0002000c11a80568007001c01081bf179a000408580b5196613b434180bb196a000c36a8f5d0bb601f40df807f179902d601080b4821700840858119816a32ca087cf3d0445042e0038cc7004206fc5e6800105361a0c05d8cb500061b547ae85db021632fc2058078821706fc5e685b7037e046203cc3db00f1001e010800682030a447bc40b580023e9203dccab0332043a03ac4ad099d000e5e6803d196e0a94150829f198e32cc65a84d7046a1b5431b8689000632fc05a8387070601d2001cbcd018632bc1218cab007a32dc1508cb3054632ec1728235054a331c26b829f196a1b547ae85db0c663bbc05280ff000601ec03fc3dd00fd02d61ed90ba815f064487040ad80021252054c2ad098632ea03ac1731981001e000800680af3e946594025a27e) (ReplayFast.packedGroup 6 0xe7c09940db81b6043a071c109062e0084004804f075a0ed4169859f065a114c2ab84cd0cea15b4083810f01c615d47a18132821f161c07286cf021d04d63ce852d1331043e83986e70d320e741f78d61086a2aec78041098042002402783ad076a0b4c10e859f065a114c2ab810f09920c5409a8107021214947a1859f08a6008409d8ee7017504d601082d3021e01f4196823719f604d477382231f7a0c2a087c5810042133433a856d0ace041c08743158012013c1da807b1f66416a0c4d04d12a101f67b6813680f70dfc0108f1500f60462027c21d0012132c13285670ade15b426881e7203a167c19684530b0e155c2c08021009e1b54083810f062e01f4772810f062e239c18a407da0e61bb435d80e50246239c78189d913d6222402cc4871d45013e10e8009099609942b3856f0ada4074268859f065a114c2c385570b02016402788e700fa062418a8109092a0d541688f0086ab11dc5ec4315a0e61bbc33c8133036a3b9c3938315068a0d946cc86c68313013c02c8189027604240e2407d89a2132c2588021062e0624084835700fa0d5405d43578dd243b42a5432d804203b671383b10c02132c25880ec843b00240ba83ad0b3a12ac4c5821d233a017401080350b3e0ec42298f6d0b0203641cf8646860b0cfc1fd910481f7039c11740e98ed603a441f80e501f64552004c00904290bee2bb849c842b0bec1b882fb0e9e24ea0b5c9390273140c551400980120084196800902d60d541ab8021017504d609a8fa1027105ae004816b0b3a0c5c2cf8021042a087c05d81c1021235f427484530f7204e20b5c00902d60d5c182416b801200840b5832d8a92151419680ba82d7080c18b81190b3a11ec18281c1021235f40b584e906b20f3c7f88f4b08010d660988f4308810c160108539119602ea178c58308461b5a10ac59d0429096e769870682070acc2a5401386b20d6c05d4009859e002429981030b0616741ca825b077a1b1c1788345083e004c4d5425b8206008412d8d1d043a11ec182843f087a0eac076430588f61084182842284b7008423d825a872b160c17a430581da0ecc221425b896e096a004c2cf001109e624a81ab08e1002608180090b3a13ac10e858300420bd427484b501da15b424a81af03561cfa12dc56d096a03b421f40098206160c2ce802105ea13b42748009043e15b425984b506260bc4076825b068a002c0cb851d029b053405d4103859e040c29983bd05e2150436383450a8a008413c800b05ff053c05d42f185a214046b54279820614cc36383450a8a16740108315021202ea081c1030902413c08184950b3a167c229810309d609e427484b30ead09e677587af092a007c13c8397034a3b9417881388207167c229859d09a60b841ca834504b613ac17f830505e6364c5db82f51d1e112408185070a02253a1cac59f08a6167446e87bd05e20e5477587af072d0e562ce84e9096615842cf845311ba1ef4178821f00420e5405d41ff850207fc141439581de161c2cf84530a960acc5088edd1f620fe4005906517ba04f40a783fb0f3a2bcc25f83950b9e182c28783d71d691ef62ce84eb89da3ab427547af8042152c7d2802314210e7e1cf90728ee7161c3b947ad94f214045314589836202ea245c589223a12fc24547a1859e0d3c7fc91a882e70d3c0b94269868a09a23c4d1a114cd03d620880e701ea10c237cc4870779190e19d8eca893f341c5514181a0f2267200bc6e51d8e1b9c3648657029611e4321833d186e12048438c1d186215c412083df093e1e2481e81a30df2060407280172216090a3c7c2c90b1615dc74d84c70e0e13048af478b868a06d426d47879b8241fc0ab91028ee7121478042d1890a0b423b4c2691545060e1a180a108fe060a3b3c00d1349061623f81848ebb0a0c0ec81fe8eaf0b3c0d781ab00160c523aac48309391d4e17a84ec8e9f13f4558473f81c6065c01a472383d607b44f746fda386442c0f380e5208625548b0460b8c162ad237cc1a91d55182e55190471555005e00b860a8b83005c2e0455d802e15722a6c0170a990abe00b82ae81db005c07644e1802e1382122c0170489084600b82108a3b005c28e4213802e084a0d6c01703591bae00b8f6a84f7005c13d407b802e01ea370c0171b8d1b5e00b88aa8dab005c83746cb802e3f2a347c0171e1d0b2e00b82ca89e7005c2794309802e0c221c6c01707191a2e00b888685a7005c1694683802e37ea340c0171cf519d600b8d5e8cd3005c3414653802e4332327c01720cd14e600b8f0a8177005c05d4035802e00d2211c0170845146600b8ec488c307bc25282c90a723c820c2c343014214640c283df08c118fe297852b134118f61a08f2486e3140c27a893c80eb16041b8856900e9181e19d860686e3005c36c814f212e0fa423b8371035a093c293463b802e1b6484b83e906563f342934635849629040564075802e18dc6d684ad1e2e18d403a4637867a3c8a31ac0a9076a0944192855c88eb11d48594399945e27ac45c900915290926124847f014218d41c78399080118d600b833d061200d41958cea851b18fc146438387060e9a319c411045d18ae0f3916c8c2b039c5254611867a1f3a007c409001d029605280768c1b45ec2b690968c1715c42a682510669181e84c90a089df13bc3038af50a0a))) (q (q (ReplayFast.packedGroup 6 0xd240dd822c860b150c45d41b792d222243cb879b0a5e06da100c57912f62264518852f0376121424e41bd93b22884400898880430e7c18284f50a02008400b89f1146a0d240de878f155906f631d8801133d027e19d824b04fa06f41f3808b013e1a0c10083968183030419944e5a0ba139461b41a9849606a22bbc4851d45150e1a4878e873f005c010857705863c542a1868b04960e7a2bbd199002e008431f850120e61e7437386ed0a5e130432b86990d521aec2bb91c312d118fe19c84771f120fa42b0837b0d2202ea300c8030c0244a231dc3e9015a0edc2b6863a8b9f1a2c768457790e625f43c38980898b121c46744b99da2346413e41b981ce0b7c2628cf2836f15dc8cf83491dc206dc0dc85cf1efa0a44206910688c3128c83e40759b5a01d21f3c4b907cd0ebe03283ae8493023c12442a58afa11820c5c58f0549030604680c0808b062c0224079995201e231ac3d91785183618b834f023105ce18b81728c172cd483f40578386015a29cc3390a721a2c1bb4091811a0244237438d803a089209dc38d02751806299907c8beb416c8d490f51fea0c2a2f7c339069e0dda2e7c5770d2510ce0738433201117261ef909c8b8b10444324551a1ea15422e0d057002d168634882c48aeb255c4df4015870e00541be42eb88260baa23ac475149a164c52e44758b2a165c57243e388ea0f8a294c8e503762a32292c1bb0ea9147680e80168a330acc8c544fb8b1e163456e44f395862b4c1e08a9e89df00b41dc8c9289d30f342b68c6e89cb1204299860c83530cbc1ae832f03520cd2264ca930692297a25bc4b719060f6c74c44b787ba0f5c64244b59d420f6c64644b189ae135472b449f890e2b9a1f3c3e70a51122e73a8eb10a2a3ad2018c031077111f62a087f70ece1e92238c47b0801110e22184d709b23a4a221ce4d09aa3952220c8ff0df223da21fc15d0846323a0c4c189128d10f67418d9505ca394a214c26f1f35108e01d80390001038e2b6856901c5108674984d91ca90f8e5f586f1076211ec63a8db100aa17046c380a2830b440c1f180e50309106e3048c528797231446483c1116d0f260f791c2829b470c0a6910a877b210c3a181ed12cd05360f380e517d500a6014814c842b085427743b7867618d2178c4af05e10ece2bb85c483cb10840f243af81a6106a12ec57d04b90eae0318f4c873f379427942458a562292060c327048901be060806e8403022c3704195832a08021ccc3db0b910dd60638374872f38dc3474185873a06121cac34912010dee0a7837108de15c440c4371829e11c21b6c64f04de01b20a6c33b0062006c3478681048e05321acc3f908dd050e2b28142862b12147ed430589ea140c498426b9e8613420e5c1cb130614ac4c241cb8a5a14bc52c40fd90fa1ed2071c5f50a31005e00b832d0395005e13580fd002e038a17dc0e70ebd03f607e826b8aae072e00b821481fb005c1e480171e8e005c004850709f624842c585a10dce195c804886a81df266c0f5893881c70f247a391a30795005e00b80e308fa3ce407740e3802e2f8c004801701fa03bc0e580e30b1644742d086e51d8e09ac24f8a6684d714ac260916d0485072e2bb8a33146e226429586f51d8e072c51081bb05f6120424283131461072e0e58f15146214cc40140ef802e2f8c07e826b004e038c182857701de0d2418a85032342218218ac78911790c160048a330a060c52135c63f133a14b455940fd84d6038c269850101f909ae5f1801683af17440fd40e3a332005e00b919d03ce038c004826b20e6141c373865703ad042632a86611df9038e0718017233a079c0ba839d0aae002418285070b0e41cc08486e70ab6195c16c89d913960c468148888860b00242c3907302121b9c2ad865705b2216c4819029120109ae483916d123105ae8b6896881c705ac07141d7945a470c4f4416b802e0c140ba40e3802e46740ba805d0aae1604897833913863ecc0eb8ef909ce0d4c2f740178012161c0b5801701c62a8c519831114ce1684377867904d50c4678a85330df1038e0b5801701c6134c07ec3590a0e0db200bc5030a0224dc18880090a02140c48b85870b421b9c37286571d8e0dc407e8c37002e0b4207ec5010f5a27fc5358411094e03f21b8c5010012122c1cc431182d6038e19d80e282d700240b583111466267449d89ef0e4645b21b6c36d01dd0c46283816b11f225144ad894f0a5a0c420b5c5010c7e15dc564816a84d71394299810304d50db683986e51d8e30dc272840d06921bbc33c86610dce195c4868765238625ac79b8d4d06c6063428b43598012247c2838a3281c7008478a807b05861514071837b06af070405d43158012245c280891e85fb0484093837885e30eb42654223895645341c5898a826f0ebc09b421d8762132a0b4cec7071104ee2a6846a826f12ac1db82f0826b114c09b41339bce338412c8dee822b43d40b4410f84461ba44c94109a0f610ba071c34506da3e34363404f8ade013a06dc4d1075a19d2027c1d7099900260278f430b3e00242ab821d065a013c1da810901c6036c26490730dce1a6418b83ad073a114c2c08021021e045408382fd006a076480f81f7081e10a40548133085e04d454e41338a0e13ec498890f10d61cdc4a3410f8b3e00242ab832d009e0ed407180db08a6) (ReplayFast.packedGroup 6 0x5ee1f98ce882f30e04728812518a6030c1c1817902f63ff21c1c3551c9639440928c53007e055467480990bd6177c7dd43819ca2091c22941098592042488543559ca2091c22983ef06aa169c2b4838086ab04446bf812518a60f3c1aa8e4c8703123c24a81ab1ac10d56729844907b6026a185c3ef1ac1091e72884391c960494629842b024237641ee80c3007e01dc2ee867d07060e9c72683811dd508c61e78e4c839f073c6dd41f9831a070e08d8d7e836717447f4414b84aa0ef2089c14b0c0d03b60f385c0802b022400a4093848e070c0d98a1d0c7e044c54888e9037603b4185833b12c20d540f381f905be197432b86230ce23e7c591836906ca024c09e82b3068a0a0c8a0868121ea0c7c07c8d2b1eda08c45f94355838606cc50e863f02262a4447481bb01da2b4c19d84290d3e1afc881843109362bbc207848106a910a60dd86790c4a0da428c8f9e86172bd41238af9143a070c0d9863f02262a4447481bb15a615ec076852b23423f541e3834514ba04f48a0424781da070c56981b311d2044c5488851049618ec577848504ae2974167836721421ac418541c3a13e03b650e89c702262a440d988e901da18fc0e1816584ba059430f862312663c3433b82df04be0da20e1c1b311d2044c0dd8a9081db25840898a91036623a44e380ed03763e8a076c9c710a219c447880ed15e906ce2ab821482e715f47e481b30b5a06d4159865f208626ec8b0411f8af617c2089c11310a21a2a089c17309b6070c08c811f0252044a0a9c2470505044e4b0817305862874089883d0c5e466431f4029805202ec0a98247193906f623b910482e7466450e8ad3037a23a44e3811314ba0b24572817301e90c2e09e8dc0837b06f4013417383d62582089c31702e6093c82d90f50bde10a41a7830b12c2045c089864a8697229c0738a4285ff121c8b4838885e715e433a4147828e4502174c68d06f90b4e22a848e84ef17644bb424f869e080c82d82cf049e12248d482ff04930d3c18b85f4840f0c5c19c82cf091246a41a78379033e14e20fac79903ea1e4c539897683eb25743c989c483af114449b41d394661f0c07b80ed145906e6243809a82eb164417485371e5903be0ba83cf04ed038e34c865703721f0204dc9eb127203bc4cd809b14c6075c55180e30bda16042be8aa5067244bc0fa8aa9063228bc0e9883d0592082446a86551d8e3c4c33082e9069613c454a847705a2123c5508eff0b9a16ec1038e5e81df03bc554893903eb038c27e8aa481df026c531831d00f5026e0eb8aa301c62a9407785330a6a2a9c25d81f5013503be0778511145e09240778511110a28ba077c0e30bda079c16985bd181a1c3c159867906ca03bc8b081bb11710b4e1a48a2f110a09260048aa883ff0d1428041d79272038c27c8aa482730ce412582c303fe0b542e740e3827215040eb829714c627ac0718aa3027214cc49c81ef0a22428c51740e393d6038c2ce84ab0b021fd42b9899b099a33ec26581f904460bc45f182d30d8e2a542ae86d701b203848a08ef505e6092445c82d1091e3d622b9c0e304aa0992071c1390a8246740ba805d095616043fa83ad0d063bac07185730b32075e00b8aa88273075c3fb87a51fe204e44d28b63001904e609c81d709661fdc14ecff11eb5075e49c80171552428c4f586e502ea467402e81e70dd23c540eb829c8dd328bc531810313b51b964f58a2f154e2a8c29581ef114918c623b8ffc827324e409c8aa884b711447f941f7936e096c4d6403583f207dc01a44938d060cda220c493066d04ce318813308811b8e72c8c891d3a3a9c37d8e788cff19fc11e823318b119fe63882351c85180e301823d046a3902301cc6d04663152226c0690112100c7bc439f873e1d0c4f081eb13210f0e4d3877b13f50ea663e8c8108ae309207bc4110b1a121c1c4825b01ee1c1c384870d0d321a8c35d884f089a126c02386e307860ea2158c33b095a12ec1258d4b07ce0e5c34182b1035118062be8ca0879b1b9c37286a91d8e1802008c6030cfe11242048011041d076681581d88063006c018405380a60f32370ce4d0812394a36cca6d14ea2a4414a8a7e8dab121c46846cfa1ea265419744c5890a1312363ccfb006a07e406d469388ee434a348d07f1e3e440a347c3e90fcd0156051801b00aa036a2e6c5350a5a0b32132c59d02ea4674111805d0b99074e13283d1099504560e98114876b121455542d3875a0ed416946758af615f44fd4651892a11aa327c24b1da20d9c1a28dc48c8f23ac0738ad48c7f2b4c07388e88beb17d42ce87a08c6b039c4a545d9935a039c441458b890e163c8c28b350bb1034606880448a870e8c14a40fb882203ea12dc25b071114061678ed089eb015405142958b1a0a520b4c1690d2d0f3605184708153425c8bd80a90db206ac36543bd8426009a1cfc4bd07790d4e0118edc860b005c2cf84bd08fa0852096c12d024e410a109c47f067a46ac18240f18042070c01080f1014211fc32882c309b60cac89340f18042084c013409d81e20272182c3e92161084e01081bd83863c1c1e6868b037908061a980ba837b11fc1a085b50aca42140a38f07079a084a0dbc635178d00ce0198df88043005c01085410fee02dc1cf8017096645ec27a85010a16269410281bd0402162c0db83050592)) (q (ReplayFast.packedGroup 6 0x852089c5a3021f06ec1cf40fd8436043a028c68b09cd00de01280cd107a11dc06180bb01fe2b7c144802708aa071410a857f1ffa16942d38323025e41c424a90b9024e114423582f3081e450c2a6803700a2168c1cf81bb09421adc35f86bd0cf2448c0e5405185e6044c0b7812101fa014409f8d711af2059c6b7413f82f2349c09f8e0c82f30bcc368869b07961124117842f16220e8c04d416f9baa37246178dd3001e358a090c18f024238446228e0d1ade383c202844907b60e92090c1211ae235e40b3cc05039a325a090c2e50242349c09fcc4d1c2e08d463d412189b206ec51441139c6638d47188c4b1aee11241ed84c281ff15a432840d58b6a159419740cd88ee0fa427482210a4e053c0d640c5803243dc27740a3829e47641b8408f8b62159419a405b892a0fe2012c0c3004a0fa41f283f908ca1204025824d03c21cc404780bb103216c4875858500b616647848eb9002e14cc21b82cc80b7012c12681e11f8e152c40c83390589014607e8f648097094c6a4880c804b030c23b80c50c6e16d4897832506420ca42378d610ad2107c212804b080230d402d83b9003a0144012404b88ee030c06286370b6a0ca42378d61084e107c1908325225e012c11480a3003a30d4012c02505561b2c12981af04e22052012cd610ada11dc237917b12de0092062c56308ee09e423540c3818a11dc19d837b092a030a062c0c3067611dc23485b50676159440c913f0ca60cd2061c477012218ec1fc8477067646ac23540bf88260f32057c3b10a39029e09e80a5868a4502045c3ef203901de46b83c1118501ce508866880d3104c0c2406387ea02b2023c57d01a900fe23c811280770ad41a48c0c805b36d47048e131c3a18b46b9401f8076135c210401180223764016801f008d00b60318e4b00760f74629401f805a3bac00f803f1a5600ec62980111bb22e740348881054e03146748e3f07fe1bfc80880a280d30114727840500c6392c1c285db0cf612141f04063879e00b672880111bb2045c016803b802237640958e50805b35fc72680451c9e00fc6958c530076018c034802d02cd01a662983db1c99018e6bf8e4d0022376422480479fce394a016c6850d123bbc2f280a513790046728801101160114727803f1a5601a40168ce9017e30f42f585e709063da4057882f00c605e46bf402d9ca20044090808b03220114727803f1a56011c72680ff089a00b47b480732241011e05380c2805b004401f8d2b0242392c023808b0322011472780ff089a3ddc2ef802c80d3030c0228e4f0242392c1c2803f1a56022c20280cd19d2029c726885300d100b603b8167005a314a053cb9d014d03361c28c3d0f6e0f82053ceeb003e0ffc2da816f014d01a600880451c9e022c2028191011201a407f85f28187011472781211c960e14045803f1a5636ec22b813f0c321a540f440a7a0ca028a039c11b070210c2008c0c30022314c0c9802d8702022a008c1211c960f740908073051200fc725808b036a00447268eeb005a02ec0bd8130802300fc6958047014e01dc2ed80451c9e10141dd902d002235fc0668e3f0a92110a0bdc0451c9e069c1a681948187048472580c318a60f7404d40c381860d52066c28f05160a447248e3b1caa023c80640c3807e34ac417817b18a60334061417b9dde178405381211f76392a090c1211e86314c1ed823082f3046c629408b81163942090c03f1a560ff4674815d02f1026637983750c99022e0458e530242393404c83d71c95030e3048ce88133394c04580451c9e04847268403007e34ac1fd83fd19d202fc0ae8c3d0bd617fc7b480c3023635fc0e1882f088e026431c874a81870f6c629408b9ca600fc695808b02f6314c01d80c300ee17742f483fd070505ee7a1808b811603fe05f80c3083633a2045c0451c9e04847268403070e392c0bd86270c0a177401f8d2b008e01a4044807718a607e42f98289023635fc06580ff0342022c05d8589035639246dd83471f01068601f8d2b1c96011c0228e4f02423934201838702f6177403b8c53023635fc674840102ba070c23f8725013105ee34680451c9e0b4c1f04121807e04820adc279091d048677583d3091e11dc17c911708a501167f883f319d2056c6ec803f1a5605741f78e4b008e39440228c53224204820adc17b07de3944095815b1fe244820adc03f1ca20fbc69581a11b76056c0958c531c96011c09041a18106394401f8d2b022e35fc0658d1b1ca6066c16582891fe2393437084490bee02f41234195807e34ac0d081a7039e37620bcc37d02f10266032803f1a56010404c8f67032a0a242c48e4886fb00fc69580410241070e01f8d2b1afe033461e85e70cf61ec41be81938f723932066c03f1a5620bc6098604808b0f7c1f783f3074e392c67485eb0bd2020c05f8f69008a36ec7f88428808b00fc69580cd008a34140c981c288531cb42144431905e35fa214ce4d00d200fc6958e530dc206441c085f3137a0a246bf81a70dd50e9e01f8d2b07e60e0e61e8ce8870311241aac1c31ca1091e0958c5282f33d0c629412594f613e453c4121854e02f4382403f9ca200fc0908dd8807f05e4728812518a6030c1aa8e4b007e091c07c81111afe06347758e4d224201dc04d85db0892183c33d8e53092a123c0d584551b761c741be81591c9e) (ReplayFast.packedGroup 6 0x3561a2882481a307ac4d840cd8592424c1a49167045605d2065c2f10065031678680ed2385030e0ff8364815312b410e402b805601ee44280ee80572214228802b00f615f42c7848721221a640c580a908223bec1ce84cb09461b74164809922962482054c919069224a203dc901131a240a015c319013203bc243858f0056243c1e0831d08a2169c4838567200e1ff2015c57d0b1e121c18c80ef063a11442d3807b0ad2159c84884cb099a004c32b86990d520e747d981fb13863bec015800f11ea17344a4821101520f7c75e8942817b101c885403b8b2200ea059c24f0d81028e2c384748133025c2bf8ed7012e026444289168133026c4308099050a249a04cc09b10c2241404c893701ce367a04cc099012e10ac0eb40998b56025e482893f0012245c182808d0c561702048c08d012203bc04d8487146a20f41e98099146e09c404b8758813314d40e940978a66074a048c9171472005c23e84fd14690236046899d0122299c4f78097063228cc83c865d0d3a025c0488a6701322a6431e80011666440c5554097956a161c88789ef012e28cc0468180812f024404b8a668123028c51980910146221451940a3837202344ce9003127502668cc8a67014628cc1a48099117a0cf442680b2813300040518a332332026453340a38012196455a4097849e0c6400b8ab4811b0cec0518ab5011a213454c408d93de025c51980a3156a3c9c45e90090cba1a7407391030119028e0518a670ff604e400b40a3812e28cc1a480a301671da455a40a3812e28cc19d80011e4a22f404cc3b504ad025e3068a670122025c558833b1ffa0b3c04c824b1da242841a280a30e1e19e41b38363117a0acc0b881988147437421685331556118c293409985c22acc29a884d153203dc04d4097a14602460048ab4811f0b0c181817f0c121542046c001155501d62e3806f84de3f1c2a540158676076c61d801480d736b415840698d321aa4034405f8fee1504259829c80bb0cec0d4405b86760afc0a94051930e25dc4d684331105012e31590a4808b00041f640418002123a01cc24f01e100de7b6826a805b039c08f401586da152a009ca450999003e51f894713fa23544d440078696275a002c4af099d000e05985468003030c23b845500260ef40fe89c30b02441403a912f006e02441fc831306b211ac0168237029e0ca419383230ad20e7402e813b0006088c1e881c71e860ff405d81c50b860a2400085330a9200540e88719000a19fc0078039000e397c6ed8e431cb6101404c40398abe36846c68d91199a0674037400f9cee350c6428cfd1cde10fc6fa4007800e0b948268918800b0014381818909b233b46ef8e3d1a62391c0ae8041191d00162e180050c06003c26c8188801f102469680391b01001620485c3033a0014007842307b6026c3c18c39047a0eaa007c40917de00e46034005833a10242e184d9001e00142db8c09181608cc0854005881200e4224862f0009005685c888513560054099819100121b8c36c81f706c2138c67c8c731c8a2bac73e4001800207442ac8885023a005400480450916127a022c0090126135426c8e68802b32947338eb3001f108c64b4001821a0054000800f1aaa35446ac88751a71003e0228bff1a2a34cc6a3800f1aa5011620680450336012c6978bf7046a08e2025c4490136012c1ed8bee8097137c2dc8ae31a8a145469a40458b72344200ac5c3008a012c00a840d00a200e46bd88751b0900e6065803880a316e472b40398336112410785f70c0a0ba466f40158e3233bc6308e651b12398401c80cb0029012e38c804b00b6032c0288ea51a0232347508039002901460658fed00a2181470182e91c01016e2af8c1b199e368c05e839880a30b940798d0b001e2f9a025c051081a16e46f18d8b1ce233c402583870415014620685b9009621d466f8399190d012e6fa8c851b2e33f411a818d04710116022805100be016c74f8dff1b42012c684405f9c0e36a4754804b1a1d016e20588751946337c1cc40519b1e33dc7398de900970b9407940459cc639ac71e88751cbd00de00980c308ee0ef401b802d00ba3ecc0ad8467008900de00980c303fa01d47a28273006e01167978440806f0754025402d89ea1002009c013005a02340a880da805b004c26684d10ada0c2a012c791120223bc0f9891e802700b401280cd00b6004a016c025019a004c23b83f907ca09cc04781b11456119405c83370ad6185c16a856f0186009c01b8493225e28440d281af08aa0fcc1f7804500be0144089802d00d6339c6dc8d7701a238ba016cdb5005a0564671406b99ce38641b085cb04b2356c4bc405180a236ac6e48dd11ac637346e58cd704b20772028c5a3073e33fc02882ac80bf04bc093805e80a335b46ee8ce100a2379a022c045014601ac2d18db71c42385470d809719c901ae055810f00d60bba051cdf11b9e37846b38deb19b20146172822b0519004e012803708ee004c05c814f01461624237403788ee0312009c025019a030c23b80bb002600dc19c85b10a8a2b7c193832300a2087c2ce875280a315140288cdd0b320bd2028c017063e07d4710839b099100de01280cd08ee030c7fe85b5116603541a8831f002e07d45c8401388ee2b7c0098565064e16d2009c02500a211dc05d80ff006e004c07e830d0636)))) (q (q (q (ReplayFast.packedGroup 6 0x19e432f85d706c60d948e18efd018e064408e40f594920c14049804b14f60d245038579014604cc07a8c3715c60c54295847723423b6c4694133809629ec05187070e1e195c33c86fd04da234a07ac04b14f60d242728e9b15b1028e0518950815f3bb41e440a3815e281c0518add136607cc0258a7b056a012c53d888513b62922057c0a315ba04cc04940a3814602bc04940a39366028c4698581009629ec4a882b5110a29248b386370629028e4a880a3110a2922051c04b14f606ec0ae8a068097012c18c8a490672281c2bf884d1dae3e2455f88d315b2039c05e404b8126012c56e80f502be29240518a07221e05320afc009012502be0578a0681eb281c0498abf009603d456e404b8096024a071cabf0376039c4798a4923a6038c4d9867106ca0b3c1a2913f0a0204f4571852b078d057646a90631f4502be0578abf01eb155c8d188d2801f0b2400780f510d621fc419865d11a9003e007865721210566258818882ab24a40aa8a7109fe29820aaca61125205542838a7482ab445c530831b01de141453741538cae1a6477d800e82a30b24064414f8056246a0a5ca35117e27c454d8ef314d104fe015890882770b142a5413980562502029c3e300a611c2099c50312a1049e066836f088a0a9201cc0391ffd048601c851680e300e4038411f80720eba08ec0390575044e01c8710821700e42fc4101807217da061c0390bf5022601c85f2810700e47a7408186d62a1a03dc635122501a626c8e90805338dc01440438afa16b431286011f3e07bc021403f9da2092c1a28367042d00f6034908e807300f4004807b0e9a00e43738ec3007900e601c81e70106027c0854039811200fc0418657021600e41af803d01020ac40108100811300fc32b85570225020e041861d115200f40618509015e022401c4113807a0c1408040c38072412c38b4089a0961cba043c571058e0b6c07281e5032e1a0a042c353224d020e06186450072020c08980850efa44943ad40858226191401c8083010e021418391250e8d02163ba8089010a1aa481d87810c3a042c041905f04261c5a061c61d010a020c06186450072020c043811d0f3e21643ad411d81120214354903b0c3a00e42ab800120961caa089c6a9010a0224407903b000220c203dc03d0012044a01cc03d001200e403d8113807a13f400b847d02c501ee01e8ec30e9900fe004803c807300fc03d800100721b9a080c7cd23861eaa01cc6c90d5200f40428089067204048298039106a40ec278881682030ce40428089106240ec278880e80f7081c37383390d52195c30e855702160004278807b0202470c087c1e720ad042e00b803c82030214041871f20be1f1a022c6df008903fe000824880f70214044807a81871dd43be905f0aae1c5a03dc79f20761e9a01fc03d007e1f8c025c009060900fe01f85570e4100fe01e80090f2a055401e8021002e1efc3f184ad2346012c3ee403d807e00f43a8803f01fe030c01e879502021efc03d87790106021c46a865b0c920c1c19687e281ff00f401f879502021efc03d8779021e187a01fc07b02161dd403d810b0e8200fc03d810b2096187c34d80ff02261ddc32c877d1b361dfa089c07b021600fc825861f1e1a03fc8e190090792079c3be85e30f09042e01f904b021604043a6861f1e1a044c0f391c30e8d044e30f8f0d021604043a6803f01fe1d1c80491c50eb6178c3b2410b807e0214041810b02c2188c33b8fa2821706ec01f4101910a03fa01fc0ff007e0404442871e820300fc38d803d0e4201ec38b87130592020c04382b503d60402061c03f007a021404187210f2a417c3ee407b823a03fc01f803d010e01ec390872b090a044c38f82cf01861ce41258ed11e7e042a061c03d007e1c8408e872b02261c7c042808921021ab436680ff010e147c851816280f7047407f80850112021c090904b0c42186c3668f132102030c41a8d030a3e20c403d81628187047404280890242412c30d8f1321021e9c311867703760cec08f880b01ce23cc06187ca82430cec08e803d010a022404187950fc24204358862520be1f7408fc84d01fd047619d863101ff00f43f6803f0e7a0214825861b1e26000408f8838807f3c9c08e8855000220e407f878d007e1f5c0418087090a092c2808f3f014233da08ecf270f76000441c857d02421abc37b852b02390486042811f9f4e20aa07fcf270f763c9c0a58839007a1fb404280890106021c3b89081056a07ac4a6403f9e4e1eec79380ff0f1a3c9c0448087007e2154681811c807f3c9c01e87ed007e044c41c40ff9e4e020c04380ff0cb61924183811d8aae2112089c349010a02248408f931d35043e78688d50ea1042e18d8e6c807b000401e810b011202143e888388217000401e8839090620aa07fc8d50ee100f607f87a70b561144405881f063a15fc0418087091e121c419870d1f0e0d1419c83191dae0ddc1bc82fd0f961cac08b843d01ce00f469c40ff8b56114418e857f010a020c07f86b10c4a042c087880920be3b5c394410f863a16ac22880ff06721aa435b80850c161d8a085c0ff0d561a8c3d1879b0f3e120c8a8911702c503fe042808920763af440440fd82be1a9c24b40f7918628e412b8a6c81e71d7414040f1926a468443740ed968e16d206dc5930b2e2482068c1ef01a1) (ReplayFast.packedGroup 6 0x8c2d88287001a16bc2c08bb7172203b4595812b1706013e0c38c6a80830034097812316a10036020800d009e16bc2b18ff102b50036006800f0cd606da006c04f0b5e158c006404f8082003c33591a70cd6013c00785af0b02160c2b183cf1dd60e4c2358bc31ad60e8c55d404f8cd62f2a020c66b1635008e2a485810afe085402085810ac215fc4458ff10a461ee400b802303fa07d458340418b0615fc007804f079e114c020404f8b0215fc10a8549111501061ee8bc2807b121401e400f801e010418d80410e66003a020c00f009e0a5c027805b0082023404d8579001e017c535852b0e15016e02d800f000602342bc870b0135016e027800f00b6000c02f808d0a5628da02dc04f00c60104007808d0a56017c54e824300b60a64460406384b6003a027c04f146a018c5348041011a27c4034809880df1af42d68707023901a61648349009e003c2bf81ef019217544cf81bb1dba22fa031c041011a013c51a8063009e2a6c4f8800f00d222fc8e980e7133e02f43498aac80d318f400740639a26003a02dcf27001d015e0f7858d054a0824164834900ae0dbc4ed8127045a14f429d80d30225015e260851080ab15e42d6865f0d7a1c1c331858d094a05b482e910b069225ac61b8fc908be033c29e853b088a044a027c041011a13e404c40418006003e0208017001e0234020830500120102007c0410012013c25e8091001e043c020816b005245b44ec400f809e12f404880410aae01540628673006e003a02ac3110081013e02080a904aa12f404884ad009627a43478ec3017e27b2025c4ad0c561332020c04100960d3c101804101fe012e0208a6d13ea15f41678001155e012c46181bb009e01540468485007e2ae4295849c807f02dc1d0803e80ab01041678001155e002c05b8d69090a00fa027c9a314da012c46181bb00022abc04c8fa3213619da025c001155e01044fa857d059e0cf402589a30aae1214046852f03e61bdc3d486af0ab6155422e827f098d012e025824b0109012e0208a6d13ea201455c800b011a14ac0b980a1068a016c0a380ba808327d4025833b008213c454f40418082000455784850132012c02782c314720b242c8808d0af2104c1528093016e2ae4253852b0a9e1c541a280571185013e51c8001155e29b404c84850199012e51c89a3009629b41a489f50592032404b404b808202344d1804b1572129c4fa81f314720b242c8857900022abc8cc8027153e230c20980e70e01012e020808d013213e423e8092808328e40008aaf006e268c02089f50592012c2c8848501322ba432a8ec71e2646642dd8a9f0a66172477f404b93ea268c55c852d008e025a020c001155e155c24280f6806f00a4035800a8057000c55e4015890601fc31981570939004e57386471495003e4bd826d10ed000e02080130b5600ac08b83192172344c00a831d0b4e159c26689c309960bc431e846d00060b0403c81e7000203bc1ea883d002202ac26280690096224c00788a28057004c6898015063a169c2b384cd1386132c31e846d1b66000c01b82c106ae04c2009c885002a000c15980ef107a0f4c009845100c6406c037802b0002013c27f8314809f000c00a80ef00c600045d1802700aa0bc40278a1105c6406c09d829f065e16cc6d8839d107a004c22883d30eb2028c0a9909080df009c000814b05a21d62015c003002a03bc80d801308a20f4c01b883d14220b8c04c802b096e12d41ce81588057004c0158349029d018e0018015095a1682009c003002a284442485a50ace004c7d981fb099615ac1718ba307de21247a282b909260cbc2d9807c800700542a5888501de000c0d9804f00de01d401386670d860fe40ed83370b6601f42288055000210040bb839d1e86270c266844b0946062409f814f02720b24031407d909216944e18569230501d600a854b110a03bc037808b201501be7e385210fcd018e2ca82eb061d00562c09065002a12b400540158996018c005400d87de056a005c029029a1334265800b001a088c2b585990b3a0f3c18f8017067630ec0f384ed0a660db400a8f43089d005649289130a2224d2006c14d099a0034065833b002613340378396801b00a4006814d0026132c26680cb002a0d741fe805a802b02c43418014801b053426584cd0b020b3c00680751c4e0e3c1c883f106020bdc2ab845301f201f203ac35b059e086400984cd0052160401a80751dea052407080dd01ae1384071407580de1332006c2cf029a01d4266400b867633ec0058225059e1b3a005c01309960cec67d800b2192003419783970716050a005c4cd1eda132c67d858104320b3c2ce8f73026e09ec06c80e101be002c7b191170269057624380a2805700ac495414d89560cec2b781db18761604832854b06da0fec26840f59aae381468690351b4d038e7b681c50261000e6d680028053155c071833f01ea136c0e0802881eb03d41548cdb040104ce304830281eb0cfc16182830b023fda071c33f0379028e50380e315ba155c46980f5157e039c0258a7b014611dc56c81bb0d21028e0718add22de028a07ac0a301c62b7423d916e81c703d40af80a30266281c0258a7b01ea038c4698343063625440f78abf0b3615fc25e8fb701360c5424783a31c563a2c0ec8e1e8267196407a411da0ba30dc20683490592)) (q (ReplayFast.packedGroup 6 0x4c402bc1bb02c900fe02b803e800f015c003407b80ae01ea078c05701e1014602b80508273015c13b407780ae01da09bc0570695024e02b8092826b015c279413180ae191a094c0571369049e02b84368093015c024412580ae3e3a091c0571585047602b8a4c822b015c505411380ae21ba087c0571105042e02b88ea81ff015c4f340fd80ae275a07cc057140103de02b8a9281e7015c56a40ef80ae297a076c05715cd038e02b8a4281c3015c4d640df80ae265a06ec0571391036602b898681af015c4db40d580ae254a067c05712ed032e02b88fe8193015c44b40c580ae244a061c0571269030602b8924817f015c46b40bb80ae252a025c0571199004e026805723322b54121801300ae297c30680270096090c02b802723322b543238a5f000202f400440ab89ee003a002c3ad0009028646880e71579026e1e180e70b45012e82d91a9069e0004025408787aa3fc43fb406188d6002201fc061007e0284546406180022864570803f151a002402688e523322b440738b310f161a4201fca1900c223940438ad101ce00fc4e2835f0a520592043c03f138a000400480610afa0d7c29480bb0d7a021a01fc06111ca15f4000800915c2026c01f852481370184472835f15c2000400481df050a296c294858f01fa04f406a914080c3018404d40878ce202aa01fc8e5037600fc1b9865c807f000400488e501ce2b440dd8847010e077c570858f007e10640e48af70a1e06fa05dc437233214a40078ae1090610640df849b07be1ae43fb86a31e66024a04ed1530011026e0c58ae080c3211c1a28349067a296c1678611210a0cbc004813d01363ae457080611f4e14cc35886af0cf21bdc1b4804f086e06d412886a5013a0c2204dc04f013502c62be86f481573e8c4ae40a1809a2394000800903be466456883b30156093c52d8591138a257450c804720120b2405086548157104c57b843700fe1b4476a813d2352296c2c882cd0a26099c50c40a19e263b1c21b8001233200240ef8ad10b76104c77f853308c2174a04dcf91138902666e0815481231414007408b9d163a1c22b8dbc810b022c04281251255021604280912146288a048c9dd1256022c53c83c90cbe024404bc4f9014502462bc808500be440453e408d80020022045c003010b015c53f400d801a03ca041c00d0c51020600682ae80fb00347fb4079801a098a037c00d0b6901a623b800880c7031c041405b801a44ba02bc0010ee6002202ac00d1db1010e2be804280a70b241a485d4809f003476e404d801a3b5a004c00d1dae0022010c2090211005e1d1800e8013008400489d1002e223c1428a02801300240018021141a196485189f9141e280c2a1800e8043005c0048003004223640268a4f1ad6095a026c00303761964562804f0053039c1df4021801222142be80210cbe16b401086570ce219543308ec7002e14ac297802905920d242c88c3720ba25ac77e836506c60bb4206819b0536031c020808300ae14fa014c017113e294c4c081bb06ca0da41a282b30676092c76883e701810086010852f0052227c4c0804d03de2472026c00d05be039c832847b147500a600b83c910ce154c12b40218042227c1e488668043002400b802101ce15f42d686790051010e02a806e805315f48d0826d22f2114448e8ff309f22942010c57d002e442c0dd845b0b5a04f43128f9f234237b412e834500b5005e00480030052277c4568a810afa005c542852b0da21a6c010815501ce213c53b40218052277c2be800900062a0400b8a850a5616b432f8659125a0f2451240178052002402f8a8300062a0427c892c801300a40218a87002e00245408509131e29dc01082690a01002601489df115a468c0aa84ad214a079c8b680091449010e02688df142606ec0218acb01ce0efc56d40438086014c02688df0376284c031807911e6295403489bf136a09847cf87ff1d4501e646f81bb00f20d943378ec70d8901e607284ad00520d1461982cf0a0209941d884910faa2fac2b481151355018e46f81bb057a461456d40538086013446f8029057a2bc400589bf0a5a014a021c04d1426237c01482bd15da018c578852b0102468414780791596039c0214079857a013446f802900c62bb4578852b0102427c2ba4063809a2bb403189bf11be01a452a828515b501a6167864f15b5018e02688df00520af4297805392ae0202026d0730dda1aec3a290730dda20cc4674045801601141d88052804301340108a4e80973fd43988c9880530924014806900c6466402588df14aa2bb456582c9001e0e8c17d404ba33200a4034802111b2468c562402980d2012c8cc8063005226fc46f8acb14aa0b2438a82fb0a5a0e7480e8af0809701a400b919920e61b9c34c901d00960e7444f823f147501a60318069142501d680e83f50fcd01a600785071215018e0078d13063a018c50189f90006445c5068543141d018e001806300d22b5c527861511b101a668980031589018e689831d001e018c88b84f7158d018e18e800f0746018c5a582fb03de0b2448e4063919e0a5488b88da80b70b1c89f8980809f000c56b404d802e167c10a82e108f9010633686b30186042c03382e68047031c0c88082801b00347b6800d004616bc2c085b10c123b94143804d00b604bc094804117322cdc0278b8a80b7) (ReplayFast.packedGroup 6 0xde0268029000a001c5f18045090a024c2c680a50afa02c435e86a10d6e002475180be805301ac01f80910af2032c06a852f0e15005663f8e89001e3a3a004c0190e69001e8cc8005809a002401e8029135e001401b8139062e001c03d804701f2032402d8115002a01a2023c005008d00de0048029000a0c5c01b804b00120ce4024404b800a18cc07c4049801200f40028fd500dd00de01b8114805300a407c800502820452014c049001200f4002804b03d600a4062404b809a002401e8049135e001436886bd0db6180478687070d9a04e446a8ae9067204dc163824f0166004c2ce80c0809302ec06a8411001226bc002822f0b160d0403d401b8af610442c785d2801300240aa801b000a0214208851a803700240aa801b001205544d7800500921bdc34e884f0109002602680088037005c03e4009935e0014004804b00a2006c0028056803704e400d83bf01ad015e02b808080a3032406786bd03760232025c009135e038402580050d7a19c40dd8fa3017500a60a080d6800b001401f852b002614bc03580e1002e013406b84110052093c028406b807a0022014c03f0a5e01340144005800a004c296804d00d600f402d80e101ae043c034848700e604e413a884f0a1e05a2035c04d000a004c296800901c2035c014c10f003600a4039400b80ea12b403484cf0802013427a400588a6155c0058005010e026403c806b04ca11f2035c073012604d400c807700d6039c12780bd0239026603a87e680f312141698eb280d7035c05f808500af039c02b40379faa047201ace911b7e115c746401f81ba34f2004d09f001600fc01b80130a5600d4026801f001215c489f813d013200fc29585790b5a189403c812311fa0212004c00b006e01ac84f804d007e004c29580090133012c040c141017d002601f8013003e01e404280130a5615e42d68625003e06ec1e2848107f2002409e823b024501e601f852b0af2121c1e280fb02a901ae84f804d001600fc01b80130a5601ac09e85790dee1aec37a8f13013201e42bb804a80f3002c01f8037002614ac035813d0af21bd47898dc080d7427c026800b007e00dc009852b006a450400f833b06620b1c2bc85ad0cbe0b6c0038043009100de01a86410676092c2808ed1066615c42b582d7006e027c035819f034e0f9c03c8df280d7190c32081ac806f02dc04980350b1a3b4416b86430a66007c1db8641013e03942b582c70ae2079c04082dd00d619542429040801700dc01a850100150306254809280df001c071806f00d2104c7e082df01b207ac06040df80321ff2002cf45000903765f9800f1a7d01ee03d8112818b03e407081eb017502d605a80c50156028c2438d131262095c150886a818b000c0628d13125d03164a7848704ae0a8443440b5800601fc04880a3090e344c54482852006238441b89c0814f029c056c0ab00fe247a053c9210122295a052c0c5003e033c07f80a5007e155c06481bb1f4619dc35d80590229029600f80cf01fe0ad4039857903da13e404987a504823b3a046c6710119003e1ec800e81070f6c007407f89fe003a004c473001101d61f4800880d70fac004403980ca00e200fc06b0a66007c01a864280d701d475c80731a9e01ac1664075803e155c0648073095a00f407f821d00d626bc1e2407380e600f4067852f007e01fc03a805a80e701cc07f8083019e01ac0dd8ea30d7619dc046cfa30189020e07f807f00d601cc12b80fd006a140203fc0130a5a007c067407d8aae00fa039c0c900e600fc297804f019d01ce2ab80c880d7121c08a401f802600f400580ff007e3ae4295804f194e032200dc10f0376037a000c083000214cc03f80010a66000c00782ff09fe13dc4a740198782003a000c885010601ac00f85a50ad6006403e8ee500360234000854b142201cc0bb408da1aa152a00fc105025e3b941c6801e81073fcc097911680d701ac03e88fb0006256429785790e16028a035c00f003201f4442850500062a2452b834900d501fe17f80a2803316ac0978ee5003204ac19c868b06f101f619d88851e8601f40978f6d0c12445c1438105107a1524000848f08860c540078e9107ae3a2a03ec33b110a3d0c0018ff30b4a041441e856b0ace000404180b5001e02b40ed807f00fa0c5439d407f81461d6427b8d6a80fb0f0475a84d71cb901ae52b89c11512054450a4035a13e013c000808d067601f401e825500fe00fc00582f12016415c6d6806b203a00d4170876f020e3cfc1fb8453025203d203fc00f011a01fc00987a509ee024a03fc3450a1601fa046c07d068a0cac12580130306427c00589af007e14ac007803f007a1414078407f8002002401e80130016427c01f8eb90a561b4434d8eb9007e420c0aa91a1009501f60d1803d009e071201ec33f058600f41418cdb0d16136c0e086cb1e2900f619f807c804f3db409940138026427c01e4013804e042c00980f701ba00f40dd82430afa059407283e3024e4614076403d811a03cc01e807f01ba009c09f824280ff03bc22a8125082615ec00980f700fe042c0f180a7234101fe0778455024a090c03f813d014a004c0b980f681df15ec00980f701de0d242c884c6807b03cc0a18127007a03cc085801301ee06ec09883bf01d904c609882428287002c06e82430aae04fe00980f70216))) (q (q (ReplayFast.packedGroup 6 0xb242a582b306c619cc3328efd040a13aa006c015001e003450a895900d60574066400d802a003c2998019003a243c02d800d0022257a006c76d0019007600c8533001e0054010852b003a01ec0068080803b0054299800f00320084295801d0f66003412140218af214cc010810308bd00862bc800f015e01d200cc00f002a024400c401d85920f240f7865513b619841198efc8033243c02d88fb0a5e010a00ac00f002a295c23e801300d2274c0158a47147a05046c181cb009e228200ac533014e004c015804d0a9601141598017002a0ab4826889c802b0244043400f803e00240568015001e002403784f900e50056170800f0a6a090c00a82550692134c299883d00be152c14f82a30a4e10ec25840158692003c29a85330486152c15983630ce6199400a800912e213e447640158a96002417082bf002a0b8422c82c700b900563a4800d11d9003e055800f001201fc03e400f8692003c164857d0a7614f42c6801909ba083400a896b003a3c3436991c3221607c4010916706c619c430e84450336034c08f89bd020200e43098605082a10740a285fd01d602548244021801e163429e853b0032007478691c303e2019c26e820d002a25ac164857d0da6034c88582b700421a1c0cd8445020100860c6811f00e100762c6853d0a76003c26e801512d60d24164857d0ce61c241b28363186e064415b86d104be0b6432a85d3088a034c0804015869215f400a401986920b242be8efd002b198c33286570ce6470c1b1825f0d79003e16485350a66003c00a834908b21994339836305663e3200ac00905c201dc0428055001b416419d824b002a15b42b7856706da003200ac27d0c86416412580970ade01b2007c00f001201f2007c00f069214ec29e858d00121d8400a896b090e1a1c8b3818d00c500562eb86650e1e19cc2df836500460d8a001c12d000500462958042800f000c003808f03de228436a80cc8007007c01e8003002a00bc08d8117022200ac1e980090032007402b809d0021007600c803d0006005401790b9022e044408d802b07a60024169801d02fa00442428d40803300640108003002a045c088809c803300f400180150056046c004804b004a012400c80e7121200cc0744021802a0b4c00190b9022e044408d803d07a605f400ec3f307fa00a2001c04d002a00ac004803d003a009405380210006014427c88c88043009c525803f0042028a013c04700c2005c21a86970d3e3b1c35086790062009c44640319a0e121c018807480c322440378285140901665238d8300d100960258001002e3abc21a852b0d3e19e432f80590ebe2ca488582c703ce009404384b91245016648480330ed5007601e80e5003a004402580490032039c484828500e50066432886b10d2165c00c8017052501266ba89008023004405382090146121c0248075050a224a024c0cd010500761138225012600744134015802601642b4804907a600541fd83ef02b63a542428060810701e407380828017000c46440018002002a003c001000d017e000813a800b017c002409780020b8a02ec00100b9024e0008ee6811f0c6c002408d8b4a0012045c5990009021e0008914810b00045454083800222c2040c001151d01f6000892e80f700043f440798002055203bc0010fc901d600089e280e70004481406f80022782035c001151101a60008a2680b7000449840598b52001202ac001132100d6260803480a3000c463404b8006218a022c003113500fe0008084806700041ca89028057114400240278002021413689ce8007000c000815500b21ad435f8ec70cf20e24299800102aa06ec0818368803f22140024003800600ac002400381222502000c005063a0014000801f007a000c025401f800a00048cc803d003e251c00180ab1289007e002800100aa007c0018026803f007c2cb8001007a015402286970d3e1a8432f900910d6121c018c0191fdd007e00f8001007a01540229199040e2464490885d01b6121c00c87f31b35009e0288044803f001400083191235003e004894e800300140018091007a01540229199003e01a40138001073a0f440188e2508da349402d801911c22d2c5664001800a007c01e8001001d009e0028045233207ac06883c3004e292c18c8982804f01148cc809a803f00f48cc805503fa2f5c6688033004e2d941ea801f007e016a007c3d3001d01a601e808e80b701148cc80a080af2fcc0418d3e80a33bec6cd801710d1012e4a780ab014501260008004801f3894711800f1891011e2c6858f0145011602282970009011600280452332011c00189fa808f00140228003140a285427d8019090e45247f74045800a0c7488b8045008e434c00b804900a2121c02540518a5e0502025c9730b1e037a024c0971211011e002831d008a005c03482d307f612147454045800a466418e911713fa13e4483403f86fe04640da8345107d00f688b8004806f001400180b5014d00a6014808a806b12fc594402f844e089405c802f021900a61d4800f0069004e7f98004801721a4497891f11e62432004c0030009001e42f81ef115d00160358029000e00240028be3012601fc0614009801200a400283b10016155c0224009806e00242968013005202a40024009800a035c2c7848d00522f8c2ab8093021e016435c86a30011) (ReplayFast.packedGroup 3 0x2450a8013003e0034048801913a600ec030800312e10066004806f012201ca00ac591019a0b2428891c313b60dbc0298191081a0a4432a8f0d018e019404486d10a6214342e9801b082e0402007c3492216042432a86571d8e1984338905d186e25ac1b18365001e1034148819b018e048402082450a7d004600a808b0021005600f8036802300ac046400d802a1644299800d002611f401582f3003200841a48011048614ac4b680911211008601f8079003b005c8264019801a004c01582f308fa00542c88533003201bc042803f00f20b24243841109321adc36e850d0e1500661a4801103162812008c3490116)) (q (ReplayFast.packedGroup 2 0x60098005003e024400880010016000c435892101ce003a002c011000a02440254005800a000c00b8091003221b407380350059006600b80030a5600b42e2851a8027007c00682ff007d000600880ab0006013403f804b001221a4073801f0001000e00189090022000c4838009003a2432001c07f0122) (ReplayFast.packedGroup 1 0x4804d0022000c009857d00020144002801f10d22284006803b000e0052002c01f00220004028800301ce004c47980590005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26448 : (runProg 6 (evenMask 217) (s26448,get4 s26448 0) p26448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h52 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26448 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4498 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z5380 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6748,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3417,Z7473,Z3417,Z3417⟩⟩,⟨⟨Z194,Z4933,Z194,Z194⟩,⟨(R Z1124 u118 118),Z5626,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2401,(R Z6845 u28 28),Z2401,Z2401⟩,⟨Z3644,(R (R Z7737 u28 28) u44 44),Z3644,Z3644⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5073 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,Z5966,Z1379,Z1379⟩,⟨(R u52 Z2680 52),Z7008,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3879⟩,⟨⟨Z701,Z5214,Z701,Z701⟩,⟨Z1659,Z6302,Z1659,Z1659⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7218,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4592 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z5431 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),Z6767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3455,(R Z7522 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u102 Z293 102),Z4960,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1161 71),(R (R Z5672 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u48 (R (R (R Z2480 u40 40) u44 44) u46 46) 48) u64 64),(R Z6870 u44 44),(R (R u48 (R (R (R Z2480 u40 40) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2480 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨Z3716,Z7781,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z585 76),(R Z5097 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1475 93),Z6030,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2761,Z7075,Z2761,Z2761⟩,Z4071⟩,⟨⟨(R u71 Z736 71),(R Z5254 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R Z6434 u44 44),Z1720,Z1720⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7275,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5469,Z1023,Z1023⟩,⟨Z2187,Z6790,Z2187,Z2187⟩,⟨Z3522,Z7579,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z337 7),(R Z4998 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z5757 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u52 Z2573 52),Z6895,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3778⟩,⟨⟨Z621,(R (R Z5148 u84 84) u107 107),Z621,Z621⟩,⟨(R u126 Z1542 126),Z6114,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u120 Z2852 120),(R Z7134 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u76 Z790 76),Z5298,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,Z6606,Z1773,Z1773⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7366 u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4909 u84 84) u100 100),Z88,Z88⟩,⟨Z1092,(R Z5588 u100 100),Z1092,Z1092⟩,⟨(R (R Z2320 u46 46) u61 61),Z6817,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,Z7617,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z431 65),Z5042,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5805 u107 107),Z1341,Z1341⟩,⟨Z2652,(R Z6942 u44 44),Z2652,Z2652⟩,Z3840⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5185 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z6198,Z1614,Z1614⟩,⟨(R u121 Z2951 121),Z7185,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4165 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5346 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),Z6725,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3355,(R Z7424 u28 28),Z3355,Z3355⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4555 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5386 u90 90) u107 107),Z926,Z926⟩,⟨(R u7 Z1995 7),Z6752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4940 u90 90) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5638,Z1129,Z1129⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6852 u44 44),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3651,(R (R Z7744 u28 28) u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,Z5977,Z1387,Z1387⟩,⟨(R (R u52 Z2691 52) u56 56),Z7019,(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩,Z3883⟩,⟨⟨Z705,(R Z5235 u100 100),Z705,Z705⟩,⟨(R u1 Z1678 1),Z6322,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z3021 57),Z7226,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4614 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,Z5438,Z969,Z969⟩,⟨(R Z2131 u107 107),Z6771,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3472,(R (R Z7527 u28 28) u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z306 7),(R Z4979 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z5678 u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2518 57),Z6882,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,Z7795,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z589 76),(R Z5117 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1481 93),Z6050,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7096,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z745 71),Z5272,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u38 38),Z6462,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z3120 u128 128),Z7291,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4695,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1054 93),(R Z5476 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2207,(R Z6796 u28 28),Z2207,Z2207⟩,⟨Z3531,(R Z7588 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z387,Z5016,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5764,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2596,Z6902,Z2596,Z2596⟩,Z3803⟩,⟨⟨(R u93 Z631 93),(R Z5153 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u63 Z1560 63),Z6134,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7145,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),Z5308,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6650,Z1789,Z1789⟩,⟨Z3321,Z7398,Z3321,Z3321⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5593 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2336,Z6826,Z2336,Z2336⟩,⟨Z3609,(R Z7629 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R Z461 u12 12),Z5049,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1363 u28 28),Z5823,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2660 u116 116),(R Z6961 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3860⟩,⟨⟨Z680,(R (R Z5196 u90 90) u100 100),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6222,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2956 121),Z7194,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z866,(R (R Z5353 u90 90) u100 100),Z866,Z866⟩,⟨(R u102 Z1905 102),Z6731,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3373,Z7431,Z3373,Z3373⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5393 u90 90),Z938,Z938⟩,⟨(R u57 Z2086 57),Z6756,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,Z7498,Z3443,Z3443⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5645,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6857,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3666,(R Z7751 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5084 u84 84) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1391,Z5994,Z1391,Z1391⟩,⟨Z2725,Z7044,Z2725,Z2725⟩,(R Z4050 u84 84)⟩,⟨⟨(R u7 Z714 7),Z5241,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z6362 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7241,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z5446 u100 100),Z976,Z976⟩,⟨(R (R Z2159 u44 44) u46 46),Z6780,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z324 71),Z4986,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5693 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7819 u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u76 Z593 76),(R Z5122 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6073,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7104,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z4102⟩,⟨⟨(R u71 Z751 71),(R Z5279 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1755 102),(R Z6538 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u126 Z3206 126),Z7300,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1067 93),Z5483,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u76 Z2284 76),Z6807,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3547,(R (R Z7593 u28 28) u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R Z5023 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6922 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3811⟩,⟨⟨(R u93 Z644 93),(R (R Z5160 u84 84) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1581 93),(R Z6154 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5319 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6715,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z3326,Z7402,Z3326,Z3326⟩,Z4351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,Z5612,Z1104,Z1104⟩,⟨(R Z2346 u125 125),Z6832,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3615,Z7654,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z477 76),(R Z5060 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1369,Z5833,Z1369,Z1369⟩,⟨(R Z2664 u116 116),Z6973,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3866⟩,⟨⟨Z687,(R Z5202 u90 90),Z687,Z687⟩,⟨Z1643,Z6242,Z1643,Z1643⟩,⟨(R u121 Z2963 121),Z7203,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4183 u84 84)⟩,⟨⟨Z881,(R (R Z5358 u90 90) u100 100),Z881,Z881⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6737,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3382,(R Z7444 u28 28),Z3382,Z3382⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5406 u90 90),Z943,Z943⟩,⟨(R u57 Z2095 57),Z6761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3449,(R Z7508 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R Z269 u38 38),(R Z4954 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1146 7),(R Z5666 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),Z6863,(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64)⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z580 76),(R Z5092 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1427,Z6006,Z1427,Z1427⟩,⟨(R Z2741 u61 61),Z7059,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5248 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z6386 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3046 121),Z7262,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4643,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z983 52),(R Z5452 u100 100),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2177,Z6784,Z2177,Z2177⟩,⟨Z3512,(R Z7561 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4993 u100 100) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1203,(R Z5703 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2550 121),(R Z6891 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3760,(R Z7837 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6090,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u63 Z2840 63),Z7115,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4107⟩,⟨⟨Z772,Z5286,Z772,Z772⟩,⟨(R Z1762 u100 100),(R Z6558 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z3231 63),Z7311,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4904 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5495,Z1079,Z1079⟩,⟨Z2313,Z6811,Z2313,Z2313⟩,⟨Z3566,(R Z7601 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z421 65),Z5030,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5791 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u52 Z2623 52),(R Z6936 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3830⟩,⟨⟨Z654,(R Z5178 u84 84),Z654,Z654⟩,⟨(R u93 Z1590 93),Z6178,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2946 57),Z7171,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5340 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z6720,Z1822,Z1822⟩,⟨Z3341,(R Z7413 u28 28),Z3341,Z3341⟩,Z4364⟩⟩,⟨⟨⟨Z164,Z4927,Z164,Z164⟩,⟨Z1113,(R Z5619 u107 107),Z1113,Z1113⟩,⟨(R u126 Z2384 126),(R Z6840 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3619,(R Z7701 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R Z491 u90 90),(R Z5067 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,Z5864,Z1375,Z1375⟩,⟨(R u52 Z2670 52),(R Z6988 u44 44),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3875⟩,⟨⟨Z695,Z5209,Z695,Z695⟩,⟨(R Z1655 u128 128),Z6262,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7208,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4203⟩,⟨⟨Z909,(R Z5374 u90 90),Z909,Z909⟩,⟨(R u102 Z1959 102),Z6742,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3388,Z7461,Z3388,Z3388⟩,(R Z4491 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4506 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5382 u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3422,Z7478,Z3422,Z3422⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),Z5627,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u48 Z2402 48),Z6848,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3645,(R Z7738 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5075 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,Z5969,Z1381,Z1381⟩,⟨(R u52 Z2681 52),Z7009,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3880⟩,⟨⟨Z702,Z5216,Z702,Z702⟩,⟨(R u1 Z1663 1),(R Z6310 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7220,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4602 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5434 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),Z6768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3456,(R Z7523 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z294 u72 72),Z4961,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1163 71),(R (R Z5674 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,⟨Z3719,(R Z7783 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u76 Z586 76),(R Z5098 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1476 93),Z6034,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7078 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u71 Z739 71),(R Z5256 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,Z6438,Z1726,Z1726⟩,⟨Z3107,Z7277,Z3107,Z3107⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),Z5471,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2188,Z6792,Z2188,Z2188⟩,⟨Z3524,Z7581,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z339 7),(R Z5000 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1223 120),(R Z5759 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u52 Z2576 52),(R Z6897 u44 44),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3780⟩,⟨⟨(R Z623 u29 29),(R Z5149 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 Z1546 126),Z6118,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u120 Z2855 120),Z7138,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u76 Z796 76),Z5299,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1779,(R Z6614 u44 44),Z1779,Z1779⟩,⟨Z3317,Z7367,Z3317,Z3317⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R (R Z5589 u100 100) u107 107),Z1095,Z1095⟩,⟨Z2330,(R Z6819 u28 28),Z2330,Z2330⟩,⟨Z3574,Z7620,Z3574,Z3574⟩⟩,⟨⟨Z436,Z5043,Z436,Z436⟩,⟨Z1355,(R Z5807 u107 107),Z1355,Z1355⟩,⟨Z2657,Z6948,Z2657,Z2657⟩,Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5188 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6202,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2952 121),Z7188,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5347 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u38 38),(R Z6727 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3357,Z7425,Z3357,Z3357⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4559,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,(R (R Z5388 u90 90) u107 107),Z928,Z928⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3428,(R Z7491 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5639,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6853,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3661,(R Z7745 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z531,(R (R Z5080 u84 84) u90 90),Z531,Z531⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨Z2719,Z7021,Z2719,Z2719⟩,Z3884⟩,⟨⟨(R u7 Z707 7),Z5237,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z6334 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3022 57),Z7229,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4615 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z5439,Z971,Z971⟩,⟨Z2136,Z6773,Z2136,Z2136⟩,⟨Z3489,(R Z7528 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z314 7),(R Z4982 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5681 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7799 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5118 u84 84) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1487 93),(R Z6062 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2777 62),(R Z7097 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4091⟩,⟨⟨(R u71 Z746 71),Z5273,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1743 102),Z6466,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7293,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),(R Z5477 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2209,Z6797,Z2209,Z2209⟩,⟨Z3534,(R Z7589 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z389 1),Z5017,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5766,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6906,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3805⟩,⟨⟨(R u93 Z635 93),(R Z5155 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u63 Z1571 63),Z6138,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7148 u44 44),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5315 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z6690 u44 44),Z1790,Z1790⟩,⟨Z3322,Z7399,Z3322,Z3322⟩,Z4339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4916 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5594 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2342 u125 125),(R Z6829 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3611,Z7631,Z3611,Z3611⟩⟩,⟨⟨(R Z462 u12 12),Z5052,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1364 u28 28),Z5824,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2661 u116 116),Z6964,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩,⟨⟨Z683,(R Z5198 u90 90),Z683,Z683⟩,⟨Z1634,Z6230,Z1634,Z1634⟩,⟨(R u121 Z2957 121),Z7195,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4171 u84 84)⟩,⟨⟨Z875,(R (R (R Z5354 u90 90) u100 100) u107 107),Z875,Z875⟩,⟨Z1914,Z6732,Z1914,Z1914⟩,⟨Z3375,(R Z7434 u28 28),Z3375,Z3375⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4571,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5395 u90 90),Z940,Z940⟩,⟨(R u57 Z2089 57),Z6757,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,Z7501,Z3445,Z3445⟩⟩,⟨⟨Z247,(R Z4947 u90 90),Z247,Z247⟩,⟨(R u7 Z1141 7),Z5648,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6859 u44 44),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3668,(R Z7753 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5086 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1392,Z5998,Z1392,Z1392⟩,⟨Z2731,Z7046,Z2731,Z2731⟩,(R Z4051 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5242,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3032 57),(R (R Z7253 u28 28) u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4631,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z977 52),(R Z5448 u100 100),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2161 u46 46),Z6781,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3503,Z7533,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z325 71),Z4987,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5694 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2544 121),Z6888,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,(R Z7827 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z594 76),(R Z5123 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6074,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2825,Z7106,Z2825,Z2825⟩,Z4103⟩,⟨⟨Z754,(R Z5280 u107 107),Z754,Z754⟩,⟨(R u102 Z1756 102),(R Z6542 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 Z3209 126),Z7307,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4714,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,Z5484,Z1072,Z1072⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6808 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z402 1),(R Z5024 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5781,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,Z3823⟩,⟨⟨Z647,(R (R Z5163 u84 84) u107 107),Z647,Z647⟩,⟨(R u93 Z1582 93),Z6158,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2940 57),Z7157,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4140 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5321 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6716,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z3327,Z7404,Z3327,Z3327⟩,Z4352⟩⟩,⟨⟨⟨Z141,Z4922,Z141,Z141⟩,⟨Z1105,Z5613,Z1105,Z1105⟩,⟨(R Z2347 u125 125),(R Z6835 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3616,Z7657,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5061 u84 84) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,Z5853,Z1372,Z1372⟩,⟨Z2665,Z6975,Z2665,Z2665⟩,Z3868⟩,⟨⟨Z689,(R Z5203 u90 90),Z689,Z689⟩,⟨Z1644,Z6246,Z1644,Z1644⟩,⟨(R (R u121 Z2964 121) u125 125),Z7204,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4184 u84 84)⟩,⟨⟨Z882,(R (R Z5359 u90 90) u100 100),Z882,Z882⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6738 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩,(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5408 u90 90),Z954,Z954⟩,⟨(R u57 Z2097 57),Z6763,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3451,(R Z7512 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z270 u38 38),Z4956,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1148 7),(R Z5667 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6865 u44 44),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3710,(R Z7772 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5093 u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),(R Z6014 u44 44),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2743 u61 61),Z7061,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5249 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z6398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z3048 121),Z7265,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z986 52),Z5465,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2180,Z6785,Z2180,Z2180⟩,⟨Z3517,(R Z7568 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4994 u100 100),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1205 u56 56),(R Z5753 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2551 121),Z6892,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3762,(R Z7839 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5132 u84 84) u100 100),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6098,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u63 Z2842 63),(R Z7124 u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4114⟩,⟨⟨(R u48 Z774 48),Z5287,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4905 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5497,Z1082,Z1082⟩,⟨(R (R Z2316 u46 46) u61 61),Z6812,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3568,Z7612,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z422 65),Z5031,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5794 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2625,Z6937,Z2625,Z2625⟩,Z3833⟩,⟨⟨Z657,(R Z5179 u84 84),Z657,Z657⟩,⟨(R u93 Z1591 93),Z6182,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2947 57),Z7174,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4151 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5342 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1828 52),(R Z6721 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z3351,Z7416,Z3351,Z3351⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4928 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1114,(R Z5620 u107 107),Z1114,Z1114⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6841 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3620,(R Z7708 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z493,(R Z5068 u84 84),Z493,Z493⟩,⟨Z1376,Z5954,Z1376,Z1376⟩,⟨(R u52 Z2674 52),(R Z6994 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3876⟩,⟨⟨Z696,(R Z5210 u100 100),Z696,Z696⟩,⟨(R Z1656 u128 128),(R Z6278 u44 44),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7215,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4214⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5376 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6744 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3390,Z7468,Z3390,Z3390⟩,(R Z4492 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4508 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5384 u90 90) u107 107),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3424,(R Z7483 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),Z5628,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6849,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3647,(R Z7741 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1384,Z5970,Z1384,Z1384⟩,⟨(R u52 Z2682 52),Z7016,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3881⟩,⟨⟨Z703,Z5218,Z703,Z703⟩,⟨(R u1 Z1666 1),Z6314,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3018,Z7221,Z3018,Z3018⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4603 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z5435,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6769 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3458,(R Z7524 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z304 7),Z4962,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5675 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2509 57),(R Z6878 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3722,Z7786,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z587 76),(R Z5100 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1478 93),Z6042,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7085 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5268 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,Z6446,Z1732,Z1732⟩,⟨(R (R Z3118 u116 116) u128 128),Z7280,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4687,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u29 29),(R Z5473 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2202,Z6793,Z2202,Z2202⟩,⟨Z3528,(R Z7584 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z340 7),(R Z5012 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5762,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2579,Z6898,Z2579,Z2579⟩,Z3794⟩,⟨⟨(R Z625 u29 29),(R Z5151 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R u120 Z2858 120),Z7139,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5301,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1787,Z6626,Z1787,Z1787⟩,⟨Z3318,Z7370,Z3318,Z3318⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5590 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2332,Z6822,Z2332,Z2332⟩,⟨Z3575,Z7622,Z3575,Z3575⟩⟩,⟨⟨Z440,Z5045,Z440,Z440⟩,⟨Z1358,(R Z5809 u107 107),Z1358,Z1358⟩,⟨Z2658,(R Z6949 u28 28),Z2658,Z2658⟩,Z3858⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5193 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6206,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2953 121),Z7191,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4167 u84 84)⟩,⟨⟨Z859,(R Z5348 u90 90),Z859,Z859⟩,⟨(R u102 Z1902 102),Z6728,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3359,Z7427,Z3359,Z3359⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z5391 u90 90),Z932,Z932⟩,⟨(R u7 Z1997 7),(R Z6754 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3430,Z7494,Z3430,Z3430⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4943 u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5641,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u63 Z2413 63),Z6855,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3663,(R Z7748 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5082 u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨Z2720,(R Z7031 u44 44),Z2720,Z2720⟩,Z3885⟩,⟨⟨(R u7 Z710 7),(R Z5238 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7231,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4616 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5444 u100 100),Z973,Z973⟩,⟨Z2145,Z6776,Z2145,Z2145⟩,⟨Z3498,(R Z7530 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z316 7),Z4983,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5682 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2538 121),Z6885,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R Z7812 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u76 Z591 76),(R Z5119 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1490 93),Z6066,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 Z2781 62),Z7098,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4098⟩,⟨⟨(R u71 Z748 71),Z5275,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1744 102),(R Z6478 u44 44),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7297 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4702,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R Z5479 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2210 u44 44),Z6799,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z392 1),Z5019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z5774,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6910,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3806⟩,⟨⟨(R u93 Z637 93),(R (R Z5157 u84 84) u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1574 u29 29),Z6142,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2935 57),Z7152,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5317 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z6713,Z1791,Z1791⟩,⟨Z3323,Z7400,Z3323,Z3323⟩,Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4917 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5596 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2344 u125 125),Z6830,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3613,(R Z7649 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5057 u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),Z5826,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2662 u116 116),Z6968,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3863⟩,⟨⟨Z684,(R (R Z5199 u90 90) u107 107),Z684,Z684⟩,⟨Z1637,Z6234,Z1637,Z1637⟩,⟨(R u121 Z2961 121),(R Z7198 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4172 u84 84)⟩,⟨⟨Z877,(R (R Z5355 u90 90) u100 100),Z877,Z877⟩,⟨(R Z1923 u103 103),Z6733,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3376,Z7437,Z3376,Z3376⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5403 u90 90),Z941,Z941⟩,⟨(R u57 Z2091 57),Z6758,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3446,(R Z7502 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z261,(R Z4948 u90 90),Z261,Z261⟩,⟨(R u7 Z1143 7),(R (R Z5663 u100 100) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6860,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3670,(R (R Z7763 u28 28) u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z578 76),(R Z5089 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1393,Z6001,Z1393,Z1393⟩,⟨Z2735,Z7052,Z2735,Z2735⟩,(R Z4052 u84 84)⟩,⟨⟨(R u7 Z719 7),Z5243,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3033 57),(R Z7254 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z980 52),(R Z5449 u100 100),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6782,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z327 71),Z4989,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5696 u100 100),Z1193,Z1193⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3758,(R Z7829 u44 44),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z595 76),(R Z5125 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6078,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u63 Z2836 63),Z7109,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4104⟩,⟨⟨Z758,(R Z5281 u107 107),Z758,Z758⟩,⟨(R u102 Z1757 102),(R Z6546 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7309,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5486,Z1076,Z1076⟩,⟨Z2295,Z6809,Z2295,Z2295⟩,⟨Z3563,(R Z7596 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z415 65),(R Z5025 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5784,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u52 Z2619 52),Z6925,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3824⟩,⟨⟨Z652,(R Z5168 u84 84),Z652,Z652⟩,⟨Z1584,Z6166,Z1584,Z1584⟩,⟨(R u57 Z2941 57),Z7160,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5323 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6718,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z3333,Z7408,Z3333,Z3333⟩,Z4362⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4924,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1107,Z5615,Z1107,Z1107⟩,⟨(R u126 Z2380 126),Z6836,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3617,(R Z7669 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z481 76),(R Z5063 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,Z5855,Z1373,Z1373⟩,⟨(R u52 Z2668 52),Z6976,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3873⟩,⟨⟨Z690,(R Z5204 u90 90),Z690,Z690⟩,⟨Z1649,(R Z6254 u28 28),Z1649,Z1649⟩,⟨Z2965,(R Z7205 u28 28),Z2965,Z2965⟩,(R Z4191 u90 90)⟩,⟨⟨Z887,(R (R Z5361 u90 90) u100 100),Z887,Z887⟩,⟨(R u102 Z1955 102),Z6740,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3385,Z7454,Z3385,Z3385⟩,(R (R Z4480 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4590 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5410 u90 90),Z958,Z958⟩,⟨(R u57 Z2100 57),Z6764,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3452,Z7513,Z3452,Z3452⟩⟩,⟨⟨(R u102 Z291 102),(R Z4957 u107 107),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1149 7),(R Z5668 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),Z6866,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,⟨Z3713,(R Z7778 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z582 76),(R Z5094 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z6018,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2744 u61 61),(R Z7072 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4062⟩,⟨⟨(R u7 Z725 7),(R Z5252 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z6410 u28 28),Z1712,Z1712⟩,⟨(R u121 Z3059 121),Z7272,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z989 52),Z5467,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2183,Z6786,Z2183,Z2183⟩,⟨Z3519,Z7575,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z335 7),(R Z4996 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),(R Z5755 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩,Z3763⟩,⟨⟨Z599,(R (R Z5133 u84 84) u100 100),Z599,Z599⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6106,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u63 Z2843 63),(R Z7129 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4115⟩,⟨⟨(R Z779 u12 12),Z5288,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1767,(R Z6586 u44 44),Z1767,Z1767⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7354 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4906 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5501,Z1088,Z1088⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6814 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,(R Z7614 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z424 65),Z5032,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R Z5802 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2626,Z6939,Z2626,Z2626⟩,Z3835⟩,⟨⟨Z663,(R Z5181 u84 84),Z663,Z663⟩,⟨(R Z1604 u127 127),Z6186,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7179,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5343 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1834 52),Z6723,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z3352,(R Z7419 u44 44),Z3352,Z3352⟩,Z4431⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4931,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1116,(R Z5621 u107 107),Z1116,Z1116⟩,⟨(R u126 Z2393 126),(R Z6842 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,(R Z7714 u44 44),Z3633,Z3633⟩⟩,⟨⟨Z509,(R Z5069 u84 84),Z509,Z509⟩,⟨Z1377,Z5958,Z1377,Z1377⟩,⟨(R u52 Z2675 52),Z7002,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3877⟩,⟨⟨Z699,Z5212,Z699,Z699⟩,⟨(R Z1657 u128 128),Z6294,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7216,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4215⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5377 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6745,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3413,(R Z7470 u44 44),Z3413,Z3413⟩,(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4554 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R (R Z5385 u90 90) u107 107),Z922,Z922⟩,⟨(R u7 Z1993 7),Z6751,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3425,Z7487,Z3425,Z3425⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),Z5630,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6850,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3649,(R Z7742 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5078 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,Z5974,Z1386,Z1386⟩,⟨(R u52 Z2686 52),(R Z7018 u44 44),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3882⟩,⟨⟨Z704,Z5220,Z704,Z704⟩,⟨(R u1 Z1672 1),Z6318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7224,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4606 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5437,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2128 121),Z6770,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3470,(R Z7525 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z305 7),Z4964,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z5676 u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2512 57),(R Z6880 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R Z7791 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5115 u84 84) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1479 93),Z6046,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7088,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z742 71),Z5271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u38 38),(R Z6454 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7287 u44 44),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1051 93),(R Z5475 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2204,Z6795,Z2204,Z2204⟩,⟨Z3530,Z7585,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z342 7),Z5015,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z5763,Z1235,Z1235⟩,⟨Z2585,Z6900,Z2585,Z2585⟩,Z3801⟩,⟨⟨(R u93 Z628 93),(R Z5152 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1558,(R Z6130 u28 28),Z1558,Z1558⟩,⟨(R (R Z2877 u103 103) u127 127),Z7144,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z811,Z5305,Z811,Z811⟩,⟨Z1788,(R Z6638 u44 44),Z1788,Z1788⟩,⟨Z3319,(R Z7392 u44 44),Z3319,Z3319⟩,Z4331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5592 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3579,(R Z7627 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z459,Z5047,Z459,Z459⟩,⟨(R Z1362 u28 28),(R Z5812 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2659,(R Z6955 u44 44),Z2659,Z2659⟩,Z3859⟩,⟨⟨Z679,(R Z5195 u90 90),Z679,Z679⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6218 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2955 121),(R Z7192 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z864,(R Z5350 u90 90),Z864,Z864⟩,⟨(R u102 Z1903 102),Z6730,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3372,(R Z7430 u44 44),Z3372,Z3372⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5392 u90 90),Z935,Z935⟩,⟨Z2083,Z6755,Z2083,Z2083⟩,⟨Z3441,Z7495,Z3441,Z3441⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4944 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5643,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6856,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3665,(R (R Z7750 u28 28) u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5083 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1390,(R Z5990 u28 28),Z1390,Z1390⟩,⟨Z2722,Z7035,Z2722,Z2722⟩,Z3886⟩,⟨⟨(R u7 Z713 7),Z5239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6354,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7235,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4626,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z974 52),(R (R Z5445 u100 100) u107 107),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6779,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3500,Z7531,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z317 7),Z4985,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5685 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7814 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z592 76),(R Z5121 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6070,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u62 Z2790 62),Z7100,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4099⟩,⟨⟨(R u71 Z749 71),(R Z5277 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z6534 u28 28),Z1746,Z1746⟩,⟨(R u126 Z3205 126),Z7298,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4703,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),Z5482,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2212 u44 44),Z6806,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z396 1),(R Z5021 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5775,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2611 u118 118),Z6916,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3808⟩,⟨⟨(R u93 Z641 93),(R (R Z5159 u84 84) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1580 93),Z6146,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2936 57),(R Z7154 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4132 u84 84)⟩,⟨⟨(R u1 Z825 1),(R (R Z5318 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6714,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3324,(R Z7401 u28 28),Z3324,Z3324⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5611,Z1103,Z1103⟩,⟨(R Z2345 u125 125),Z6831,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3614,Z7653,Z3614,Z3614⟩⟩,⟨⟨Z473,(R Z5058 u84 84),Z473,Z473⟩,⟨(R Z1366 u28 28),Z5830,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2663 u116 116),Z6970,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3864⟩,⟨⟨Z686,(R Z5200 u90 90),Z686,Z686⟩,⟨Z1638,Z6238,Z1638,Z1638⟩,⟨(R u121 Z2962 121),Z7202,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4182 u84 84)⟩,⟨⟨Z879,(R (R Z5357 u90 90) u100 100),Z879,Z879⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6735,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3378,(R Z7440 u44 44),Z3378,Z3378⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R Z5404 u90 90),Z942,Z942⟩,⟨(R u57 Z2093 57),(R Z6760 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3447,Z7505,Z3447,Z3447⟩⟩,⟨⟨Z268,(R Z4950 u90 90),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5664 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6862,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3707,(R (R Z7765 u28 28) u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5090 u84 84) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),Z6002,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2740 u61 61),(R Z7058 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4055⟩,⟨⟨(R u7 Z720 7),Z5245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z6378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3034 57),Z7258,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4265 u90 90) u100 100)⟩⟩,⟨⟨⟨Z35,Z4642,Z35,Z35⟩,⟨Z982,(R Z5450 u100 100),Z982,Z982⟩,⟨Z2164,(R Z6783 u28 28),Z2164,Z2164⟩,⟨Z3506,(R Z7548 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z328 71),(R Z4992 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,(R Z5700 u100 100),Z1196,Z1196⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,Z7831,Z3759,Z3759⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5128 u84 84) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6086 u44 44),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 Z2839 63),(R Z7114 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4106⟩,⟨⟨Z761,(R Z5283 u107 107),Z761,Z761⟩,⟨Z1758,(R (R Z6554 u28 28) u44 44),Z1758,Z1758⟩,⟨(R u63 Z3228 63),(R Z7310 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨Z2310,Z6810,Z2310,Z2310⟩,⟨Z3564,Z7598,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z418 65),(R Z5027 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5790 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u52 Z2620 52),Z6932,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3825⟩,⟨⟨Z653,(R Z5170 u84 84),Z653,Z653⟩,⟨Z1585,Z6174,Z1585,Z1585⟩,⟨(R u57 Z2945 57),(R Z7167 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5325 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1821 52),Z6719,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z3339,Z7412,Z3339,Z3339⟩,Z4363⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4925 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,(R Z5617 u107 107),Z1108,Z1108⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6839 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3618,Z7698,Z3618,Z3618⟩⟩,⟨⟨Z484,(R (R Z5064 u84 84) u107 107),Z484,Z484⟩,⟨Z1374,Z5858,Z1374,Z1374⟩,⟨(R u52 Z2669 52),Z6979,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3874⟩,⟨⟨Z692,(R Z5206 u90 90),Z692,Z692⟩,⟨(R Z1654 u128 128),Z6258,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7206,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4195⟩,⟨⟨Z897,(R (R Z5373 u90 90) u107 107),Z897,Z897⟩,⟨(R u102 Z1957 102),Z6741,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3386,(R Z7457 u44 44),Z3386,Z3386⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4591 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5413 u90 90),Z961,Z961⟩,⟨(R u121 Z2115 121),Z6766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3454,Z7515,Z3454,Z3454⟩⟩,⟨⟨(R u102 Z292 102),Z4958,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1158 71),(R Z5670 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64),Z6868,(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u44 44) 48) u64 64)⟩,⟨Z3715,Z7779,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z584 76),(R Z5096 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6026,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2745 u61 61),Z7073,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4063⟩,⟨⟨(R u71 Z733 71),(R Z5253 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,Z6422,Z1714,Z1714⟩,⟨Z3071,(R Z7274 u44 44),Z3071,Z3071⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z991 u28 28),Z5468,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2185,Z6787,Z2185,Z2185⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z336 7),(R Z4997 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),(R Z5756 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u52 Z2572 52),Z6894,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3764⟩,⟨⟨(R Z620 u29 29),(R (R Z5136 u84 84) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1541 126),Z6110,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2848 u56 56),(R Z7130 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4116⟩,⟨⟨(R u76 Z785 76),Z5290,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1770,Z6602,Z1770,Z1770⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7355 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4319⟩⟩,⟨⟨⟨Z87,(R Z4908 u84 84),Z87,Z87⟩,⟨Z1089,Z5504,Z1089,Z1089⟩,⟨(R (R Z2319 u46 46) u61 61),Z6815,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,Z7615,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z428 65),Z5034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5803 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2632,Z6940,Z2632,Z2632⟩,Z3837⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5183 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R Z6194 u28 28),Z1606,Z1606⟩,⟨(R u121 Z2949 121),Z7181,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5344 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6724,Z1871,Z1871⟩,⟨Z3353,Z7420,Z3353,Z3353⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4932,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1119,(R Z5623 u107 107),Z1119,Z1119⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6844 u28 28) u44 44),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3642,(R Z7727 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R Z514 u12 12),(R Z5071 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,Z5962,Z1378,Z1378⟩,⟨(R u52 Z2676 52),(R Z7005 u44 44),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3878⟩,⟨⟨Z700,(R Z5213 u107 107),Z700,Z700⟩,⟨(R Z1658 u128 128),Z6298,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4219 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5378 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6747,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3415,Z7471,Z3415,Z3415⟩,(R Z4495 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26448 ok26448)
