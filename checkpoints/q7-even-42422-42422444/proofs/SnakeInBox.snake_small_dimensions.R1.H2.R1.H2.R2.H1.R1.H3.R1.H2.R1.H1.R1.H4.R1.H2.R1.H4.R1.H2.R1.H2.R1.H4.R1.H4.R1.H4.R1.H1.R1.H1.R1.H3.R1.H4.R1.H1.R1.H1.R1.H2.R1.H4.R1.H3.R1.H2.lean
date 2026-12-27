import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s23108 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565197140020) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 16845471756) (lf 12013887651) (lf 12013887651)) (node (lf 62127843434569) (lf 91270202834976) (lf 62127843434569) (lf 62127843434569)) (lf 3162383)) (node (node (lf 221195) (lf 123156845903916) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1130525562998865952) (lf 11879702699) (lf 11879702699)) (lf 123709622395033) (lf 3391829)) (node (node (lf 10403111059) (lf 136354475720824) (lf 10403111059) (lf 10403111059)) (node (lf 417835) (lf 1130517869235929162) (lf 417835) (lf 417835)) (lf 1892455) (lf 12215091335)) (node (node (lf 7969714099905612644488) (lf 15034171498) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1646665) (lf 96766150443016) (lf 1646665) (lf 1646665)) (lf 2056371) (lf 136354475368568))) (node (node (node (lf 1204363) (lf 136351656935544) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 1130517865612050452) (lf 12148056197) (lf 12148056197)) (node (lf 8855446076609906933904) (lf 93469494558756) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3211553)) (node (node (lf 11611119757) (lf 963875885453852724) (lf 11611119757) (lf 11611119757)) (node (lf 132503030849709) (lf 1130496976098770982) (lf 132503030849709) (lf 132503030849709)) (lf 6376054863) (lf 3441003)) (node (node (lf 810733704834072708) (lf 1117002671636545608) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1153027620096835744) (lf 1130534362850115672) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 1630363545429098538) (lf 100067638829108)) (node (node (lf 88521223348365) (lf 1080990361923174502) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502125705) (lf 82472767504396) (lf 119310502125705) (lf 119310502125705)) (lf 16712130775) (lf 1008900884731887640))) (node (node (node (lf 4630814725) (lf 136354072854648) (lf 4630814725) (lf 4630814725)) (node (lf 1450151) (lf 1130514567211335702) (lf 1450151) (lf 1450151)) (node (lf 1761367) (lf 7969885249331675054128) (lf 1761367) (lf 1761367)) (lf 3440941)) (node (node (lf 1695903) (lf 1117015864970772532) (lf 1695903) (lf 1695903)) (node (lf 417811) (lf 1130517867088445482) (lf 417811) (lf 417811)) (lf 123710025179297) (lf 3539321)) (node (node (lf 6715326495144419672198) (lf 1117018064799334500) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6778593349) (lf 7305577260705321746440) (lf 6778593349) (lf 6778593349)) (lf 131957436235950) (lf 15033876615)) (node (node (lf 1318945) (lf 1130496974085505032) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 8191075026037589147668) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105533) (lf 1116992773347541016))) (node (node (node (lf 581639) (lf 123157517533228) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1130517866014703642) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973401673) (lf 130855172161606) (lf 5973401673) (lf 5973401673)) (lf 3473723)) (node (node (lf 11879456909) (lf 119860190691400) (lf 11879456909) (lf 11879456909)) (node (lf 12282388631) (lf 1130534360165761072) (lf 12282388631) (lf 12282388631)) (lf 15504023779) (lf 85772108652568)) (node (node (lf 119307280507029) (lf 1117015866312949832) (lf 119307280507029) (lf 119307280507029)) (node (lf 56630687948871) (lf 7969714090555602108424) (lf 56630687948871) (lf 56630687948871)) (lf 1153054011731607728) (lf 123158725189704)) (node (node (lf 8264866511433774596240) (lf 1130485979237498892) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449731147) (lf 91269531746326) (lf 7449731147) (lf 7449731147)) (lf 3293443) (lf 123159933288472)))) (node (node (node (node (lf 286739) (lf 98966516351028) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 1103469879568367636) (lf 29140078338083) (lf 29140078338083)) (node (lf 12396716465226540187664) (lf 8191237162221244547104) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293455)) (node (node (lf 1269899) (lf 1035922479409578028) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1130494776941264932) (lf 16040452267) (lf 16040452267)) (lf 1117015867454570648) (lf 3342687)) (node (node (lf 14161240211) (lf 126456051875942) (lf 14161240211) (lf 14161240211)) (node (lf 12953559197) (lf 16845979722) (lf 12953559197) (lf 12953559197)) (lf 131407143526599) (lf 109961632350215)) (node (node (lf 120407194837147) (lf 1080989269525135460) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933703852103) (lf 7969885227341442498568) (lf 48933703852103) (lf 48933703852103)) (lf 9224480056518695862450) (lf 1117019159478976523))) (node (node (node (lf 1597587) (lf 15033958556) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 16845537300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698602707) (lf 8191246171619522560036) (lf 14698602707) (lf 14698602707)) (lf 3195173)) (node (node (lf 1187979) (lf 1035933479491911732) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 1130517866820010022) (lf 12953460909) (lf 12953460909)) (lf 123710025195679) (lf 3408241)) (node (node (lf 10256777027746147745798) (lf 15034171584) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 16443621486) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 1026919677798285323)) (node (node (lf 720662262378037388) (lf 1103458883646619656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119311039013001) (lf 7969759128750899150860) (lf 119311039013001) (lf 119311039013001)) (lf 2039929) (lf 864790094702608408))) (node (node (node (lf 13221568645) (lf 1080990364876013670) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 1130525562327777302) (lf 1351817) (lf 1351817)) (node (lf 52232641372183) (lf 108864805060676) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 1140957193) (lf 9150620987438333214772) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 16845717546) (lf 12282388627) (lf 12282388627)) (lf 123709622460577) (lf 3359103)) (node (node (lf 7896026205551422750854) (lf 131954281152618) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369543875) (lf 81372987424776) (lf 15369543875) (lf 15369543875)) (lf 131407076245678) (lf 131953610252400)) (node (node (lf 158331889188880) (lf 1103490769484300296) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027366541) (lf 7305793440084505690132) (lf 14027366541) (lf 14027366541)) (lf 210014640652382) (lf 105563317682200))) (node (node (node (lf 1630343) (lf 119859653738540) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458404) (lf 16845586458) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106505241) (lf 122060286967896) (lf 48934106505241) (lf 48934106505241)) (lf 3211591)) (node (node (lf 11879587985) (lf 1117002670965456968) (lf 11879587985) (lf 11879587985)) (node (lf 1499317) (lf 1130525565414785092) (lf 1499317) (lf 1499317)) (lf 15504007331) (lf 105563317919768)) (node (node (lf 10268893321) (lf 1117002666804592712) (lf 10268893321) (lf 10268893321)) (node (lf 98531217821735768159698950) (lf 7305649318299359805448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1666396739890462770) (lf 123159664312331)) (node (node (lf 2617548835) (lf 1130493675819008012) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 107762206408726) (lf 14027448523) (lf 14027448523)) (lf 3514795) (lf 1117015863091724312)))) (node (node (node (node (lf 1138821) (lf 109963377868872) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1130494775867523092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206729) (lf 8191246169420499304480) (lf 15101206729) (lf 15101206729)) (lf 3227927)) (node (node (lf 9887652990688889487364) (lf 900819993112412212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1130500274499485732) (lf 62125695672337) (lf 62125695672337)) (lf 122610245066955) (lf 3424613)) (node (node (lf 86321931657363) (lf 136351656640618) (lf 86321931657363) (lf 86321931657363)) (node (lf 864795044384964764) (lf 16443375696) (lf 864795044384964764) (lf 864795044384964764)) (lf 1108016365720846502) (lf 126454307283046)) (node (node (lf 981870491076804746) (lf 131956025983082) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933166948361) (lf 111059801817096) (lf 48933166948361) (lf 48933166948361)) (lf 2023543) (lf 105563586494488))) (node (node (node (lf 1409359877) (lf 119860190478408) (lf 1409359877) (lf 1409359877)) (node (lf 161635054706694) (lf 1130491477466808342) (lf 161635054706694) (lf 161635054706694)) (node (lf 14698569875) (lf 108862791794726) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 1695889) (lf 1008916279773954100) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 16443031590) (lf 132504104607917) (lf 132504104607917)) (lf 122610245099679) (lf 3391859)) (node (node (lf 87421443301523) (lf 131956026638448) (lf 87421443301523) (lf 87421443301523)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (lf 7584211023) (lf 1080962875944468532)) (node (node (lf 846764701413179532) (lf 1103464381204840456) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 972891882211819656) (lf 7969885229540465754124) (lf 972891882211819656) (lf 972891882211819656)) (lf 25233924184) (lf 9150395792063801491480))) (node (node (node (lf 11074183301) (lf 7379508371979579588652) (lf 11074183301) (lf 11074183301)) (node (lf 7181017131) (lf 1130491477735243802) (lf 7181017131) (lf 7181017131)) (node (lf 122609976533143) (lf 122058944790596) (lf 122609976533143) (lf 122609976533143)) (lf 3391797)) (node (node (lf 2214731785) (lf 14631305398) (lf 2214731785) (lf 2214731785)) (node (lf 169328347856916) (lf 1130514568956166192) (lf 169328347856916) (lf 169328347856916)) (lf 1013431976446263456) (lf 94567060045835)) (node (node (lf 48929945346069) (lf 1008923977697640520) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369543813) (lf 8191029983444245594120) (lf 15369543813) (lf 15369543813)) (lf 202317723713584) (lf 109964048785480)) (node (node (lf 123708011454623) (lf 1130517864806744072) (lf 123708011454623) (lf 123708011454623)) (node (lf 13960249484) (lf 111060607123476) (lf 13960249484) (lf 13960249484)) (lf 17248952545) (lf 9150485864056349065240))) (node (node (node (lf 79791760533807327459983364) (lf 1116998272247857196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1130500274231050272) (lf 97318390292621) (lf 97318390292621)) (lf 8120901657) (lf 3457353)) (node (node (lf 1204243) (lf 15034171574) (lf 1204243) (lf 1204243)) (node (lf 2039991) (lf 1130517868967493702) (lf 2039991) (lf 2039991)) (lf 195719848542244) (lf 119856969080856)) (node (node (lf 10805780629) (lf 1117015867252473942) (lf 10805780629) (lf 10805780629)) (node (lf 127008023060679) (lf 90169080578056) (lf 127008023060679) (lf 127008023060679)) (lf 2007251) (lf 15034171531)) (node (node (lf 3422871587) (lf 1103478675124649996) (lf 3422871587) (lf 3422871587)) (node (lf 13893198023) (lf 8191291199919214952470) (lf 13893198023) (lf 13893198023)) (lf 3227913) (lf 9150620972045170425880)))) (node (node (node (node (lf 1138823) (lf 125356540657764) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1103489670777962516) (lf 125905692565667) (lf 125905692565667)) (node (lf 16174948497) (lf 8191327234213792120864) (lf 16174948497) (lf 16174948497)) (lf 3195163)) (node (node (lf 11611021453) (lf 1026920782679015476) (lf 11611021453) (lf 11611021453)) (node (lf 1369155862660481040) (lf 1103500666968145956) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1126021967331868826) (lf 3424615)) (node (node (lf 6641530511650192507012) (lf 1026930679088971848) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460897) (lf 1130525566756962392) (lf 12953460897) (lf 12953460897)) (lf 9076870067985174806694) (lf 100067101990956)) (node (node (lf 103914654638235) (lf 1035953265735155812) (lf 103914654638235) (lf 103914654638235)) (node (lf 119310502125765) (lf 8781623031379431981064) (lf 119310502125765) (lf 119310502125765)) (lf 974951) (lf 1116978479696379928))) (node (node (node (lf 2483134469) (lf 1035945572509204566) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1103489670912180246) (lf 15503581351) (lf 15503581351)) (node (lf 729157) (lf 96768432144426) (lf 729157) (lf 729157)) (lf 3195179)) (node (node (lf 1302663) (lf 123159933517876) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 1130500274902138922) (lf 16174686353) (lf 16174686353)) (lf 1008928926440472734) (lf 3424633)) (node (node (lf 118209782161559) (lf 15033958506) (lf 118209782161559) (lf 118209782161559)) (node (lf 15235375299) (lf 7453115184498247565320) (lf 15235375299) (lf 15235375299)) (lf 7449927759) (lf 12886392843)) (node (node (lf 10671579287) (lf 1130491476527284232) (lf 10671579287) (lf 10671579287)) (node (lf 1486246156383641610) (lf 7969669061156398088212) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 2056411) (lf 119858982486040))) (node (node (node (lf 1105927) (lf 105565331488812) (lf 1105927) (lf 1105927)) (node (lf 95669055742090) (lf 1130500273828397082) (lf 95669055742090) (lf 95669055742090)) (node (lf 9076770979996205891734) (lf 8191291226307494019142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522869)) (node (node (lf 5436088337) (lf 12886392938) (lf 5436088337) (lf 5436088337)) (node (lf 12685058213) (lf 1130522265537675312) (lf 12685058213) (lf 12685058213)) (lf 1859683) (lf 9060565003)) (node (node (lf 18143619751945) (lf 9150548940839411433544) (lf 18143619751945) (lf 18143619751945)) (node (lf 56629748359235) (lf 7969687068957837836296) (lf 56629748359235) (lf 56629748359235)) (lf 141303419117745) (lf 131954281341040)) (node (node (lf 123705863938193) (lf 16442785800) (lf 123705863938193) (lf 123705863938193)) (node (lf 6376005711) (lf 130851816718356) (lf 6376005711) (lf 6376005711)) (lf 3195139) (lf 8486466127796380549144))) (node (node (node (lf 13490069641) (lf 9150548925446248644652) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 1130514567882424352) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709622509721) (lf 3178833)) (node (node (lf 10134659219) (lf 125359359443044) (lf 10134659219) (lf 10134659219)) (node (lf 1581209) (lf 1130525565549002822) (lf 1581209) (lf 1581209)) (lf 134155788370116) (lf 1116976278524854279)) (node (node (lf 10805780617) (lf 9150621006130030886998) (lf 10805780617) (lf 10805780617)) (node (lf 8486430125394151096454) (lf 7305676339897124077576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023635) (lf 126458870685798)) (node (node (lf 12013838499) (lf 1130514566540247052) (lf 12013838499) (lf 12013838499)) (node (lf 16040714439) (lf 122055857782806) (lf 16040714439) (lf 16040714439)) (lf 3195149) (lf 100067102130220))))) (node (node (node (node (node (lf 286725) (lf 900818891990171700) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1130534357749841932) (lf 15235113123) (lf 15235113123)) (node (lf 1513254010252492816) (lf 96767761055776) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211535)) (node (node (lf 352267) (lf 1080987067414872108) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 16442982432) (lf 11879702695) (lf 11879702695)) (lf 136904298930329) (lf 3490133)) (node (node (lf 12013723795) (lf 125356540248164) (lf 12013723795) (lf 12013723795)) (node (lf 352283) (lf 1130522267282505802) (lf 352283) (lf 352283)) (lf 61029808136231) (lf 12215091339)) (node (node (lf 1269787) (lf 131956429504624) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 8191237149027105013768) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 1035953265466703883))) (node (node (node (lf 1335435) (lf 109964048957512) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 1103500665894404116) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 7969786163542802956324) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 6346382602072256233604) (lf 119859653804084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 1130500274633703462) (lf 12953460911) (lf 12953460911)) (lf 192420910907470) (lf 3457387)) (node (node (lf 810733705035423876) (lf 1026938375670366294) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1597507) (lf 16443490398) (lf 1597507) (lf 1597507)) (lf 1630363545428901930) (lf 105565196967988)) (node (node (lf 103914654638229) (lf 1117019159479009382) (lf 103914654638229) (lf 103914654638229)) (node (lf 119311039013061) (lf 87970325725196) (lf 119311039013061) (lf 119311039013061)) (lf 16577781975) (lf 8412490000317058220056))) (node (node (node (lf 9463472261) (lf 131956428996720) (lf 9463472261) (lf 9463472261)) (node (lf 1368201) (lf 1130517865746268182) (lf 1368201) (lf 1368201)) (node (lf 52232775721031) (lf 108863462883376) (lf 52232775721031) (lf 52232775721031)) (lf 3457325)) (node (node (lf 1695919) (lf 8855464075059188760628) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 1130522265135022122) (lf 12148170915) (lf 12148170915)) (lf 141302345490641) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 126456722964582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6778560517) (lf 7674512142180183867400) (lf 6778560517) (lf 6778560517)) (lf 1080995317645164718) (lf 15033876491)) (node (node (lf 158331889188880) (lf 1103478674856214536) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027415749) (lf 87970862596116) (lf 14027415749) (lf 14027415749)) (lf 2007229) (lf 963875883574804504))) (node (node (node (lf 1122439) (lf 100067101720620) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1130522264061280282) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901719) (lf 118760812511306) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 14026940557) (lf 123158725574728) (lf 14026940557) (lf 14026940557)) (node (lf 16577388695) (lf 1103490773510832196) (lf 16577388695) (lf 16577388695)) (lf 15369789635) (lf 774702707851493400)) (node (node (lf 88520954929289) (lf 1035937872572366920) (lf 88520954929289) (lf 88520954929289)) (node (lf 98530627489893313900199942) (lf 8191075019440519381000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753663295664) (lf 1117002667811340360)) (node (node (lf 8265006124671624773776) (lf 1130488178260787212) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989319) (lf 7305793441184017317910) (lf 6375989319) (lf 6375989319)) (lf 3318163) (lf 119856968843288)))) (node (node (node (node (lf 548899) (lf 1080962877085319220) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 1130491477332590612) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027448521) (lf 107762877497376) (lf 14027448521) (lf 14027448521)) (lf 3326223)) (node (node (lf 1400971) (lf 8855473077860397006892) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 1103475378200330276) (lf 16040452263) (lf 16040452263)) (lf 1117012018962432152) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1080990366620844134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 1130534361910591562) (lf 12685058221) (lf 12685058221)) (lf 135805726941383) (lf 117658214260822)) (node (node (lf 120407060603027) (lf 1117018066544164964) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120453641) (lf 8191246156226359771144) (lf 44535120453641) (lf 44535120453641)) (lf 2040053) (lf 774704908015599640))) (node (node (node (lf 1597603) (lf 12886179946) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1130534358286712852) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 108862657576996) (lf 14430134467) (lf 14430134467)) (lf 3309861)) (node (node (lf 1187975) (lf 105565196730420) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1103500667102363686) (lf 11879686289) (lf 11879686289)) (lf 123710025162959) (lf 3457393)) (node (node (lf 1252047977019793426) (lf 125358956871780) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 13624713411) (lf 16846274670) (lf 13624713411) (lf 13624713411)) (lf 62129856929895) (lf 1035926877187244043)) (node (node (lf 846764701413228692) (lf 1130480481410842632) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 972891882211819716) (lf 93467883945996) (lf 972891882211819716) (lf 972891882211819716)) (lf 206716307161176) (lf 1008905282778464280))) (node (node (node (lf 10000375941) (lf 131951865233514) (lf 10000375941) (lf 10000375941)) (node (lf 1450121) (lf 16442900502) (lf 1450121) (lf 1450121)) (node (lf 122610110881991) (lf 8191291225207982391364) (lf 122610110881991) (lf 122610110881991)) (lf 3260721)) (node (node (lf 2214731789) (lf 9150666023434607001652) (lf 2214731789) (lf 2214731789)) (node (lf 819754100241744018) (lf 1130534359763107882) (lf 819754100241744018) (lf 819754100241744018)) (lf 141302345441441) (lf 3383707)) (node (node (lf 1253401) (lf 136352327729258) (lf 1253401) (lf 1253401)) (node (lf 15369576645) (lf 6051207670890045292552) (lf 15369576645) (lf 15369576645)) (lf 1974385) (lf 136351656763512)) (node (node (lf 88521357631641) (lf 1130512367248523272) (lf 88521357631641) (lf 88521357631641)) (node (lf 13960298692) (lf 107762072190996) (lf 13960298692) (lf 13960298692)) (lf 17249018097) (lf 1116998270905679896))) (node (node (node (lf 1122313) (lf 123158188621868) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1130534358689366042) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526426882073) (lf 130856380121176) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 14027071633) (lf 123159665098838) (lf 14027071633) (lf 14027071633)) (node (lf 12282405017) (lf 16443277380) (lf 12282405017) (lf 12282405017)) (lf 1035953273856082082) (lf 105563317010443)) (node (node (lf 119307280507017) (lf 1026940576170016854) (lf 119307280507017) (lf 119307280507017)) (node (lf 127007083520195) (lf 7453223270889304653832) (lf 127007083520195) (lf 127007083520195)) (lf 2023669) (lf 123159664746582)) (node (node (lf 2885984291) (lf 1130494775330652172) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 7674737329858134196246) (lf 14027448519) (lf 14027448519)) (lf 3383707) (lf 1026904285038542872)))) (node (node (node (node (lf 1204357) (lf 117659959263318) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 1130496974890811412) (lf 11611185315) (lf 11611185315)) (node (lf 16174948553) (lf 108862389141536) (lf 16174948553) (lf 16174948553)) (lf 3277079)) (node (node (lf 1206973497100812292) (lf 963870387895713844) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 167129056116752) (lf 1103489671851704356) (lf 167129056116752) (lf 167129056116752)) (lf 122610245066907) (lf 3457381)) (node (node (lf 99516339626131) (lf 1117024661198012528) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559217) (lf 16846028880) (lf 12953559217) (lf 12953559217)) (lf 1071983720075411622) (lf 126454307012619)) (node (node (lf 981871590588432522) (lf 1117018066946818148) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933703852041) (lf 114358336749576) (lf 48933703852041) (lf 48933703852041)) (lf 991351) (lf 1035913686403563544))) (node (node (node (lf 2483101701) (lf 109961632628808) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368157466630) (lf 1130494776001740822) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 680005) (lf 114360350015526) (lf 680005) (lf 680005)) (lf 3260711)) (node (node (lf 1302667) (lf 9150485879449511854132) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 16845684774) (lf 132503030833297) (lf 132503030833297)) (lf 1008928926708973774) (lf 3252619)) (node (node (lf 100615582834835) (lf 136354073149560) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161600707) (lf 6493884492663606050824) (lf 14161600707) (lf 14161600707)) (lf 7449960551) (lf 1116991672963498036)) (node (node (lf 10805829787) (lf 1130485978969063432) (lf 10805829787) (lf 10805829787)) (node (lf 972891882211803272) (lf 108861046964236) (lf 972891882211803272) (lf 972891882211803272)) (lf 16712130777) (lf 105565331324952))) (node (node (node (lf 13221666949) (lf 8486313016404165951532) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 1130493676758532122) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9076798002144061571270) (lf 130855037943876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424565)) (node (node (lf 3288473609) (lf 15033958582) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 1103496269726875696) (lf 169328347742228) (lf 169328347742228)) (lf 1153045214564909216) (lf 117656804573195)) (node (node (lf 18143619768329) (lf 8412679177889687191624) (lf 18143619768329) (lf 18143619768329)) (node (lf 1026930679425286276) (lf 82472499068936) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 202317723467824) (lf 117660630179926)) (node (node (lf 88521223381137) (lf 1103500665089097736) (lf 88521223381137) (lf 88521223381137)) (node (lf 1695823) (lf 114359142055956) (lf 1695823) (lf 1695823)) (lf 17248952513) (lf 981902376712192024))) (node (node (node (lf 9740205138888510980100) (lf 1008916279237083180) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1130511269347491872) (lf 95119232770189) (lf 95119232770189)) (lf 66526426767385) (lf 3162443)) (node (node (lf 1543675923) (lf 126458468417638) (lf 1543675923) (lf 1543675923)) (node (lf 1581237) (lf 1103500669249847366) (lf 1581237) (lf 1581237)) (lf 1603336999258325028) (lf 123155503964184)) (node (node (lf 10268876937) (lf 8486529212276024311894) (lf 10268876937) (lf 10268876937)) (node (lf 127008023044291) (lf 7674593206973476683784) (lf 127008023044291) (lf 127008023044291)) (lf 2007219) (lf 126458468032614)) (node (node (lf 6644097059) (lf 1130500272888872972) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 114359276273686) (lf 14966972619) (lf 14966972619)) (lf 3293449) (lf 1116976278525526040)))) (node (node (node (node (lf 1204359) (lf 126456052285542) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 1103490770289606676) (lf 12148121765) (lf 12148121765)) (node (lf 132506252353737) (lf 118757993938976) (lf 132506252353737) (lf 132506252353737)) (lf 3244315)) (node (node (lf 95118293049477) (lf 100067638591540) (lf 95118293049477) (lf 95118293049477)) (node (lf 167133284016144) (lf 1130525563267301412) (lf 167133284016144) (lf 167133284016144)) (lf 1126021967331803290) (lf 3457383)) (node (node (lf 702645114753925252) (lf 1035937878343729224) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 17248559281) (lf 16443441240) (lf 17248559281) (lf 17248559281)) (lf 61030076801067) (lf 1035922479140667403)) (node (node (lf 86322065875085) (lf 8855473108646722584676) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514274869385) (lf 122054918258696) (lf 110514274869385) (lf 110514274869385)) (lf 974935) (lf 864785696656031768))) (node (node (node (lf 4630618117) (lf 117658214023254) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 1103490770423824406) (lf 15503646887) (lf 15503646887)) (node (lf 729109) (lf 108863060230186) (lf 729109) (lf 729109)) (lf 3244331)) (node (node (lf 1433735) (lf 1026940573888315444) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 1130511270018580522) (lf 132504104607889) (lf 132504104607889)) (lf 1004422578034032798) (lf 3449251)) (node (node (lf 100615985488019) (lf 131956429291632) (lf 100615985488019) (lf 100615985488019)) (node (lf 8338874188302428700867) (lf 8190984947447971807240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507192058063) (lf 109963377696840)) (node (node (lf 14966579355) (lf 1103472077786349576) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 82473304375316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105595) (lf 123157517369368))) (node (node (node (lf 73735) (lf 900819992575541292) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 1130511268944838682) (lf 94569476931722) (lf 94569476931722)) (node (lf 9076798002144061472918) (lf 114362497499206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359035)) (node (node (lf 5436219409) (lf 131954281726064) (lf 5436219409) (lf 5436219409)) (node (lf 12685058197) (lf 1130525564072607792) (lf 12685058197) (lf 12685058197)) (lf 6913040483) (lf 131950455947275)) (node (node (lf 48930482233353) (lf 123159933681736) (lf 48930482233353) (lf 48930482233353)) (node (lf 47834058006599) (lf 84671522357256) (lf 47834058006599) (lf 47834058006599)) (lf 140753663541456) (lf 136352327852152)) (node (node (lf 123708011454621) (lf 16845438984) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449747535) (lf 7969714098252183502870) (lf 7449747535) (lf 7449747535)) (lf 3227907) (lf 963853890255241240))) (node (node (node (lf 13490135177) (lf 123159933452332) (lf 13490135177) (lf 13490135177)) (node (lf 846773498580123788) (lf 1130517866417356832) (lf 846773498580123788) (lf 846773498580123788)) (lf 136903762043081) (lf 3211601)) (node (node (lf 10403094675) (lf 126458871070822) (lf 10403094675) (lf 10403094675)) (node (lf 2040001) (lf 16443293766) (lf 2040001) (lf 2040001)) (lf 134155788370084) (lf 1116976279532273688)) (node (node (lf 119307817394313) (lf 1117010363385987158) (lf 119307817394313) (lf 119307817394313)) (node (lf 8486466154191170060422) (lf 7969759126551875895304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023603) (lf 126458870415371)) (node (node (lf 15235063971) (lf 1130517865075179532) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 130851950936086) (lf 16040845519) (lf 16040845519)) (lf 3244301) (lf 900814493943660588))))) (node (node (node (node (node (lf 548869) (lf 1026919681556774964) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1103464382010146836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716465226540187664) (lf 7305793446681575456800) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3244303)) (node (node (lf 614411) (lf 1117015864433901612) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 16845635616) (lf 16040468655) (lf 16040468655)) (lf 1117015867454570696) (lf 3277151)) (node (node (lf 14161207443) (lf 1080989267109216356) (lf 14161207443) (lf 14161207443)) (node (lf 172626681348122) (lf 1130525565817438282) (lf 172626681348122) (lf 172626681348122)) (lf 13208400242012121219142) (lf 12886179847)) (node (node (lf 155032951603210) (lf 136354476015736) (lf 155032951603210) (lf 155032951603210)) (node (lf 48933166964805) (lf 107761266884616) (lf 48933166964805) (lf 48933166964805)) (lf 1859763) (lf 1117018061242564708))) (node (node (node (lf 1597579) (lf 117660630351958) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1130525562193559572) (lf 15369281669) (lf 15369281669)) (node (lf 712787) (lf 96768029491236) (lf 712787) (lf 712787)) (lf 3277089)) (node (node (lf 647185) (lf 123158188687412) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 1130512369261789222) (lf 16174686383) (lf 16174686383)) (lf 123710025195735) (lf 3285391)) (node (node (lf 1237015) (lf 1035945574925123670) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 16846143582) (lf 4765294659) (lf 4765294659)) (lf 1630361895557480490) (lf 105565196288011)) (node (node (lf 103914654638221) (lf 9150666050922397696102) (lf 103914654638221) (lf 103914654638221)) (node (lf 114912455598217) (lf 7969732107153134878732) (lf 114912455598217) (lf 114912455598217)) (lf 16577781943) (lf 9150359763266782461976))) (node (node (node (lf 10000343173) (lf 1117018062383415396) (lf 10000343173) (lf 10000343173)) (node (lf 1450149) (lf 1103500666028621846) (lf 1450149) (lf 1450149)) (node (lf 52232775720983) (lf 118759067680816) (lf 52232775720983) (lf 52232775720983)) (lf 3178801)) (node (node (lf 7600842271574581133446) (lf 1035926877456089140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 1130525563669954602) (lf 12148170899) (lf 12148170899)) (lf 123710025113761) (lf 3219847)) (node (node (lf 7896026202252887867526) (lf 1080990367291932774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490495683) (lf 7969660047360073564168) (lf 13490495683) (lf 13490495683)) (lf 131957436039342) (lf 125356540198923)) (node (node (lf 158331889188880) (lf 1130500272620437512) (lf 158331889188880) (lf 158331889188880)) (node (lf 14027415693) (lf 91269397528596) (lf 14027415693) (lf 14027415693)) (lf 140754267570364) (lf 119859653574680))) (node (node (node (lf 1237127) (lf 1116992774689718316) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1130525562596212762) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973401625) (lf 118761215164496) (lf 5973401625) (lf 5973401625)) (lf 3547567)) (node (node (lf 10805715081) (lf 1026930678417883208) (lf 10805715081) (lf 10805715081)) (node (lf 1107986125593821334) (lf 1130512371275055172) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369789603) (lf 810731504870522904)) (node (node (lf 10805780631) (lf 8855473093253559795784) (lf 10805780631) (lf 10805780631)) (node (lf 98531217785703672605851654) (lf 87970057289736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974899) (lf 119861129830486)) (node (node (lf 8265006124671624741008) (lf 1130491476795719692) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449731143) (lf 7674728322658879438870) (lf 7449731143) (lf 7449731143)) (lf 3350935) (lf 1117012564556840984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991674104348724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1103472078591655956) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174948559) (lf 7674737335355692335136) (lf 16174948559) (lf 16174948559)) (lf 3162391)) (node (node (lf 1663115) (lf 1080958476085968940) (lf 1663115) (lf 1663115)) (node (lf 1071953480082866342) (lf 1130496975964553252) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 9150593986187843141784) (lf 3375461)) (node (node (lf 1220629) (lf 1117019163639873638) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 1103500669920936016) (lf 12685058205) (lf 12685058205)) (lf 131407143297191) (lf 14631010443)) (node (node (lf 711654513434574986) (lf 126458467795046) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 48933166964745) (lf 108860778528776) (lf 48933166964745) (lf 48933166964745)) (lf 2007269) (lf 810733705034629144))) (node (node (node (lf 7158066364012550996100) (lf 131954281513072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 161630826807302) (lf 1130488178931875862) (lf 161630826807302) (lf 161630826807302)) (node (lf 14430134419) (lf 118758262374436) (lf 14430134419) (lf 14430134419)) (lf 3162407)) (node (node (lf 1302673) (lf 1080969475765698612) (lf 1302673) (lf 1302673)) (node (lf 16174686381) (lf 1130522264866586662) (lf 16174686381) (lf 16174686381)) (lf 123710025162911) (lf 3482023)) (node (node (lf 1252047977019793414) (lf 126458468499558) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 14161584323) (lf 5903588682303826657288) (lf 14161584323) (lf 14161584323)) (lf 7584211051) (lf 1080962874132037639)) (node (node (lf 846764701413228684) (lf 1103463281693196296) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 936859236700815496) (lf 7969786150348663422988) (lf 936859236700815496) (lf 936859236700815496)) (lf 25233924214) (lf 8412526029114077249560))) (node (node (node (lf 11074117765) (lf 1117024659453182064) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 16845553686) (lf 96768164659336) (lf 96768164659336)) (node (lf 122610110881943) (lf 114362363281476) (lf 122610110881943) (lf 122610110881943)) (lf 3309873)) (node (node (lf 3288473613) (lf 109964049170504) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1103490772168654896) (lf 1482805) (lf 1482805)) (lf 141302345375905) (lf 3441023)) (node (node (lf 18143619768341) (lf 1117024661869101168) (lf 18143619768341) (lf 18143619768341)) (node (lf 13490495621) (lf 7305586267904576503816) (lf 13490495621) (lf 13490495621)) (lf 62129856716849) (lf 136351656640523)) (node (node (lf 123705863954589) (lf 1103492968507588616) (lf 123705863954589) (lf 123705863954589)) (node (lf 13960298636) (lf 7969885233938512265236) (lf 13960298636) (lf 13960298636)) (lf 17249018081) (lf 7896107267041817853976))) (node (node (node (lf 40133852274697) (lf 1035933478955040812) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292645) (lf 1130494776672829472) (lf 97318390292645) (lf 97318390292645)) (lf 8120901705) (lf 3293511)) (node (node (lf 14027202705) (lf 1026938374999277654) (lf 14027202705) (lf 14027202705)) (node (lf 1581239) (lf 1130534361507938372) (lf 1581239) (lf 1581239)) (lf 1876069) (lf 900803497418096664)) (node (node (lf 14563877015) (lf 1035947775424774230) (lf 14563877015) (lf 14563877015)) (node (lf 118211393167559) (lf 7674584199774221926408) (lf 118211393167559) (lf 118211393167559)) (lf 2056437) (lf 1035945571099918422)) (node (node (lf 3422855203) (lf 1103475376589717516) (lf 3422855203) (lf 3422855203)) (node (lf 14966989007) (lf 8191246163922941165590) (lf 14966989007) (lf 14966989007)) (lf 3178761) (lf 8855464059666025971736)))) (node (node (node (node (lf 1335429) (lf 14631223452) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 1103478675661520916) (lf 12148056227) (lf 12148056227)) (node (lf 14027399313) (lf 8191291205416773091360) (lf 14027399313) (lf 14027399313)) (lf 3293463)) (node (node (lf 9887652990688889487364) (lf 119858982715444) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 167133284016172) (lf 1103490771363348516) (lf 167133284016172) (lf 167133284016172)) (lf 122610245001371) (lf 3539301)) (node (node (lf 86321931657349) (lf 963880284305670216) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559201) (lf 1130534362313244752) (lf 12953559201) (lf 12953559201)) (lf 1108012517094375590) (lf 136349911810055)) (node (node (lf 88521223397525) (lf 136354475212906) (lf 88521223397525) (lf 88521223397525)) (node (lf 12101460473106039078920) (lf 8191327221019652587528) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 8121147495) (lf 85772108382232))) (node (node (node (lf 4630585349) (lf 1117002669220626504) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 1130496975025029142) (lf 15503515811) (lf 15503515811)) (node (lf 679957) (lf 118758396592166) (lf 679957) (lf 679957)) (lf 3309863)) (node (node (lf 1433739) (lf 8855401024664405458996) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 1130534359494672422) (lf 12953460881) (lf 12953460881)) (lf 1008928926708973726) (lf 3375481)) (node (node (lf 118207768879251) (lf 125359359524964) (lf 118207768879251) (lf 118207768879251)) (node (lf 15235342531) (lf 7231754255613330292744) (lf 15235342531) (lf 15235342531)) (lf 61030076833871) (lf 12886392839)) (node (node (lf 10805829783) (lf 1130488177992351752) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 118756651761676) (lf 1663051) (lf 1663051)) (lf 17249018073) (lf 900819991233363992))) (node (node (node (lf 13221798021) (lf 8855247897879028072492) (lf 13221798021) (lf 13221798021)) (node (lf 96218878664867) (lf 1130494776270176282) (lf 96218878664867) (lf 96218878664867)) (node (lf 8191327264458147414166) (lf 7969903275824812474438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473717)) (node (node (lf 5435957257) (lf 125357211959396) (lf 5435957257) (lf 5435957257)) (node (lf 12148170917) (lf 1130517867491098672) (lf 12148170917) (lf 12148170917)) (lf 1153045214564843680) (lf 15033491467)) (node (node (lf 48930482233367) (lf 963880278534307912) (lf 48930482233367) (lf 48930482233367)) (node (lf 1630279) (lf 7305604282303086018568) (lf 1630279) (lf 1630279)) (lf 141303419363537) (lf 126456723202150)) (node (node (lf 123705863938201) (lf 1130522262853320712) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436465227) (lf 118757188632596) (lf 5436465227) (lf 5436465227)) (lf 17248821441) (lf 1008923974476415000))) (node (node (node (lf 13490004101) (lf 900814490588217388) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 1103490771094913056) (lf 97318390243469) (lf 97318390243469)) (lf 123709622509769) (lf 3195211)) (node (node (lf 1812111379) (lf 14631223402) (lf 1812111379) (lf 1812111379)) (node (lf 1482905) (lf 1130522267014070342) (lf 1482905) (lf 1482905)) (lf 195719848296484) (lf 1026904286984699928)) (node (node (lf 119307280490633) (lf 1026938369899003990) (lf 119307280490633) (lf 119307280490633)) (node (lf 127008023109831) (lf 7969741112153366380552) (lf 127008023109831) (lf 127008023109831)) (lf 2056439) (lf 126458467762187)) (node (node (lf 3422904355) (lf 1103490769752735756) (lf 3422904355) (lf 3422904355)) (node (lf 16040714443) (lf 8191327228716233981974) (lf 16040714443) (lf 16040714443)) (lf 3326217) (lf 9150666008041444212760)))) (node (node (node (node (lf 1335431) (lf 12215091306) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1130512368053829652) (lf 11611185285) (lf 11611185285)) (node (lf 132505178546321) (lf 122056528871456) (lf 132505178546321) (lf 132505178546321)) (lf 3293467)) (node (node (lf 10537246853) (lf 1116992775226589236) (lf 10537246853) (lf 10537246853)) (node (lf 11879702701) (lf 16443015204) (lf 11879702701) (lf 11879702701)) (lf 1126020317460381850) (lf 3359083)) (node (node (lf 810733705035423890) (lf 109964048547912) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 17248559265) (lf 16846094424) (lf 17248559265) (lf 17248559265)) (lf 61030076604459) (lf 94567328989228)) (node (node (lf 103914386186389) (lf 1080989262411546724) (lf 103914386186389) (lf 103914386186389)) (node (lf 119311039013063) (lf 130851011411976) (lf 119311039013063) (lf 119311039013063)) (lf 7986798679) (lf 7379472332187444281368))) (node (node (node (lf 2483200005) (lf 1117010365802020950) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 1130512368188047382) (lf 11879637157) (lf 11879637157)) (node (lf 565269) (lf 118758665027626) (lf 565269) (lf 565269)) (lf 3309867)) (node (node (lf 1695879) (lf 1080983769416859700) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 1130512369530224682) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123710025179345) (lf 3473785)) (node (node (lf 118209782145171) (lf 136354475802744) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (lf 132507192058031) (lf 117659959091286)) (node (node (lf 14966579351) (lf 1130493675550572552) (lf 14966579351) (lf 14966579351)) (node (lf 14698537163) (lf 7305631310497920057364) (lf 14698537163) (lf 14698537163)) (lf 2056381) (lf 1026920780799967256))) (node (node (node (lf 188423) (lf 963870387358842924) (lf 188423) (lf 188423)) (node (lf 95668988559498) (lf 1130512368456482842) (lf 95668988559498) (lf 95668988559498)) (node (lf 9076798001593970114710) (lf 118760544075846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 9731940489) (lf 136352328237176) (lf 9731940489) (lf 9731940489)) (node (lf 12148056213) (lf 16443113520) (lf 12148056213) (lf 12148056213)) (lf 7181475939) (lf 136348502523915)) (node (node (lf 84122774184073) (lf 119860190068808) (lf 84122774184073) (lf 84122774184073)) (node (lf 56630151028807) (lf 6051252706886319079432) (lf 56630151028807) (lf 56630151028807)) (lf 140753663541424) (lf 136352327729163)) (node (node (lf 123708011454617) (lf 1130534357481406472) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302214727) (lf 8191075027137100775446) (lf 5302214727) (lf 5302214727)) (lf 3252619) (lf 8855401009271242670104))) (node (node (node (lf 7379382255801213173892) (lf 1026940573351444524) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 1103500666699710496) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311441666201) (lf 3244369)) (node (node (lf 12013707411) (lf 15033876586) (lf 12013707411) (lf 12013707411)) (node (lf 2039961) (lf 16845946950) (lf 2039961) (lf 2039961)) (lf 1099004218327990436) (lf 98966515908615)) (node (node (lf 14563942553) (lf 9150666042126304673878) (lf 14563942553) (lf 14563942553)) (node (lf 8486466157489772093574) (lf 7231916385199915925512) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056419) (lf 15033524330)) (node (node (lf 11476983971) (lf 1130525561656688652) (lf 11476983971) (lf 11476983971)) (node (lf 8781650092566125297862) (lf 108861986488346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260685) (lf 1116987276057837612))))) (node (node (node (node (node (lf 286731) (lf 1035926880811532340) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1130485979774369812) (lf 1351717) (lf 1351717)) (node (lf 1513271052884099088) (lf 7674728328156437577760) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3260687)) (node (node (lf 1155211) (lf 9150611975841031946284) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1130534359092019232) (lf 11745452199) (lf 11745452199)) (lf 1008925627905540248) (lf 3318163)) (node (node (lf 12013756563) (lf 1117018064128245860) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 16443326538) (lf 12953559213) (lf 12953559213)) (lf 13208400242012121219110) (lf 12886179975)) (node (node (lf 87421711769747) (lf 125358956167268) (lf 87421711769747) (lf 87421711769747)) (node (lf 40136939708425) (lf 7674737322161552801800) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 126450951569419))) (node (node (node (lf 1335443) (lf 14631305372) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 16442884116) (lf 125906229436549) (lf 125906229436549)) (node (lf 679955) (lf 7674737337554715590692) (lf 679955) (lf 679955)) (lf 3178789)) (node (node (lf 1216014781417340934) (lf 1026926280237154356) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 132504104607919) (lf 1130514568285077542) (lf 132504104607919) (lf 132504104607919)) (lf 123710025195727) (lf 3375473)) (node (node (lf 1252013892092182534) (lf 1117010368217940054) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 5033746499) (lf 1130534363252768862) (lf 5033746499) (lf 5033746499)) (lf 13355938164155175485482) (lf 123157383012404)) (node (node (lf 103914386137229) (lf 1117024657037197418) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502109321) (lf 90169349013516) (lf 119310502109321) (lf 119310502109321)) (lf 16577650871) (lf 819754098428903448))) (node (node (node (lf 11074084997) (lf 126454307045478) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 1130522263792844822) (lf 11879620745) (lf 11879620745)) (node (lf 48934106488855) (lf 8191246189211708604484) (lf 48934106488855) (lf 48934106488855)) (lf 3211569)) (node (node (lf 1187857) (lf 8855473082258443518004) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 16443064362) (lf 12282388643) (lf 12282388643)) (lf 141302345441489) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 1117019164310962278) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 125907571876035) (lf 8191020976244990836744) (lf 125907571876035) (lf 125907571876035)) (lf 1080995317645164718) (lf 126456051843083)) (node (node (lf 19327623184) (lf 1103489669972656136) (lf 19327623184) (lf 19327623184)) (node (lf 13624713357) (lf 96766955749396) (lf 13624713357) (lf 13624713357)) (lf 909407) (lf 1026926278358106136))) (node (node (node (lf 1368199) (lf 963875884916981804) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 16442933274) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882121) (lf 122059750096976) (lf 66526426882121) (lf 66526426882121)) (lf 3162439)) (node (node (lf 14026940553) (lf 1080973873946427464) (lf 14026940553) (lf 14026940553)) (node (lf 12953510069) (lf 1103500669115629636) (lf 12953510069) (lf 12953510069)) (lf 15504007363) (lf 100065759780888)) (node (node (lf 119307817394327) (lf 1080973869248757832) (lf 119307817394327) (lf 119307817394327)) (node (lf 98531217821735768226848774) (lf 6272631650169745866760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 811059) (lf 123159664713814)) (node (node (lf 1335331) (lf 1103472078054785036) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 8191237156723686408214) (lf 7449862223) (lf 7449862223)) (lf 3482023) (lf 1080987066072694808)))) (node (node (node (node (lf 1106053) (lf 12886392988) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1103473178103300116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 132505178595529) (lf 7969885240535582031904) (lf 132505178595529) (lf 132505178595529)) (lf 3211543)) (node (node (lf 1155085) (lf 105565331554356) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1103478676735262756) (lf 1450033) (lf 1450033)) (lf 1117015867454455960) (lf 3391845)) (node (node (lf 3556974613) (lf 131953610063978) (lf 3556974613) (lf 3556974613)) (node (lf 12684992669) (lf 1130525566220091472) (lf 12684992669) (lf 12684992669)) (lf 1108016365720846534) (lf 15033663627)) (node (node (lf 981871590655615114) (lf 1080990369036763238) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535120437257) (lf 8191264170624869285896) (lf 44535120437257) (lf 44535120437257)) (lf 2007221) (lf 100066028355608))) (node (node (node (lf 872488965) (lf 136352328024184) (lf 872488965) (lf 872488965)) (node (lf 1324114368157466630) (lf 1103469879702585366) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14698569923) (lf 107763280150566) (lf 14698569923) (lf 14698569923)) (lf 3211559)) (node (node (lf 1433745) (lf 1116998272784728116) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1130525563401519142) (lf 106114751766673) (lf 106114751766673)) (lf 122610245099727) (lf 3359091)) (node (node (lf 1252047976952643590) (lf 14631305322) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 15235326147) (lf 6051162634893771505672) (lf 15235326147) (lf 15235326147)) (lf 7584211047) (lf 1080962874132037643)) (node (node (lf 846763051944411276) (lf 1130484879457419272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 972888033719779464) (lf 96766418878476) (lf 972888033719779464) (lf 972888033719779464)) (lf 206716307161176) (lf 8855247886883911794712))) (node (node (node (lf 13221601413) (lf 864790096044785708) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1130534358420930582) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 118760409858116) (lf 119311441649815) (lf 119311441649815)) (lf 3375413)) (node (node (lf 5435957261) (lf 117660630564950) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856932) (lf 1130512369932877872) (lf 169328347856932) (lf 169328347856932)) (lf 1153045214564909264) (lf 83571943604235)) (node (node (lf 13745439023113) (lf 981902379933417544) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907571875973) (lf 7969669054559328321544) (lf 125907571875973) (lf 125907571875973)) (lf 202317723713616) (lf 109964048269319)) (node (node (lf 123705863954585) (lf 1130514566271811592) (lf 123705863954585) (lf 123705863954585)) (node (lf 13557596300) (lf 108861583835156) (lf 13557596300) (lf 13557596300)) (lf 17249018049) (lf 1008916277894905880))) (node (node (node (lf 9739988966106397196292) (lf 105564659859500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915728511147) (lf 1130496975696117792) (lf 103915728511147) (lf 103915728511147)) (lf 5973286937) (lf 3342663)) (node (node (lf 7674638256168252833928) (lf 1117010367546851414) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499289) (lf 1130514570432561222) (lf 1499289) (lf 1499289)) (lf 195719848542276) (lf 963853892201398296)) (node (node (lf 88520954912905) (lf 119861129592918) (lf 88520954912905) (lf 88520954912905)) (node (lf 127007486189767) (lf 7969732104954111623176) (lf 127007486189767) (lf 127007486189767)) (lf 2007267) (lf 1035945568885194763)) (node (node (lf 2886000675) (lf 1130496974353940492) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 108861718052886) (lf 16040730831) (lf 16040730831)) (lf 3211529) (lf 9150611964845915668504)))) (node (node (node (node (lf 1597573) (lf 15033876636) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1130500273425743892) (lf 15369281699) (lf 15369281699)) (node (lf 16175079633) (lf 114359947362336) (lf 16175079633) (lf 16175079633)) (lf 3326231)) (node (node (lf 1206988890263601156) (lf 123157517598772) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369155862660481040) (lf 1130514568150859812) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 1126021967331868874) (lf 3359079)) (node (node (lf 99516339626117) (lf 123158725656648) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115557105825) (lf 1103503968992739416) (lf 106115557105825) (lf 106115557105825)) (lf 1108016365720617126) (lf 100067101212683)) (node (node (lf 88521223397517) (lf 1117024664016584816) (lf 88521223397517) (lf 88521223397517)) (node (lf 114912455614661) (lf 118756383326216) (lf 114912455614661) (lf 114912455614661)) (lf 8121147479) (lf 1080949682677350424))) (node (node (node (lf 1409392645) (lf 1026938373254447190) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 1130500273559961622) (lf 12282355879) (lf 12282355879)) (node (lf 5570600981) (lf 7969786166841337839658) (lf 5570600981) (lf 5570600981)) (lf 3326247)) (node (node (lf 1695883) (lf 9150548929844295155764) (lf 1695883) (lf 1695883)) (node (lf 16174817457) (lf 1103478677137915946) (lf 16174817457) (lf 16174817457)) (lf 1008928926708908190) (lf 3408249)) (node (node (lf 118208171548823) (lf 126458871152742) (lf 118208171548823) (lf 118208171548823)) (node (lf 14161633475) (lf 7305541231908302716936) (lf 14161633475) (lf 14161633475)) (lf 7449960527) (lf 12886392967)) (node (node (lf 14966595743) (lf 1103469878763061256) (lf 14966595743) (lf 14966595743)) (node (lf 1486230763019452426) (lf 122055186694156) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1153058410315284696) (lf 963870386016665624))) (node (node (node (lf 7231862348606289805445) (lf 9150395803058917769260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 783720904639398026) (lf 1130496975293464602) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9076798002144061571222) (lf 111063962566726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506485)) (node (node (lf 3288604689) (lf 126456723587174) (lf 3288604689) (lf 3288604689)) (node (lf 12148170901) (lf 1103500667773452336) (lf 12148170901) (lf 12148170901)) (lf 1153045214162190496) (lf 126452897726475)) (node (node (lf 48929945346057) (lf 8855401035659521736776) (lf 48929945346057) (lf 48929945346057)) (node (lf 47833655337027) (lf 7453178234893030866952) (lf 47833655337027) (lf 47833655337027)) (lf 132507191877809) (lf 126456722931723)) (node (node (lf 106113677893777) (lf 1130525561388253192) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436465223) (lf 122055723565076) (lf 5436465223) (lf 5436465223)) (lf 3187075) (lf 8412679151501408124952))) (node (node (node (lf 10268844169) (lf 963864885371519020) (lf 10268844169) (lf 10268844169)) (node (lf 846773498580123812) (lf 1130512368859136032) (lf 846773498580123812) (lf 846773498580123812)) (lf 136904298930391) (lf 3244363)) (node (node (lf 1812127763) (lf 136354073067640) (lf 1812127763) (lf 1812127763)) (node (lf 2039989) (lf 1103503967784779846) (lf 2039989) (lf 2039989)) (lf 125909316706469) (lf 1035911486239457304)) (node (node (lf 14563877013) (lf 8855464093750886432854) (lf 14563877013) (lf 14563877013)) (node (lf 7896134315035445444742) (lf 91268592222216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023651) (lf 14630871146)) (node (node (lf 11476967587) (lf 1130512367516958732) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 118757322850326) (lf 14966972615) (lf 14966972615)) (lf 3178765) (lf 810742501396086828)))) (node (node (node (node (lf 1597575) (lf 131953610424432) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1130514567077117972) (lf 15369347237) (lf 15369347237)) (node (lf 132506252353681) (lf 7969759141945038684196) (lf 132506252353681) (lf 132506252353681)) (lf 3178785)) (node (node (lf 11610988677) (lf 900825490670551092) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 1130534359360454692) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 3391851)) (node (node (lf 810731505810817156) (lf 1080973874617516104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 141300197630113) (lf 1103512765085892696) (lf 141300197630113) (lf 141300197630113)) (lf 1630363545429098570) (lf 1116987274916986924)) (node (node (lf 103914386186381) (lf 9150666049822886068324) (lf 103914386186381) (lf 103914386186381)) (node (lf 114912455614601) (lf 81373255860236) (lf 114912455614601) (lf 114912455614601)) (lf 16712130791) (lf 7895981166252251250712))) (node (node (node (lf 4630683653) (lf 125358956576868) (lf 4630683653) (lf 4630683653)) (node (lf 1368229) (lf 1103492969447112726) (lf 1368229) (lf 1368229)) (node (lf 1531272257321074708) (lf 107763951239216) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3391789)) (node (node (lf 1433759) (lf 1080987067951743028) (lf 1433759) (lf 1433759)) (node (lf 434227) (lf 1130514568553513002) (lf 434227) (lf 434227)) (lf 141302345490649) (lf 3506553)) (node (node (lf 118209782210711) (lf 125357211336804) (lf 118209782210711) (lf 118209782210711)) (node (lf 6778560579) (lf 7231790284410349322248) (lf 6778560579) (lf 6778560579)) (lf 131957436235982) (lf 15033876487)) (node (node (lf 999887088878043286) (lf 1130494775062216712) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14698504387) (lf 7969714097152671875092) (lf 14698504387) (lf 14698504387)) (lf 2105589) (lf 100065759543320))) (node (node (node (lf 319495) (lf 119858982649900) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1130514567479771162) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 122059079008326) (lf 1777753) (lf 1777753)) (lf 3440955)) (node (node (lf 10805715085) (lf 963880283634581576) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 16845766704) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7181492323) (lf 85772108619800)) (node (node (lf 10268893333) (lf 1117012567778066504) (lf 10268893333) (lf 10268893333)) (node (lf 56630687899719) (lf 7674566185375712411656) (lf 56630687899719) (lf 56630687899719)) (lf 132507124760752) (lf 136352327884920)) (node (node (lf 7084274890716363292816) (lf 1130484879725854732) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6375989323) (lf 87970996813846) (lf 6375989323) (lf 6375989323)) (lf 3260675) (lf 9150548914451132366872))) (node (node (node (lf 106507) (lf 1080983768879988780) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 1130522264463933472) (lf 846773498580074636) (lf 846773498580074636)) (lf 136904298930377) (lf 3342673)) (node (node (lf 14161191059) (lf 131956429209712) (lf 14161191059) (lf 14161191059)) (node (lf 1116998272919437464) (lf 1130534361642156102) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 134155788124324) (lf 98966516621364)) (node (node (lf 14563877001) (lf 125359359737956) (lf 14563877001) (lf 14563877001)) (node (lf 8486466157489704943750) (lf 7674638242969750470664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056403) (lf 136354475335800)) (node (node (lf 12013854883) (lf 16442818572) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 90170691190816) (lf 1712209) (lf 1712209)) (lf 3293453) (lf 100067639001140))))))
set_option maxRecDepth 524288 in
private def p23108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49a6c1c28104b9353e30485ff014e0f641ef83e31a9e29e232ec6c70cb9360602d80d1140f070c0938d0f0c45063e2de80890b72063c36480fb0362023c66089df140e35f60ac8a30809b021c0708275009920260ee84d68bcb179433f428783fa0a1c12e47959012043c3ca4d7b8d0e1782679ccc1018206ec2a28a490b8e293a65ec38b14ff029c65e8070838f33940e34a47948e28c40ad89b2948f055c0aa89b893ab291c53f815313a926762ab85448bd317a4341493f8b2616b235cc6bb0d711c7630480a68d031b1c34042d1857e0b42180c301127e29a4660871d0b7223d238ec71d0b7a16042ba82e5046e33cc11f82ed04ee21ba38ec5bd0116021c13d871c927f0c0453485810aea330412082e511b20aa443149038a5e2672360c2bf059d196e044825b04b2009c05f86c886030c0432d86cb0c9e24fc2b6857d12060bb417488ab059e081c27d86c0920715b42be88d91af60b3c103890286030c04182893f857e35ec45582e911b10c061808a688d830bb417488ab041a24fa180ccc101120c042de85b90b0215d42dd86c1047e091417288d9064206cc0c781db11f91b0636082e905e62362360ccc10ada15f46be889b11b20bec17c89110f7e164c3608903841a13ec4814d7f836633ba360c2cf0cb2199436084710b5d35f62b685810afa15d417282ed05e208ec455894b09f6250c2c9893f041a136c63a4cc1837233020cdc0890b7203ec0cd81909af70bb4179889a93bf054c0a78a0b19de277a6bcca570a3a297a6bbc5630a8935d62be85751ae714542a44d6187de0312681c3fb096d2a361f183df1ac114e6681805f0c0e18cc05385390465243e546890f13dd35c62dc8abf19462af26a7cd4f005e024a6b7c6b30c6135b651a8a13138235ae0a781269ad3034c06689aa951b099c1318a8c9acf188c2f8c6b30be1355602f8d549acb14745534d638b720f841f28d61954e328c5524d5f80ba029c684812e9abb16e4220844909762aba6adc0db014d356607584c903c9355e19583d09a9f16e46518d4e93d3035c06989b88c8f250c2978d0c8c7318e43238296921f09844f4416f808a05ba484c90f0a5e24226aac03100dd354e553850315dd354636285f89a9f2bc41e289f69a9b140c57e4d4b8b72295452f850319462972668caf11a4a2c3a346c56919a21a32026c04d0145352631786c50c71341e68386309a4b0fdc6924d47814e024c6a2c6010d8617da6a1c0870086028a333c043008a06ba2ebc02f0bc601cc11785ed0016175c3338364911714b44454cff87c20f94577460b8cde179605385e50c15178e31686350bae178c2f6866d19fd350630280a69a7316e469c8ac08bbb029c30086050bae17742f6866b19ff33fc0394d3f84e6096269ec6350d0e19b269dc05f00c22a9269cc54d131d34de1178d3583ce0972699c1ef045d34c61f68d2300be16e41e28ad1097634942208d2f959e34b6281832706d134ae193844906d134962dc8d249a53009c12e4d2799de29c2692c4510975348e2dc83e107ca34865688ca3159d33060448cc09a3f15345894d1d99462be268dc611024d346652e8ca314bd345e0378001024d0a6614c80a699f733ec1ed89d09a2b02441498d138bf2191e36286469a2334240534d059a0a029a687c6b30c2134364a485331289342e2dd855c9a131844683c6b30c0934163038d039936049a67dccfb13a23406053854d0533182414c864d8bc6193267fc00506c933f6040808314ad33ee06d80d313a133e6361860c99ef017401980d102a633d603780a7197b32f42f64cf383fa0972678cca10525334e669862c998b16e465d8cbf162a32e46624cef832e338a676c6c30c5933ae13f8ce983ee0972673c6c30ccd3336666860899cb029c65e861e99c716e4670c089031d337e2eb85ed00dd33762eb861f0389336e1168cd98c261a943194cd7824e01bc66ac60d19a71b0c2f64cd18d961aba64bc08d192d333e30a81ef199b08b4665c5e30c6933260ed84d48d3f1b1c34f4cc78c6a029c2f18608998316e46604cc599062c9a661c1ef045933060808192997f0a4c0538645197b1b0c3004cbb8b72036c14986450bae180405383d507ae1aaa65cc5b907c60f7c355caff19462c2a2f3c5e70d5532de1ff83ca8d9316e435fc089032517a62f486be8bd717ac3644cb58b2a16aa659c2bf196316bc1688caf8d6e194636386508bd717ac35a85ae995b0c342e24cab8b2616ba654c58b0b6d194e0ed84d685771aec32942a785760a9c0624ca78afa15bc63c4ca5850e095a353c5c90a9e1b2436586a6994702341f883310781328631686c30c89327e18385c4993b0e245c6416f80c603940b7807c99371a9430941fb816e02f401641f983f207ec2c444558b46115403483f106f1326603483f106ed325e1f983c0992b05f42474c938ab6158c14283fb0189324626283ed0841323e18b8c8d81d20af2645c2850a8d116e22d857908a9322626685c4990f130c2e24c858baa171225ac3eb00d20e5c1948378896712d406084b298fb0fac63e4c83836e13141f684b69903018c1f5839f06f10e9603180e7074a01f263fc3eb073e0dda63ec39f084131ee18785c498f30c242e24c778512096263ac5ad09e231ce35b868f8d8e1a3a638c6cb0d9131be2cb846b0b5d31b6475846711c5) (ReplayFast.packedGroup 6 0x4940da84a1045602cc02d8a7b14ca2a0404080d11b1e369456d8d7f03ce07bc6c24da5818202fc2a285490b7215f42ba85570a2a2c3c65183d51609363e05386050d6618c405f80b30bfa34cc6d54d8584ba2b1253dc0c1017e18742a48501024a06d411580b300b616e453d8a5101a234646c0825d0056079c1e085fd010a297a6c0ccfd14ae35f60f785fc9a3316e41ef83e31a3129ee06080bf0c3a15242808545024a06d402d85b9010236046be8a7b0bfa0f7c1f18da494f7034c06a8a710aae29ea6bec0bf0166079c0f78d7c9b03020406080bf0c3a152428085450166016c2dc857d0aea034428a8355194636040f381ef04ba35c41ef8d079a0e029a6c0c54b0bfa08bc1ec83df0c5a2c0436185571a6b191414d8ad09a3b0ab412c461d96561874250822b0b8e2abc5328d351b292ba668e8b0493c327845744d358456299404080c1017e02e4059805b0b72097401581e703ee0f0454d8b0500660f842fe80a70a02140c3008af90d86331e2f68d3494db0e2c201461d824a06d411580bf01a2034c0648a511b0a29c2092c125149917f6663822e894304940de8a4c824b02fc2c08575024a17f453682e51b1e187425080c91b0206dc6d68d8593ca365c1818a6e9b0304941158609037d32862e38aca8c1316e46a781d111e112866c780f701020494115805b1b0206fc6508d8503d208b431a86870c12185405384a1025d36060db8a84998b16e41f083e51b49328611581bf1b022b6a30ec5fd14da04942c0857505ca363c02d828f01a6328430e8dad198a2c9a6d6c5bd0b7606dc6d3c3211a9d33160408cc51b2b0c0c5624cc5818202fc05985b904ba0964015825f078232fc1f08b048c3b016c0698ca11b1e020411580bf016618742e38cc51b36097c12c4ca1818202fc2a485450a02152c65082309b1f08ac5344d85817e0c0c6748d818632353a6bfc0c1017e15242a285010a9608bc650cca1053535f612e8a6e9a6b0de41c080728d631b1c35885688c3b016c07b80811b4e18d4343861d0309346e53281b714a129b62fe8a6d036e2abc54680bf024a16042ba82e50456295404080c10166016c68d8ab50a8a152c69a8aa104b2097c6a782b11546034c14c4d4f8b72234269ac22b0606295268dc5fd14da06dc65cc5c7155d282e02d8a0a8bfb27ac2fe4a0b806601ba4fec02f012127ae0a980d119ad18ce28085488c372b2c1368a9e8bfb08ac0a9805b14aa020407b8d850c221acc30d81848457030405f80b30b7206ec0d9822b0c6627f45578a6d1b5e2a8432d825d04be00ac1e08aa7010a054c6d08d7f038636043128d8f0d4a28442fe819b012227aa4fec633036606ec66080c1017e362c4fe87691972282a3b4c5b90aea16ec2bf808300fe02144f78abf1ae2328c1e2844908ba13543b44a0b9b1618cc0d9805b141629bc0688153014e181469a86b30002346a69ac6330366362c537815301a2337a505c6330366330402d8d351b2a35f40a98a0b005e029c30086c30bee02441318d4e9b2b34d4319805b1b2a00046824d35836601ac06889e9019234d45384d95836601ac6ca8dad1b47016c67a4d9580b6365469a8cf499bf016c66f4a0b93ca066c5054d3583060c040d980c1017e034406a8a7b13ca0f1469a8a789b2b016c0648cf49b13365404849fd9b1618cc0d981bb00b62a0456280d1010627f405386010d86187c6d149fd9b1606ec56280830c6606cc5408153018202fc05985b91b6a2c1465183c115f20cac1eb83e515d22c3c5938035070e0f142a289fd0aae36241318ada9b6b030405f83dd07c22be45938db38a1a15226d8c51d160936be1158da1151a18cc0d98a6d02a635fc02d808319e93686017803113d6066c5084a8d8b722a3265cc3e707c632e42a4850d15f9353e1208a709a6b14744ce8a8699e708fc54f49e1870e0d92319ccc1149908ae0d981bb198202fc02d8633146229240688da10456278405386050d6618c405f80b3198608b469a8a348457330431981b3146203442c0857504560b9402d85bd0b760c8451b873919e518ce0d9806b0c66353c6d6c0d113d229c26a7c1b30376330402d8cd71afa054c5058a810336279403f8da70c6a1a1c6a74da7817e02cc661822d1a6a29ba66bc05b1a2e1a1c31a822d0012000c66b4633836606ec05f80b300b6369c3198a8102a6345c3438635198608b46d5cd351589345e02d85f30c2a345a6d3c1b3017e016c06880c913ca066c6cb8a0b14de053c0798cc319b2049a319c0c1017e016c6d386a50c0e18cc1168231000e140405385491b530f9c65c4d079a0e08c26d3c625198216042ba822b05ca06cc06080bf0b72171c4688da3056e15145434da594f2328c53b4da382a6070a679ccc1037629246d080bf014e180436186450536152c6794cdf99be18024f0c08300fe28d46cb89e09b4316e41ef83e31482328c51e4a078b7202240c980f1140d367e66e860c8c7b1a1c31e4ce995222ae40458ce89b3b0a142a44d9b9b3229aa136c1f704d936661818aca8cdf198c3374d97810e09c412c4d959a8a029a6c9c603014d3646142855a9aff03440648a6d1afe27aa6c7c0f501e629546608a329b1b0c0c55c4d8b81160a1a136c08b04da096a6bec14f1af9359e6b381c293ab291c4ea4d8980b6032404880711b0f17c42fd4d8581ee)) (q (ReplayFast.packedGroup 6 0x35d61aa8d749bdb0f941aa85b9024a12ec22084b700b637b419183271c12354c58183669c1316e4703c08d078137b61f285b9024a12ec22084b700b60d8c1b4838d0a0637b2702c67908052a26040805b151234045684d3995722a842818d388cf700bc04985f90d8a19ec5364e0387da0fdc57849fb80ce0a0c06249e58b7227ec6418a6f1b2e27924fdc9fb1b2e2b02700cacb1b2e280a6b9c57d0aea35ca6bbc28b1aed37fe57a8393080536ce1458db29bfb105c2b14dfb8b7204946fa84bb0882016c57f8df7089603dc0948157164133466688a429bf3016c6d54df795fe34945274dd9810237626e0c05b1b8137d61fb83fb15fd2c0e1c6838b160612f45804df38a9a10126f8c05b000a01ca6becd531af935ce1428d729bdf0e345904dd387da0fec58a4823811a16e41f983c10656049425b83b5030616f42dd8d7115760f941eb838715962b041e28dd3190610440d682850642208a556c12500b616e45528d2507ee28cc25d80f70882112c094815715592b6602d8ad9146e055c0964a898102016c05386050d6619ac09285b9064e37ac54480c3097612dc2208363071a0e2c6f6caad097a2aa2544c08b0c061b142ec86010d86189c2f6808100b6096412e825f002a009c0f381f7151200cc006806f041e03d40a582cd023e28426f5c3270116016c05386050d6619ac09285b90a060da422084bb018609740f385fc9bd316e42dd83f7097612dc062844b01da03a426b4de780b6375a6f1c08100b6029c30286b30cd604942dc8abf1542379c55e8d2507ee378c51a4de7824a016c2dc83270a060da454d844115820fb425d4de3897603dc2208d5e9a7f04942dc83271a7e0e341c58b21162a0fb425e84b69a7f022c092805b0b720d8c0398441005e00cc25d8a03153e030c69f461b8c0a1acc3188acb01160a1c55a805b0c3607a41164ddb8c3a16e409283fb097636e46ed8de31a4a112c6ef8aa1158628d46f2c15719ad378e6f08aef157a0f546958af09bc30d541ee83d7157e34ac5804ddb824a36e41fd808100b6029c30286b30cd618c46ed8de1157a377414486329bc316e41fd84bb088202046928ddf1bb228d26efc5bb051215146e285629bbb016c5528abd01160a2469b4ddb8b7204941fd84bb088212dc02d8a7b064e0da41b18501071a0e2c2a48289158212f45614a7b86aa2afc6958a7a9b7316e41fd84bb088212dc040857d0aea16ec14782850a8a15242ab851500d2349422584d701d203140458abf1b7228d41ea8dd981ee357a6ebc5030bf9365e1408d969b9302342dc8dc89bab0cac07083d09b930fa40768dc90781331602d8aff198a2bb22eec5030bb9331e02d808b050e0974553801d0056079c0fb8a97014e00cc30085fd0d8614046638d528c7717c431d4dd3811a0fd42dc83c1003e37366e6854495370f5402d83271535374602d8a9b87160d92115c05b04ba07dc1158a9a9b9f034c06489f29b8b022c12e801d1b8937360468dc69b8b16f4045825904ba03140fb8dc49b970d8c03884410296050a6e4c01f0189333666680a69b8f10640624dc581c609fa6e1c08b0512097401585b907ea0f026e0c5491b5714042fe4a7b80b62afc580808b0512035453d4d2b87de15f42ba808b050e0a246b94a7b84ba0e2c0fb8a970457029c0198daa824b02fc060822b024a034c06480d514f629644f18a61078a26746954a7b860629ea6dfcb270892293a650cca1158936f62e38b049b7703545894db99572155c5604db7876e35c26d8c5c71b6136d66b883e115951aae2dc86aa9b0b0c0c6c24daf818202b405985b90146005c02783c1079536b60538dab8c021b0c2f680729b4b0e2c0a780709b1f053c09444a180b6054c0944125824a09042504d2b824a362c1158cff860235e453543bb8a3a0eea662c035070e01ca539c6c313c319e420244a195be08ac0928d8b19fa030405f80b300b616e44f085490a02143425081b5036e29cc05386050d6619ac6628b25149a34ac2248b0906d20c8c1e04cc5845604946c58a5d15fb0c0c55e4a7395fa0f8c59244a189422a122eec05b0bb927860928d8b0456366c02d822b024a12846c58cfd1b4a363c28e8cc5014e1814359866b198a0304059805b0b72171c29989e1036e29e465183c114ee0c8c1958365070e29ca4f0c0c10166016c2dc8b0519460f0457c832306562782662c5b9198a0f9c67f4da586020c0c6c7ca6f036e36162e38ac499ff0f940db8ae899e7328c58246478892357a250c4a1024a030405f85450b7616f40e0832119fe191c6c5822b1b3608ac0928d8b19fa016c2988cbe8c8f030405f8545024a362c1158cf311b2366c11d864699e7030405f8545024a362c2968acb04c233ca67fc5bb0b7a070425083210b7224c2250c5bb09421572540ccff15fe0f745854a018c02029a250ca8114f6098c2dd81250ac6030405f85490a1a152c1158d8b19fa016c57e84a114020f741e28b08950316ec0928563018202fc2a4850d0a9608ac6c58cfd00b616f4540827b078a363c55e8d85157d363e2dd81250ac616f46c58a8104f60f1406080bf0a9214342a5822b19fa016c1818a5d14be36161ee82989503049406080bf0a9207042de85bb064208ec42c4a7b824a18766c58ac88943029c30086c30c8a0a6a092cab3018202fc30e85490a02) (q (ReplayFast.packedGroup 6 0x2bf4355800500e60e041c9838f16422bb4194837719a311042278dd9149d0016040805b014e180c3628675000a0eda57eccd11b1617741fe8afd07ee331a668cad907fa17741ff81850b76158457a83f7018602dc6688cf384b2097c0408ce980b632fa668c5dd198f36542e38d9895eb15f42ba8aff0a32331a56cc1850bba0ff4040805b159e2b8405386050d6618446688af5024a16e425d84510882112c56c4cd1830a0fdc57a45dd87fa0ffc0c285dd1b1618cc1fc8afc8bbb0ffc0c285bb0ac61772523c1251bbd177618183fd07fe1774523854505122b22523c08100b6030c1fc80a70c02181436186b30c8a18c452385010a822b0e2a5829a948f2a9402d8d331bb917760c28081024a16ec56783f91bbe36cc55c8aa303de37e42b1853e889b14b44c643fd889a0ff46c5818515850ff60c2844d07fa020402d80a706aa15d42be851907fe16ec2b0838b024a16e430086050d861acc2f6866b0c62177422084bb15f2291c663c54d0809291e02d8a4715692be65708af58b8e2b6a226c18507fe0ff422686338b7635da226c30307fa0e2c040805b014e2b946e182890c661132572c08100b6029c30286b30c62180436185ed1542291e039800304590ff60c283fd1b16291c561cd8d0716020402d80a70c021b0c33c8df316552a2656d8449146d10162dc89910a66263a1fec3030b7a061406180b707fe291c572825904ba07dc13f825f06aa020402d80a70c02181436186b30bda19e43358ac3080a0ff45448d3f161510161c58355078e10142a68cc495cb0d542ba857d0a3216ec2b08d3915952b0e5518ce915c207a46f34a778ac61502523c3f501860e2c040805b014e180422686c30a0219e47084a3193aa2c541f58afe93ef2b041f58abc93ab0fbc1fc8af0933b0fec1f78b0e91eb110402d8abd08a2112c51a8ac301ee055c0944773810e02341e64669864e0eda0c2c2410309113630286b30cd638346e843bb850a26720c2c185024a16e42c08575089a0f4c33484bb07761dcc4188d2508960b944ea853711e9275603585b9162a37ec5908c830c1a291c66e8a86906316e41e98125096e060c2de8a8115e20f141e18c83097a10440d68ae515ea0e444184773824a060c1aa83e515022c546e482811b3519a62dc86691b522c9c1f283e119e62be2334c3d30b7235cc14285451946155c58783df1601113622681850cd2020402d81250776029c30286b30cd618443b98ded0c021b0c30f85b9096e12ec220849f00d637646688c83097a27dc6928a3113aa07224fbca7715ea056c0e247738b72049425d8441096e016c58a8dfb097a37bc70b46698b7215f42ba80b701860fb41fb83fb07e6374c7018aa916021464281898d0a3a14b46f1892d131e0ac412c444d830a020422689f71c42020402d8185089a27dc05387730cd20c0c03481250b8e2c3c56280ed0c351dce09285b90afa15d428c8af91c32140c3b9898d0606171c2968ac51b7a263a4fbc1251ae60a142a280690aae18645548ac103de3702226c185089a27dc57c83eb14db2c3c2e38b1493ef2acc040805b014e18143598631018602dc33485030606171c69b8ac48cd3020402d8e19014d11360c283ef16250ee633486c50ce906160c2812507720f4c1eb83db07aa0eec35543b9830a0ffc040812500b616e42dd83b9097612dc22083bb014e1814359866b0c2217742268dfb00d2328c225830309ae378c074861b81160a04062444d8b72049425d84410776020402d80a70c0a1acc33585dd0c021b0c33c8dd9147a11346ff45dd80b60e2c70b43bb8b7235cc65183031b710ee60c2808100b60fdc05386010d8619e41dc8a6d15490ee6040805b014e180c36286750c021b0c2fb83f307ee030c05b83bb071637d457783b9076e147400289f68777020402d80a70c061b1433a86010d8617b41fd83f707e60eec5778df1076d0eee181808100b6029c2ee861a830b38540c2822b8b720f641ea8ae8830b061470a83bb15f238842dc8ca30102016c0538cc71b560c0c30186c50cea02041154dab870201a4040805b0646002c6d58378998f387c18185b91946180c36286750102186c6db8281076e331a6dec2810c310eee2dc8d73050a152465185010776020402d80a70c061b1433a83b716112c6602d80a70c021b0c2f68073000617f21ddc3bb156518660458259056603121ddc00b0102016c2fe418587a63854040805b0b72387405386030d8a19d457c8ca31c32061411583bb1b7908ae1ff83b71c1e35c20c2ce1500b638741e98081014e386457c81250c061b1430c8e2104560e4c1c086050d6618c405e832300160614220837b0a0208ba0c2c3d31bb2171c5248b19089e0612710caaf0b8e2ad2115c5b91946180c36286751c3e38842e383d3018602dc040822a9c43180c362867507a602041db86aa845708ac58283bb1589387e30086c30bda37c257ccaf90b8e2bfa70ec3d3018602dc04083f507f22bbc05386010c061b0c36285f70cea0edc002830313ef2af46cb825913ee097c04a4e1b8b8e2c2a70cc3030c35385e1aa836306ce0c8c1938e091aa62c2a70ac38b07ae020402d8e13814e18043618e049c2315042a584089c1f365c1e64a4d964a11245264185817a06140b68142830b020407881849c1b0204193830314f5382e0538d090251) (ReplayFast.packedGroup 6 0xac01483230d9229ac52a8d4b07ca0da433686870c6a360c002805b1a66295a503c0950b72049432384bb088212dc1aa822b000a0c042c085750afe29fc66089e105ca116414084bd08f211d42608dbb031e281c3da838b160614745604a07824a063c660805b149e281c5434a7f86aa2a04002805b14d6295452f89f70a060c9c136836914a619b40f486870c6a08ba323c22b012a001409285b914fe02341e080290d92191a53fc22b06aa02540028301024a2a0433a89e1050232840418db10b720224092819301e233045278dbf1abe28c606880c90ee527862de85b913c127de0028cfe812b090404a499d800a0c040928a6114d637246bc4095800a02544f280c3016e08ac18081250b7226745188a7f1982064c01380f101f609744fb851d157a328c6e48af0957b18646dd83eb15dd29fe53083eb14b9279606180b7000a0c0409285b907da374c1f98a611602064c28e802704ba2b024cec22b012a030c092899d1b9229b24cec0050456030c05b8301024a16e44ce8cc10326009c07880fb04ba186406880c919421dcc28e8a7919de27e24cec3d3018602dc002830114d6295452f8d79010a365c12e89e303ce03246f345d78a3a2c2204ac5d7045603541e980c3016e049402d85b9012a33040c9802701e203ec12e8619076a328c6b88a3d143a020c0a78d048c330f4c002830100b6186404180a70c0a1acc30888310a3a29046b58a1e9063016c4f2461987a6030c05b805b00d620c404280a71a1235b204ac0d507a6030c05b80050602016c2dc8a5d14d6328c6bc8a5f04da365c12c808514a6278c12f80a70066351404a4185871603541e980c3016e016c0c288311482287c0418031029e29fa2ebc22b0bae0904202c0c3016e16e40928193004e097407d80f1198226741f984048a73147451a440581aa0f4c002830100b614e430c8083014e18143598611080a016c28189e5949e35ac515453981aa0f4c06180b700b606145858aa71062290429c8a1e933b030c05b85b9024a064c013825d071603541e9805b1942020c7094773950e33bc5014539810607bc0a785388c332b2c2818aa08baf00141808a6b0bae362c30c45d7800a29ac1c580d507a60c0452a85030bae18666bc83f30c31175e002805b1b2e175c4f14675800a191e53586198b8e2992115c3bb050a001409285bd0b72191c56c864707760a140928773133a19d46b9861900d237a41154675850a19d42a24619850a191c2a285490a020eec6dd8005024a016c2c085751ae601a430c82a71a9e0b946608d8114a92676142854506aa35cc33ac125057227ea323c3bb1b76001409285b9016e0f4c1fa867513ca29844ce8b011982064c0428647148519d61fc83d3016e0eec6dd828500b619d404180a70c021b0c2f68abc949b11246c749e5800a0fec1fa83d3016e0eec6dd8285024a16e4526883114be2c1404189e4949b0fec1e98ae519820c9c042838b077636ec02d80a70c0a1acc3358a4d06c52b960028a6895b329844f0c08919c6064c00d80fb13c20312539c0a714e61802561c4491b1e288255ec005024a016c2dc8a5d1982064c51e80fb143a2aee0188aad829e01ba4f2ccc103262904323c0f10c8d278607080e9036123d667385ec87770fbc1dd4675800a04942dc8a5d0cea2af2418c005024a16e452f8abf0ceb34a40c9444d810a0e2c02d8185014e140430085410d86152c4f0418580b602143058a9a800b0c0c00280d315be001406480d101aa27940c28e0107fb171c5924185800a03540698125030a0fbc1dd8303089906166dd8005860600141fe8185024a16f42dc85810aea16ec33a8da911ea2cac1f283e11b6a022c14389d5190620c41908d2514f70b946a749d58b722ba247ac0051b520ff42dc8b15161e0f941f0883119462c02411cd2315c119d60028185024a187433a8d71076a0f7c6ed8ac48ceb0f8c6f08823158918761e98dde889b2b5455c82891b89001600283030c3900161818004880b359455a4005889a020402d89d5014e18143598611000a2ad45568cb8800b11341fe808100b6275405386010d86191447a8185080a2aec33a8a7b0176030c28080050a5e0a6a002c08100b6029c30086c30bda1aac57f8005096a01cc576838107220df46688b20957711344ea8acb1ae20ed46f18d84880b16ec5608561162a29ec280852f080929ee04580a70c021b0c32285fd03ce096c12f82928ceb022c67988f48cd3096c12f8298889b2acc4ea808100b6029c30086c30c8a23d456185750afa0d5428c85b90cd2140c22684048cd306141fe8a7b06aa020402d80a70c061b1433a86010d8617b466283c30cd22c2a53dc5750afa0d5428c85b90b762aa42b08b150a0611344c749d586062752523c05b014e18143598631198527561fe8a7b13aa06145238ac894f70c0c1aa808100b62b6469580a715ca180c1c386c5157619d41e18e0d076e29ea56cc8f507fa2b04045828919e523d60c28ade87fb06142dd83ff07fa158c1ed83d707aa1aac1e9854505120c0c6b845dd8b7234821fec3fd0102049402d85b915fa2b646c580a70c0a1acc30885dd0b8e365418188f5097517762ee8ad91b16366256cc08100b6029c30086c30c8a2b6457a854d05352bd62ee808100b6029c30086c30bda0ff41ff81850b76158456c8af500d2)))) (q (q (ReplayFast.packedGroup 6 0x2542dc80e3194602341da8005024a001c2ee8a5d154a034c660819301f62672003c09501c606142dc808d024a001c0c98029078210141f483f314d9001e0c283b5000a016c5358a5914aa352c1f280d3031e38241958a5b070e2c642f18007045d063e1f98674830b001409283f51c1200a43648a6881c7038c0c78d8b13ee16e40448125032603ec04a844d19820014180818500b608ac3558a41143e2afc018814f0106337c29b80a68457038c0c78d8b13ee16e40448125032603ec04a844d19820014180805b00d616f42dd808508a208ac05383d315020f7c1f083d514562c9c58a814f0976320c225832103021f12115c0050602362c228805b0c021b0c2f6822b0a3a2aec509422b8c021b0c2f6805b157628aa0c7c09501c6063c2dc8089024a064c07d844d198228840718095031e08ac29c83e1165514e632d80850b720224092819301f603c42268cc100b6029c30086050d861acc2f68611106214e42eb8da114662ab450845d7810a016c05386050d6618c430086c30c8a097c0028301052e14ac118453980b628dc6b58a16845716e40448125032603ec0788cc1146229ba0c7c00514d627dc52c8a5f14aa02141f080d301160014180805b014e181435986311a0e08b429581e70cd106160718095030a362c4fb844d13ee16e40448125032603ec66083551502016c115818f157e290450f80830062053c05386010d8617b4038838b1606279425b418f8b720224092819301e233041aa80050602016c2ba857f010a114405386050d66184429c84bb096e110422c84c1031e04a229cc05b010a029c30086c30c3e17b40028301198211442dc8089024a064c07d83ed13ca191c33d851d13be070c3b9422b93ee16e40448125032603ec0788cc106aa2a04002830100b608ac04280a70c0a1acc30884510a7214746df8d8f145514e602d8a13149a2b12228c539149d08ae02d8abf1482287c5828083029e11247054185812a038c57285b9011204940c980fb01e2009c2c0857519820b942268355150215fc0c2822b097612dc22c84c108ea12f423c818f0f6a0e2c5818b15155202146f58a308457038c04a8ae50112330422685b9024a064c01380f101f606141aa8a8100b6175c05386050d66184433680e3012a2b9466085d70b720224092819301e211341aa8a810456114432d825f19d1175e2bf857506aa11742be8519010a2c2c5208b051aa611243b7445195a228dc54480851abd08ae5728089198211342dc81250326009c07880fb030a0d54540805b0456328450380831af90616061825d0c31038e04a8005024a16e40c28a7708a2019c319828b1b6629740448ce30326031407d80e288a302540c28a7708a20224660812519c611342dc8193003603ec50e828901e2016c4f084bb088228945508a3314222a9c041814f0252183430986c30d4a17b430385d7014d28960c285b9024a278425b809514ee11440448cc1089a064c00d80fb005216ec512853f133a0de420d8562944b06142dc812513c212ec220809514ee11440448cc119c611340c9801b01f6287414480f100b614045238d33010607bc31a8df90d0e17cc30a85d7025e29022ebc5810aea0b9404a85bd0b7216ec1ea85d71a9e320c19049e1812a061453b8451011233040928ce3089a16e40c9801b01f62874144805b13c22a846d08a3314222abc041814f151a33d24f0c095030a29dc228808919820494671844d0b72064c00d80fb143a0a240148a47133a28f451289e0947b14fc2ba85bb0afe0de41bf8457073a158a512c1ef0106016c2808df91a660f7c31a8a49144a1a1c0a78d16943b04942dd8545018a038c2b1499d947a267450e40e38b7a038a523ca13133a28d2228c005024a16e452c8a5f14ba29540698a47097611442258a2d1bca298a523c005024a377c52b808514b2034c5328d19148d29de0c28095024a16f42dc8ae50112338c0c9801b01f629dc319828b018a038e07580e3036129de0c28ae51982025422685b9011204940c980fb1aea0a241158a21954e27865208a1f133b053c66b444d824a03440698d271b9d08ae1ee80850b720224092819301f603c4660805b014e180430286c30d6617b4308863104561134336ca33142235746c7444d80b6330a115c5b9011204940c980fb1982284c51a844d15410616092805b0b7202dc1e983ef07f236ec1158cc1032603ec0c28aef147a28740428031029e33d20c2c095018602dc2dc81250456064c07d8cc107de19b42808185162519b62dd8a768c8f36ec02d8a13146a2b040188da48baf36ec5548a43144211360a78d54845700141f78dbb07f20f4c0618a5f14c2113452e4095845604942dc80950bae362c14189e1133a27dc1ff808d078237544fd45d7812a001409285b90c8e175c0468ca30782297401481928baf191c1158095000a0c0409285b90cda0224660819313c203c407d828114de175c5188abe94df016c5658ab5199e20c2518c5b9011204940c980fb01e23304002830100b602141f0851d142628d40a781270c261a9430380a701a203245378cef13dd281e2dc8089024a064c07d80f11982016c5658b271062020c6d486130d4a181c51880a68cdb00140928a5d13ee01a4045828104b20aac062464784560254002812500b616e432384bb0882281c1da808d0782) (q (ReplayFast.packedGroup 6 0x4de0da80c482570ca41a94007800e090c092c00513b5038e0458c76800f001c534409580920e92003c081000e16e407180950256320c0928aa715a22c2c580805f07b6036c2a680a70c021b0c69a4125800e038c04a85b90256320c2dd8561024a2cac56f857d0aea144468f8d0c824b16ec2dc8c830ac202042be8575024a2b7c2888d1f05da242c2998908825f0fdc28c41258b72320c0db800513ba2b8455a8b1501ca09241ea80db153e04940978a0304be09846a18acb03b608ac25b412b81c60ff45954125953e0334133812e812b02540038125037a04aa097c5dd156904ae2c0857505ca16ec2de8da6824b001c07181bf15f102562dd85bd000e0c840718081000a16e409289cf154e2b445858a7900be035c2288e1b160a04ac02180dd025e12dc25d809509ae08cc31286a50c0e192c0538531053504be1e9829482572b4453c80d7010216f40d6882b0a6e071a092c5bb0b7a001c19080e3024a04dc0df81e7150a020400285b90b76035c0978ab5137e358c02180dd025612dc25d809509ae08cc31286a50c0e029c02e8d3b1a4a28ca095cab50afa15d42dd83ed07ee15845548519025504be06b80810b7216ec02f812f07c2029c30086c30c3e09cc02180dd052a12dc25d8233012a135a14ac05f0116030c12c825f197d09ce04080d700be0f8405386050d6619ac00285b904e612ec2208dd91366349469689ca84e7022c00280c307da096412f8cfa825f017c06b8081000a16e42dd89dd0086037411584b70976110404a84d70466188c31286b30d4a184430380a707ba37dc07b812e8467037402180630392052c202422b80be022c0618dd304b2097c65d41e78b7a06b42dc8826837f001c071822b150a38842dd85bd064216e40df892f0a5a342c49841bf81ae017c0408b271b52029c30286b30c62092411681e9153d04de2dd8081000a16e44e28aa314e2208c570805f0b8e2b6c09b804301ba06fc25b84bb0882025426b81e70466349451b80f719b604ba119c5750afe2b3c22c85031a6234f411741e78116079c0f4825b04e62a42117c05f045d06fe02f8a710116030c1f683f704ba2b5456781e701b2375a09bc05f010216e44f980cb014e1814359866b026e030c25d84411bb228dc6928d2e826f022c2de8ceb04b104ae2a68d0c81c7001c2de812501160a2412c825d003a07dc13f812b01be038c09585810aea06d4172860881c703141fc83ef0afa15d42dd856301c504ae0928289011609740f3825904be001c040812b154e2b4453c805f01ae32fc6bf861c8257001c092808b0512096412e81e704be14e405680c10a921514280854b026e06f40958ab300be08bc31686c30c8a0a52095c50103ce00ac00e8015000a15f42ba85bb138a2a8c51b805f01ee08cc2b185150c6a0e7c63f868700fa110430a814b025504de05685bb0b7a0c84015801d002a02042be8575037e175c2fe85630a2a0e7c63f813700f917f600289d707be17f22ebc02b003a00142be85750b7627142b185151a9e04fc63f45398b7a022c144825904ba07dc13f801d04be0204002861d0a720fec06280dd0bfa271229cc5bb0b7a0c8404085b90bae14e42fec005137e27a42eec05f197d175e00285b90b76271429cc0dd018a0fbc26a8928812b018c04a445186062afa202c41100f90eee30380a686c70f546ad412586062b2204ac47908ea01f2003c007016602fc04a8a5f14aa021402f812519fe29ac1368d9704b20f8452989e304be00e46c480cb0b8e346a092ca5500be297c04280c1017e02cc1dd854914c214041ea83631b2e09744f181e702490d8e52f83bb14c20f5405f80c10a9214046b98a55000a26d405680b9016616042be857f08a2033c06c89e314a2010c1b181b50809114602f8d80880b072c0d0807d048e042c1b5820500590d8e06080bf0a8a0eec2284125819e17f204ac125080a0d8c00380bf016615f42ba85d7036e02541368d9704ba00ac2ee8539010200144df89dd137226f44d5805f07c2184e01c860d8196351a2eece0f0129175e2ba840506c6001c05f80b30afa331c6cb825d00560f3411585398a223202228c2ad1b5d113624084d6880b001c06080bf0a8a02cc68e809486c7001c0608d730aea15f428c858106c60b945958ab31a9a16e44794363800e03046b981bd06c5064e07683eb0189001e003808b0502097400e8d9703260f3407683c187da03120c9c19306c7092c115c00513ba171c4eb4193800e365c1dd83cc831f0a8c0624185854a0312003c005012a001a092c0050496273a04ac3030129038e28a8540812b001412589c0800f092c4da4005812a0494071800700ce362c0c285b9194602341da8005024a063c3558a5d032600a41e083f30b8e27520c7c5b9011a049402d822b031e064c226802901e203ec1e083d307d20fcc57c8363080a029c041807f146a2b144f78cef0ed1101602d86010c0a1b0c35986790c2210145218ac3161d10161c58df286c7016c5658a4f14562c540418031029e32f20c7c005024a016c2dc8a59145a33f453580d307ca029c30286b30cd6063c70483230656296c1c383630882112425d8a6484570014092805b1982296467e8a6b01a60f9405386010c0a1b0c35985ed0cd6063c704802906460cac52d8035070e372a0c2c06707ea0a2c6e68632800f) (ReplayFast.packedGroup 6 0x10a424e49df804202cc4ea814093bb163c65649db810e02240ea81ac93af104426b49d5810e02240b2815f0351080e04380890359080610082030b1127461f083270a060da21b3c50306cd03de07b8830939f1c4c70349cb810a0f7c30c49c5819a035c59649c181d226fe0db80c4808f011c03e49bd98d630d42818c5c937313d44dacc730b5924c6032893089e7137427949b380aa0cb24d7c6970a4126ae2a8899d8bce1af2411c5a1104524c6034845a8bbb153428e85dc904711dc411478780721e1a2fdc63d0bf502466c38090921f03240178092921316dc2f7483180ba382a411c5cd19511f1605880af0a891e260f5826104a51e1e13380911a260a5a3c1c44b07ee0df23bdc3f10f891dd6688812c8ee702840d8471b89b613c22e7c5cf0b891c4e2148498824703ec0c6411d8246004c08e42e78e261dd417387890b1616e438d877b0b891cae2c587728e370204042807f01060c3c186871b0e560afc18286610526181c1358207041a1e0c27d878709b214923bdc5cd0ef51f1619883788c4b13bc31286a08ee7172c2e2476f995215dc27d47698c220b3a173c2e70eaf1adc49f42e78cba0b9a3a3c1390d97169c22e46c78ba21712362c5d10836135a361c1d509a1197e32f82bb05a11aee296852285cf02040418305057e1d1c39582e70ead1ace272802c8d5f17042ad46ad86960f42355c58d0b891a962e985c48d471394271802c8d3b13540ecc1d9039a031234dc2bf06091a6604280830d211a5e35c86a08d271ae42d7469189ba1492345c32907320dda344cd571c0d1a1e1b288f500e50f060db80eb0781058e08081628d0b12bc21484968cb706e4080818c8c7310a425284968bbb09840f5863885c3020402f8ccc828b113c1ce814505c219aa285c0a1035914260198072866714242858588834b069432d42e185c20b8c19a83330b1100362ee800c863f03cc29b8cd9024d0c5e18f83170b891a0e1f583788cff0fb41d484208cf707a45058cd3045919e61d0807c8ceb0f6430c467386261712204c5f50bbe1022336c1b50cd919c60de81408cdb0c640b281de826f019409b4643805e190a2acc5590b8918860e280931aa21882196c32d06a50cbe132832e8c87190c037466b87d60dda334c0270451199666985368cc717c4039465b8996171232cc3f906520de2325c58f0b160bfa139c41104e518e631c82528c7b17c4037463b99aa01ba2ffc63b00e50cbe01c81eb04a618f42ff8090865b0cbc19685888c8f0b74322c051023d190e2f78d51012518fe066803903d2099c116862f1aa2024231acd3d06c9025e02f80968c6701fc68a463180fe36222f1c0610bc5115622a8456832701a40c9462d80fe27f2315c393193901ce02d807280df016c037407180b601c2116c05f0459094e041825286cb01841b2409180fe02421b4c06106d10d9e03083668463017c118412980ba04a2096c05d0259049e02e8126876f02141db409380fe024a0f3c58b03cd18a635d86988c4b1aec348461d8d8e18fa2e3c6b30b8d18663618a008c2b1b0c33946118cca1962304c68b0d05181e35686a28c0b1ab434d46038d5a19c2300c6ad0d2515a636585688bfb1b2c34e45f98d961a5a2f0c6630d11177e331867e8bbb1a1c31545db8d4a1a122dbc6c50b6d176636286288ad31abc2b4400d8bc200322ebc5df0019171e2ed800c8b6f1764006453981a20a5602d82948a6f017c66145318116329227fc0e718f913f60758c9089f7163427d42df8b1e0b7a12ec08b04b9095e045825684b3022c12c425b8116096a24cc5b90931126e2dc849a893b16e424e44978b72125a1bcc06906f105060328140828f01940a3414980ca052203ec06300f9028e04380a2828b01940a2414380ca050a27cc58d09f111ee2c684fe88a3163427e418d811206320c8c08903210dee034837a86fb01a41be437780d20dda202c33119310ff600289d687df00144e543a5800a27121bfc005137d0d8e00289b2860300144d7429b81f2047a14acd6700dd0a4e3568642850f034c6aa42738ba2158a119c31d0b89058e03281b502c60502115c30b04ed079e23d85a10b6d070e06b8292837f01a41bf40a7896e12e4214849c812f330c1288cf0800f071c0038cc1000a025c4e78ad11482090c124805d154e2a5c0f4822d0c6a1a1c2ff80a7036633bc4fc819580fe033413380390121029e00381c7012e00144e78243154e092454b81e91982290402e822d0c5a1b0c3228ad103060c0453c80d70526094412f865b157d025e66085bd0b0215d4053824304920b940e181b319de338c13f81950cb6025c48785b910bd025e0df80851546285c4f98a91157200f413281e9045a18d434385ff012d070e2dd85bd064233042c0857514f5066e0068d7b0c69029e66080890b7a16042ba85bb014e0c840cd828714f5029e04281b319c606546778cc1000a16e44e289b31ad226ac4d7805d006e070c04885f90d8a180c1b180a713a20f7c64189d68387001412f82630cb627020cdc085198200144e289e9136626e402e819b135e03cc0a681c30376275c1ef80a719ba18020e1c005198226cc02e80850b72070c31186250d661a9430886070252029c22083d307be12ec4eb419b800a27044e285bd0b72066c4d5827b04c621a20e3c24b024906fe02e805f1465))) (q (ReplayFast.packedGroup 6 0x2e340cec063070a2e12091c06900c6274c4e48385138d03de1c981f315022aec26284c309760e0400d800f07860f2455e8c8705b6048c122863313ba048405d801d061e067412b8063138a052c36880f716b20c0c5bd412383e60e4c5408abb07860f241c08abd039212ec6438417098a02ec05c80ab0c26048c31982bd04de0e94368c06900c62d541818b78874b018c02c8b6517222cf41d28b708c67018c5c0461380ce018c52343a5810a0f7430940f780ca018c5a98b9116b6111c04283dd01ed072626284bb074a18cc0e444bb817a02e403480650afe15d42dc8459097518ce16e801b001e321c18482f902310e9603183a5190e0c4c5c043a580c6071c1d241c9851e0724183827e83932afc03189c500d2019402c86d1158218cc5b48b4b16de2d745b581c907ba3392319c0390c6507260aa81c89583018c4e2806900b22cdc59c83dd197d2afe05d8063003a097c12b8abf165e09845984abf84c6099c5b34abd803e003c2c683529577018c5cd4a819502018c5cd81f3072612fc0bb8063024a277255cc01b001e163c08f4a8d80c62e4a540c39303e62a041c3838f000a01a454684bd098e2bdc55ac17714a61712546c06900ca006c0078c5917d605dc260811f181a0b740688153152e309a540c1f307262a0425f8ab8950300140348a81156a132c2638a8c95032a04034801b001e034455d8177023e0b7454b8c2895770e2c63384c71573001455ac17713b92a5e6b38a0a950300141c0806900ca007c00d800f02962a041a9811f0236163465684cb098e12fc546815317da0e2c5f84a8d982a0e2c6084a8180d20194546838b188e2f8c2608a80951b2a346258be50982054c6034a8d897a13245f3815318112a265488c0a87fb035c551439387262a5c0f9439394921dfc031846d172e29243bf846d07261b541fe81f3070202f4055806900ce01641c58a85153e31943bc8421079226f41ae8bb50aaa00bc4ee81710c1a306a542c387189d0e4e524877f03e60e042368a7715090da662d839318b907ce28b806306020e0405e80ab00ce1a1c1c58387071a2a345ea8bd317962f145eb84bd0daa10841e183c917a22e7c1ee8369005e03243bc850315122f620f8c1f303e215a2559c5690d692abe0aa84470ddd2ab60318b96955305c45484aa789c213ea552c5830aee11624eec01b001e047c4ee811a954701646664aa1810a33da54fc387071a313c6328c6907860da46314a978702292453b4a9194e2293c3524a898aaa17145218a891785290e02c8a4319e90ee632882d286d30c9c1ee80bd0172140425c844107720da228bc069179d144e28b85770a2529c605c80ab14e12a3600f800f0b1a0d4c50c4a8982fa293a543ca490909069e0d380a2950b01a462e4a8182a6301253fc5930b9129ee220848494f302841e84a7782ee123a538c17d03c90ee61dc83b694df02e400d86be87fb02f405c80630b7212dc1fe4a6d8ca20b3a534c20d09e91a1e0318b488017002c001868694cb0bc43a04a6380ca018c5a94a6180c62d9252dc06914b60e2c1c78bc894b701a40318b4107062cfa52cc7690e35293603480631732140c5c44a49949229645268a51817a02e403480650972294425b44698de61d9c234876094b302f405c85a10971292617d8a4d149201945fa8a5914b602e405582fd03ca30640a982f10dcd29265268a5914920bec17e8a5b00ca02e405581e517ba056c3794a4994b2293452d81571491296e034806500c62e545a88447171529660328a4d00d2116c3b34a5188521162526ca49029629345288a4f00ca296452d8159029e2f7a52dca49149a29440a58a4f14a629645218bc294b3052c52980631692052c527806316ca0194031814d16a5294e00d800f05b6047a528c0bd017212dc2dc858b0b6a1712527c0b90156079418481e0949b29240a5806307fa162c00d800f0b6a29445268a4f023632b408f4a4d8296006c0078a59149a294a52cc06517f1294e0a781531781293e032806316a2293c5b14a51829602e405582fb03c9293e0a68b46949b0bdc08f4a4985fa1bca3b9c30f0ee5291e147824c948701940a981591775290651a8352947b1b043724a378dee1bb41af86ee946b01a4033867d89c214522f1c5e3045d198e0f4822e81bb100c331867c8087010c06e807c946702c405785488927124c35f4685877a1a12091c19d024528c60c183b5093517f62fe864e945b174420b84d69457169c2c44a258baa327a510c34109df13742774a1f89c213e250ec5a708a5285e296862589ba189428f4a138a56137c28f434f861e028413d4347868e0d3c0164a1189ba13c43b4c7690d29281e04680890935280e15b8562940301ec23e8371075d277e11184fa8e33194416847038e06277c38c49fd8c0219524f2c087011206ba37fc309010e022437f477d816e02cc046808913c612e424d470393ca1c0c18482030632076c3be8087011627f45d58267187127f617983090406076c3be808b1842097c008802304521634184823304051df6128877c93ef1adc32886c093e702340438417079927a626e84f093cb023400346ff83b606b2370c6e1021e1bfa386c30b0e19277e18380870116277a330c251060a1484303866093bf0aa413d470d843609f20a4c0b3004205244f189df0e19278e046808913c3) (q (ReplayFast.packedGroup 6 0xfbc05d80b9015600740be8a7103be132c2e2830f04ae0914034806517de30ac61d8bb3029e0994371457f863201a403183ef074a0694213c3690792184a0d2c0b9015605f453881a503bd0e960348afa82af055c0348c1283e7034401881f2833f02e400d819f031908ce032806917dd05de2fd80f682af274c000815901a200c40ab863d0c45055e4e9800102b203440e24123810607bc2db4119806e03de06580928077169c172400181ee048c0ab8001046615fc4e98063170a0e0421383e3074a02f4055842100ce018c02c8b4902ee2aa45b28b770b6a15542e28119167a01fc01d860c8b6b01a403380630a262e7428187788aff055c000846980d2018c5c683fd970a0e0c5c942338002055c091806900c608cc5c68063170a018c1fe84c916c90ff61c18a8c84670004034806304662e320d3c4c70b89046608c81a685b701a403385a30a2908ce07b81570002048c1d2842704660b6c2e284c70afe006c0bb800f023e0b7408d85d10baa16d41f1845f017602ac031846914f20af43058b6d16fe07a41fe460b87062e122bfc06314b62d0a213c49f00d20194031857f0aea16e41b1845d08921d921d2c0630036003c2c789ad02ee047a16dc063169205dc52942338002019c0318b76800308cc01a800102460b6c1d284c9098e109c068806900ca07cc5f74427800a01a45de8a7515690e961c08001024601a45e7800502ee29dc2da89dc85b708cc1c7800100d2316a119c157000201a4624400187160e1c0ab8c4d070e055c1808123070e055c11984c90002054c60542338002052c1c58387000a055c091838100ca2f2c119815317d108ce55c80b901560e9460382db046607921d2cab9017a02ac54484208003048c0ab8387000205dc5e5400181ee055c1c3838b060211241f18427189a1b3c034806700b230bc0008c3f0aae144c1d28c52884f055c1c3838b017a02ac1c080f702460f8c1808449084e108462644278dde117c23b86fb0b621adc340843f084e04a42f2c4a30bc2185a180c06517d1055e09180f7093e0e0400f801b001e055c0bb8353023e0b7418084fa88d3174404180850dba1b6c2d886b70d3e1aec36c430182ee15f422189dd0b6a122a0abc1230bca0c04234868717a60f242648b9f02ae2f0a234c06517750c0623480f700ca0c042248bba8603179407b846907020c0409145e981a62a8c0048d5e86370c6c33943018d0e018c18083e3157a02f4055806700ca01645e98bc517760f0c1e4842117a22e7c042802f019217a44e88bd90aae2f1c0008a4302962a445e145e98192021402c860a8bcb11a4031838b1691101e2f2840688d301a42348bce899b07a4116446980d2018c1f7812301ee127c1c0801f0036003c0bb835313ba047c2da82dd0916110c27d44458bd216c2221c06900ca160c2bb845c82af054c0ab41c98b2e16ba0abc0d10c85048e26180650392055c1c68bf7070203dc09181c9000a110c0ab8387071a271424f893117aa311426684451912054c60d415780d2019c618806900ca2fbc0918069188603dc09181c90886001424f806908d2055c0a98bcd15e6303c2668c8888d307240698cd6888b0f8c02c84490da600060698619106217b4000806e8887127c498844300b211a43198c4507860f240698c63088a2ed2234c49f1262110c03480591882184c06983c3079231545d88445939600bc2fb809288870e04234876708ce0bf43bf41c981ee127c49881c9155a110c034806500c611120e4c063172e03dc24f8687099a24c41c0806303922af44e9812519121cf24e9c06900c62e323b6c0bd003e145e7048006899b170416d84d28247018c0918b490246145c1c68bd4824703dc09184c3099a170424f8931070202f4055806900ce019412282db09a610842ab851313a60e3461a8bf718d61124281876c93a701a430983c300d201946308c2b17de304c62b83e7154113362e0849f12620e0405e80ab00d2019403182db09a610842ab84cd171211165a684450ecd133603380690a26127c498806500c6110c5a78b75149a11243b6444388861d9a091c123098512ee03183930975048e091831b0b7e071c1c080bd017602ac03285590842091415e84cd04be27f45238633071a0f2460d8bf7185a274c5da4a4781ee127c4988063172e1cf607b806500c6110c5b28b53155e0bbc39e49fd80d2018c5c680690c260f240348065182630ac5f78bb313a703440a980330122282a309cc4907223172091c38100d2184c55e81230c662bcc1c88ae28c670e1c1c68c4e8c27071c2e24393871a0e4a261c06900c6130c31586130c662e1a309c38d1725130e556863307270e2c63241198036003c185830f023107ce0a9829481ef07cc1c98a8101ee184c1c684c305b6019c0328c1b0da330d44f58bf689eb083416989fd09e9130e1c08387071a271426186d0938b2af457346d1800a1712309ca8101ee01a41b480f7072607cc5408613098a01a4609806500d22fbc0a980d100d201945f7806719ae30c2309c4c3000a01a457b84d305b61712261c0690c2618cc2618c5e8c6701a41b4461387160e3463484c318c903de540806900c603dc5c6806309772e5c031838917250b6e0b8801b001e0b6c0d18118874b140c37b40f79502018c07b8b96834f02ac00781a681ef03dc0e4c06900c6) (ReplayFast.packedGroup 6 0x1bd41a08b8481af03dc2464037803e02940a8815700c600dc37d847707fa1bbc25e81e2806f02940a883810b52122c052801f000203cc0ab803707060f5c22080630de212942138b82806f054422f80a5003e16c435e86030d6e194435a80010d9e03cc0ab806700c601641ca8325007e10dc1a086f50b1a164c06b837f16e6069c25e803681af07c42eb8c9b024d00de221811908a1007e01b838102a2000406b801f029e066a0cec4991c0d066e3b68abd0253018c5c9830316c903de1198a48803f054407b85b3070202940ab801f001e0d4c51a8a3708ee1bca07bc0a50d9e035c01b8381067a054422f800101e6055c00f800f0df60d4c245848f01ee16bc35e86b50c06066c51a86f706b20d741ca803100c604942208abd00b204a430786170bc216dc0ce8303097a128c60e419d80d2019c0328c33182e07c4260842308b9066e05286fb003e003c1c0835301ee054422f8abd091e16bc35b865101ae00dc2ba857709f604640d385c50996305a08cc20705b228f206bc001029a02940a881570702007c00786f301ae16cc23b8a41146d035e000814d014a0e040a880f302ae007c00786fb06a6122c22081290c2e178407b80d707c6128a07bc5910b2a28d437b40d7870202940a88001029a1bec24584410d9e00dc19e845f01e6055c2d786bd0d6a180c63885c907ca20c40688394819717ac2e44037800200dc0a680a50d9e055c0a6819a806f055c1c58381014a054401b8a61149e032c3b68abd0b8900de01b815707160e0455e80a502a2018c06b876d167a15640ed81a481af0e2c53040cf8c5e08ba01bc157006e0002065c31d14e100de01b80cf00fe0f5c02c8d46814b05440ce817d14c20e04052815101ee00040ab819d01ae032c1ff83cd08f20f5c0038abd0296018c08c8449033602140408b8f16ae12fc0cf85c483370364079805903e6071208cc0d900b21b4c3ba40f782ae00040a8819d014a032c1eb817d0296016407b844114c2036436a877481ef055c0a8838109861d9a065c11902fa052c031805916ca00dc03f80f30196071c07b4119951a018c1e48b3c81af054405283c3033a05f40a5800101e6055c0318059078e128406b819b16be032c08c419b800200dc0ce815102fa052c067862114c1035e0ce8446814b06740a8817d02960004079815700c601640cd8357097616d4530857f078a02945be8b3501ae046608c81c79aa2071a052c381078a03cc0318059007e0d6c24f8a49050e02940e38d5101ee2cf2143c3c500c60c7c59980d7050d0c7e02c831e86b700fc03180590bca11241ad831f1675179607980630252183c6a880f716662cec1f184c68aff052c0be84bb14c203cc25e85e5007e018c1e2857f014a0f8c3108b3a8aff018c02c857f063e2cca2bfc0f300c6035c310857f167517960318b7d1706035c22483e3106116d60ab8151033a0d5c25d819b02fa052c00085b507ba018c5b280631702035c07980591a0916d60318b908aff1124263c0d71061130e2248a86897712840428063078a2e42250c07f088f018c59e41c78c1e071c6c94357833a11a2143c0f314f620c20f9c6230c3e343c30c81c786b604a20cdc19d02a2055c000846900c627640e38557173a019c034851300c603cc0338059048a2ddc5c28b710a060c9401f81e90dae066c33141c7870202f40558421097a131c23c81c7017602ac031831b0b8a0af4187870b03c711245cd419d82a205f40ab8387033a078c0f983c9181507ce0f1815102fa019c60081e302ae0004018815101e60a1c0be814b00b22e8c06481f3048a2ffa143c1e302a200040be814b180603cc14385ed19f2049a0f1c19d02ae0e1c000814b02a20d5c06880310c760e0407981e30942292453d435781a200c40a580f3097a111c310835703c62eda1f7c0f31b3e0fba223c0d1079218ec1f7c1e318a10d5e068863a833b055c000819d02a107ce03f81e903e6282c1ab890883e7032450585ed19f204a20cec17d071607cc60b415182ae12ec0ab800102a206741c681f318350676000819d098a055c0a8814f01e60fbc1f18449084f17940f143ef82ae0e34634419d82ae06740a88381017a02ac261838d150a0f0c36a8421071601a40338c3518c60f7454f877906be26f42ab85e91889067624f844912621d9a0a8c15709760004556815102ae111c0ce83ef084e13140ea89310e15109e3b3806900ca116c24f8a4908da1dfa1f7c06900ca1bbc22d84c50de506760a88447021a01a4032806303021bbc22d86f3094a06741e48a6f021a06a436f43a585de1d0218fc03700fe1832119c4490ddd078e224812882af055c4e9800100d2078c621831f0002274c1198069084d08ce119814f00d2019c5d98c31050e17bc6a8890e863f0e0418f8abd0002274c0ab806900c60fbc18183a48ab302e4055800f03be078451280a2874b08cc0a7823300d2019c6188c5b01aa335a18fc15713a601a403183ef07020e94309826f060702f4055817d09922a4421041e3874a078a137cc49071e316a0f1c31900d2018c1f78381017602e4055806700ca15fc1b485590606078c0ef84170296323c1378c3117de0c7c61d4303861e0c0a2acc0bd015632242ac8420860701a41b4831900c60fbc05d80ab003a0af42ac819904ae30ec1818bfc8aff15fc18c806900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x290652083cc94ab164c21c86ba8f3b11b4238879c93cb00844f2479f88c611c43cf495588da118c4aa494f88da118c4a74a538b4614423e8c7d108c21f7a43cc87908ca1e92338c4590ce2114a527c24f076a1492194c32906f5293626e851e830309240c04a4986e211d41d749ab8a5a26ac6554a4789021b124ebc47513ad2796008811f13c9108e295842289871a3c2614a43882201ec24083b294830fcc3444a3d8b3e173423f8ca88d1b1a3438d4a3988220ec24e2c3c7035d05de27381768ed313a44e246cb878a1bc230ac4130d9513ce3b484f2842b0854110802c8bef18542fb47d581b634022edc47108c61f520ebc1d701890eee1dd85db094519de04e81b08cd3060c0d545c78b8e0f8433b83b680a301443344a3789ba1482508c20d142110562058414946b158c12383ac9417115c22c83f7096d280e0d581ad13fb012c08f49dd876a32da4e9c52d0dbd27461da833d0795089e08b822705bd272e02781ae868f0d1c27c49b78b4626da4e2c2350a2926f62d289b786e214524dac10f0fa126be296854e92cf089423d490f921e1fa24b2c46d08e21f3a4b1c9af0b5925861a584f892a3137c2998520921f11bc4b04445888a10fa458c8c108da22c2484c46d11c520c61f683bd07951dd61f984b88ecb1d94231846d12a11d964b0846112e11d8e26f852b0a411d862cb88928ea3145428782390a89110e05c84b708851cf629680ca840702a405981e504051c462cb88ce81bf06ac0d780df03c9180e30183ce8e170a0412b46f78b2632c2378c52d14fd075e0eb83208ddf169411d84e10a211b7e4d5893e8dbb14bc2a746db8a2a14441bbc3f906ed1b6610686d78b2624fc63a86b70ace29b22b2c20d137229a42b287688dab050422e46d38d4218a4282461f98e616aa14ac2950c3d085e272821709f51b3e11a84e904091b361fa855e8d97174c50146bb936a13ba1bfc37f0c3d1236087848c8d7301541a946b38a6616642e44693882629e2343c56b0ade143a2fcc5f90d6919ce15c85628cdb137c29984228cc711ec27d83510d65190e6c885628c7b36742b14151856e054231dc41709a918ce20b84ce8c5b105c2ad418585720612315c5cb0ab5188e289823d0abd18861038aa68c3f137c299851e8c3308ec28a4339867213aa1f4c3e907ea158230bc5a30a1d184e1fa85488c1f00043b0460d87d210821f7c30707dd123624685ae8c07381c1f483d08bf7164c34945eb80021d8a2f4c0010ea11796013802904ba030c703453f817e030429f45e383061a6a2ebc029002e047a20ac4150189173e2c585cd0b8916de215802c8b6b174426745b3855a09fa2bfc1cb0189156619c8e06803f137c2ca801e8aab0b44657893e8a830ce419584f88a7f09740158e0684df16541378a128a6312ec1e2c3c50d99149e1a58a1e8a330fd42a242958b260a5435044cb8d3e130e354854e8977166429785c889430aec16944938a5a14cc4b2435d8a5a0d72246c3b90d6d11de22e8453026a123a234c42d027a1b2a223c5d109a9007600e80bb04b910de2c585ce884f02fc0f2442386be14121fec4df0a66149a1f7c2a904fd07060e08966878b1ae449f4395836603121c9c2b102a10dfe34b8cb486d3087c23d4367843e13ea1b1c2ab04fd0d7629988c686b70a242a240dd81aa03720a2c16d028907161ff81c48247017c091435987ca0d9a1abc0e90cd90c06064862c810302042dc808514be328c52e808314ae362c52a8dc314d615f42ba8300863f16e40c8802919c203047038006833f06ec0cf431d8102020c34d430387f60a2406243018a06146417342d9841a09aa14ac6b90b590a1e009802906a509be34b85ae8467161428a41fd82a6335a0f9c553133a16c20f8c2610385078e1fa81e18512150a0e3c00b0bc507161c5826e838314bc2968962834b06945c9862b172d06961c9836880df00bc037419f8212124a096ccd9025905de274802c8197164c0654157865219aa0a8c5d30ac102460fe853080df0324048806e82530c3c36341198a7e030c2a040f78bb218ba06bc04f014502960f08a2503bd00de2318766803f2acc2d640058a0608ba000c06502ae00140008a63071a2fda000c00502ae00045318381070e03dc032806306c6007c1818bde8003035c01b8065000a055c000810d070207040528387071603dc08c81b117e601940318363017a02ac0348067084217142aa8be117f6144c281871082330e1c032801f07922fa206bc00502ae019403180d7070e2d4a06bc00502ae0004052806507162fcc2e1806500c60d8c1c0830306022f7c03283c9006203440ac8177174100de0028001006e035c05240f780ca2af451c40d7899201945ef815901a200c414a40a580ca018c0028b52806f00145318157000a007e032838b17e500160ab8037070e0e2c00f8c4d006e001405281510702035c18184c90b16123a06bc0a5000200dc0a786cf02ae0e1c00f815101e60e0407b80d70882123c5248c0b07c6034441840f7800200dc0a78157070e007c0a884bd181603441f74037803e02940a8800102ae0e040318037029a1db407b811907fe13244db8128833715c42b5845c8233007c23440f78702123c3b6838100c6162c1fe83ff025100de00f80a502a2055c1c0803701ae123c52480f7093e110a07bc06309f2) (ReplayFast.packedGroup 6 0x1adc0878718853f00dc3b385a714a1053e2a880b9933a16b2055c0670e8100de3a08a650efe0bbc3798c6f0d6e194417682e90e4e02ac05c81e5006e018c168814f029a2d9212dc2bf0ad100de1d2803681bb00cc06e403794ca00dc2208488806f29943bf8441006e01945fb4237946e081c127827681df174c158855c80cf01a403380650b4a03bc2c282e4844f01a403385128447080412e41fb81420f3a0dec5d5199106960688a96800b140c31a8004830f0abc14f80c48303011403e41498616171209dc0eb1ac104c614289c0821318f42ad410389c2277a053c0bf01821512023c58d008e0c3411184fb05e60bd42be85850d8e089c101860f14f5011e023830f0142087c2d94047808e2ad408185e9014d040e2e884170c86156c50f86130795029e023841713e617442b182b90206190c2ad8ab503a6085c1a4802d0212122c05384ab07f211a417f41098ba2158c15c81030c86156c0ea811108f2111c64983fb030e04c45368549154e138411e86da8207174426784d7039a324a053c1d914ea031203bc087011a0f3a023c077156a074c24780470036018c03280ab0172047c0f285eb00022594376404780ee2ad40e98217008e287c23d84f90b0616142bb84e3014e040c084813b005a287441884b9037a0a3417f413b8112023424e4109891e278c55281810059040e0238a1f08f601dc55a81d30206081c3b289850b261232081c21709f2138c3018087005a029c247810505fd029e3bd86830795011e03b848f156a074c10b8349014e011c2c184e109ee0bfc0818a1d03160de424e83c7077a041425c80bf036e152452d4105827a2a92081c2ff04b615dc2c28583014e123c081876506f60414084814901f204ec0d283c9083229720d2c48f079a010c0d2895a82931d9424782e50482090c0a483c913c221ea0a4c1a5122d04261e385590d5e298a082c5770b0a00840c3810101f604141728243046e2ab41e681a5032e2a343e74105878e15643578a610361040e17f813d08b20de422b404780ee011c10b81d3156a0d240538431031612741de83c3143a1634081814906a2062c50e85b90042168c25880fd0211040e27d80210b1a0bfc3a384b9017e1524122855e808f2ad45348217008e074c55a80770692029c2c681fb020a03e408182ff0276037c2de82e30b1107ee1a4821709f6074c55a8077014e008417f8a7103f615e4146c23f05c907ee27d858d048a150400385890b22081c2468984830304f417f410981be03142e08672808f2ad4534821703a62ad403b8349014e03ec08081870042042424780470293242417f4047842e096c27d8047048a0522023ca33008e079454687e08293157c0c08aac821304240808187091e282c2d382fe814f00b45578089010e02a40598a5c80ef183c0e9821700ee13e42c1857d0b0a138c0a489c5005a07ec044808d0166029c503414980ee13e427185850b06085c55a81d30c06021c016811102921dc20c0c23f0519052608884f909c6180c23d81d3030e04040cb8149090a06020a4c4e30aee160c50f89670796103434184b7029127160888a1d0316042c24e813502620ef425c49679946325c22e4771821604cc468407780ee0224043808d01660f3424d87708c2f0dd429ec53b0c2d0d46152853d0abd01de0e98217069200b455a89670b820d44218818b093a0f1c1e183bd0c8601da357c3c31c0e0fd4357496783a6085c1a4802d0222259c218818b138a1272536c5790af6042a4b3cab506a30bbc46841d386a2259a03bc08d037229b406281d3057201da55ac58d0612174c15b8ca70b8a158c27c83c3000d24262d2823b0db503be2d2851480ef01dc07744e59212240210cc4e5043213ea213c0af084d1afe0d986be956706c40d680fb0c892abe029811e955b10346e34aa994661582551c27d04fe0a8412e46cd861a06c40d681130d9909a612882689543118c23689149523129438945fd8bfa1482366c0890059110e08a80568373023454841498b0615dc27281b908ba052422145418a82381c20686cc8e8f16e43a349e193c230dc5d68265184527864f0826104ce2ea24f0cba504c6307a3a3ca710e8d126e4f0849b153f0fb425c4a5b811a11ec33183c303161abc0d64a2b8a26294c20243fd84a20ff250ec18b14b51d1e2148a2a83731d1c50e41438372050a45cc1f704b505060dc810102811bb654686ec891b22e424687e095230cac0164a8d951a2efc5a2815317712a365468b4f02b22f6a546c14d029e2d82528ca5112611dd63ba849c86f30fdc1bc46d198361b445cb4477830e06ac0da810a888715dc2c1847708852a261df83ca888707ec221802c950f062424c4a858b4a29c42c44a818506144253dc4fb0b0a138c27282df14ef044c01642c585860b140164a71858e29c253ac4ad088d29c6164802c94bf297c06f4a6f83161272536c1870222072c0d4442d8b4e10b416485888967127c1e2403b896e12cc0de803a94d702841e64747891e1d1c2424a69927a11b448b40fd81fa03fc2c44a63835a298605880c103c915fe0db84b883a7074c2bf4a5f836e06aa52ec1e5035127de4fb893e94b710c424c43c5878a29fa52bc46308e21f0a3e9c46308e21f4a353c52d0d4d064e0c9851492b3118c23887da8fa31f44237846512b125f63fa846512f9)) (q (ReplayFast.packedGroup 6 0x22604483948d2716fc26745db8d26176a4b2c5b90b1223be218842f005921ce1ed8df28e3316b435b869f029e0984290441f8b2a1c62129c41f0ac100260e180090c9107be0f78252905310c4085412d825a08b2181c08b0605200605680c108411a5e65a86970ec51f0623688728de7018c02286f28f2f10a422b47438e861e5a3dbc8010f82118c3db480188ca11c44774791868a2a2206bc5d1082e158c1e680e1079a035c1e546f7867a087c2284581860e0c3c4174559843e0ab423d855d0432158c1e48964814b0c1c052830f104d0ec603483b10bd1154e109821d00590296187830b060e16044148a91094a1564052845f105e20043c882bf021e1bda052c30f0b8616f42e0855309a606cc0524559861e20a42e084790ab11d9e3b3879890530c1c18788288b030c3c183882310510d1e21485808593161416483468b03160424b45598ab218e425284cf0822160245cc4a50c651f5612182e48b0310a4389865b08a915ee2c2857b0b02161c1008d8b0c0614422e7c59912f115661df8558839f05d42e740c988f2073a017c02f0191147e2d1851e87eb0fd41ad47d1875222e22bac5750afa046428a85b91946001a01dc3fb00751f361ed87d48f0f03343c3470f8f9a1f420abc40502ae0f32093c1730e1d00266878d6f0012049a4d2c41106960f2a319c5d10c6519f62cf8aa7047e19f2455c30f0e5515161fd85448cd30434334489b91560bb444d436986960da24d1c1db0cf1267623c845a8c77174431d4985841a29624c0c981134a14cc4d349818a5a14bc4d1497989be14cc283497189622a1a4b3c4e904b925963018278898714b426184ee8f9b11b423884630f9904c6098856292c7014c1a9495b81d20792338c45901f219c2067c1ef019d1b7e29786de83af0834347865103ae13c20ddc5d50b9a0bfa0c8c34b08f506360c681910376125a48bc015004e046a487c0270056198c1a94113822e044c0bb41ab8a5a28da025c1ad009606aa475c2510ec516de07f85b68a2f163c16285170b1122e60ba870e90f3045c16f47e9855a37f23a1c10f10151a4e23886928e7f02341f989be8d6321e45d78ba704c22eaa349c46512e1176e2ed87e88293163c0a445a58a56153a2c8c33d076a07ea246c2511301082e2d288b911f2123449f86b70b4623ac2c8842511fa1aec19f834310c21a7c347873f0e8623f426e89e90d62082c12882c10d22171c51b448d8b4a22e447c893f0d7a168c4758591061e118c47e848d0ce61aec47f88e3067a1a4a246c9ab051e123245cc8c90b4a149c2d18c6d0b3e15dc430848509f623f445c82511879232610f8aa68d4b0c24352467986120c822e7c0450cf1121e1cc848b0b9e121a43cc87918720994612487984ce098c61040d981b219d2204c40910f1231607688c480070abc001822c8bc3178431b48c5850a3582038c0d102b601c245bc01700f906fe1fc81be8463334c1184009801208b243cc0d500e50cde1f9833690a7259448744cb89962212418c13f0b4e115a3c5c78b021e1fda29ec36f0a791e4e5948afb0a062ac23bfcaf30876286a027c04f0efd1dae3c9810f100d1c3e07381808c170e2c305429b80a60a6a386c1d5148d1b36231876a8353021c045870c8033021c0448019035227cc38740218022008c41840198032021c01280210022008c08d86cd023d20c615682288feb090c28a42338af608ca30dc02b00520b2a00ec01d0c351566014842f093a156424b461f8c3e13ba0c3c30f030d1fc61e883cd067a0ed450b47e78b7e11e426b472193b21c8458847338b16163c39988ca8fbf0e2c1c787de8c3315bc2b583710c311f862df85628fbf1f7c57d472187162bea373c58f0dce043c390456781aa034c56942cf93f614420ebc567059d061e0c381d68c7f2b7454e89ff0c7e2ac23efcaeb00aa1dfa3e7c39115d51e862c6858b1089073e2df81cf0ecb12b426943798ef21d942b5857106f203123cfc5bf0ab6190c3b2856b0ae2324c06283f908a51e16024812a8eff163409543b380ea0d341d947798ad615c40db81b508ad1dc63d8820d0fdd1d9e087880c87db11c43f3436d8ad615c41b6845307da0ec23b2c56b0ae201940348458826304c42ad4747916e043c3ef474188e21f5a399c10f0fe91c9e3f8810f11911c7e2d282e4860b0afc12883048e33137c295896289230a3c11b4337866e124470346f381fa00b2098c3fb02611bb6429825111891abe2dc85c48ce72884236861e8c7b14b429041959aa2065231ac417079504ee04582890275184e4bc84650fe10cee1df833a8c1f168c3b4851f0059032606480728c070a2412e437d87d60df22a9c4cf01d6134a05cc0b90aa517ae3c2871f041a1cca2d9c39702ad157e19383dd06c915660dd818c812b012404a807d074e135a0a1c0df036a06aa080c10102850fc6022811e82470fc419881be819f048c067454180aa08a228fc4e706e61452265c4710f4112de3cf8878895720a41768816891b14b411b447d8a1a0eba234c0db07b232fa11bc4dd0c02181c11b84f0888f14b4190828f0dbd1066265851e874b01540dc437987820fac22942e380b636b2157c0d300e50a7e2d482fe800b0f940f4800481570e1c62640378e820ba43a0829f0e4e117c532877f01561de42ca80370ece183c23e85af0de6) (q (ReplayFast.packedGroup 6 0x2f40fd8113053a146451540ab84360c2c16f81a90b1e01a411582c30236092c24880fb024a02ac54881a70e02144a06fc30b0b1e15ec0a682c481af0c2c2c78353013e014c13e857b05bd02762d4821b04be0b34387848b185a30d40f4809d189e0104107862719da08b204ec5a905d223242f4833d013902ce10d8d8b048208aa055c7c500fa04940d38333015502762c9807508e6119c3eb86bb0fb501d646a861f11b1015e1568395008609fa00cc10305d20bd417980df0032174402b8417096227cc1a88a570a5214ec065849f0902203a02bc5d10b46105c25889f31bfa0d4429d8185095a18ec24081b50366035c54889cf194610ac22e401981be16a440b80b30bb612242c985ab0d6e2354347820b003205042f440198032104c1a88259187a123419d80e3058a0b5c16a8075069a027402b40e3861a080c2c18431042a21e407140b38b521b5405985e911aa16c435b868f0283288449c40b38b4600641b884130166161c2c2853d040a0d141a6846a8167104c2d183710ed202cc01b8113068a0812059c5a3061a0b7c0a082210c4608fc28a83c10b0619e423b8d0308b9006605480b303ca006206fc2e901be0bcc46d430389ba1aec219856881bf0ba406f85a90bd211b41798cab0d6e1a3c46a8a2111b1080e2dc830d0406163c2c484e702260b7c0a086790429037e17482f305ea037c42c88d90b2616a43db85ab0d6e1a7c0d588d481bf1bcc1b885a301be1c8c46840df91e20c3410185a306e21da420e8303095e1d4419d85850226037c16f818b04291236246887a8de70bcc40746718b261aea102c7f50759038e0168215046a0814071851086d711d41b885a30ce108ce1b582328677139c1b58345085e0cea338c6710b0610ac24886f30e0d1c8e25283028e0f014c524470199460f2a37dc5d510111bd623184710fb91ba62318976872b0e5412646d588e21eea352c58d0d490c0e20e8429143a1b52161c2c306051b9e10f80bc88b7174c22d46e5893e0ffc36144e38a5212c21a4c4e3069213e2371c1391339148e12883051462148a18dc34b148504ce18d802d0266044433c46c58baa31e2112caa7042e08940164317862e135235fc4a909a906fe0df855a8d4717443f4469d88c61d02346c47108c61f6220ec42912e1103e207841d0189037e01b80de8c5b118c4a944b18ba218b201dc4ad096200ea340c2ad04e519e60c588288cc705dc2a3465b847626f2329c28f0761116e15b8dfc88ab12943cb437388b611541b9877a85b711c416d460f8b721b1a0d5c2510355182e15483b08b6f081c2db45e991d20d1e40888e5068e224447188cd0baa076c33c86d90552216a1a3c5e910210cc654884a50c720d1c32d833108b517a647088cd061a163c2dc8c8511c5019e29680668b93094451b45b7867a26e22d7c2510d210aae14e82ab0189051e0da8146816302c406081de8287145c034c30f00d105060a081428aa70f2426b4303922e0b7a0c7c2b5031d000600083028a8f00044b24531800223ba28bc0010aa50b2600082c88263000409841858002061226dc0010e7d12ee000890e892300042db448180021a720bbc00102ed044e000811288d7000428b43a580020e92211c0011189061e0008186882b0004542440d80021a8a0c7c001031d0f06000860e8277000409d41b9800206e2162c00105890c6e0008a708567000420a421580020852153c0010cc5076600081d8854300041e041f380020a9a062c001018900b6000802c829b027c13e411789b6167434640bb876a18d2044c2a9017901a6050827c80cf179c248855080cb02840d7406381c20af202cc1a1023900de000811714ed006e00080a1017a0a841598773035e02242068a6b077a2a8c01386be8003000417d8066801f137c211400180ce006c00780bb00020bcc08f40018002019c01b876d0635000601b8067063200dc03382a9000211ac18481b1078e16342c7833d0176018c176805900ca053437d86e30dea159437240658dce2822000c00100ce01a403182ed075a0ebc1ff845f03e50166034806500c6016451f8a2f140a28ec4d8808507ba0344018815919e907ce01b8067056e0a3c3a581f30e9111fe2ea865288d7019c1768700800b0c94002403780ce0bb403380370e020ec62ea89a28003019c00082ed0e750b6e0878cb2829b054c0a689ac81770bbc05d414f8b2a053a05dc0bb00021cea113c5d11bf9079e15680bc829f14ac0a740bd861e028413f40bb806e120403480631471019e01b846b0bd2019c3a9847503cd019e16d846b07621d6c2c985af0d6a31c4113846b01761d5403387368177152c05e80bb00ca1404297854708fe11245fd447f80d23182113c4bb044e17221d8c54b0bd202f405d8a3d08fe1d542a3852f18d5089e29482270ea90b6e22f85e900c610441d841e78bd201a40328931154a127c16d875b0b9a079a16dc2db0a621d52235c5e90eb21c1c01b89a70eb6164c4df87530c16117c23586c503aa1ba2305c9bf0ea6269c3ad85e9083616bc35b86810c1617a420d806900c612043748425138a1c8c08783ad067a10fa4e2c76d1383163c18686c6937f17a4031841b08ea0ec24d3c5e90836018c23f83b08c17018c1d841c580a6272a055c1c5172602ac62d41c5838a182c5c649798b7e156a1cacd8b04ed) (ReplayFast.packedGroup 6 0x6bc10e80e2822f083408b415783aa028453586c3092a06b203bc40502ae0f3a00dc207021a006a012c52d04550046008802500ed096605f80c10a91094e0ea844c846f089417f41e786a6258c33b40ab81420c3c3b980ab035906f60078183844a019a0a4c2410a2102ae07d8aae80cf019c055830901420aa41f7834f040e093c49f86b70d1e27a444d83b9021a06bc0c1868f0cba27a434d889a81df005401b40ab829202ac17c81bc8157052405581e701de16c429686b70d1e13bc19e86bd0bce1a7c52689dd0a9d079e0f388be8157019c0a485d3061216a430a82f90156123c58e8b1b0b89079e36c8882837b16a426586d908e21eaa0c7c48f1635052603381490142076c18482f915660fba0a4c06709da063c22f847f082205220c7c1e700ce076c2ea8309031e16c435b86b503ae09640eb8593057e0c0c446418f80ce13b40f386ff03b617541848593113619cc1a38411037a094c25384a9031e0ec20f3c067056e0ec2077c89b0db22202033c00f127e20740f383070d7a019c07782c3108503be18382b101de08da161c81d03ce0c1c49f86bd00ce207c18382b1082e0b0a164c2bf0605079e11281e6856b14a425940ef8a5203ba151c2b505461c0c06242c78baa0c5a162c2c705910b0e1c98529046d02ae2d488b10db202aa153c3090d5d0a7e04d844284fb0c542e24259888e218a129c447117908ce2ea86ae83df14dc6a481ee80ef0d4c03b422f805a124407c8456845b118c23689568457153c1ff8134844b0ba411241139466044a112c2f305ee088600788dc813b362c04e421b8dea25f20dcc1b90799085630683ce815b02fc05682bc841f1b343c0420b8eea1262101c79d08de1e920e0c493038107d64aa897b08c225a20e7c59b0cd904e62d38479027211520d4c5f90b5904d6347869f09de274452641158b2614b438c4111817a01a4140822281c70efc0c5802c813302f41a78a7914d607dc1d28a1d0bc9003e46c800f11a6026423c81cf01c60cc440a40e391a6003c04c81cf0222038c0d4847903aa0d2449f86bd0d6a179c6388115154e08fc12486d1026a275411241a991a6003c04c8479039e044408c81a918d614b4299890a822b045407ac52d01ea1bc20e7c0e311a60c6c00741a988da233208ac46d11cd0446469800f013211e407185a9035222e440a40998132203c07188d3001e044408a85930b5a1ad463886b70d3e197444788db10b2234437881418a5a127c2914115801e234c07185a9035104460ea8773061e0434088811513b610342c985ad0d6e19440a082d11125050623184250dee1112071c09911aa003c469814108f2073c40a88b901c6079e3ff86d90ff1038e05280e3103d073e00f81cf112a1b6442f41cf88f212943618411068e0d04338414191a6003c0e781410d6e1a3c277833d0682290c1a341cf803e073c2cb8812839f007c2d686bb0d6e194421e82d10ffd007e2c9801e828316b42cb81410ec106d6045808704f9027e26e809f0d7503d6372854e819f03d406741a98e1a011a0d3c46d0c5902a605480b50579065e2e8855881330bd4007c00f013211c43df4099801e02640d387bd0f1e11b43da86d50b521edc22f87b91522129420886ad032e13420d3ca55001d05262368346813311c4007401f8b5a1adc34f84dd0d76026463a401994f206e4535400f91b20a7c00c8149003e003c40d88150c720ed41bf4149902e007e14f8019003e069c42c88db0292235a0d3c01f04be32ac35e85e70d6a31c439a8739033a236a00fc29f11a6069c00c801f0bf61a8200fc30d0b1e1b1c00f85b9000e23cc1da83fc834f086c0f3419d8a5a26ac37884690a9d05261288696801f003c46c401f90c2183c42f400f8e2216a42d586b70d1e007c4668a21101e23540ce88cd119e1c442d586bd0c0a16a446b800f008e236a00fc5a9033a233c21283810e2216ac35e85e70c0a235c26f8149003e069c46d841f0a56053c2d281f50a0e036c11686370bbe100a0d3c80f034e234c46885b91381069e3d9871105b6223a0cec01905fd05363d487c70db21e6a08dc4dd0235052626f853506c214120a0c8ed0db2217208dc09909dd006e187801a8227174412940df81b621ca011c02301bd040e1c087de81ff0d2415340f7882e0f4206fc0150975035e3468612816703ac1bc40ab8f822212007c59d001d027e4f48099867a081c03ac069149e07ea00cc2f50031015e04c8362806f09fc13e829d04b90066179801905d2086c185858f00ae06a405980750a3e037c2d1837105be1da428a80370afa0dac40b40758032086c05982e91192097c1668501013e164c06b80ab067a01d204fc01904360c2c02b81a90166037c16f85a909121a04208809f01ee095408140f784ba245c53c8a6b07321464289409f8032164c22f85ab0d7a179c2d484890d02104410d830b00d208ac13e882d051e092c04f8551024a046c2948149005203fc07d8513097e121c1b7819d0795037e11980de81af16a43db409d8c06144a02bc0191192086c059809d0a3e035c17485a90bd2097c166850100ae11b405540e3927e019c35e40ab986a30b462781e90082083c07b822e80af0c2c10d80570166232428f80d70352037c16f80e30586123c081827d013e02aa081c60304ba144c057829d039e0e52071c1a90436)))) (q (q (ReplayFast.packedGroup 6 0x15f42b182c7021602c4084410b800e13ec2be85d10ede1cac41184c90226120c0a3862b154e068c0cc810b02ea0b0a089c2f1000f044c20b800702fa16d2089c417154e174425881750261001e20b85d10ab6001c23d811301d22a9c12c830d03bd044e15b8007822616342e883150c1e105c355857d000e11441e383e90d1105d605a80b70a91044e2e8855d154e09cc023811304b2077a0b0c161053505760708aa882870c0c4834139882e0062016c52d005904ce02180fa80cf019c45e412f8b1a2892033c80b00ce16e42c688bf0d8a22b2033c72d0e5e230c03388b508c610942cb81c90d6e1ad4347869f1016226c08f84dd13d2027c1a1833f0ad221540f682510b920b042e38524820b0bb40de4067918622fc0de806708e21ebc09c88bc80cf230c45f81050666019c46388bd0c720ed41bf889a820b11b42d886b70d1e288444d4067917e230c08282ed00cd041623a812f06e216a439882ff0cb604140bb8411076504be500833d0b26047e35d889a82230bc43d340ff89c213e4345867c81fb158c12384f9146a0cd40df40f1907a0d7c41a404b861e0284025806881df16540d48506805700ac00b822881c7034c3c480330bfd02fe24485db163502f6332802e815f02bc14282ce815717dc1db40a588220062038c03500e1019607c804502ba019204ec1750301026e1f689968133089408e4065844a047a02bca29144e1712016c4dd01421fc41ff81f68033006402b88d28033015c016893b003202641128057013a019404d80a505e224f436c8141126a149c53440a580ae24da04dc019013a094420f82f10135027602b8938805b02641788225005a029404e402d8efa015c25580470692085c0e98133003a0b0c209819112c20b14016818b143a15dc1de81090b82297c07c828c814b006405288c1057e28444ca40a580321b64032409d80ae24d204dc0571279026602b892880cb229402bc2ed00ca060c47c80650136174c04c8057003216a429382f311fa23fc44b84e50281026e03281830956015c2dc83090d5623e204cc4ab00ae026403285b90d4a0bb40c188f881330bb403288ff003223f4128841f11f50196255830900ae16e421b82ed1201015e17688f08033019402b80190132060c4804099803212ac04c82f711f10266430806585da006202bc2fb0031012e0d7824f0bc5006600c893d10d6012c2558593127e1adc347869f013e24e2025c4ab006e24d2016c53114de00b200ec527008d00664358929014a1df4025822509560c3c2dc858b006e028400c801d0f2229e453583bd00ae0aac05e82130a2e0264275818b097206bc2d080fc80af12ac050830f0312107428581af0afe072c50e8aae803b12ac050877d044a0c3c205801d017e062420e850b035e15fc0e585d7143a145c08f8069002a097200ec40b05660aac1a780bd04aa007416f83450316145a00ec0bd043a14c401b830f0b72162c0fd80e3077e0ce428b818b01fa16841054019895602843be830f0b16006400e8801153e287403282150456145c02b4065814200dc18785b90786125c2bc8587136603bc196401d806e0c3c53c8a6b050e0cac1de851706a6079c03480bd00ae07140d9801c803312ac01b877d0b72162c20e84290d0a1684155834f017a0804111821d015e108453c82870031012e2cf822509560c3c2c5877d0096362c032858309d2139c4b3809d015e030c04d80bf09720dc417e81e50155026e2dc8a1d0a2e0442032c5110a2a0fe41ad404b8efa0bc411284ab00962874032861b0285019625582f1009628743be859f0b16026c032821d0cc5019603484aa80970194025809b84261b3a025c77d0b3e162c02584e701e2062c0c4802d0a2e026c13c829d055615141fb82410a2503c62c1830f0a1612741a781b70431012e18785b90b12151c0cf809b043a0714333804b04f20a7c0db895a80cb1df42cf8225061e16e42c5858501e20b2c0c580fd00c903c62c2859f002a084c0ff87690a2204bc05387c5055612e4126837105fa01f2052c58b0b96029407884ab115616e449440f18d5e21ea052c4ab061e21aa01ec62113ed00361b080370b1a08944648559043e0da464f836306f20034178880e801b00dc08e847b014a0ca412f84ed09161c3c62e8c2d17aa01840ea86e106d61d0c3b58795007a03fc04181eb04de0844078832700190de61b1858d06c2327c1bc437d85de003a1bcc2fd05de003c2c0436b8e861d9c3b5841f0f290d9e0a5806e86c716342e283618afa0d9a1a8c6751c0908661de82aa806f0284187821f043200da1a6c53f0d910d1e4a382ed12190cee46e81bd11a9042e2c1858502150cce48f82ed11cd0cc610389f6862f237c176891483f309442fe82d0835b0bec17685e8820f16240fc8107074903ee0d881ad01f60fc20dfc1bf07590c361a5804686070834181430b8baa1aaa181c225113907560ea872706be1d1a17bc2a90dcd0bd63b887a4825f0fec0974013804e004c11442e98e8614bc3b542df8786126a055c0a101562acc53c805704290b5e24f86a685ab048c1be832907950b0e10b81d3069200b2099c21703a60d24099414199561adc34f865d028108ae1df822a8283050439e42b189c20d24484422b885e2a2454f849683ef130c2c8841883ab26d445940e3869e028405e81fb03ee) (q (ReplayFast.packedGroup 6 0x22241ff884700d216dc53c40758b1a01d408ac52d133501d62c781150a3624fc35b868f09e2081c277833d0d3e01d444586d90dd904562968848818f14cc563858d120624fc35b868f023e05440638685022905462c7889b0db22b1c14181ef1561031e06280c701c227fa08fc11f083a045208fc52f1095031e06280c7065e1c6a08ac52f132102de045808d016a02dc4f18ac7160e150c594851d0eed00ee125803b0167091454e403b8482045415b82b9054a15cc2e185bf0b1e15c43258ab113b2047c58d843b00ae04744f280b30f3e25e401d883081672c6c0598a8301a2056c33d411f822a09042c58ab100be2764220811f0aae2ca426686371ade19bc0a8848f097a13245918a8307ce03440ba415187020e741ac8afa823f25e408f8108822b0adc0504021801e0082050c2ef0141042601e872113b22c4432c838f15d502862c6858b06750086156858d0b16163c01085eb1539027e2e181b5015100f601e82f105f6233201ec1a9044a006401e8109127e1adc347869f0142057444d859309ba200c04f8851022a0ccc2e484170a52054444f40a18352006401e8109035a164c36b86d9127e1ad405082c910e902861038109127e1af42f386b7035602841f7891c835b1b6449f86bd0bce1adc3fd8833035700943518332807b06b40d480190356001c199858d09da06bc01e800e835f175418481db054e111c4ae41ad835200644198007127e1af42f3833313a614b41e289af07b2036c38481a71c0906ae1128803044a226c00383330356175418481db088d06ae112889e8303010c0c081b08353248417688e8826f298409b419d924a0bec1a3819d020a25ca0cec8390b1a00644b685b90d8a24920b6c0db07b205b203fc07f0339036603f80d8834f01fc33a41a380fe368a0cfc07f0775066603f82e2832f01fc3e6418b80fe131a0c4c07f080d05de03f8a7282eb01fc6a0416d80fe1c720abc07f0531051e03f8cf6828b164c16d4131917a21fc36c8988825f04bc1328267156d04be5458263151d02262df85c30642192a042ca03023902060b6839d089e020401481450b16122a028c64705ba0142040c39d089e0dda01fc68301ce22da00ec01900fe02043e587f3044a007437c879901121e9409787ef007e0212097c7cb0f320c242ea858d0d5e1f92042c225003a1f2c040879901121e943f982f505a61954149865304d102063e58085044a1e6418381db01010216112801d0f4a02143f987ef040e04bc16986550c02051a097c225010a1e943f787f3003a1be4086c07f007d0216103812f026219541498225010a1fcc3e5810d0f4904c610382250d820072097c207044a007425087cb025e0c1c1b0830a825f1e9432087f3040e1f2c086c269051e0ec43cc4085806e1d9a025c10d0095020e11b81bb04f902060508ab280ff055c35b807f0102089432e81770cba1a7c34c81748103089435b865d063a02142d4804d022101fe0988189010a060c3a2807f010204bc00c407f810a060c35b818b0e8a1a7c041876305ce188430e871700fe020c135418b8d6e089432e817483130bb40984175863a226a040c08102e905de18e87288263055c35b865d0261055e49f80848263089418e872482471a8c00c40858246055c3ae4081810a01fc04185b9010202844f7813113f1048e0ab82250e4a0bf4375810f024504c62f2813082eb0c7c040415785f60bb43a641238cbe0c7208fc475003103d622f801908da118c18b841101ea0d2c09189a481eb047c231846d062e006422f81750d3a25d449f870d0d7a1ad437485e718e203d208fc45f003205d4231846d062e104423f800f087205dc52a895904a60bac2c985c1023e15940ab887682ef00640bb87d3129e0c6c231896a82ef2954231896e82eb16a40ba81f502ea00640bb893f0d6e1af42f38189004a08b20c4c5a90e1e117c20b86fb154105de0ba801908be16a438781a70b26001c1168177001e175437d81dd07fe0b5c26941778b520bbc387417588c605d441b8a55107505d622f80190696269420881238a4e048c1d5415d93d2226a0a3c9e9044a083400e414385f60bc43d941318b720d32089c527056101c61c880708223019c465410b8702080a01ec10905e2006408882ed007a013449f86b70d7a1ad432e85e718e20c7419981c114fe1d3c48d86df02161b72088c8350b1a257c2dc86c51241042e06d83d906a104260d6891881ff06ac44d403f841a137415f82510d8213cc32a803f0526181c16c82690a42149406683e11a8d03f61ae855081ef2764058cafb070e2baa051c7a5021e215a023c14310c9007602387af02221ec400e878c808f028c02381110f61028e3d6804d800e0062023c1bd05da1ea200ec7a906121eac2ea81db088e226a003c007145a18ec20b85d1003a208c315864307f603fc2a4401d882e001c2e8804d008e0c3400e89d701fa0642026c04d154e105c2e880b102ba065c0e980a28163013400385d1082e18ec55383cd07e60422026c0070c76105c4f9858d0ba202c42de804d079a03dc520832b066e0fcc27b80550d7e089c08481f3082a003c417404d882e174402640b1800e18ec20b858d0ba2183c520804d809a158a003c5d1016213242b18245000d02c62e88633098a27cc09840078b1a174455380070ede13ec24184c90982) (ReplayFast.packedGroup 6 0xec00b80110b16093411d806109923252030c01100662a0c044814b0a71014e2c580eb09fa1324210848507d6066a01cc58b091e122c25e819a8057005c54e4029802e2a744ec802915f600cc01d802900722c6c1c08501002215bc2b5805315ba145434380d300560a2c039806d01d617b45918ce709b6157c583405380520ebc01c404982e2016201cc029002e00f40248b1b007a005c0088053138627240308385138e0f0c1e489cd13520f7401c80cd04ce18c2029c03d0022170c2c58391071a2b8c56683c904fe27d4133806f0296042a024c9bb152a0e3454c40298076005c008858b13b22a7458d803300520e041cb83710822083c1268049047211f454182a100d100a62e185bf007a1f3c014805300ab10ec02b403b802e004401d801913b22b7454e8b2301a600cc208803d00aa2c6c03687cf096a2bea02ac41113b2005c54e84c91506015416a877b089e2c1c52583df028d015654189d9002e2a740198afb00560152036c38d07c60662034c01113b22b7454e8b231652034c01983e703310106008824c807700ec26280188077004456e89d9002e2a74069803b15d60104541805500d217cc3268063049901a6039807107021e0c58d406380222b740f881c3158e097c048405580222b740698afb016201cc0cc85f307ca0f743268b29160e07c40f18ac68093056c29c4047841a22ba020c063138e01044dd403b896a005c00889d915ba2a7457d80d3006600ac27e838100e60f242f7819513fd00ae4ec803300560f741e18b06805727640088add01a606640d1838d0125005e00b823f0ad615bc02a80290a2a0f0c008858d0b1e046457d8b0713b22b745588b2907ba0c9c0698503038e0e0435c83c9005627fc12f80ab0601005e052803d01ee00f457589d90f9e2c6c0088add01a6016c01e858d0ade15ac2c7823f00762ca4288877b0d062c1c01583e104be055c1a0801680772ac42b6858b0102292c01d848f099227ac541403b80222b7455880d30296335a014c58d072e04aa010c231055d005e05b852d1331004612589d9004200442b7856b00760b540a48021007600442028077009e0f2c33580290ae2011c0fd8271031a09d403180170b1e048419182d50a02170c2df850d1562015c53380cf158d011e01d80210022101403b804f079619ac047858d0b1e00ac024403b80d600ec010803d0022162c0588afb0e420e341e48b1b13fe0d9c245403b804200f4008858d0ade15ac2c7825f007600ac12386b9047a1b6c1bd80f6807700ec023824b13b201260108011009216cc01e858b00c601a40a587cf163612142648539150501a601080110b161c3c2458b1a80c700d40198a928093092c010803d13fe0f2407b4047807627fc010803d04961c840108011080a013c1e5403b808e097c01d808f0042004403b8afa8077008401e803b070e018c5754023807a163458889d907062bac1438023009206e2031c02100461c2a023ca9d04ca2b1a010c0210116021c1c0824104962ac44ec8ac7017a27fa010c02100c6092c03680110b8616fc2c78a8313b2011c0ac8a4b00ae0404034406d849602cc54181a513b101a607c808480c700842c58241063208dc03180e90ad615cc213813705c9018e0108241014215bc2b581cd00c601b428a836f03b1018e0318021048202840e6824b070202cc4ec80690066152c0c282a5081e0f4c58880d50811018e010824101420c641258381002202cc4ec809f039a018c6ac84c116222c8c1ec80dc8143162c18c82370ad615cc1ab82e4813f162c05f40938b8616fc2c789d915062c6c0ac815300ae0584525406381ea2c6a010c2f90141004600882ed0041011e0a9803b84962762010c241007615bc2b5806300220a8c00882f90ade00ec4db801100420744023824b007615bc2b589d90a2a2ac4541844f00eb03440fe8a4a8043162c429818e802300ec2b7801100ea0a9415c86170042031432580c9003101d603a803b015202b40368c8d0126004432587e7003101b62b7856b00d9024e05680a90ade15ac076842315020af203ac03b0ade15ac120824514a6145404f8375014e0aaa008c011027e00ec2b9823b0e3d004601d856f0ad6004405a806d818602ba008c03b0ade15ac2e1858f002203a411d82ef03be2794062806386ea1452008c03b0476186400880190b7e135c03184d480231634008856f0ad6064a031c03b047615bc2b5844b0a29011e2df87790ec900ee01d80630b1a162c15482ed008e02ca034c58b023201b201dc0190882170c2df80b304822ac40f4803b029611e458d843b00ae04b40af8a4a8077092c031803b0b1601a423a836d00e901a62c5824b048202cc031803b00d2030403acc8b00db260459440698b1600744ec803d00da08dc0198ab10ad615cc2e185bf05ca133409e862f1aa201a402b843b02b22c6c541844f1ab21c82034c58f13fa024c4ff4063807616342c78119165201a41368281153a01d405b81bd0a66226c106824105da092c55889d9099a18bc6a8830113fe09c403140b78a66240a03ac1191652163403a8115133101d61368a9d0502093c0de893f0d6e1a3c34f807509de1a4419e83b5079e09c407082ed057901d62c7889b041a2224154894280d300ec08c8b29016e0a3c2c6858f158e031c03a889b1332268436c85930172))) (q (ReplayFast.packedGroup 6 0x2403d800107361a1c009c0050b16035c12187928013000c0048127001700142e185bf00a9002600080030ade15ac005803d000a2bec1c48b10800b000400885bf0aba002458d80030492000c1d083a707020004594800315f62bac54e8243000a2ac2004c0090002000c03585c30b7e162c2c78b1b02d6010c245844f0d0e2ca457d824900461f44014805703620ba2004cb1b0012000400180110b7e1574009800100222ca45258add16220f6c02e854d01b60622009c0e7097a19fa004c001000615bc2c5800900262c6c1d480390916090c529803e8027000400885bf0aba0024001814b02fe05e40b98013163e2b5c5228b1714fa134c07983e709fe062c224877e8013005c0108001000615bc2b580270012066c005c00b04861442005c00b0ef60f2a013c00307422bea010c017000200442df85610ad615c458f8ad7148a115c2678b17161a2bcc1f3805d0a9a036c4c18497080a0e040bb401786aa0004343819b0006090c3c9819d149611245914009800616fc2c5848b090a05ec26a4001800609240048003004200442df83a90ac60e9c1d0817f0002005c2b7856b0b16163c1028027014600cc0f183ca804f00240018021075200042c5817f074e005c2c78a790ecd0086010800180022c6c0008013000600241d483a70076163c032811d006a00560d083d08027000c0bf80308003117c00480030022170c2c5858f0026005413f803b023a03ec03c80270bb612dc0e6802b0276000434940278012000c2e1858f00f2090c1f880f9004e04744f280fb0bae0114008827f08be15ac2b9858b045e1de400082e50056192c1d884ca802b162c00b8013003a000c2e185bf0b1e015c02480651506055452540138026002600185c30b7e00bc0b98057005e000c0278011008e090c12f816902fe052c00a843b14fa2b5c52280091555013e1248002808f000c017817302fe005401e80170b1a162c0278047110e0d0401085bf1432154c00c4047805e0be400b80471539013e001802f02e605fc00a80170b8606c4027805100a610ec54c40538b86000c0178173002a06c400b87a1009e162c2c7820d101901460088a0d142a099c5cf404f8b161ff2017c015002e000c2e1858b0b1e04cc3b3802e802b005c00180110b86162c2c780e502f209240b7807d0086005413f803b014600ac1448256802f14a402780cb002e000c124801104862c6c56e8a9d15620ea402f8b1102da332c26640178006005c12481790086090c008863e809f0ad4001801702f214a42e185bf08be24fc35e85e700321a4c027812700a9013e22f80030ad6162c2b8869307fe106c1cf84530a9e086a00bc5290966005a017c02f007501060328056807716fc2e18056806b000c008856b0ae61f54044403182e6288a017c0030b1e05cc08e40178032000c00885c30b7e163c26a84d301ce0ea40bf809d0492010c0c0809504fe18ec1e783f500561e2c02b401380f6000a005c0030b1a1e12001c0030272000c00887e08007000c009816502e2052c4ec800b002e00bc0088567141e335c502402f8006004c0be802188762c6a009c017009e00f400180190b7e1132001c0030022005c4ec8567009e00ec0098021006201cc2f6805b0b162c442a68a8302b2007406c83c48043004c4ec800b0082170c2df858f1506015c558864501f201d2009c01716222764027803d0076002c008856f0ad6170c2df858f005e14044db85110a2a0dbc04f824d1562008402b811d039a004a010c031004100be01d80030a9a004400b89d90ace013c00585c30b7e163c5588b29006a17b4017807313fe00c402c8056806b016c01a81a7164500d667683fb0a6e07845634013802216342b585730b8616fc2c5858f023a191402881a113ca03e413d828d0512061c11b40038022002c126800b1562004400b89d90ace013c01d8013052e19242f88d6f0005004e01d89d9009e16342c7825f0026162c08882070b8616fc01a86d9120a0bbc32387ed021e015a01ac58b0b1e04442c6899f00a60084018803509e9014e2c6858b133e163c088871b0d2a244c30882ef0e660b4a027c9d9002e2c4408180418082002e00b8b11047e002c12f80910067004456e8a9d04c22b1a005c23f13b2002c0278011002e159c02d8add153a00cc0cb8b2903c60424583838107aa0662027c23f0022005c4ec856700162b7454e8ac7009e0e0439081090ef62ca42ee8b06809f002c11f89d900222b7454e806302322ca2023c58d0b16163c0238940801727640088017001600ec28085c31622013c594850d15f61c84030823f00a5013e2b7856b0a52013c287400b8076005c4ec800b0a1a2c44594804f809e08fc54e404f8a9a018c1c0838f15d6013c3c389fe80c700cc15785f50bbe037a005c011002e27642b38235007614042c6858f16222bec343872100c20f5c294833d0a82002c54e8033055e17b42f78ce70bb2157c58383c701222b1c35880e30c4a0842030c721075a00f2029c27f153a0f1c01982af160e23d454d403b80222b72015c011025e27c44f3826113d900a62c58028802f005c4ec40298992014c0b3848e802f00a401d8501002215bc2b5802b002e0e041ce83a30a2a2bec3438aeb15ba0a2c19280d30a1217b42f98ce70c9a0d942af83e3160e2c8c04682a100c62a0a00bc02b0052) (q (ReplayFast.packedGroup 6 0x1aa43608207041206442a8854f0522004417085ce800f00cc001c225004e0afc00f8019000e002400080030056005410684f30015007e000801f0046005200fc225004e0cf400f86550c0e006431a8007076a00242d7800a803f007c36040238032000c015401f840e083423d800880370afc08b4017802e0ec42ea824b0626049400d401785f60002008c4010079000e2dc8002801f003c0168008801f00dc000400d804a0bb401340018002006402285b9003e0042000c22500320114000802f0062116c1884001801614b4000800909ba012c006803f002d0036112800e800300640228007005e008c55384e109f20004293834912120032000c4a50001008e00c80450a96011c01180350082002c08c803900860b54630404389be18e41da85990da6284a01cc04709be00f4022801906aa00e45488639094a10a4371847906e60ed420c83ff07120e2c2688163173100e60248046806b00e4011c54b0082046404c8bd9044a010a000c5b908521c4c2d18001092d002e00580228013002401a401d80120072025c0090ff9012600480f0808f00241a3404580122102021c0090ecd01060048980807f002438a403b80121d7a019c009129900be004884c804f0024457402580122272011c00912950056004887080230024417400f80122032006c0091041002e00482ed12210026004800b06d224fc35a8c710d7a179c00685bb007a00dc026802308da003a005c00b004a00543e381450021009600c8009060e0054305802f107d003e004825f10561c1403f882c80170be41be400980320024008800f0662002a007c2ed001d004e01382c2801f000c49f86b70d6a19442c98009000e004436082d105b6081c21a843b154e096c012801310de003c4364025928a137c4a4401382820bbc3e4400b8322002a004c00905da0bbc0088013021e08940a640138aaa00461128015004a2014112802500220134033821f127e1af42f3800d0b82232444d80fd051e09dc127841f100d0046112889b002224fc35e85e70d6e1a7c01287f70032001c03389d30d9626bc14883d911d6004c22086fd033d004e112811305da22a2008c025044a16a444d893f0d6e1a7c008801309b225840054025800600cc112802500ce00ec24f86cb113500ee50e8a07058500ce00c8025044a019c00a889b13a60a3c1d888a6804b005400c80070ba208940018033114d008e00f8018802b005449f86b70d1e008c510803c802b00fc0de893f0d6e0b3432e86510076005416882ef0f29008e01182ef0379008e01d8025004600fa012c025127e1adc32882d1007d0096020803f059a24fc35e85e70d6e1d0c012879480830064340803a807f089449f86b711361af42f3803f004a019a01fc12300770414112803f008224fc35b869f007603fc03340418db200fa01dc03b007f24fc35a8225109e21bc2c982c88077089400c875703ae226c20b84e3026900d64c588451282264c184802e8053000c2dc80288043008417888ce8043008449380350f860bbc0054021904a249c01d8923044a228436c893f0042219a01dc927006a1f0c01cc31b003100d611281451141000600081068067000415340318002183a017c001046500ae00081288053000463d4027800210b200fc0011449006e00085c4802f04340fc400f89be24fc35e85e7083e14ac2d2814f01de036c04b400b802e0064000800f0612002a00bc81d002200f4236881f0b2616ac35e85e7001e14b4001854f07fe00042dc80190baa08942d4873d093e0be404184d4802704443fb82510c7900460268009801e002400982f90306206418481450f4600640ed80110fd5004e00c8001060e002e119800280130bcc0c188988007002446882fb0005002617880038012000c0058019003624fc35b868f09de0cf434f8013017616ba005c013009a002c49540038006009c004893f0d6e19440098017003e0894009804d1175007e00180270036007c0044027801621a200dc00b125d005e360801b05a1004e0018013006e009c0098009127e1adc34f868f0006089444d8017023622ea013c0090006004c011c93f00431adc32e8651002b1b0416882070095004e0058015002621a4004800b0db224aa009c013001224fc35b86510d820052009c0090026002c49f86b70d3e081c0108aa710d2098449789511259008600482070dbe274c553898c802f057445d40138026089445e401380120b340988991127e1ad463886bd0c0a1adc34f8013040e0644553803d131e073c14a89510b9e1acc1ef85370bc2128a00ac2250016228a009c9f70011002e005801312fe005415483b100050056005801310fa0064001800b0026089445d80090612076c008898680270414004400b8016002400182f7044a0c2400c800703b622f443f8991002324fc35b865d0aaa19a4182400b80320024001822505f2164c18485d503b6111c3f182db1135002649982ed11ed00161a0803c8007209c1768814800315c42df85c30ad6000c002845f0012002c1cf80210012000c0058001073e1a1c03d80128017000459480090006000400885bf0ac201ec002858b0016008c04d400b800a117c00480030016005c2c7807b023a16fc00a84d680472b742a68b10802f000c004839b000a117c2b585c30b7e15c400b802188b210ec02040178006) (ReplayFast.packedGroup 3 0x1a00041128005021e08940018005800e002a001c0070032002400a859b08ca1094001801105a2193c32b825b0c12136421f833d09f2003c00d8005003a004a001c003002e00a2000c1430001007651e8000802f173400040038006203a00ac0030041004e00188d68023000c42c400f80062352006c2fd0001002e001888e8013208c000400785e20002001c0170031000600c80170002001c005800f001608940038003002a003400882210476000c01d801d09b2137400486ef022615d4009401d8442001c29681f9021e0bbc00e4011857e002c023804109be23ac4c286610d421a7c00482bb0c52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23108 : (runProg 6 (evenMask 217) (s23108,get4 s23108 0) p23108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s23108 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4939 u14 14) u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z6096 u52 52) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2036,(R (R Z7421 u52 52) u116 116),Z2036,Z2036⟩,Z3382⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5294 u48 48) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z6340,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2286,Z3708⟩,⟨⟨(R u65 Z424 65),(R (R Z5492 u27 27) u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 (R u29 Z1458 29) 31),Z6656,(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,Z2613,(R (R Z4062 u14 14) u27 27)⟩,⟨⟨Z594,(R (R (R Z5819 u45 45) u48 48) u117 117),Z594,Z594⟩,⟨Z1818,(R (R Z6837 u52 52) u116 116),Z1818,Z1818⟩,(R u121 Z2960 121),(R Z4668 u48 48)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4964 u14 14) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z6152,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2081,(R (R Z7510 u52 52) u116 116),Z2081,Z2081⟩,Z3470⟩,⟨⟨(R u102 Z293 102),(R Z5343 u32 32),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1212,Z6404,Z1212,Z1212⟩,(R u63 Z2418 63),Z3805⟩,⟨⟨(R Z491 u106 106),(R Z5596 u32 32),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1656 u95 95),Z6700,(R Z1656 u95 95),(R Z1656 u95 95)⟩,(R (R Z2741 u54 54) u61 61),(R Z4254 u27 27)⟩,⟨⟨Z689,(R Z5863 u117 117),Z689,Z689⟩,⟨Z1853,(R (R Z6915 u52 52) u116 116),Z1853,Z1853⟩,(R u121 Z3047 121),(R Z4777 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5034 u14 14) u45 45),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6212,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2189,Z7714,Z2189,Z2189⟩,Z3530⟩,⟨⟨(R u71 Z331 71),(R Z5401 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z6476,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,Z2487,Z3864⟩,⟨⟨Z540,(R Z5641 u32 32),Z540,Z540⟩,⟨(R u42 Z1726 42),Z6741,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4342 u27 27) u48 48)⟩,⟨⟨Z758,Z5984,Z758,Z758⟩,⟨(R Z1923 u117 117),Z7079,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3203 126),(R Z4811 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5215 u27 27) u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z6276,Z1077,Z1077⟩,⟨(R u42 Z2244 42),(R (R Z7832 u52 52) u116 116),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3594⟩,⟨⟨(R u71 Z363 71),(R (R Z5446 u27 27) u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1370 92),Z6532,(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u121 Z2535 121),(R Z3976 u14 14)⟩,⟨⟨Z576,(R Z5691 u48 48),Z576,Z576⟩,⟨Z1782,Z6789,Z1782,Z1782⟩,(R Z2928 u118 118),(R Z4486 u48 48)⟩,⟨⟨Z806,Z6036,Z806,Z806⟩,⟨(R u7 Z1993 7),(R (R Z7225 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325,(R (R Z4876 u45 45) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4948 u14 14) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z6110,Z869,Z869⟩,⟨(R Z2055 u48 48),Z7465,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3388⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5303 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z6352,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2291 u106 106),Z3757⟩,⟨⟨(R u65 Z431 65),(R (R Z5499 u27 27) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1542 126),(R (R Z6668 u52 52) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2651,(R Z4073 u14 14)⟩,⟨⟨Z629,(R Z5825 u45 45),Z629,Z629⟩,⟨Z1823,Z6865,Z1823,Z1823⟩,(R u121 Z2964 121),Z4703⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4984 u14 14) u32 32) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R (R Z6164 u52 52) u116 116),Z915,Z915⟩,⟨(R u121 Z2121 121),Z7549,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3489⟩,⟨⟨(R u71 Z318 71),(R Z5347 u32 32),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),Z6432,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2431,Z3827⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5625 u32 32) u45 45) u48 48),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z6710 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2825,Z4291⟩,⟨⟨(R Z700 u110 110),Z5954,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1862,Z6978,Z1862,Z1862⟩,Z3071,(R Z4786 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5048 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6224,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2207,(R (R Z7801 u52 52) u116 116),Z2207,Z2207⟩,Z3547⟩,⟨⟨(R u7 Z335 7),Z5410,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z6488 u52 52) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2498,Z3880⟩,⟨⟨Z545,(R (R Z5647 u32 32) u117 117),Z545,Z545⟩,⟨(R u102 Z1744 102),(R (R Z6746 u52 52) u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R Z2877 u117 117) u127 127),(R Z4358 u27 27)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z6002,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u102 Z1963 102),Z7145,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4834 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5239 u32 32) u45 45),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z6288 u52 52) u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2251,(R (R Z7849 u52 52) u116 116),Z2251,Z2251⟩,Z3644⟩,⟨⟨(R u71 Z368 71),(R Z5452 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6620,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u121 Z2548 121),(R Z3998 u32 32)⟩,⟨⟨(R u92 Z580 92),(R Z5703 u117 117),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1791,Z6799,Z1791,Z1791⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4595 u48 48)⟩,⟨⟨(R u1 Z814 1),Z6048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),(R (R Z7270 u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3337,(R Z4887 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4954 u14 14) u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z6120,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z2067 102),Z7471,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3425⟩,⟨⟨(R Z268 u14 14),(R Z5315 u27 27),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1198,Z6360,Z1198,Z1198⟩,Z2332,Z3778⟩,⟨⟨Z467,(R (R Z5504 u27 27) u117 117),Z467,Z467⟩,⟨(R Z1547 u93 93),(R (R Z6682 u52 52) u116 116),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R Z2661 u116 116),(R Z4102 u14 14)⟩,⟨⟨(R Z650 u93 93),(R (R Z5832 u45 45) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1833,(R (R Z6872 u52 52) u116 116),Z1833,Z1833⟩,Z3018,(R (R Z4738 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4994 u14 14) u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z942 u20 20) u23 23) u27 27),Z6176,(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R u121 Z2128 121),(R (R Z7616 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨(R u71 Z322 71),(R Z5356 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z6442 u52 52) u116 116),Z1223,Z1223⟩,Z2440,Z3835⟩,⟨⟨Z520,(R (R Z5629 u32 32) u45 45),Z520,Z520⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2833 63),Z4304⟩,⟨⟨(R Z704 u110 110),Z5962,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1869 u116 116),Z7018,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4797⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1032 29),Z6236,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2233,(R (R Z7815 u52 52) u116 116),Z2233,Z2233⟩,Z3564⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5435 u27 27) u32 32) u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6512,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R Z2502 u110 110),Z3907⟩,⟨⟨Z550,(R Z5673 u48 48),Z550,Z550⟩,⟨(R u102 Z1757 102),Z6761,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4422 u32 32)⟩,⟨⟨Z794,Z6012,Z794,Z794⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z7161 u52 52) u116 116),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u126 Z3304 126),Z4847⟩⟩,⟨⟨⟨Z163,(R Z5245 u32 32),Z163,Z163⟩,⟨Z1105,Z6308,Z1105,Z1105⟩,(R u42 Z2258 42),Z3656⟩,⟨⟨Z387,(R (R (R Z5481 u27 27) u45 45) u48 48),Z387,Z387⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6636,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4018 u45 45)⟩,⟨⟨(R u92 Z584 92),(R Z5800 u48 48),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1799,(R (R Z6804 u52 52) u116 116),Z1799,Z1799⟩,(R u121 Z2952 121),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨(R u1 Z825 1),Z6058,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2016 71),Z7284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4960 u14 14) u27 27),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,Z6138,Z897,Z897⟩,⟨(R u102 Z2072 102),Z7483,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3443⟩,⟨⟨(R u102 Z289 102),(R Z5321 u27 27),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1206 u23 23) u32 32),Z6386,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,(R Z2344 u110 110),Z3787⟩,⟨⟨Z487,(R Z5592 u32 32),Z487,Z487⟩,⟨(R u92 Z1649 92),Z6692,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2665,(R Z4196 u27 27)⟩,⟨⟨Z681,(R Z5853 u117 117),Z681,Z681⟩,⟨Z1846,Z6880,Z1846,Z1846⟩,(R u63 (R u57 Z3029 57) 63),(R Z4749 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5024 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z6202,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7641 u52 52) u116 116),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3519⟩,⟨⟨(R u71 Z327 71),(R (R Z5390 u45 45) u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),Z6452,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2452 u127 127),Z3860⟩,⟨⟨Z529,(R (R (R Z5634 u32 32) u48 48) u117 117),Z529,Z529⟩,⟨(R u65 Z1704 65),Z6725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 Z2842 63),(R (R Z4319 u27 27) u32 32)⟩,⟨⟨(R u71 Z742 71),Z5972,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1895 u38 38) u45 45),Z7049,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4805 u27 27) u45 45)⟩⟩,⟨⟨⟨Z88,(R (R Z5209 u27 27) u32 32),Z88,Z88⟩,⟨(R (R Z1073 u93 93) u117 117),Z6252,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2239,Z7824,Z2239,Z2239⟩,Z3570⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5439 u27 27) u32 32) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1325 92),Z6520,(R u92 Z1325 92),(R u92 Z1325 92)⟩,Z2507,(R Z3959 u117 117)⟩,⟨⟨Z557,Z5678,Z557,Z557⟩,⟨Z1768,Z6775,Z1768,Z1768⟩,Z2924,(R Z4458 u32 32)⟩,⟨⟨Z799,(R (R Z6022 u52 52) u116 116),Z799,Z799⟩,⟨(R u7 Z1986 7),(R (R Z7172 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319,Z4871⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5283,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1125 u118 118),Z6328,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2275,Z3689⟩,⟨⟨(R u65 Z415 65),(R (R Z5488 u27 27) u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6644,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R (R Z2607 u116 116) u118 118),Z4041⟩,⟨⟨(R u92 Z589 92),Z5809,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1814,Z6822,Z1814,Z1814⟩,(R u121 Z2956 121),(R Z4654 u48 48)⟩,⟨⟨(R u65 Z845 65),Z6080,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2022 71),(R (R Z7290 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373,(R (R Z4922 u14 14) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4940 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z6100,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z7442 u52 52) u116 116),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3384⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5295 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z6342 u52 52) u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2287,Z3713⟩,⟨⟨(R u65 Z427 65),(R (R Z5495 u27 27) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 (R u29 Z1461 29) 31),Z6660,(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,Z2632,(R (R Z4064 u14 14) u27 27)⟩,⟨⟨Z599,(R (R Z5820 u45 45) u48 48),Z599,Z599⟩,⟨Z1819,Z6860,Z1819,Z1819⟩,(R u121 Z2961 121),Z4675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4979 u14 14) u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z6154,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,Z7518,Z2083,Z2083⟩,Z3471⟩,⟨⟨Z294,(R (R Z5344 u32 32) u45 45),Z294,Z294⟩,⟨(R u84 Z1213 84),Z6408,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2423 u15 15) u45 45) u48 48),Z3806⟩,⟨⟨(R Z492 u106 106),(R Z5619 u32 32),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1659,(R (R Z6702 u52 52) u116 116),Z1659,Z1659⟩,(R (R Z2743 u54 54) u61 61),(R Z4262 u32 32)⟩,⟨⟨Z690,(R Z5864 u117 117),Z690,Z690⟩,⟨Z1855,(R (R Z6944 u52 52) u116 116),Z1855,Z1855⟩,(R u121 Z3058 121),Z4778⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5039 u14 14) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6216,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2194,(R (R Z7716 u52 52) u116 116),Z2194,Z2194⟩,Z3531⟩,⟨⟨(R u71 Z332 71),Z5405,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z6480,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2488,Z3866⟩,⟨⟨Z541,(R (R Z5643 u32 32) u117 117),Z541,Z541⟩,⟨(R u42 Z1732 42),Z6743,(R u42 Z1732 42),(R u42 Z1732 42)⟩,(R Z2874 u117 117),(R (R Z4343 u27 27) u48 48)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5986,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u102 Z1951 102),(R (R Z7080 u52 52) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 Z3206 126),(R Z4829 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5218 u27 27) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z6280,Z1079,Z1079⟩,⟨(R u42 Z2245 42),(R (R Z7838 u52 52) u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3613⟩,⟨⟨(R u71 Z364 71),(R (R Z5447 u27 27) u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1377 92),Z6602,(R u92 Z1377 92),(R u92 Z1377 92)⟩,(R u121 Z2541 121),Z3982⟩,⟨⟨Z577,(R Z5698 u117 117),Z577,Z577⟩,⟨Z1787,Z6790,Z1787,Z1787⟩,(R (R Z2930 u116 116) u118 118),Z4506⟩,⟨⟨Z808,Z6040,Z808,Z808⟩,⟨(R u7 Z1995 7),Z7265,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326,(R (R Z4879 u45 45) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4949 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z871,Z6112,Z871,Z871⟩,⟨(R u102 Z2057 102),(R (R Z7466 u52 52) u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3390⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5304,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z6354,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2292 u106 106),Z3763⟩,⟨⟨Z436,(R Z5500 u27 27),Z436,Z436⟩,⟨(R u126 Z1544 126),Z6672,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2656,(R Z4086 u14 14)⟩,⟨⟨Z632,(R Z5826 u45 45),Z632,Z632⟩,⟨Z1825,Z6866,Z1825,Z1825⟩,(R u126 (R u121 Z2992 121) 126),(R Z4734 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z6168,Z917,Z917⟩,⟨(R u121 Z2123 121),(R (R Z7550 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3495⟩,⟨⟨(R u71 Z319 71),(R (R Z5348 u32 32) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),Z6434,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2432,Z3829⟩,⟨⟨(R (R Z516 u15 15) u27 27),(R (R Z5626 u32 32) u45 45),(R (R Z516 u15 15) u27 27),(R (R Z516 u15 15) u27 27)⟩,⟨(R u65 Z1692 65),(R (R Z6712 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2826,Z4295⟩,⟨⟨(R Z701 u110 110),Z5956,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1865 u116 116),(R (R Z6980 u52 52) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4792 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5051 u14 14) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z6226 u52 52) u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2220,Z7809,Z2220,Z2220⟩,Z3548⟩,⟨⟨(R u7 Z336 7),Z5415,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1282 u93 93),Z6492,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2499,Z3881⟩,⟨⟨Z546,(R (R Z5648 u32 32) u117 117),Z546,Z546⟩,⟨(R u102 Z1750 102),Z6750,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2878,(R Z4362 u27 27)⟩,⟨⟨Z785,Z6004,Z785,Z785⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z7150 u52 52) u116 116),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u126 Z3301 126),(R Z4836 u32 32)⟩⟩,⟨⟨⟨Z141,(R (R Z5240 u32 32) u48 48),Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z6292,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2252,(R (R Z7851 u52 52) u116 116),Z2252,Z2252⟩,Z3645⟩,⟨⟨(R u71 Z369 71),(R (R Z5474 u27 27) u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 Z1423 92),(R (R Z6622 u52 52) u116 116),(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R Z2556 u117 117),(R Z3999 u32 32)⟩,⟨⟨Z581,(R Z5790 u45 45),Z581,Z581⟩,⟨Z1794,Z6800,Z1794,Z1794⟩,(R u121 Z2949 121),(R Z4596 u48 48)⟩,⟨⟨(R u1 Z817 1),Z6052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),Z7273,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4957 u14 14) u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z6124,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z2068 102),(R (R Z7472 u52 52) u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3427⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z5318 u27 27),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6370,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,Z2334,Z3780⟩,⟨⟨Z472,(R Z5506 u27 27),Z472,Z472⟩,⟨(R u92 Z1643 92),(R (R Z6684 u52 52) u116 116),(R u92 Z1643 92),(R u92 Z1643 92)⟩,(R Z2662 u116 116),(R Z4103 u14 14)⟩,⟨⟨(R Z651 u93 93),(R Z5841 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1836,(R (R Z6876 u52 52) u116 116),Z1836,Z1836⟩,(R u63 (R u57 Z3019 57) 63),(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4998 u14 14) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z943 u23 23) u27 27),Z6184,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z7625 u52 52) u116 116),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3503⟩,⟨⟨(R u71 Z324 71),Z5361,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R (R Z6444 u52 52) u116 116),Z1224,Z1224⟩,(R Z2448 u127 127),Z3854⟩,⟨⟨Z522,(R (R Z5630 u32 32) u45 45),Z522,Z522⟩,⟨(R u65 Z1700 65),Z6720,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 Z2836 63),Z4308⟩,⟨⟨(R u71 Z733 71),Z5964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1870 u116 116),(R (R Z7020 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u92 Z3107 92),(R (R Z4800 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u23 23),Z6240,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2236,(R (R Z7817 u52 52) u116 116),Z2236,Z2236⟩,Z3566⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5436 u27 27) u32 32) u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6514,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2503 u110 110),Z3939⟩,⟨⟨Z551,Z5674,Z551,Z551⟩,⟨(R Z1762 u106 106),(R (R Z6762 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4434 u32 32)⟩,⟨⟨Z795,Z6014,Z795,Z795⟩,⟨Z1977,(R (R Z7165 u52 52) u116 116),Z1977,Z1977⟩,(R u126 Z3305 126),(R Z4868 u45 45)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5251 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,Z6320,Z1108,Z1108⟩,Z2262,Z3661⟩,⟨⟨(R u1 Z389 1),(R (R Z5483 u27 27) u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6638,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R Z2585 u54 54) u58 58),(R Z4022 u48 48)⟩,⟨⟨(R u92 Z586 92),Z5802,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1805,Z6813,Z1805,Z1805⟩,(R u121 Z2953 121),(R Z4630 u45 45)⟩,⟨⟨(R u1 Z827 1),Z6060,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),(R (R Z7285 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4961 u14 14) u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z6142,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2073,(R (R Z7484 u52 52) u116 116),Z2073,Z2073⟩,Z3445⟩,⟨⟨Z290,(R (R Z5323 u27 27) u117 117),Z290,Z290⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),Z6392,(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,(R Z2345 u110 110),Z3789⟩,⟨⟨(R Z488 u106 106),(R Z5593 u32 32),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u92 Z1650 92),(R (R Z6694 u52 52) u116 116),(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2732,Z4235⟩,⟨⟨Z683,Z5854,Z683,Z683⟩,⟨Z1848,(R (R Z6881 u52 52) u116 116),Z1848,Z1848⟩,(R u63 (R u57 Z3030 57) 63),(R Z4771 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5025 u14 14) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z6206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z7671 u52 52) u116 116),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3521⟩,⟨⟨(R u71 Z328 71),(R Z5391 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z6464,Z1228,Z1228⟩,(R Z2453 u127 127),Z3861⟩,⟨⟨Z531,(R (R Z5635 u32 32) u48 48),Z531,Z531⟩,⟨Z1706,Z6728,Z1706,Z1706⟩,Z2857,(R Z4322 u27 27)⟩,⟨⟨(R u71 Z746 71),Z5974,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1897 u45 45),(R (R Z7051 u52 52) u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z3195 126),(R (R Z4806 u27 27) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5210 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6264,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2240,(R (R Z7825 u52 52) u116 116),Z2240,Z2240⟩,Z3589⟩,⟨⟨(R u7 Z344 7),(R (R Z5440 u27 27) u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 Z1326 92),Z6524,(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R u57 Z2509 57),Z3963⟩,⟨⟨Z564,(R (R Z5680 u45 45) u48 48),Z564,Z564⟩,⟨Z1770,(R (R Z6777 u52 52) u116 116),Z1770,Z1770⟩,(R (R Z2925 u116 116) u118 118),(R Z4462 u32 32)⟩,⟨⟨Z800,(R (R Z6024 u52 52) u116 116),Z800,Z800⟩,⟨(R u7 Z1987 7),Z7198,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5285 u45 45) u48 48),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1126 u118 118),Z6332,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2276,Z3690⟩,⟨⟨(R u65 Z418 65),(R (R Z5489 u27 27) u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z6646 u52 52) u116 116),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R (R Z2608 u116 116) u118 118),Z4042⟩,⟨⟨Z590,(R Z5812 u117 117),Z590,Z590⟩,⟨Z1815,Z6825,Z1815,Z1815⟩,(R u121 Z2957 121),(R Z4655 u48 48)⟩,⟨⟨(R u65 Z847 65),Z6084,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),(R (R Z7292 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375,(R Z4925 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4946 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z6102,Z859,Z859⟩,⟨(R Z2053 u38 38),Z7461,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5296 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z6344 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2289 u106 106),Z3754⟩,⟨⟨(R u65 Z428 65),(R Z5496 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6664,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R Z2634 u52 52),(R (R Z4069 u14 14) u32 32)⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R (R Z5821 u45 45) u48 48),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1820,(R (R Z6861 u52 52) u116 116),Z1820,Z1820⟩,(R u121 Z2962 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4982 u14 14) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z6160,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7520 u52 52) u116 116),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3472⟩,⟨⟨(R u7 Z306 7),(R (R Z5345 u32 32) u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),Z6424,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2428,Z3823⟩,⟨⟨Z493,(R Z5620 u32 32),Z493,Z493⟩,⟨(R u1 Z1663 1),(R (R Z6704 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2744 u54 54) u61 61),(R Z4263 u32 32)⟩,⟨⟨Z692,Z5866,Z692,Z692⟩,⟨Z1857,Z6955,Z1857,Z1857⟩,(R u121 Z3059 121),Z4782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5045 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6218,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2196,(R (R Z7728 u52 52) u116 116),Z2196,Z2196⟩,Z3545⟩,⟨⟨(R u71 Z333 71),(R Z5408 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),Z6484,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2489,Z3868⟩,⟨⟨Z543,(R Z5644 u32 32),Z543,Z543⟩,⟨(R u102 Z1739 102),Z6744,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R Z2875 u117 117) u127 127),(R Z4347 u27 27)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5988,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u102 Z1954 102),(R (R Z7105 u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R (R Z4830 u32 32) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5220 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z6284,Z1082,Z1082⟩,⟨(R u42 Z2246 42),(R (R Z7844 u52 52) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3620⟩,⟨⟨(R u71 Z365 71),(R Z5448 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1393 u95 95),Z6604,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u121 Z2542 121),Z3986⟩,⟨⟨(R u92 Z578 92),Z5699,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1788,(R (R Z6791 u52 52) u116 116),Z1788,Z1788⟩,(R u57 Z2941 57),(R Z4590 u45 45)⟩,⟨⟨Z809,Z6044,Z809,Z809⟩,⟨(R u7 Z1996 7),Z7267,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328,(R Z4881 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4950 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,Z6114,Z882,Z882⟩,⟨(R u102 Z2059 102),Z7469,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5307 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1177 u95 95),Z6356,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2293,Z3775⟩,⟨⟨Z440,(R Z5501 u27 27),Z440,Z440⟩,⟨(R u126 Z1545 126),Z6674,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2658,(R (R Z4092 u14 14) u45 45)⟩,⟨⟨(R Z646 u93 93),(R (R Z5828 u45 45) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1827,(R (R Z6867 u52 52) u116 116),Z1827,Z1827⟩,(R u126 (R u121 Z2996 121) 126),(R Z4735 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4988 u14 14) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z6172,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R u121 Z2125 121),(R (R Z7562 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3498⟩,⟨⟨(R u71 Z320 71),(R Z5349 u32 32),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1221 84),Z6436,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2434,Z3830⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z5627 u32 32) u45 45),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2827 63),Z4301⟩,⟨⟨(R Z702 u110 110),Z5958,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1867 u116 116),Z6988,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4793⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5054 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z6228 u52 52) u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2222,(R (R Z7810 u52 52) u116 116),Z2222,Z2222⟩,Z3550⟩,⟨⟨(R u7 Z337 7),(R (R Z5431 u27 27) u32 32),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,Z6506,Z1288,Z1288⟩,Z2500,Z3883⟩,⟨⟨Z547,(R Z5650 u32 32),Z547,Z547⟩,⟨(R u102 Z1751 102),Z6757,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2888,(R Z4363 u27 27)⟩,⟨⟨Z788,Z6006,Z788,Z788⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7154,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u126 Z3302 126),Z4840⟩⟩,⟨⟨⟨Z159,(R Z5242 u32 32),Z159,Z159⟩,⟨Z1103,Z6300,Z1103,Z1103⟩,(R u42 Z2256 42),Z3649⟩,⟨⟨(R u71 Z370 71),(R Z5475 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6628,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2560,Z4002⟩,⟨⟨(R u92 Z582 92),(R Z5791 u45 45),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1796,Z6801,Z1796,Z1796⟩,(R u121 Z2950 121),Z4602⟩,⟨⟨(R u1 Z819 1),Z6054,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2012 71),Z7275,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4958 u14 14) u27 27) u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z6126,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z2069 102),Z7480,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3428⟩,⟨⟨(R Z270 u38 38),(R (R Z5319 u27 27) u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),Z6374,(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,Z2336,Z3783⟩,⟨⟨Z477,(R Z5589 u32 32),Z477,Z477⟩,⟨(R u92 Z1644 92),Z6688,(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R Z2663 u116 116),(R Z4113 u14 14)⟩,⟨⟨Z679,(R (R Z5848 u48 48) u117 117),Z679,Z679⟩,⟨(R Z1844 u52 52),Z6878,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z3020 57),(R (R Z4747 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5000 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z6188,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z7628 u52 52) u116 116),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3505⟩,⟨⟨(R u71 Z325 71),Z5387,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),Z6448,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2450 u127 127),Z3858⟩,⟨⟨Z523,(R (R Z5632 u32 32) u48 48),Z523,Z523⟩,⟨(R u65 Z1701 65),Z6723,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2837,(R (R Z4317 u27 27) u32 32)⟩,⟨⟨(R u71 Z736 71),Z5968,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R (R Z7032 u52 52) u116 116),Z1871,Z1871⟩,(R u92 Z3116 92),(R Z4801 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5205,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,Z6244,Z1050,Z1050⟩,⟨Z2237,Z7819,Z2237,Z2237⟩,Z3568⟩,⟨⟨(R u7 Z341 7),(R (R Z5437 u27 27) u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1316 92),Z6516,(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R Z2504 u110 110),(R Z3947 u48 48)⟩,⟨⟨Z553,(R Z5676 u117 117),Z553,Z553⟩,⟨Z1765,Z6772,Z1765,Z1765⟩,Z2912,(R Z4450 u32 32)⟩,⟨⟨Z797,Z6016,Z797,Z797⟩,⟨(R u7 Z1981 7),(R (R Z7168 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3306 126),(R Z4869 u48 48)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5254 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,Z6322,Z1114,Z1114⟩,Z2273,Z3663⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5484 u27 27) u45 45) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6640,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4026⟩,⟨⟨Z587,(R Z5803 u117 117),Z587,Z587⟩,⟨Z1808,Z6814,Z1808,Z1808⟩,(R u121 Z2954 121),(R Z4631 u45 45)⟩,⟨⟨(R u1 Z828 1),Z6074,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2019 71),Z7287,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4962 u14 14) u27 27) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z6144,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2075,(R (R Z7486 u52 52) u116 116),Z2075,Z2075⟩,Z3447⟩,⟨⟨(R u102 Z291 102),(R Z5325 u27 27),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1209 84),(R (R Z6394 u52 52) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2346 u110 110),Z3801⟩,⟨⟨(R Z489 u106 106),(R (R Z5594 u32 32) u117 117),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u92 Z1651 92),(R (R Z6696 u52 52) u116 116),(R u92 Z1651 92),(R u92 Z1651 92)⟩,Z2735,(R Z4240 u117 117)⟩,⟨⟨Z684,(R Z5857 u117 117),Z684,Z684⟩,⟨Z1849,(R (R Z6883 u52 52) u116 116),Z1849,Z1849⟩,(R u57 Z3032 57),Z4772⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5027 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),Z6208,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z7683 u52 52) u116 116),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3524⟩,⟨⟨(R u71 Z329 71),(R Z5394 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,Z6468,Z1232,Z1232⟩,Z2485,Z3862⟩,⟨⟨Z535,(R (R Z5636 u32 32) u48 48),Z535,Z535⟩,⟨Z1712,(R (R Z6729 u52 52) u116 116),Z1712,Z1712⟩,Z2858,(R Z4334 u27 27)⟩,⟨⟨(R u71 Z749 71),Z5976,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1899 102),Z7075,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u126 Z3199 126),(R Z4807 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5213 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6268,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2241,(R (R Z7828 u52 52) u116 116),Z2241,Z2241⟩,Z3591⟩,⟨⟨(R u71 Z361 71),(R (R Z5441 u27 27) u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1328 92),(R (R Z6526 u52 52) u116 116),(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R u57 Z2512 57),Z3967⟩,⟨⟨Z574,(R (R Z5683 u45 45) u117 117),Z574,Z574⟩,⟨Z1771,Z6779,Z1771,Z1771⟩,(R (R Z2926 u116 116) u118 118),(R Z4463 u32 32)⟩,⟨⟨Z803,Z6028,Z803,Z803⟩,⟨(R u7 Z1990 7),Z7199,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322,Z4873⟩⟩,⟨⟨⟨Z189,(R Z5286 u45 45),Z189,Z189⟩,⟨(R Z1127 u118 118),Z6334,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2277,Z3691⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5490 u27 27) u48 48) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z6648 u52 52) u116 116),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R Z2611 u118 118),(R Z4057 u14 14)⟩,⟨⟨(R u92 Z591 92),Z5814,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1816,Z6831,Z1816,Z1816⟩,(R u121 Z2958 121),(R (R Z4660 u48 48) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6092,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2024,(R (R Z7381 u52 52) u116 116),Z2024,Z2024⟩,Z3376,(R Z4935 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4947 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z6104,Z864,Z864⟩,⟨(R (R Z2054 u38 38) u48 48),Z7463,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3386⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5301,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z6348,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2290 u106 106),Z3756⟩,⟨⟨(R u65 Z430 65),(R Z5497 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R (R Z6666 u52 52) u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2635 u52 52),(R (R Z4070 u14 14) u32 32)⟩,⟨⟨Z626,(R (R Z5824 u45 45) u117 117),Z626,Z626⟩,⟨Z1822,Z6864,Z1822,Z1822⟩,(R u121 Z2963 121),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4983 u14 14) u32 32) u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R (R Z6162 u52 52) u116 116),Z910,Z910⟩,⟨(R u57 (R u42 Z2093 42) 57),Z7547,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3488⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z5346 u32 32),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1217,Z6428,Z1217,Z1217⟩,Z2429,Z3826⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5623 u32 32),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u1 Z1672 1),Z6708,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2745 u61 61),(R Z4286 u48 48)⟩,⟨⟨Z695,(R Z5869 u117 117),Z695,Z695⟩,⟨Z1859,(R (R Z6957 u52 52) u116 116),Z1859,Z1859⟩,(R u121 Z3060 121),(R Z4784 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5047 u14 14) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z6220,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2198,Z7800,Z2198,Z2198⟩,Z3546⟩,⟨⟨Z334,Z5409,Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R Z6486 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2497,Z3875⟩,⟨⟨Z544,(R Z5645 u32 32),Z544,Z544⟩,⟨Z1741,Z6745,Z1741,Z1741⟩,(R Z2876 u127 127),(R Z4351 u27 27)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z5998,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u102 Z1957 102),(R (R Z7126 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 (R u31 Z3231 31) 63),(R Z4832 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5238 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z6286 u52 52) u116 116),Z1088,Z1088⟩,⟨Z2250,(R (R Z7846 u52 52) u116 116),Z2250,Z2250⟩,Z3642⟩,⟨⟨(R u71 Z367 71),(R Z5451 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1421 92),Z6614,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u121 Z2547 121),(R Z3990 u27 27)⟩,⟨⟨Z579,(R Z5702 u117 117),Z579,Z579⟩,⟨Z1790,Z6794,Z1790,Z1790⟩,(R u57 Z2946 57),(R Z4594 u48 48)⟩,⟨⟨Z811,Z6046,Z811,Z811⟩,⟨(R u7 Z1997 7),Z7269,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3335,(R Z4886 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4953 u14 14) u27 27) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z6118,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2062,Z7470,Z2062,Z2062⟩,Z3424⟩,⟨⟨Z247,(R (R Z5314 u27 27) u32 32),Z247,Z247⟩,⟨Z1182,Z6358,Z1182,Z1182⟩,(R Z2294 u106 106),Z3776⟩,⟨⟨(R u42 Z456 42),(R (R Z5503 u27 27) u117 117),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u126 Z1546 126),Z6680,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2660 u116 116),(R (R Z4096 u14 14) u48 48)⟩,⟨⟨(R Z649 u93 93),(R Z5829 u45 45),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1831,Z6871,Z1831,Z1831⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4736 u14 14) u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4989 u14 14) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z940 u20 20) u23 23),Z6174,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u121 Z2126 121),(R (R Z7610 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3500⟩,⟨⟨(R u71 Z321 71),(R Z5350 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z6440,Z1222,Z1222⟩,Z2438,Z3833⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R (R Z5628 u32 32) u45 45) u117 117),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u65 Z1695 65),Z6717,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2830 63),Z4303⟩,⟨⟨(R Z703 u110 110),Z5960,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1868 u116 116),(R (R Z6990 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4796⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5195 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z6232,Z1023,Z1023⟩,⟨Z2224,(R (R Z7813 u52 52) u116 116),Z2224,Z2224⟩,Z3563⟩,⟨⟨(R u7 Z338 7),(R (R Z5434 u27 27) u32 32),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6508,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2501 u110 110),Z3895⟩,⟨⟨Z548,(R Z5672 u45 45),Z548,Z548⟩,⟨Z1754,Z6760,Z1754,Z1754⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4421 u32 32)⟩,⟨⟨Z791,Z6008,Z791,Z791⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z7156 u52 52) u116 116),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u126 Z3303 126),(R Z4842 u48 48)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5243 u32 32) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1104,Z6304,Z1104,Z1104⟩,(R u42 Z2257 42),Z3651⟩,⟨⟨Z386,(R Z5479 u27 27),Z386,Z386⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6632,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4014⟩,⟨⟨Z583,(R (R Z5792 u45 45) u117 117),Z583,Z583⟩,⟨Z1797,Z6802,Z1797,Z1797⟩,(R u121 Z2951 121),Z4603⟩,⟨⟨(R u1 Z823 1),Z6056,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R (R Z7276 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4959 u14 14) u27 27) u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z6128,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z2070 102),(R (R Z7481 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3430⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R Z5320 u27 27) u48 48),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R (R Z1205 u20 20) u23 23),Z6380,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R Z2342 u110 110),Z3784⟩,⟨⟨Z483,(R (R Z5591 u32 32) u48 48),Z483,Z483⟩,⟨Z1646,Z6690,Z1646,Z1646⟩,(R Z2664 u116 116),(R Z4195 u27 27)⟩,⟨⟨Z680,(R Z5850 u48 48),Z680,Z680⟩,⟨Z1845,(R (R Z6879 u52 52) u116 116),Z1845,Z1845⟩,(R u57 Z3021 57),(R Z4748 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5023 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z6192,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u42 Z2145 42),Z7639,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3506⟩,⟨⟨(R u71 Z326 71),Z5388,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1226 84),Z6450,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2451 u127 127),Z3859⟩,⟨⟨Z526,(R (R Z5633 u32 32) u48 48),Z526,Z526⟩,⟨(R u65 Z1703 65),Z6724,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2839 63),(R (R Z4318 u27 27) u32 32)⟩,⟨⟨(R u71 Z740 71),Z5970,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7034 u52 52) u116 116),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R Z3118 u116 116),(R Z4804 u27 27)⟩⟩,⟨⟨⟨Z87,Z5206,Z87,Z87⟩,⟨(R Z1072 u117 117),Z6248,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2238,(R (R Z7821 u52 52) u116 116),Z2238,Z2238⟩,Z3569⟩,⟨⟨(R u7 Z342 7),(R (R Z5438 u27 27) u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1317 92),Z6518,(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R Z2506 u110 110),Z3955⟩,⟨⟨Z555,Z5677,Z555,Z555⟩,⟨Z1767,Z6773,Z1767,Z1767⟩,Z2914,(R Z4451 u32 32)⟩,⟨⟨Z798,Z6020,Z798,Z798⟩,⟨(R u7 Z1984 7),(R (R Z7170 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318,Z4870⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5281 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1124 u118 118),Z6324,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2274,Z3665⟩,⟨⟨(R u1 Z398 1),(R (R Z5486 u27 27) u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6642,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,Z2596,Z4030⟩,⟨⟨(R u92 Z588 92),Z5804,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1813,(R (R Z6816 u52 52) u116 116),Z1813,Z1813⟩,(R u121 Z2955 121),(R (R Z4636 u45 45) u117 117)⟩,⟨⟨(R u65 Z843 65),Z6076,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R (R Z7288 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372,(R Z4921 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4963 u14 14) u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z6148,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2076,Z7508,Z2076,Z2076⟩,Z3469⟩,⟨⟨(R u102 Z292 102),(R Z5340 u32 32),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1210,Z6400,Z1210,Z1210⟩,Z2401,Z3803⟩,⟨⟨(R Z490 u106 106),(R Z5595 u32 32),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1652,Z6698,Z1652,Z1652⟩,(R (R Z2740 u54 54) u61 61),Z4248⟩,⟨⟨Z686,Z5860,Z686,Z686⟩,⟨Z1851,(R (R Z6899 u52 52) u116 116),Z1851,Z1851⟩,(R u121 Z3046 121),Z4775⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5030 u14 14) u45 45),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z6210,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z7710 u52 52) u116 116),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3528⟩,⟨⟨(R u71 Z330 71),(R Z5400 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6472,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z2486,Z3863⟩,⟨⟨Z538,(R (R Z5639 u32 32) u117 117),Z538,Z538⟩,⟨(R u42 Z1720 42),Z6740,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4341 u27 27) u48 48)⟩,⟨⟨(R Z754 u95 95),Z5980,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1902 102),Z7078,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 Z3200 126),(R (R Z4809 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5214 u27 27) u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z6272,Z1076,Z1076⟩,⟨Z2242,(R (R Z7830 u52 52) u116 116),Z2242,Z2242⟩,Z3593⟩,⟨⟨(R u71 Z362 71),(R Z5445 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1339,(R (R Z6528 u52 52) u116 116),Z1339,Z1339⟩,(R u57 Z2518 57),(R Z3974 u14 14)⟩,⟨⟨(R u92 Z575 92),(R Z5685 u45 45),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1773,Z6788,Z1773,Z1773⟩,(R (R Z2927 u116 116) u118 118),(R Z4464 u32 32)⟩,⟨⟨Z805,Z6032,Z805,Z805⟩,⟨(R u7 Z1992 7),(R (R Z7200 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3323,Z4874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5289 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),Z6336,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2285,Z3696⟩,⟨⟨(R u65 Z422 65),(R (R Z5491 u27 27) u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1443 92),Z6652,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R (R Z2612 u116 116) u118 118),(R Z4060 u14 14)⟩,⟨⟨(R u92 Z592 92),(R (R Z5817 u45 45) u48 48),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1817,Z6834,Z1817,Z1817⟩,(R u121 Z2959 121),(R Z4666 u48 48)⟩,⟨⟨(R u65 Z851 65),(R (R Z6094 u52 52) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,(R (R Z7409 u52 52) u116 116),Z2030,Z2030⟩,Z3378,(R (R Z4937 u14 14) u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23108 ok23108)
