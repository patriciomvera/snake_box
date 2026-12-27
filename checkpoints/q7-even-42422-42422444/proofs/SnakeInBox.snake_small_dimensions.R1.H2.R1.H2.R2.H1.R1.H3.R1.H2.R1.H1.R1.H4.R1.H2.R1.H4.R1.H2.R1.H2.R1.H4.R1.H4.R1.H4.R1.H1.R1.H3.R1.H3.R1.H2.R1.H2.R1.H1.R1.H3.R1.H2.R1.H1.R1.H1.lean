import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991672963498036) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9150422824656682041388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 15435874394) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023603) (lf 8191237149027105013768) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 1008922874092453972) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 7453313345080875483148) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 1116978477548240924) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1053944574500208698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269340830) (lf 138003608797278) (lf 123160269340830) (lf 123160269340830)) (node (lf 3350935) (lf 999881586957139990) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 1116991671687872552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681079912863791333380) (lf 16107044936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644964580) (lf 7231790284410349322248) (lf 16644964580) (lf 16644964580)) (node (lf 3424627) (lf 882806693040783416) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335429) (lf 102263910105146) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 117659287601196) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 136354743648356) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 6789068428839538032652) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479093893) (lf 1117010364661170262) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 1035927976699035702) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 1130496975025029142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162395) (lf 7010456383720266088468) (lf 3162395) (lf 3162395))) (node (node (lf 14295408773) (lf 9150422815860589019164) (lf 14295408773) (lf 14295408773)) (node (lf 1515701) (lf 1053944574500356154) (lf 1515701) (lf 1515701)) (node (lf 15101313244) (lf 138000118366250) (lf 15101313244) (lf 15101313244)) (node (lf 3539277) (lf 6789149501329412243482) (lf 3539277) (lf 3539277))) (node (node (lf 120956816408716) (lf 117653516124200) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687899719) (lf 9150639015030982262860) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 693629111553441800) (lf 15906726117) (lf 15906726117)) (node (lf 116557292929035) (lf 130852890460230) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 4630585349) (lf 117656804573256) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 8633895980591412068404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107603027) (lf 137999716253704) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 6789095450437302304780) (lf 2056427) (lf 2056427))) (node (node (lf 1433745) (lf 1080987064931844192) (lf 1433745) (lf 1433745)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 136904298930391) (lf 1130507970409906202) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408169) (lf 972867689398337556) (lf 3408169) (lf 3408169))) (node (node (lf 100615985488019) (lf 116558702215196) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126002723126591642) (lf 1053954470104891464) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772442787) (lf 1130534361105285182) (lf 15772442787) (lf 15772442787)) (node (lf 3473751) (lf 101166076067872) (lf 3473751) (lf 3473751))) (node (node (lf 6644097059) (lf 1080980466318344232) (lf 6644097059) (lf 6644097059)) (node (lf 50032947060803) (lf 8634085149367948017748) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503521126143398363182) (lf 1071931485487104008) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1053928084040663068) (lf 999890383050162214) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 73735) (lf 963882476215304203) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 8265096207105371308084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544182333624451366932) (lf 1130485979237498892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 1071933684510359564) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 15704580202) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 123157516910646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 138002265882656) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 747687708163620886) (lf 3359031) (lf 3359031))) (node (node (lf 972878684649324680) (lf 9150620974244193681436) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033730115) (lf 126450683035720) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 5682227753418909384712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424613) (lf 107756837699616) (lf 3424613) (lf 3424613))) (node (node (lf 125905692565637) (lf 1053967664244621352) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576127045770) (lf 1080981565830021206) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974509) (lf 8781397851398063046664) (lf 1974509) (lf 1974509)) (node (lf 94567328710700) (lf 1071957873766481976) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 548869) (lf 100064618414134) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 1116987273641525292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 647243) (lf 16643981402) (lf 647243) (lf 647243)) (node (lf 1859795) (lf 999873890375745544) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 1080980468130512980) (lf 1269899) (lf 1269899)) (node (lf 1974447) (lf 131953475846196) (lf 1974447) (lf 1974447)) (node (lf 52232641372183) (lf 137999716352020) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 7822338323837052616762) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 828746997589868570) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 1026920777309929512) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 116561923440716) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098538) (lf 8191020976244990836744) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375481) (lf 999900283352629304) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335431) (lf 1026922976333217803) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510190665) (lf 9150666053121420951658) (lf 6510190665) (lf 6510190665)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775))) (node (node (lf 7526974222789667537028) (lf 128649974726667) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 8412634131997808754742) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 134700241305622) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326235) (lf 8781343814799604269076) (lf 3326235) (lf 3326235))) (node (node (lf 7822230220957683957892) (lf 1008892084880998428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 9150611983537613340730) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1130534359763107882) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 7453250302382673575962) (lf 3260753) (lf 3260753))) (node (node (lf 14966579355) (lf 136347495497768) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 136353133035596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177933) (lf 6789095448238279049224) (lf 16175177933) (lf 16175177933)) (node (lf 774704907143184412) (lf 6789167522324991524902) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 9463472261) (lf 125353386082376) (lf 9463472261) (lf 9463472261)) (node (lf 20133027882) (lf 102266661453876) (lf 20133027882) (lf 20133027882)) (node (lf 6107586627) (lf 1130504670667014152) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 7453178237092054122508) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 1098979476296319124) (lf 8486466144289054965814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272277) (lf 1130514567479771162) (lf 15101272277) (lf 15101272277)) (node (lf 3375405) (lf 828743699994705940) (lf 3375405) (lf 3375405))) (node (node (lf 12416376981) (lf 117658213859356) (lf 12416376981) (lf 12416376981)) (node (lf 174826577149998) (lf 1008922871206674504) (lf 174826577149998) (lf 174826577149998)) (node (lf 195719848542276) (lf 138002265882694) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359067) (lf 765703198936973344) (lf 3359067) (lf 3359067))) (node (node (lf 15235063971) (lf 1053959967663112232) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 8486529211176512684116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090799) (lf 882795696045457416) (lf 132507192090799) (lf 132507192090799)) (node (lf 10470121500) (lf 7453340383171314171946) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1122439) (lf 1026932871938015243) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 134701181403148) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 882795696313892876) (lf 3350935) (lf 3350935))) (node (node (lf 1187981) (lf 16107233392) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927826794610844) (lf 134701584252970) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227961) (lf 90170020380694) (lf 3227961) (lf 3227961))) (node (node (lf 32437539397651) (lf 131951865233436) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 1080987063388209224) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 6272523563778688778248) (lf 16577847527) (lf 16577847527)) (node (lf 3408231) (lf 999917870841004064) (lf 3408231) (lf 3408231))) (node (node (lf 1026915284114751620) (lf 1117019159478976552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167947789) (lf 9150593984532266614870) (lf 5167947789) (lf 5167947789)) (node (lf 811091) (lf 8781415865796572561416) (lf 811091) (lf 811091)) (node (lf 1116987274648551468) (lf 8781650079365475319864) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548875) (lf 1008906381149601846) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 8412634126500250615852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 126458870415456) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 8781623031379431981064) (lf 2040053) (lf 2040053))) (node (node (lf 42333143965709) (lf 14227767307) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974417) (lf 837769592289312822) (lf 1974417) (lf 1974417)) (node (lf 135804653084887) (lf 137998641971220) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195157) (lf 8781559983183671934988) (lf 3195157) (lf 3195157))) (node (node (lf 10537312403) (lf 7527091322972686172188) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908980) (lf 8855392020763685584954) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 794719) (lf 137999849930790) (lf 794719) (lf 794719)) (node (lf 3260743) (lf 972862187813208090) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 102259413696552) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 1008918473160212556) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411765419) (lf 6272568599774962565128) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506553) (lf 107763145949252) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 1116994971498381370) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 131952938975276) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510157841) (lf 1130480481410842632) (lf 6510157841) (lf 6510157841)) (node (lf 16577650871) (lf 5682272791614206427148) (lf 16577650871) (lf 16577650871))) (node (node (lf 385041) (lf 737291) (lf 385041) (lf 385041)) (node (lf 6863008549520194945170) (lf 112162400469046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287332425) (lf 1130534358420930582) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 828743699054985236) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044238822162438) (lf 10469572636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414162721943142426) (lf 9150639005135377612858) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 1130522266074546232) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 882790194058133530) (lf 3391829) (lf 3391829))) (node (node (lf 999903581552459926) (lf 1026932871938015272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973286983) (lf 8855401042256591503444) (lf 5973286983) (lf 5973286983)) (node (lf 15906480301) (lf 90169080545288) (lf 15906480301) (lf 15906480301)) (node (lf 85771235688476) (lf 828753595599355942) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 10000375941) (lf 128652189450312) (lf 10000375941) (lf 10000375941)) (node (lf 11611234469) (lf 1035926877187407924) (lf 11611234469) (lf 11611234469)) (node (lf 14295916691) (lf 134699301781512) (lf 14295916691) (lf 14295916691)) (node (lf 991345) (lf 747674506507845644) (lf 991345) (lf 991345))) (node (node (lf 1433759) (lf 1080989263955099748) (lf 1433759) (lf 1433759)) (node (lf 34638441930791) (lf 1035927976699183158) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909905947) (lf 16443015200) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506477) (lf 972858889278636052) (lf 3506477) (lf 3506477))) (node (node (lf 14564139159) (lf 8855446047466539712540) (lf 14564139159) (lf 14564139159)) (node (lf 12819325087) (lf 1117009263874179144) (lf 12819325087) (lf 12819325087)) (node (lf 15369789605) (lf 1130522267282505802) (lf 15369789605) (lf 15369789605)) (node (lf 3490139) (lf 909818389160312864) (lf 3490139) (lf 3490139))) (node (node (lf 12013887651) (lf 123151745499176) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 8634112170965712289876) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796782) (lf 1071946880395362312) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 117656804573224) (lf 882806686732550200) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 40134926016521) (lf 1117004866834595916) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433771) (lf 9150548929844295155764) (lf 1433771) (lf 1433771)) (node (lf 121510599237781) (lf 1130504670935449612) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 7231871351402665394188) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 9150666024534118629430) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756520526) (lf 138001461313598) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440955) (lf 6789149499130388987926) (lf 3440955) (lf 3440955))) (node (node (lf 10404224881745549475850) (lf 1116987273641295912) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1613893) (lf 1117018059967332424) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 7453115184498247565320) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 91270471532582) (lf 3441003) (lf 3441003))) (node (node (lf 1368103) (lf 16107044904) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 126458199326806) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 7969822176946659196936) (lf 2023669) (lf 2023669)) (node (lf 11543863340) (lf 999906875724578884) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975187660854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333096278779019272) (lf 8265096202707324796972) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 666609712812425228) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 1026938371845161046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176150) (lf 137998775877654) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227927) (lf 738675011216424980) (lf 3227927) (lf 3227927))) (node (node (lf 10537312389) (lf 8855256896282189807644) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 8855401027962940342330) (lf 136901614297269) (lf 136901614297269)) (node (lf 794657) (lf 1130534359494672422) (lf 794657) (lf 794657)) (node (lf 3195211) (lf 828752501724872730) (lf 3195211) (lf 3195211))) (node (node (lf 121506572230797) (lf 1116994970222805032) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 123158993305676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 7453160220494521352200) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3416479) (lf 1071964474460454980) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 112155286896651) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 7896026217641687826484) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473472877428752) (lf 1130485978969063432) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1693419988264353848) (lf 693631310576697356) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 9961593105863934033926) (lf 1026943869671735392) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1387139475112869908) (lf 8486457137089800208438) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12691792317210438565960) (lf 137999716401178) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162407) (lf 972858889278324756) (lf 3162407) (lf 3162407))) (node (node (lf 14429642899) (lf 8633995046589074866204) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 954875276826345544) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772475619) (lf 138001460543550) (lf 15772475619) (lf 15772475619)) (node (lf 3539285) (lf 8191327230915257237530) (lf 3539285) (lf 3539285))) (node (node (lf 1297089471455658000) (lf 963886874261880872) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4899512329) (lf 1117009263874228308) (lf 4899512329) (lf 4899512329)) (node (lf 62129856897071) (lf 74771488571400) (lf 62129856897071) (lf 62129856897071)) (node (lf 85771235835932) (lf 8781478932684030279718) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 13221666949) (lf 589835) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 8412634130898297126964) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 882782497342226444) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 1080990363466727526) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 12214550582) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 138001057775648) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424565) (lf 6272586621870053474326) (lf 3424565) (lf 3424565))) (node (node (lf 14564139145) (lf 8634103132980131954716) (lf 14564139145) (lf 14564139145)) (node (lf 1564857) (lf 1035945568885194824) (lf 1564857) (lf 1564857)) (node (lf 9003074083391570215076) (lf 1130534362850115672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342687) (lf 101159767834656) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565667) (lf 1053965465221333032) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 128657088397396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1076488969238724782) (lf 747672309632122888) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 136348770959400) (lf 8781532985775163473976) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 9740205152083120300038) (lf 963886877550231636) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 9150593965840568942644) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 1130514566540247052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 765688907164893196) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 963856087935942684) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 954865381221662778) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162959) (lf 16845668422) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162431) (lf 8191183113528157863958) (lf 3162431) (lf 3162431))) (node (node (lf 87421711769747) (lf 963869282075574312) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042054213) (lf 1080992560946430024) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081637) (lf 666607513789169672) (lf 16712081637) (lf 16712081637)) (node (lf 3309935) (lf 1071947981786038310) (lf 3309935) (lf 3309935))) (node (node (lf 56628003282983) (lf 98967589650476) (lf 56628003282983) (lf 56628003282983)) (node (lf 130305886822541) (lf 136353804124246) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 855758700689211400) (lf 2007219) (lf 2007219)) (node (lf 1008905281906409524) (lf 1071967769371164742) (lf 1008905281906409524) (lf 1008905281906409524)))))) (node (node (node (node (node (lf 90117) (lf 12080701492) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 1117021358502264922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 8781532959386884407304) (lf 2056419) (lf 2056419))) (node (node (lf 352267) (lf 1026937272333533268) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8855473082258443518004) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1103466581033435156) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 8191183108030599725068) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 10469310492) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1080966172667084858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 138004682539118) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 90170288504858) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759242) (lf 12080021544) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 97926681115941660810297348) (lf 16643981384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 666607516339306504) (lf 1925227) (lf 1925227)) (node (lf 3506547) (lf 101166076182584) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597573) (lf 954865381221548043) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 11543461932) (lf 58827831894059) (lf 58827831894059)) (node (lf 130856783569098) (lf 128658296356966) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 14362402902) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 1080963973643829302) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1130504671606538262) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7231817312605183361044) (lf 3195163) (lf 3195163))) (node (node (lf 14295670933) (lf 102265050841116) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 12482986042) (lf 16711622837) (lf 16711622837)) (node (lf 15101313240) (lf 1130514568553513002) (lf 15101313240) (lf 15101313240)) (node (lf 3178833) (lf 747682205236772890) (lf 3178833) (lf 3178833))) (node (node (lf 120956816359564) (lf 125351037042728) (lf 120956816359564) (lf 120956816359564)) (node (lf 98530627489893313900199942) (lf 128656551526476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726093) (lf 738675010411118600) (lf 15906726093) (lf 15906726093)) (node (lf 123154362793995) (lf 972888581193007178) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1409392645) (lf 9328869448) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 8855256909476329340980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933443) (lf 1130494775062216712) (lf 5704933443) (lf 5704933443)) (node (lf 2056379) (lf 7010456379322219577356) (lf 2056379) (lf 2056379))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 99517816152213) (lf 963870381855916086) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 1130511268944838682) (lf 15101272279) (lf 15101272279)) (node (lf 3457321) (lf 6789149498030877360148) (lf 3457321) (lf 3457321))) (node (node (lf 118209782145171) (lf 8265105201110486532124) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1117004865827602504) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 138001863196740) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 107763145932832) (lf 3490135) (lf 3490135))) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 58829040083011) (lf 8855446078252865290324) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503516619794991923246) (lf 747687707224096776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1116978478555529244) (lf 8191327237512327004198) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 188423) (lf 112156226453515) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 8412670159695316156468) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 1103466580496564236) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 747687707492532236) (lf 3260675) (lf 3260675))) (node (node (lf 139273) (lf 15704342539) (lf 139273) (lf 139273)) (node (lf 93696104703966975552176150) (lf 8855464076158700388406) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 138003608223776) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 765702106673135638) (lf 3408183) (lf 3408183))) (node (node (lf 118759605059720) (lf 126454307012636) (lf 118759605059720) (lf 118759605059720)) (node (lf 5033746499) (lf 136347495645256) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012120989734) (lf 630578716770140168) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457381) (lf 1071964470836232224) (lf 3457381) (lf 3457381))) (node (node (lf 125906229436549) (lf 1080989262411497512) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 14362034262) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 7231889363602151653384) (lf 974947) (lf 974947)) (node (lf 918828887084204043) (lf 8191264197013148352568) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 155655) (lf 918834388870463542) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 11543314476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 647239) (lf 8855464099248444571744) (lf 647239) (lf 647239)) (node (lf 1859763) (lf 1071931485487415304) (lf 1859763) (lf 1859763))) (node (node (lf 1400971) (lf 1117009264881107028) (lf 1400971) (lf 1400971)) (node (lf 1417361) (lf 136351522422836) (lf 1417361) (lf 1417361)) (node (lf 103367511432038939215151174) (lf 1130494775867523092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 8781532961585907662860) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 8855355991966666555450) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510338137) (lf 1130507971215212582) (lf 6510338137) (lf 6510338137)) (node (lf 3162439) (lf 855768595756744730) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 1053942375476805672) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 963882476483821644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545428901930) (lf 675614713043927048) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408249) (lf 1071957877390688312) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 1053944574500093959) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 125355869110316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583932489) (lf 131957099724906) (lf 7583932489) (lf 7583932489)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046280383705464964) (lf 128652189450330) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 8486421108292781178934) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 137998776188950) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 90169885851668) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 1035913683047874588) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 125356808634426) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 1130507972423172152) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 7231952423892539605018) (lf 3293521) (lf 3293521))) (node (node (lf 12819095703) (lf 589864) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 8265105231896812109908) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 7231817306008113594376) (lf 16175177901) (lf 16175177901)) (node (lf 819740903416971292) (lf 7453250308979743342630) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 10000343173) (lf 125351037042699) (lf 10000343173) (lf 10000343173)) (node (lf 164929764409356) (lf 918833285130944564) (lf 164929764409356) (lf 164929764409356)) (node (lf 6107586579) (lf 1130507969201946632) (lf 6107586579) (lf 6107586579)) (node (lf 2007261) (lf 7969687071156861091852) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 1098977826827436180) (lf 8855401025763917086774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885013) (lf 1130522264061280282) (lf 16711885013) (lf 16711885013)) (node (lf 3391789) (lf 855765297758978068) (lf 3391789) (lf 3391789))) (node (node (lf 14563860629) (lf 1035913683048022044) (lf 14563860629) (lf 14563860629)) (node (lf 174826577117230) (lf 1026937269984591944) (lf 174826577117230) (lf 174826577117230)) (node (lf 195719848542276) (lf 138003205521478) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391835) (lf 828753594659684384) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 1080981565829988392) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8855464092651374805076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 90169080856584) (lf 131407411994831) (lf 131407411994831)) (node (lf 9060286504) (lf 7453367404769078444074) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 1237127) (lf 1035940073541779532) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 8412679166894570913844) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 137999716286476) (lf 121510330785989) (lf 121510330785989)) (node (lf 3514795) (lf 90169349292044) (lf 3514795) (lf 3514795))) (node (node (lf 1187977) (lf 16107044875) (lf 1187977) (lf 1187977)) (node (lf 105015642841255) (lf 8855491097756464660534) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 138000119136298) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 909817294749253654) (lf 3277113) (lf 3277113))) (node (node (lf 50029725442067) (lf 136349911810076) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 1117015860944044104) (lf 14161633475) (lf 14161633475)) (node (lf 16040911015) (lf 6789032397843495747592) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 765703207124287526) (lf 3457383) (lf 3457383))) (node (node (lf 1026919682161262724) (lf 15435874344) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495237412451287052) (lf 123159664394326) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7231952413996934955016) (lf 811059) (lf 811059)) (node (lf 1116987274916986924) (lf 882809985267433534) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 286739) (lf 1008906381418037302) (lf 286739) (lf 286739)) (node (lf 31338833174537) (lf 8633995055385167888428) (lf 31338833174537) (lf 31338833174537)) (node (lf 6375989323) (lf 128657893703776) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 8781650052977196253192) (lf 2007269) (lf 2007269))) (node (node (lf 42333143932933) (lf 1008923973335646294) (lf 42333143932933) (lf 42333143932933)) (node (lf 131953073684624) (lf 8486340043499488362550) (lf 131953073684624) (lf 131953073684624)) (node (lf 122610110881943) (lf 1130514567077117972) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227925) (lf 8191327223218675843084) (lf 3227925) (lf 3227925))) (node (node (lf 12147925139) (lf 8264961085922410414108) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262892584) (lf 9150539925943575281722) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510338081) (lf 1130514568285077542) (lf 6510338081) (lf 6510338081)) (node (lf 3293511) (lf 999883785980084250) (lf 3293511) (lf 3293511))) (node (node (lf 1279038238836817932) (lf 918836583665713192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839618) (lf 1117004865827717196) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 129207851638955) (lf 6789077433839769534472) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539321) (lf 909834887874822212) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 12482723851) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 7583899665) (lf 1103463281693196296) (lf 7583899665) (lf 7583899665)) (node (lf 1117028512710705334) (lf 738672811656265740) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 647185) (lf 1138778) (lf 647185) (lf 647185)) (node (lf 1482805) (lf 7896161326730020814902) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 134700509429786) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 855765297221861396) (lf 3244321) (lf 3244321))) (node (node (lf 1252047979033059334) (lf 918820091930968092) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 105015911276715) (lf 128655343566906) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772459235) (lf 1130525564609478712) (lf 15772459235) (lf 15772459235)) (node (lf 3424597) (lf 7453367395972985421850) (lf 3424597) (lf 3424597))) (node (node (lf 158331889221648) (lf 1080976068271767592) (lf 158331889221648) (lf 158331889221648)) (node (lf 4899528713) (lf 9150548947436481200212) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 747672307484590088) (lf 1957999) (lf 1957999)) (node (lf 954848891969896476) (lf 7453313359374526644262) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074117765) (lf 131950455947336) (lf 11074117765) (lf 11074117765)) (node (lf 11611234445) (lf 1116991671688036404) (lf 11611234445) (lf 11611234445)) (node (lf 14430134467) (lf 137997836664840) (lf 14430134467) (lf 14430134467)) (node (lf 991329) (lf 765688905285763084) (lf 991329) (lf 991329))) (node (node (lf 1695903) (lf 1080989264223535204) (lf 1695903) (lf 1695903)) (node (lf 31339772698647) (lf 1053942375477100598) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 16845668384) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 999880487445512212) (lf 3522861) (lf 3522861))) (node (node (lf 12416360585) (lf 9150593952646429409308) (lf 12416360585) (lf 12416360585)) (node (lf 12819292335) (lf 14227767368) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1130525565817438282) (lf 15906676933) (lf 15906676933)) (node (lf 3539291) (lf 999890383049900064) (lf 3539291) (lf 3539291))) (node (node (lf 15235113123) (lf 128649974726696) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 8855473099850629562452) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 6272640657369000624136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 123154631229480) (lf 7453367412465659838520) (lf 123154631229480) (lf 123154631229480)))) (node (node (node (lf 9740061023700435124228) (lf 1117004867103031372) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433767) (lf 117659824472116) (lf 1433767) (lf 1433767)) (node (lf 119311307415701) (lf 1130507969470382092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 7969741114352389636108) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 131953610063926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1576312652513886286) (lf 134703329083460) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3473723) (lf 747680006213517334) (lf 3473723) (lf 3473723))) (node (node (lf 10404368996933625331722) (lf 11543085096) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 46734143692867) (lf 15301640264) (lf 46734143692867) (lf 46734143692867)) (node (lf 16175128805) (lf 8781280757807751200776) (lf 16175128805) (lf 16175128805)) (node (lf 3457387) (lf 909818395200405542) (lf 3457387) (lf 3457387))) (node (node (lf 30239321546787) (lf 16643981352) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793849485) (lf 9150639020528540401750) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 8191183105831576469512) (lf 2056437) (lf 2056437)) (node (lf 98960878764043) (lf 1071964470836248644) (lf 98960878764043) (lf 98960878764043))))) (node (node (node (node (lf 1106053) (lf 1116992772206690358) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 738671712144621580) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1035945571099918422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 918834384642572342) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 134701181485078) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079))) (node (node (lf 12147990677) (lf 9150404801462079504412) (lf 12147990677) (lf 12147990677)) (node (lf 1515703) (lf 9150548933142830039098) (lf 1515703) (lf 1515703)) (node (lf 123710025212121) (lf 1130504672948715562) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342667) (lf 972867689800990746) (lf 3342667) (lf 3342667))) (node (node (lf 121506572181645) (lf 12482723880) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172895966150788) (lf 9150611993433217990732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224435015574619766954) (lf 7969669054559328321544) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3383707) (lf 111061680865350) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 112159514787912) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 8264961099116549947444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473472877395984) (lf 1130488177992351752) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16712130777) (lf 738675010679554060) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187979) (lf 1035951068658057312) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869908) (lf 8634031089679745056822) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123709622509781) (lf 1130494776270176282) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227943) (lf 1071938082556870676) (lf 3227943) (lf 3227943))) (node (node (lf 12282224791) (lf 9150503880653881835548) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078634) (lf 963882476215304264) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 8781650062872800903194) (lf 3359063) (lf 3359063))) (node (node (lf 158336117121040) (lf 1008922871206674472) (lf 158336117121040) (lf 158336117121040)) (node (lf 48933166948361) (lf 14227816532) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 909801896485847048) (lf 61030076833871) (lf 61030076833871)) (node (lf 1008892087498440732) (lf 882796791127900198) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 13221798021) (lf 1138760) (lf 13221798021) (lf 13221798021)) (node (lf 15906218149) (lf 9150503893848021368884) (lf 15906218149) (lf 15906218149)) (node (lf 48933972254741) (lf 1130534357481406472) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 76970511826956) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 15435874315) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 8412724203990356328502) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558295504352788506) (lf 138001460477984) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473717) (lf 747680004065984534) (lf 3473717) (lf 3473717))) (node (node (lf 101165137297544) (lf 125354795368476) (lf 101165137297544) (lf 101165137297544)) (node (lf 1556664) (lf 1053959967663112264) (lf 1556664) (lf 1556664)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 909828284765110304) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 1080987063388209192) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634004080183119200394) (lf 131955623329876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7453232278088559411208) (lf 1974385) (lf 1974385)) (node (lf 1105960) (lf 909828284765225016) (lf 1105960) (lf 1105960)))) (node (node (node (lf 79174032212100) (lf 963886874261880843) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 1103500665357533196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 7453250294686092181516) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 1008892084880736284) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 102260621770810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162911) (lf 138002266619978) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 882787995034877974) (lf 3244351) (lf 3244351))) (node (node (lf 102815008792731) (lf 98962086723624) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 1117021358502264904) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108011748) (lf 6124985639985762959368) (lf 16108011748) (lf 16108011748)) (node (lf 3482023) (lf 828755800930844714) (lf 3482023) (lf 3482023))) (node (node (lf 56628540153895) (lf 819749695013699628) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464516) (lf 15033172058) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056439) (lf 882780298453483528) (lf 2056439) (lf 2056439)) (node (lf 1026919677798285323) (lf 999917870841004102) (lf 1026919677798285323) (lf 1026919677798285323)))))) (node (node (node (node (node (lf 155653) (lf 12080021515) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 954857684640268332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 15704342618) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056403) (lf 909801896486158344) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 1035944471588290644) (lf 614411) (lf 614411)) (node (lf 1433773) (lf 126455917625396) (lf 1433773) (lf 1433773)) (node (lf 52232775720983) (lf 1130488178797658132) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 882782497476739084) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1116994970222919738) (lf 1515577) (lf 1515577)) (node (lf 1008928926440472734) (lf 1130496976098770982) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178821) (lf 747682203089240090) (lf 3178821) (lf 3178821))) (node (node (lf 837755303000948874) (lf 963870381587218472) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747289283) (lf 8265096220299510841420) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 7453151213295266594824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539315) (lf 909828290805055544) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1138823) (lf 963872580610506763) (lf 1138823) (lf 1138823)) (node (lf 58827831861283) (lf 9150593961442522431532) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302231113) (lf 131956831289446) (lf 5302231113) (lf 5302231113)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 123154362794074) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1116992771199664182) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1130507970141470742) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 693635711173345300) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 954848888547246108) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 9150593969139103825978) (lf 16711622837) (lf 16711622837)) (node (lf 15101296856) (lf 1130522265135022122) (lf 15101296856) (lf 15101296856)) (node (lf 3211601) (lf 7010528444612839030810) (lf 3211601) (lf 3211601))) (node (node (lf 10671579287) (lf 126450682888232) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 9150666036628746534988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 6125012661583527231496) (lf 15906726061) (lf 15906726061)) (node (lf 131950455947275) (lf 999917875538673752) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 4630618117) (lf 123154362794056) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 9150404814656219037748) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 1130496974085505032) (lf 5704933395) (lf 5704933395)) (node (lf 2056429) (lf 7231817308207136849932) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 101716973625493) (lf 8265105215404137693238) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885015) (lf 134700509741082) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 747678906701889556) (lf 3195179) (lf 3195179))) (node (node (lf 7896026205551422750854) (lf 8412679153700431380508) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576148527) (lf 13690830920) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848542276) (lf 1130525565414785092) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178841) (lf 11006427168) (lf 3178841) (lf 3178841))) (node (node (lf 11476967587) (lf 14227767336) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 9150593983432754987092) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 765702105733611528) (lf 132507192090855) (lf 132507192090855)) (node (lf 1116978478823964700) (lf 7453313361573549899818) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 319495) (lf 1008918475777507404) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 1130488178260787212) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3285391) (lf 765702106002046988) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 15704612970) (lf 270353) (lf 270353)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 138004682096672) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 828752501456437270) (lf 3424567) (lf 3424567))) (node (node (lf 118759605043336) (lf 9150638988642703196188) (lf 118759605043336) (lf 118759605043336)) (node (lf 13624713411) (lf 737352) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 738667313829609480) (lf 16040911075) (lf 16040911075)) (node (lf 3506533) (lf 118753161953312) (lf 3506533) (lf 3506533))) (node (node (lf 810742502000967812) (lf 15301640232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5167996997) (lf 8412724221582542372950) (lf 5167996997) (lf 5167996997)) (node (lf 974931) (lf 765686708141637640) (lf 974931) (lf 974931)) (node (lf 1008900880973791243) (lf 8191327247407931654200) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 155659) (lf 954863185889493046) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 7822338316140471222316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 778319) (lf 125359358771296) (lf 778319) (lf 778319)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691))) (node (node (lf 1663115) (lf 1117009265149542484) (lf 1663115) (lf 1663115)) (node (lf 1974445) (lf 837769591081353270) (lf 1974445) (lf 1974445)) (node (lf 103367511405016791359471638) (lf 1130496974890811412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293455) (lf 909804095509413900) (lf 3293455) (lf 3293455))) (node (node (lf 10182836931262867980292) (lf 9150395794262824747036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279119913) (lf 112162668904506) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338137) (lf 1130511269750145062) (lf 6510338137) (lf 6510338137)) (node (lf 3211591) (lf 882790193923620890) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 1116992771199516712) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289221) (lf 9150548943038434689100) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 738672811387830280) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3449251) (lf 104464611065918) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 1053944576715079738) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 126455380754476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7584096333) (lf 136355146301546) (lf 7584096333) (lf 7584096333)) (node (lf 16577781975) (lf 8191020978444014092300) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046286980976582794) (lf 136348770959450) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 8855355989767643299894) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1130514567211335702) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 747678904554356756) (lf 3522845) (lf 3522845))) (node (node (lf 1252030384766599174) (lf 1053928081825792028) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1414164371814629418) (lf 8634112156672061128762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 138001057890360) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 828746998529589274) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 954875276826345512) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 8412679184486756958292) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 693629114103578632) (lf 15906676941) (lf 15906676941)) (node (lf 837755301926486044) (lf 7010591501604692099110) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 11074084997) (lf 125353654517832) (lf 11074084997) (lf 11074084997)) (node (lf 164929764409356) (lf 954862082686779444) (lf 164929764409356) (lf 164929764409356)) (node (lf 14430150867) (lf 1103489669972656136) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 8781343810401557757964) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 1098979476296204436) (lf 9150548930943806783542) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711950553) (lf 1130525562596212762) (lf 16711950553) (lf 16711950553)) (node (lf 3440941) (lf 882786895523250196) (lf 3440941) (lf 3440941))) (node (node (lf 12416376969) (lf 10469720092) (lf 12416376969) (lf 12416376969)) (node (lf 12819325111) (lf 1053958868151468104) (lf 12819325111) (lf 12819325111)) (node (lf 23891583044) (lf 138003608223814) (lf 23891583044) (lf 23891583044)) (node (lf 3440987) (lf 882796790993436704) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 1117010363385823272) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 9150611997831264501844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994799) (lf 909817293809729544) (lf 131407411994799) (lf 131407411994799)) (node (lf 112159246352424) (lf 1071950177185087530) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1368199) (lf 1053954470104891403) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 8486466143189543338036) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 999889286625738764) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 16107266160) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 9150639002936354357302) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 134702523777080) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 999889287296827414) (lf 3359035) (lf 3359035))) (node (node (lf 50031738724379) (lf 819749693805658152) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 15033172040) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 7231754255613330292744) (lf 16577781927) (lf 16577781927)) (node (lf 3359083) (lf 828753601907589158) (lf 3359083) (lf 3359083))) (node (node (lf 8412526040113556504708) (lf 1117021358502264872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849541) (lf 8855464093750886432854) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 828737102924939272) (lf 679987) (lf 679987)) (node (lf 11543830572) (lf 909834881834991684) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 548883) (lf 1035927978913873974) (lf 548883) (lf 548883)) (node (lf 162731479343142) (lf 9150503889449974857772) (lf 162731479343142) (lf 162731479343142)) (node (lf 7449731147) (lf 9150666047623862812768) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 5534689831825006821388) (lf 2007253) (lf 2007253))) (node (node (lf 42334217805837) (lf 1008923970718318603) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8633913996089433210934) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 1130534358286712852) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162391) (lf 5682272796012252938260) (lf 3162391) (lf 3162391))) (node (node (lf 14295408787) (lf 8486322014807327686684) (lf 14295408787) (lf 14295408787)) (node (lf 12416639157) (lf 116560715481146) (lf 12416639157) (lf 12416639157)) (node (lf 6510338081) (lf 1130522264866586662) (lf 6510338081) (lf 6510338081)) (node (lf 3342663) (lf 747687708432056346) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 963872580610506792) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 13690945612) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023324234498250) (lf 7231799291609604079624) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3187075) (lf 972885282658123844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 12483387450) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 819754093060210740) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396644405983100600336) (lf 1130484879457419272) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2039929) (lf 7231799293808627335180) (lf 2039929) (lf 2039929))) (node (node (lf 385035) (lf 1026943869403299936) (lf 385035) (lf 385035)) (node (lf 31339638579221) (lf 8265096208204882935862) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865737) (lf 137999044313114) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 882786895388737556) (lf 3277089) (lf 3277089))) (node (node (lf 10256777044238822162438) (lf 8265060165114212745244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911276699) (lf 131953878499386) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 1130534360702631992) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 8781532969282489057306) (lf 3473749) (lf 3473749))) (node (node (lf 1297089471455658000) (lf 1117004865827602472) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 48933166964745) (lf 117661971955796) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 828737101985218568) (lf 62129856929895) (lf 62129856929895)) (node (lf 963856091224653852) (lf 7969822193439333613606) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 13221601413) (lf 136347495497739) (lf 13221601413) (lf 13221601413)) (node (lf 15906218155) (lf 12080185396) (lf 15906218155) (lf 15906218155)) (node (lf 14430134419) (lf 1130514566271811592) (lf 14430134419) (lf 14430134419)) (node (lf 925793) (lf 828739301008474124) (lf 925793) (lf 925793))) (node (node (lf 1695919) (lf 1117018061242564708) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 1080963973643976758) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 137999849668640) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 8191327227616722354196) (lf 3375413) (lf 3375413))) (node (node (lf 14563844233) (lf 123155772080156) (lf 14563844233) (lf 14563844233)) (node (lf 12819292319) (lf 1008923970718318664) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1130534361910591562) (lf 15906676901) (lf 15906676901)) (node (lf 3277151) (lf 1071947978161569824) (lf 3277151) (lf 3277151))) (node (node (lf 8338730055520019054755) (lf 136347495645224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 126458065109076) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913600174) (lf 6789149491433807593480) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 125353654517800) (lf 7969876246530466807864) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 9740205138888510980100) (lf 13691314252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564847) (lf 1116991671688183860) (lf 1564847) (lf 1564847)) (node (lf 121510330671253) (lf 1103489670241091596) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 8191102043237306908684) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 16644137080) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 136351656640566) (lf 135802505322647) (lf 135802505322647)) (node (lf 1576312652513853518) (lf 138001863966788) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3506491) (lf 7453250300183650320406) (lf 3506491) (lf 3506491))) (node (node (lf 10404369013426366930954) (lf 98960878764072) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 46734412161093) (lf 1053968763756265544) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999717) (lf 5534689829625983565832) (lf 16711999717) (lf 16711999717)) (node (lf 3539307) (lf 972868789983707174) (lf 3539307) (lf 3539307))) (node (node (lf 56627600613411) (lf 6715425585324827770924) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886871693) (lf 128657222615126) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 8781478916191355863048) (lf 2007267) (lf 2007267)) (node (lf 954862082686615563) (lf 7969903274725300846660) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 1138821) (lf 1116992772475125814) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 116559775957036) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 128658162139236) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 1080981567373705302) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 1008906378532159542) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068054) (lf 137999716368406) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293463) (lf 6272586620770541846548) (lf 3293463) (lf 3293463))) (node (node (lf 14295474325) (lf 100066027552796) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 117660227125306) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095064) (lf 1130507971483648042) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457357) (lf 999889287565262874) (lf 3457357) (lf 3457357))) (node (node (lf 86321998758028) (lf 112155286896680) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276964839556) (lf 125358016593996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9224444022773874507946) (lf 8191029983444245594120) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 100064618266635) (lf 118758262374470) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 872488965) (lf 116557292929096) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 8412535051706494795828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 137997836353544) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 6125012663782550487052) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187975) (lf 1053965465221333003) (lf 1187975) (lf 1187975)) (node (lf 169328347856916) (lf 8855392018564662329398) (lf 169328347856916) (lf 169328347856916)) (node (lf 136903762043093) (lf 1130496975293464602) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260711) (lf 828752501322219540) (lf 3260711) (lf 3260711))) (node (node (lf 14429708439) (lf 112160655638556) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 1008918473160097864) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 1130522266477199422) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 91270471270432) (lf 3408215) (lf 3408215))) (node (node (lf 1335331) (lf 1026937269984591912) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 8412724220483030745172) (lf 5973286921) (lf 5973286921)) (node (lf 61030076833839) (lf 972852292208558088) (lf 61030076833839) (lf 61030076833839)) (node (lf 1008892087766876188) (lf 909818389160575014) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 7231862348606289805445) (lf 954875280248963148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906218125) (lf 112162266251316) (lf 15906218125) (lf 15906218125)) (node (lf 1531272257522516036) (lf 1103463281961631756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3219847) (lf 909804095509102604) (lf 3219847) (lf 3219847))) (node (node (lf 2214731789) (lf 1117021359777448042) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 8486511180285328752694) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 16442245152) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 828744798566613014) (lf 3506485) (lf 3506485))) (node (node (lf 118757323341960) (lf 8634112140179386712092) (lf 118757323341960) (lf 118757323341960)) (node (lf 1597507) (lf 1117010363385823304) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 999900278654697504) (lf 3375461) (lf 3375461))) (node (node (lf 99517413499013) (lf 1117015860944044072) (lf 99517413499013) (lf 99517413499013)) (node (lf 1053955576194228362) (lf 136353669906516) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 925807) (lf 7969741112153366380552) (lf 925807) (lf 925807)) (node (lf 1138728) (lf 972878680487936056) (lf 1138728) (lf 1138728)))) (node (node (node (lf 1138699) (lf 963886877818667092) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 8486529193584326639668) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1130525561656688652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7231952416195958210572) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 1026906483658653724) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1008908577555415098) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269340878) (lf 134704671260760) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 7453367393773962166294) (lf 3277119) (lf 3277119))) (node (node (lf 102814874558611) (lf 1008905279020367912) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128261) (lf 15704342600) (lf 46734412128261) (lf 46734412128261)) (node (lf 16644882660) (lf 6789068426640514777096) (lf 16644882660) (lf 16644882660)) (node (lf 3359091) (lf 855777398695116842) (lf 3359091) (lf 3359091))) (node (node (lf 88858040197222780681601030) (lf 9150404810258172526636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 15301640282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 7453367386077380771848) (lf 2023651) (lf 2023651)) (lf 1026919680415924276))))) (node (node (node (node (node (lf 286725) (lf 12080734260) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 1035922479140896812) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 16107044954) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 972852292208869384) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 1080980467862077524) (lf 1155211) (lf 1155211)) (node (lf 16174669997) (lf 128654940913716) (lf 16174669997) (lf 16174669997)) (node (lf 48934106488855) (lf 137998641659924) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7453367388276404027404) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 12482838586) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609909481630) (lf 1103483074916057126) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195205) (lf 765696601867157530) (lf 3195205) (lf 3195205))) (node (node (lf 837756402512576650) (lf 1008906378532012072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098570) (lf 7969660047360073564168) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3252619) (lf 972878685588357176) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 1008908580441292858) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 123156845821996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510207049) (lf 136354877866086) (lf 6510207049) (lf 6510207049)) (node (lf 16712130791) (lf 666609715362562060) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 123154631229530) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 12214403126) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1130511268676403222) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 7969687075554907602964) (lf 3277083) (lf 3277083))) (node (node (lf 117110136348821) (lf 85767947354140) (lf 117110136348821) (lf 117110136348821)) (node (lf 2039993) (lf 123157785346106) (lf 2039993) (lf 2039993)) (node (lf 1859683) (lf 1130525563669954602) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 7231889373497756303386) (lf 3244369) (lf 3244369))) (node (node (lf 12819095707) (lf 128649974579240) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 131955086458956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177957) (lf 6272586614173472079880) (lf 16175177957) (lf 16175177957)) (node (lf 136348502523915) (lf 1071975469576732760) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630683653) (lf 123151745351691) (lf 4630683653) (lf 4630683653)) (node (lf 164929764409356) (lf 100067638165556) (lf 164929764409356) (lf 164929764409356)) (node (lf 6107619411) (lf 1103483072902791176) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 693631313126834188) (lf 2056413) (lf 2056413))) (node (node (lf 1433739) (lf 15033171975) (lf 1433739) (lf 1433739)) (node (lf 1098979476296319140) (lf 8412679167994082541622) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930389) (lf 137999044624410) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 7231952420594004721684) (lf 3260715) (lf 3260715))) (node (node (lf 10134659209) (lf 9150548916650155622428) (lf 10134659209) (lf 10134659209)) (node (lf 1432179320012849198) (lf 963886874261880904) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 23891583074) (lf 1130534361507938372) (lf 23891583074) (lf 23891583074)) (node (lf 3227993) (lf 122056797306912) (lf 3227993) (lf 3227993))) (node (node (lf 12013838499) (lf 117653784674344) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 123159530176596) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090831) (lf 828752500516913160) (lf 132507192090831) (lf 132507192090831)) (node (lf 10470088732) (lf 8191183124523274141738) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 581639) (lf 1026932874287022156) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 9150539922645040398388) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237843) (lf 137998104789004) (lf 121510599237843) (lf 121510599237843)) (node (lf 3318163) (lf 828752500785348620) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 1117024658043895920) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 8634112154473037873206) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832738461) (lf 137999850700838) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 882795696984981526) (lf 3178809) (lf 3178809))) (node (node (lf 1269787) (lf 128653330300956) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1053965465221333064) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 6124949611188743929864) (lf 15504007335) (lf 15504007335)) (node (lf 3539301) (lf 122052099489824) (lf 3539301) (lf 3539301))) (node (node (lf 1026919682631049378) (lf 1053968763756265512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5167996941) (lf 8634085150467459645526) (lf 5167996941) (lf 5167996941)) (node (lf 974899) (lf 7969759126551875895304) (lf 974899) (lf 974899)) (node (lf 1053936877918584843) (lf 8781623057767711047736) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 286731) (lf 963870384875814966) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 7896125292435443646508) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 909391) (lf 9150621011627589025888) (lf 909391) (lf 909391)) (node (lf 9224480056518695862450) (lf 8191327221019652587528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 16174653585) (lf 7527109351664846848054) (lf 16174653585) (lf 16174653585)) (node (lf 122610110882003) (lf 1130507970007253012) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326223) (lf 8191264172823892541452) (lf 3326223) (lf 3326223))) (node (node (lf 10182981046450943836164) (lf 98966515908636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405154423445291048) (lf 8265096210403906191418) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 53332690018337) (lf 134701315047462) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 84667093221402) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 12214255656) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 117661435084876) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962027) (lf 6124994647185017716744) (lf 131407411962027) (lf 131407411962027)) (node (lf 3473785) (lf 972881984123240510) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335435) (lf 1116994971229945914) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 128654404042796) (lf 102816082665643) (lf 102816082665643)) (node (lf 7584096329) (lf 136355548954736) (lf 7584096329) (lf 7584096329)) (node (lf 16577781943) (lf 8781316788803793485836) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980775231620) (lf 1106010) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 9150503894947532996662) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 1130525562327777302) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 765693303332274196) (lf 3178785) (lf 3178785))) (node (node (lf 1252047976952643590) (lf 1116978477548503068) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1414164371814629402) (lf 126456320278586) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 1130514569493037112) (lf 6913024035) (lf 6913024035)) (node (lf 3375445) (lf 8191183115727181119514) (lf 3375445) (lf 3375445))) (node (node (lf 14966841503) (lf 1008918473160097832) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 8634040113371674230868) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 8781343808202534502408) (lf 15906676909) (lf 15906676909)) (node (lf 85766739034123) (lf 7231952430489609371686) (lf 85766739034123) (lf 85766739034123)))) (node (node (node (lf 13221568645) (lf 126452897726536) (lf 13221568645) (lf 13221568645)) (node (lf 20133027852) (lf 1008905279020531764) (lf 20133027852) (lf 20133027852)) (node (lf 14295916739) (lf 1130511267736879112) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 90169348980748) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1695879) (lf 1035953267681312868) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570708) (lf 1130534358689366042) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3457325) (lf 909808493555925012) (lf 3457325) (lf 3457325))) (node (node (lf 14563860617) (lf 8412724189696705167388) (lf 14563860617) (lf 14563860617)) (node (lf 12819325103) (lf 1080980466318344264) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 138004682096710) (lf 15369789637) (lf 15369789637)) (node (lf 3473755) (lf 91264163037216) (lf 3473755) (lf 3473755))) (node (node (lf 15235080355) (lf 14362001448) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 125358553464916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796814) (lf 999889286357303304) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 116557292929064) (lf 8191327239711350259754) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1122313) (lf 1053954472319729740) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 8855401024664405458996) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 1130496974353940492) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 6789149493632830849036) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 128655075131446) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938767) (lf 138001058660408) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 1071946881334886422) (lf 3391803) (lf 3391803))) (node (node (lf 50031738707987) (lf 94562832187432) (lf 50031738707987) (lf 50031738707987)) (node (lf 1017928978064244931) (lf 1035953265466703944) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805726941351) (lf 630578719320277000) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 882796797436133414) (lf 3391851) (lf 3391851))) (node (node (lf 1026919682631049348) (lf 15704342568) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886871749) (lf 125358687682646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1666396739890462770) (lf 7453313342881852227592) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 11543085067) (lf 972885277557702724) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548899) (lf 1053942377691824182) (lf 548899) (lf 548899)) (node (lf 162730472685576) (lf 112161729380396) (lf 162730472685576) (lf 162730472685576)) (node (lf 6375989319) (lf 131956428636256) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 5682263784414951669772) (lf 2007221) (lf 2007221))) (node (node (lf 80999653353768227677749252) (lf 1008923973604081750) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 9150422830154240180278) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101266) (lf 1130488178931875862) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211543) (lf 693635708623208468) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670547) (lf 8633895967397272535068) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 8265105217603160948794) (lf 12416639157) (lf 12416639157)) (node (lf 6510288929) (lf 1130525563401519142) (lf 6510288929) (lf 6510288929)) (node (lf 3162443) (lf 765702106941571098) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230805) (lf 1008908577555300392) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878448541828) (lf 9150593979034708475980) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234498218) (lf 675614715594063880) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3219847) (lf 999906880422395972) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 112159246352456) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 7822239241346715402292) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716463577138528272) (lf 1103464381204840456) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121147481) (lf 7453160222693544607756) (lf 8121147481) (lf 8121147481))) (node (node (lf 647215) (lf 1026943867054456843) (lf 647215) (lf 647215)) (node (lf 169328549208114) (lf 8412670160794827784246) (lf 169328549208114) (lf 169328549208114)) (node (lf 66526963769417) (lf 134701181517850) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326241) (lf 81368558338068) (lf 3326241) (lf 3326241))) (node (node (lf 12282159251) (lf 8486421093999130017820) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 1130511271360757822) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 999883785980395546) (lf 3490133) (lf 3490133))) (node (node (lf 158336117121052) (lf 13690830888) (lf 158336117121052) (lf 158336117121052)) (node (lf 5973286981) (lf 1080980466318393428) (lf 5973286981) (lf 5973286981)) (node (lf 62129856929871) (lf 882780298318970888) (lf 62129856929871) (lf 62129856929871)) (node (lf 963856087935844363) (lf 8191183122324250886182) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 11074183301) (lf 1105992) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 7822338320538517733428) (lf 95119232770189) (lf 95119232770189)) (node (lf 963886882651390098) (lf 1130522262853320712) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3162371) (lf 855760899175350284) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 15301640203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 1116992771199811638) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 138000118136864) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 693636808134836246) (lf 3391797) (lf 3391797))) (node (node (lf 14564139157) (lf 8486529180390187106332) (lf 14564139157) (lf 14564139157)) (node (lf 860289795624386718) (lf 1026938369496236104) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369543845) (lf 1130525566756962392) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 882806686598234144) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499043) (lf 737320) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206509461699) (lf 9150639019429028773972) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317645164718) (lf 7231871349203642138632) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 136348502523944) (lf 8191237175415384080440) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 79791760605864921497911300) (lf 13690830859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1958063) (lf 12080332852) (lf 1958063) (lf 1958063)) (node (lf 9003002018649834406084) (lf 137998105100300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 7231889365801174908940) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 918820090991149084) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 918836583665827898) (lf 135801968320663) (lf 135801968320663)) (node (lf 1576312102422495310) (lf 16443015238) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3522875) (lf 828744799506333718) (lf 3522875) (lf 3522875))) (node (node (lf 10404369013426299748362) (lf 918833285130780712) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 55530505183301) (lf 15435874376) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081639) (lf 5682263782215928414216) (lf 16712081639) (lf 16712081639)) (node (lf 3285391) (lf 999890387747979302) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 9150395803058917769260) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 131955757547606) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7231979435594699227144) (lf 2007251) (lf 2007251)) (node (lf 963869282075574283) (lf 999910174259494982) (lf 963869282075574283) (lf 963869282075574283))))) (node (node (node (node (lf 1204357) (lf 102259413696523) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 9150548925446248644652) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714443) (lf 131956697071716) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 1117010364392734806) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1026920777310076982) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101206) (lf 1130494776001740822) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326231) (lf 6789095454835348815892) (lf 3326231) (lf 3326231))) (node (node (lf 12147925125) (lf 837755298638151708) (lf 12147925125) (lf 12147925125)) (node (lf 16711622839) (lf 1008908577555562554) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095064) (lf 1130511270018580522) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490125) (lf 6272640667264605274138) (lf 3490125) (lf 3490125))) (node (node (lf 120956816408724) (lf 116553870278696) (lf 120956816408724) (lf 120956816408724)) (node (lf 47834058006599) (lf 126457528238156) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 8781325793804024987656) (lf 16175177963) (lf 16175177963)) (node (lf 112159246352395) (lf 122056797306950) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1409359877) (lf 116553870278667) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 8486322028001467220020) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839167571) (lf 134701181370376) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 6272586616372495335436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302673) (lf 1053965467436007520) (lf 1302673) (lf 1302673)) (node (lf 169328549208084) (lf 9150539923744552026166) (lf 169328549208084) (lf 169328549208084)) (node (lf 14564384981) (lf 1130504671874973722) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 90169886162964) (lf 3309863) (lf 3309863))) (node (node (lf 14429905047) (lf 9150539909450900865052) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 1035940071326974024) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15772442819) (lf 1130525565012131902) (lf 15772442819) (lf 15772442819)) (node (lf 3424599) (lf 93469494558752) (lf 3424599) (lf 3424599))) (node (node (lf 2886000675) (lf 1053958868151468072) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8486511196778003169364) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666798638) (lf 999873890375434248) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 1026906483658555403) (lf 972868784883286054) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1105927) (lf 963882479503720524) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 7896161325630509187124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 1130484879725854732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 972854491231813644) (lf 3227907) (lf 3227907))) (node (node (lf 139277) (lf 15704342535) (lf 139277) (lf 139277)) (node (lf 93696104730989123407855654) (lf 9150593966940080570422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 16844898336) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 82468069965846) (lf 3522869) (lf 3522869))) (node (node (lf 118759605059732) (lf 8855473069064303984668) (lf 118759605059732) (lf 118759605059732)) (node (lf 4765294659) (lf 14362001480) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 5534653800828964536328) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391845) (lf 104458302767136) (lf 3391845) (lf 3391845))) (node (node (lf 125906229502117) (lf 15033172008) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053954476615417994) (lf 1008923970718351446) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1974511) (lf 8191102041038283653128) (lf 1974511) (lf 1974511)) (node (lf 837764098019508268) (lf 999900278654812216) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 106507) (lf 1008922873824018516) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 9150611980239078457396) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 1130534357749841932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 828739301948194828) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 1080949679992406044) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1035930175722291258) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 134705073913950) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309887) (lf 972859988790263830) (lf 3309887) (lf 3309887))) (node (node (lf 6862900449933387776138) (lf 1026919677798285352) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926090784102505085681668) (lf 1117024657037197384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16644964582) (lf 7010429355525432049672) (lf 16644964582) (lf 16644964582)) (node (lf 3391859) (lf 972870989006962730) (lf 3391859) (lf 3391859))) (node (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 1053968763756265562) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 7969876220142187741192) (lf 2023635) (lf 2023635)) (lf 1116991672695062580))))))
set_option maxRecDepth 524288 in
private def p37034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444e0198242a22316141b184d3079d429604490a4a21f018c10e510d81da03cc85e8cbca21701cc884c0050259441e079821ca20b198434c812ca207018c0965101a1fa02e210ec21d017143fe3c38698a1fb1a6487dc7870d11087610e868aa1f300241d250f78b0a32b287ac081010632f2879c7950d29430603190c0a1e302e4851d0a30cd943be2448134a1db09fc03682e5041143ae3bb86a6a1d306240d950e7a1b61aba000c0011a05438e03490dd809201ea332c0e519c90876332869b0259000600082590439433610482cf025932560a38c948cbb1e5435c40018cba0314000465d98fe339406e827500fe191c8718d29219a000406581af0356069c6ad8cb1199e06840c680f300c6426c32090af0172099468c8209059e04b434b865d0d4605c4111896680030874672827518fe09143218357059e00040c4818d2196333a000c0dd00fe06cc35786b10cb2197434a867b012e00040028043007a04b464a8c5b028e32c2866c645043a438c1308d2918fe339406e827500fe43740148033038642f468c8ccf00ca09940c690d918fe08746728033217a333c0c690e31a52191413081c31a320994032803701ba01fc32080d3035e06ac1f08d5b1962355484d80f309a64332872c7970d45438e10e82511a05438633d865d21bf1ac40d950dd8516087286dc7950e154346205806701721a1434486590cc21c8c387843509da0e8a866c173017234d63518a218f2e1a1a10eca21216234a46728d35017e06bc0d581a71ab632c4667909b213e039403180830c86190485780b9043a087c59950bf8d5e06d2857c0f300c642fa69acce5219a34d2845d0af0d1934d68588d2906b2431c84582f11a3209940df8065059e339469a90d101b206cc07586af18b6196410986b903f943468588d2914421eb41ac90c721160bc468c826500ca3394861808321a209d486c47ad8c8e190c3208087011206843e082210f59436606b840721af06cc86ac0b921a7428c35750d1a116339432380dd01c231fc62d80870092429405390cf828e067a845d0c7059e33946588063211604b434a86590d5e433407281b2a19b06248658ccf213e06340748c7ea197190c864c0890305427e84f818d010e31fa863c643218b09d41ab50c38c0e17ec035806d05fe4252860c0f3017242fe34286870d12196432e86610d5e1a8c34c81b502e613b409750bd834e421a85dc69b0eee1af285cc12d00e642de34a87950cd942d63588d598f2e1a42510ca2112e6356432186070bf617cc13a8357216a0c5469a82c70592015c0f481c31a320bfc109814718b542d60f38d02a1671e6c3be4a218c0a17ec0d781ab1ab632c46a784a109122882858c6430c8242a604590a8a11703b4079908aa06b023481a50af83fa42b633386be8edf1e643b750ab8d7e02e4333868ca14b190c85250a984f608fa0f3c1e7004207ba853c089214941e60df81fc9ab3356484a9078a14b03f40c350a38f2a1a12850c0e50171427e0c4818b031a325463f909d80a2029a84dc4171a9d425632180cb019a0d5a83ccd59213241e462d8973212a0d6469a5079a0f201ea84cc643212f02fc0608356a12b084c6818d19212301b413f908f838608226accd5918b601a48484d59a11e356431e85751a6a25cc1098d191a06424e036827f0386082a847d08f1465424683c9020a11f1fb43288a310ae60d4c4b9908f18b60c6c69a8213061a34644fc8d0303b6082a847d079052201ea83cc6450c0617cc026804f0ab135666ac85fb0be641e2846c023006e07926accd591465422e8438ccea11303ac14950878c8641b604481869ab3282c511864314061fc46ac86470c0a17cc25784b51442287423c906f022a0614483816d199d1e4683686ec839b07340e7860e8cd719ac3c85085827e0bfa841c78b21031e6436b507d8c2e41f283fc6210742122a83ec29f059141ee315861120f30c7431f5077a06e00e283ac11b20e51b863cd86e0a0e718441508325059141c608e819ea0df185422684bf09ca047423c506d8f361b52835c6150542048c16450698882117a3c0c7810bdd1cce3c68732a0cf138426685248ea3135c19786f58ea21d6c37a50658e5e1d263cd8748a0c717bc3a6878d0f014186245905f8e5e1cee3cd873aa0bb190c19e833f055a08f236cc78d0db1416e193835aa0b30a4414480d6a0af139c04e81a0a0ab180c2fa900ea0a709ec11d505184f208f2827c4e30b5a0e2c1fd504d894e412e21f845ca093007c01a8394a08f071c0e28340a08b0cf41a090438116071413d823c8683190c1a05041817e030c28146f98f2a1be281fc711207b1ddc34d503b85420b1a81cc0c9019e00e281bc1c70392183a81ac41d07c140ce21080d6a06303ec22b502f89be1002816c409087140ae26f8404a053190c59b50278b62193a812c6410c862cca811c069204303ac03d501f80d201ea80ec43520371c2c80cc7950e45405e08981d70071405613b85d6893f127c2ff84988a0331542698c5889fb140406984fc8bef114c22a860d0bee0b1c809c1e303b600e2808c6050bee403e273864ea01b09f411f500b839608ea3afc7990ebd402626f864ea00f18342ff81a5034e0bf2802c3c509b5400e0828180a003113c22880389fff13b47fec44709a92a7625684af15392e5e215842f172d) (ReplayFast.packedGroup 6 0x81405c855b0836426c13b85d8a38b471466751b1838a46c28e2c32b1a511c263c387088e2b1c0438a51c3810e19043218253047d47062ef85d4a107420c8bc5133a26602e28dfc05304ae46f60e281e4a3771a1c05c4d35865602e469a8170a03302e421d90190d091a4601f806101c2062c03a8691021946e60708cd4a36f03c40778cbb214a327a8dac08b030546ce0c4818d09de31c28d8c6410c86022c1288240a35f45340d951a980c2335463680e1036600f48d486b4a1db070c87651ad80ae070c0f251ab865605c28d3c06101b6469a644c03d007e32242778c5ea35301d43bb8672a34f025c03a91a5a22a19f28d1c0f3025946861958226a33f194c5b6519d888e13b426b519b80da463a8cbc083044d1b5e3cc86d6a31b421c07b81a29aaf02243238643003e015c0298d56a30b09c412141838c82190c0c1513782f21bb4037831b204b429430385fb02b6458c17e46ef8f321bba642c06101c206cc0968c23a1fe1aca363c7770d8d1bb63768c8518464086034804b2041238632388e0984705e416791850bf619043028c3b18460d541ac8353197e430c65a8213197232ec0e182f10416325c2ad856b198e333c20c9025199a12842448bf4a04b0184812848102661a6c3bb871107660e9a812c0e100c213f42838509083a06ec66486b307660d8c3c3870f0749332e24084fd1999308e0bc86070bf6308c18d82fc98471bb48c88c848d071cb4380868291c3149427e48df829a30ea376c6470212067c65c864109de19a68af896689df021c0748259226d07be334872c8307072c13c824282f3191c6658179033e19043768967180a32141a1835b0be618141908a8702162f6423c84c9097e304c27e919709da33320bcd1850dda4094665919b231a429447084ef02f2327c8c78c9c82f342942778183017e034404486470c82190c0fd8c2302f206140d18c9d06860d6c029825905260c840f74179817e429464080890c82007c0bc8c9d12ce06446308259014d060e85284ef06860d6c64e8321030513be1a1835b11c20b6427790870066237c5f3c2730411237e190818319cd13be16c808911c2191c320864301a213bc0d18967030a00cc1048c8b032231b2277c1a9017e034416c90a50112238432184ef030a00cc00f8209014e096467344ef85b2190446f88e306860d6c0c4919d19162f9c68b80ef02b2310c07081b309de1acc87f812ea33b0b6414d834306b60c1447085f30c0e19048c782cb150e0adc10a86db0d871dec361519b8dda23848c68cb5214a326416c8cd5231e334a8ccd1731859428e05c90a300e9355e0d1818499971bb43218ccb0112429407b8185210e06a46ab51978c822fd2277c641068a301427684ef232b43540dc4d5786860d6c32385fb0c82181408e832702ae126c28f8c0517b230b45fa8c13095213b46ab4be78c8e147c2fd86050936190464f8cd51a2e3454242850f17cd332e3768343232630ec47091851996084c8ca4ccb997e055c66548e18c8223828caccb9231e32ea665cccb196a191c32085250a2e304a8c9c15306b546460a4835a8cd719ac39b518f84e6423a376c6ed204946363208aee8ddb19043768aee8307022432181870306191c019801f01ee079412c81a28e971e643a546ed85364614320918d185a0c2c8c78a87065e1bb43cd86d5056d463e19085f30c0e463a8c6c64111ca30148c285f30c0e17ec321918d060a0c1c31f8a87098a13341648bf509fa304c089811b09da0614666518f9a5632fc8b182c8a31b190c1938d2b197e462e0d390c4a3131a3405c51879982429465251858c8227ba651cca3214a32fa398c7990e61460e14c82b8a3030a64197517f848634728bec0650c82190c83c81fd224232f28bdc651185545e614c82b6a2eb0224320864322e945de0d38356a2eb090411f803301a2421a8b9c653182542960d290a4a2df0224321916ea2e30224321803d007e31cc647916f81ee06540c246918d221e5c337516d997a1614664516b8a0230ea886c0f3229143be0318d271a4244348775169882e34428b3c64303560b9c1ab516581ce44ba8b1c0f7217907be2b981eea2c315ac2ec509d817e031484e515fa2be458462f818b18c945860c8818d1909457e6438cb5031e319a8adc64322b5457616281e4a2b70c6c1ab5159864207928abc0b914421b128aac1bf0aba08128a9c06520f2080c2ae8d20a2a302e487d9078a29f1e1c35d514d8d6644563c3867080fb190c320807d0102020c65d8d05034e44528a2d14500c604bc24081bb0a1213f468b84891a21452e2c28d12a293018c05c90fd0269451607680f32289451e3cd86eca28b42f465d514381a60d5a36bc6d7056d4506689855d1a9144fe3cb867aa27b32ec2ae8cc6a277151c859c5ef21661d7289cc5b5180944de02980a6a26b1e5c36250fba1f61aea899c6850f2a19e2898c055015544be0438049014d44b63218b2ea23f191c867511d882a10646a44667a25a447c35f86590cce3154389911ca25b344c1b19128a1f31c54334c0b90cd21a3a32cc6b90d7e1964333866d0e2643e2330c66122571a2405c50f9a1f201da894c0b9074a1a24893c7870e1d449603280671a21448e32c8685017144860de8242a23f06fc0ff511d86c60e9288dc363223312241d451178aba0e9288ad08704f6)) (q (ReplayFast.packedGroup 6 0x67c0d081b300a21acc35a91c30f0e1ddc68e86710d321a2c3948265025e02e424084fd0a1240b403a839f1a7140b605f80d1018a01046788d3704b202ac14983e307e2176c8168d3aa2370b648bf911b236e00f48dccc7309de33c28dbc1f3198203cc04080e101a60314030864100ea19b43ca865700320d741f08d3b06c634e28bfc0d1018a190432181bd037e45fa88dc3b31a711a9635286a30f0e1e5c34c86b1025e06d4885c4810a1213f2874c1570a49323e01e8c8e9a1b156c2ec4c8f831a025a643cd292362340a44ac0e101a6034403086410cea01cc132826d000e08048e1855b0bb234a20f9c0d301a203143208643035207cc8858c8f112a345c66a8d0d1a0a45d41218245006600dc0c283e10312344c04291cf237206cc64286b5236e1ddc645867f22de025c6364895a21606a485291b523b222542068c86912b191c2fd86050106335c6908489094214842898894990f476488581a9214a321c8da8cd70c8e17ec302852109423484289848917d5321e0718c8f2216069c0308c87000a45c409682672201321e07191d9191e442c0d380d301a2032c06280610c82190c6438185006600d407683e1025a1a6c3bb868b0e2202e4133820b1a76156c88d8d38990f47648858167226e06a40d390a500c2191c2fd86430c0a47340718c870172099c1118cdb0a42128469c8b178a26122458b4c87991e442c03086850d121e543c386af0d3204b407790e918ce45bc64351cd8312059c89b81a700c2191c04780db0346478c122821f01721a143ca86af239a0d6c0e18d5722b9478e06d91d9191e442c0d38061012e19f433d87870f2e1a643438133017212248efc2671a7147668da8c8f221606a40d380611a7e338c69380e10106099c8ec80b90d0a1a243ca87870d5e1a6487451d98352102c6a64c8f991e06a416781f31a2e46d46938167226e034c06880cb018a1904104803707860f846ad85851aa5323e0f980d301a203143208643191e46e466a91cf1a1a34148ba8243048a00cc01b818507c20624689808521be1e5c33d8097238631b2686c1f322d2442c0d38d0b2372059c89b80d301a20184320808304ce02e434487870e1e343468985851a3217642ad911b1a21473e01e803f18da45bc6454d0d83e645a488580d3018a018432083e11a220d741b2848907460ebc6864c8f881a46d488581a7239e1c3c38887870eee1a2434d91d91a3a323c13483c31a8147668e7870f0f0e1a248da806123be335c07091d9010a0f0c05c91e184de34a28efd1cf0e1e1e1c34480610106099c8edc0e30171473e8e791d9a36a0b3c0d380d301a2032c06280610c82190c1048033006e06141f0818919c234ec69180e10106099c86b51cfa36a0b3c8858167226e03440658061239e1614107855b22363482847c0d10196423a8e7c2cf221603440658061041e156c88d83c31a9d442e0f98167226e06a40d390a500c2327c64c8ca5195e46d407091d71942020c13380b90d121e1c387910b059e473c6568585078632c28e7c0d301a2032c06280610c820f84655803706ba0d941088ca70ab645861d783a4a243156c10551198a2610ea885d0a5035232bc8eb81a7194a07cc64f91b51942099c64c80e100c2020c8ed43c381a60344320916083e7059c89b81a9034e429406880c500c2181c2fd864303e20c0c0f991191932329465780e104d6475c8ec91cf017231843428687007a1e543cb86790cb632748d88ca1037e0f0c0c28189012e088454c50b981a20314320864320f207f48908cd68ceb018433a87570d7e07f40098007217119d603086750d3a442a8eec41b2135080e87d8202a397177c67251c7831206d288cc0e303e642940d386070bf607c418181a901a6034406280610c82190c88c826b2396474c8ee8ceb1a02470c1218c6b037a01fc8e3834aa3bb06a432391b11a4e14842898ae0a3b702e41a5868b23ab1ddc37e51d399ae46c466951cb84d607cc0b391370352034c068806123961ddc37e834aa1d30314030864321d144660f98167226e06a40d380d301a20314030864319b633c407091b11a3a472c3bb869b0d6a43a609681b301da474a0f9c167226e06a40d380d301a20314030864103e60b648ea8cdb1a7e07dc0fd80e119e246c468e808321d217546a0841b0b0a02e469d868907c21e1c69c835d0e1e4462874c5df1a82106c869c513190302e486981ba83e742948e78c61007a06a465791d7034e32941358c9901c2018406891d901721a1c3cb865b0d0a1e54357866d0cf2059c89b80c50c8601cc0f983c321d206121e1d0a51932034c0628641006a03b407b83e10032320465683c3032202628e7d0a5035232bc8eb81a7194a09ac64c80e100c203448ec80b90d0a1e543578c9d239e13ba8ecc08300fe32848e18c60a3af105c65551d5834e034406280610c82190c16c917119b60384039866d0cde1e543cb86850d2a19ec64780b504ca34748ba91c3048609146398033012e474e0c48184991f069c0d48d3f00c2474c64780ef025e122469c51d3834e336c07081a91a7e01848b78c7300fe474620680b8a39f062485281b3193147360d98cd2a39709940df80830c821a2c35e80b9040a156c2dd85d92136356a8c5c6432315288600c80b91442196a8e4c5df0ba1471e32086fb0dfe1e1c3ab86bb0d1a) (q (ReplayFast.packedGroup 6 0xf0c8f080b90d0e1e5c351832b23f205c28fdc1b319ad47d666b818b1919225644a81f300fa46d487a840b00c20f0c8f080b90d0e1e5c35191f5065605dc8fcc015076647e28fac18900fa46d466b91cf831a473a44ac18903e601f48da90f5081601841e191e101721a2c3bb86fd0d0e1e5c362816d23ea47ec9018007191233ac6358895044d480e0f9807d236a43d4205806107864784900c0b90d0a1e5433683b300e947fe1f18434a3fb018409751fb831a334a8fac07d236a478406880cb038647d410451f983e601f48da90f5081601841e191e101721a2c3bb86fd0d121e1c38780d101960e948fbc55b041e47d61678346a3e7008410551f18c0a13ac2fd84a10c862c8c58e84d3091232b28f7c07d236a07cc8f6d13723d745b466751e98b0a0f3a8f0c26723c1479e34487870e1e0d7401b8061075e44841d251e584ce335a8f1c3e11a4540662899018a3b3451467151d7a22a1c9a8e8c061091204bc81f83a6a3731614599516984ce0cac00a801702ee0f1c11651618912452288ed11d1a9e10446aa509b9a7e06b465243c3878601f6857807c9a8f0ecc21d439f86562c7a03ec07d03560e7c340c68104da09bc68546819a3209ac6a0439f81c601f40d5839f01a2031432086430d0234646728d411ab6351c681cd29048607146814d4783e6333c0408061213602e434387970d8a1a8c06980bf018a190419581bf044e091484f817102ea00542698d5507ba0f846a783e306ca351c1d790d08d03038c03e81ab073e07cc3408d171a7e33348b48d270656458420c8d4ca2c345a469381bf03e6333404080d3018a018432080b90d0e1a243cb87870d8a1c3c11685851aa60f846a6835d06ca15748b08d44a2d303440628cb98c82190c647c243038a3402340c41b01c607cc06980c500c219043409137191e43d48b680b907c21a2489e8cc706ba0d943c38cc30e1e4582647c1f3153346c465c46818d02474c20d80e300c2020405c86890f0e1c3c3408a990d161ddc3aa86850f2a19e406880c50c82190c88b84d31a4608fc8e18245191e31e288bc51309e52a6606980d1018a0184320864307c200dc1ae83650486347c6828a991a411a060718680953315748b04681818a034c320807d0356106c030808101721a2c3bb86fd0d020f841ae86890f0e1c3c54c8cd519be0ecc88b4a99873e01f432385210c82031406981ab0836018404080b90d161ddc37e868107ba0f8c34287950e46190c54c832b2173144c5934a999a72144c1d984348d0319048588a991a7501f603e80c50c82190c06886811942090c0e28c9ca15742ac0ff468180fa1a048578cb08d0301f464f8265073e32bc8eb81f3192e19043408cad1533134c2c28c048d0307cc64b808101a60314030864107c232ac1ae83650aba329c1d783a50e1e1e1c34480b901c232621cfc07d03e6181c2fd8643035e06b41818ca5192e327c1cf8c9d23623284195868103f62a62340c07d035a42bc0f98c97035e329464e91b119420cac3218681165d1bee30185fb0c82190c2b88b2c8d03180c2fd8570873f01f40d68c9f0d0206bc652826b01a603440308641073e07fc2ad85d919621574655468181a203143208643037a06fc1218ca0873f06b403e81f3192e327c0d78ca504d61afc3ab86bb0f0e1bec340839f194242c61958348873f07cc0d68c970102326407080d1018a1904321823f238609146478c6080fb181c2fd812b00fa0e7c8588343060607cc65a82d90c86474c1958a98a16301f466d80d100fa0e7c0698641237242e4132826d19ae3394858828d0ba942e60f98cb521720b4c8b451b9842645a61ac8cd8a28b06bc66d477f8f321dfc2f750b980c242e435f87570d3a468a88dc1bf0656091411345b78f0e1a648d1439f99aa01f603080e1073e06bc2db8d1722d242bc68c807d1a0a46c4673407d80fa09a405c86850d121e543c386af0d324512857c0d301a2427632091c0912b091484e45b78b6e0b4c0d783591a6622546774c718a2606ea44ac1f3197e02040708061236246cc68d90af04ca47422dbc0e103e616dc65c91b1197a099433a821306b232fa2dbc06101e6468c64286950d3606240c687950eee19b435e835901c216dc6358c712362084c63782650ce916de2778895042633ba1cfc1f3073e16dc66080f3190a062456ac18d237116de1cf911b01c2034406280610c82190c13585b7047e2b5407991a3190a1a640c4818d0f0e1bec1a3832b239f31bc2778cea95ab07cc32080d1018a190c11f90f5017e018465e8293037e177c667840f017244f4344914f040916de88d839f0256181c2fd830303e6034c06886030c8216dc14685d5199e44f42b88ae88b6f038413580d301a20184320808101e6468c642869b0d321ddc3c3868b0df60a3405c83470baa0cac0b68c8715a616dc56a511b873e04ac0f981b101a2018465d8d0b2346446c34c8c6d0f0e1bec8e18d05239b099c8bfc32b068d0e7e09581f303620e7c685911b18da45fc0c484ef19cd46de06980d10c8217642bb85d4a2ff446c63681f3197603840688061205a0cac8e18d04a23707cc65d808101c2034406280610c82190c0c681b3205a1ad419587771a0a19fc11f8245007a025a816c0f301021a940b8439f825607cc0d880e101a2018432382d919820204079911b0312) (ReplayFast.packedGroup 6 0x22540c1822682df134c32083c302de023420f802b07c131e6035802500fa191c322864102de099c63c808d083e0f741f0912181ae445e1b280e9080931e6269808100c21904071840d01721a1434487950f0e1c8c3878c79194f17542ec85db0ab6352420680e300c20ecc21d84ed074d31e604084d301c6018420680b90d121e1c38786870f2e1b1435186850f2a19b403580c9018635241d98895044e060c0b8892d800a01d244ac061037a005c0df83a52242344a0c1c1890c8e19141228183014e02b402a83fa8307191c3228643080231e404a8b0c82df134c1e191df112a3482012c16d02de060c0128ca7050624b469f4ca7995e01f4321892d1a7e0d5c1678c8519c51a9601580d6804b00940408641222e023420f83dd07c20f8c1ae86a504c60a0c6538d388d4b19143209117011a107c1ee864707c20d94202802b00fa1a928e8cd211942105c1d991d0a22f0094269818302de05b403e8643222234ec1418357059e3214670402589a61904321832b222e00a4012802b019a033c12191e2830705b403e864300d6060c4968d3f0506459c1ab82f11a2e4546699821300fa0a0c3218357059e018432080e322a2481c6a95151810210249048d2704ca4542904c3bf02ce191c32291c318fa10040d083e711ed24b632086430656349c045827d191d060e0359117125a34e4141807d09a6020432081832116481e046841f23f7035c14885d4a1171034845418380d6445c269816d030524b60b684d300d6445c20b818301021904845808d083e0f741f083e306ba24b413190d0925b1914320808109a6105c845808d083e0f7432383e106ca10141ae83e300d601f406b809d02da0ecc86882231259422e03e80610c8634ec141916701c60d5c69782cf05e2344c13288ff837e084c84580b8830701ac03e86470c8a19040c1808d083e0f748ef83e11a3a0d9414186a50809060e0b386470c8a19043218d231a76022c13d8183047e459c6898d2f0426470c14681a1080223fc29088fb085a23da88bc4d30656445c6908d4923bf190c045864104fa090c01b841f07c1445e195889589a601f432386450c820f0c046841f07ba0f841f1835d06ca101444a90d18102329e07183b321a1225613186a581d2035a1e1c6410c86348c045827d03e7090c0e28cfa82d318142fd84a1240d01f607181f302d201f466341b1865605da03ec6a500f905d6004807480fb01f48da8175078605a48a2800104d234820bac07d02d22b5444a81f3236a43d403080b90d0e1e5c35181750356329c0b980f3195505d634387970d4643d40d891df02ea445c1958d38a22f1a2c3bb875519ae445c69351dfa3be34e48f7c64323cf0cac59151dfa32247d28ecc68f017146ae19586410c8646e2888ccaf09a632b244ac8950d4b329c0d681af02d207cc03e91b521ea018466f8cab222203cc3525145a3be46d469051119956348469c80f3235543062078d4ea05b47849054ca782d2062466f818d18ee13bc67c489582d207cc03e91b521ea01846908ad5112a06c41e1800104d202e434287950d5e329c81681b319c540b6653807d236a05a469081f3112a06c41e1800104d22b540b481f300fa46d487a8cdf218232aa653c1691a9a07cc03e91b521ea05a456a80611a4222540d883c3000209a405c86890f0e1a640b5816d0c8e190c65591fd09da1484593489580fa05a456a91b511292bee03080b90d161ddc37e834895ab10346a648959a4206ac69c826703e643d403080b90d161ddc37e8d3904ce42c20b4c1f300fa46d487a80610786102c0b48ccf197a47bc13480b882d305a4321889507662bea44ac169222222540308ad5194e06bc8a2902d1949329e888840b078607cc03e91b521ea01840d88001194e02e413491e701e63282653cad523b203cc6534ad5a222102c1e1816b15aa06bc8f391fa82d305a4888889508160f0c0f9807d236a43d4030920f242202e490685fb0c0a12840d8920900014846888889503e601f48da90f50d0a1a1c3ca87970d5e1a8c0b980f3194a32640d78caf0a2606d2907c1692222225420583c303e601f48da90f500c205bc8ec80b923ce48360d7920b9a3a09a46a051e780fa46d40f980d3018a018432081b1000209a46508d270912134c8fe8d230d360f843bb835d06ca1c441d183af1a3d476634487870d321a143ca86af222222540d991d8994f4444205807d01a6034406580c50c8232bc2698cad07c2479c1b28ca6a223225420583c303e601f48da90f500c204ac0d5909b1a3a350413480b90d0e1e5c38c920b222234ea905c1f300fa46d487a840b00c222541e18d411a3a09a405c80d301a2032c06286411a6f0f848f383651a6d05a60b6816915aa06bc1e18ad5000206ac03e91b50bf6181425091fb241309a4903cca11a4e48162448be2a3f72b540d5807d0312225420581f3236a43d403080b90d121e1c34c91d9031a47ec8fe8489240731f42778d00a3f731842778c9ca3b301848ec8c9923f312240974ad58312225456a8cda912b102c1e181f300fa46d487a806123c202e444a91ee89ef190c591832b1942349c24484f6a3df102c1e1807d03e6034c06880cb018a19048f783e123ce0d94661489583e601f48da90f5081601841e191e101721a143ca86af112a47ec44a81f300fa46d487a840b00c2)))) (q (q (ReplayFast.packedGroup 6 0xecc1d1910b0869347e01291c31a3e40748ef840b218140762058d209a3f1074046864107c200dc321918500fa10742818509011a19041f0836506ba0f741f18d211a3e459c1d7901ca387470c20791c304de020403080b90d121a2c3c387770e1e1bf48fb91b51a460d2c690516780fa01848b3434b84e601b413791310ab60d2a8fbd1c304de05ac8f851678a0e12048b351dd81721a243c3870f23b905ae04586410c8609c48d888ff047e090c12281bd19f2020403080b90d0e1e5c32d86850f2a19e4040806119f631ac1b1803d02d6025a8f8c26f0102018405c86890f0e1c3c6918d051a4247762ae9130a38700948908c86a2cf0ecc1d15121884243be32090d184ee47020dcc0f302df0b648a44025804a05bc6a681b901c60d2469f8ca79ab609a420c808100fa018432180b90d121e1c34c8ca71a2e09fc1ab82cf05e242c68d18cae994f09a420c86608693038c040832b194e356c6a6841904d2018405c86850f2a19b434487870e1e42c434587770dfa0d2285cd1f723c542c66ad8d4d0832018468b855d191f05d41d241b982de06e46478d26994f0ecc6a64c8f811a09c465c41b981c606e257dc55d165923fe13891c2837300940b78d5b1aa61054040807d00c2190c0dc8d3f0782349c13488ff1a2e09fc1ab82cf05e2441c88848ff804a05bc6ad83c11a4e09a4330c08100fa0184321827506ae0b3c1ac88ff1a650f063208643011609ec64741b9804a05bc6ad81b9236a46ac69341b9804a05bc6ad84150102018413780b90d0e1e5c3628d170372349c2c2832b037e08b20dcc16f004a356c20a808100c209bc05c808b0d0e1e5c32d86850f2a19e40b7808100c219043218271238608fc1218c7d048a06f401e8d03012e0f040b5c16b003105be071802523ba0204330816f15f6209c134806101721a243c3870f0d0a1e5439181b90c82191c3218b33194e350604680610c820ecc67385b51a81339e1d9808d00c2190467341b9810209a40b6806101721a143ca86af0372018405c86850f2a1c8c34487870e1e023432083b30bba350621d843709da0f8c1d1835d07bd2bee040832b01c62bea673d1e3074e0d7427691ff07bd2bee8ee826715f5329e66f8521217106e60dc851319bd2cbe0d98cd4912b0b3c1ab41b98372337a352c6a507c1198603e85fb0c86181444a8661236a348468e827f06ae0b3c1788ca10942335c0798489190a05b458e46618cc209c43308025112a209c0b7808d0c82190c0718243038a2cbc1368ce6965f19040468643048600dc1ef83e3038a08fc12291dd0102018405c86850f2a19e4858482780023502330c895004a477404080611a52341468e826d104e038c3308b2e904f00946948d0504da34840b7808d0c8203544134b2f8d761a64136807d0c860d5c167915321de084c65091671a35225644a827102de0234320889501aa0f841ae83dd07c6098c8688d20912b0094071868d11290d268da91e106911a368da91dd010201848f080b90d1a1d5c3bc868b0eee1bf46948b2f0ab601b41a5c20f059e0d2a44ac02506861a04320816f011a477404080610c8602e434287950cf22254653823f0486091401b81c507be0f8c858d1c318d6340e01e809a994f00948ee808106861a0403080b90d1a1d5c3bc8d211a0a1574597c5dd0b81225604686410c86340a0f9cd550c0617ec32181f282df009426991dd01020184071816f04c602e434587770dfa09c46918ca704ea34ea0f9c57122822cba0b7c4d301c600946aa91dd010201f4030864303e6348c13480b90d121a2c3c387770d321aec37e816f203634ec1ab82cf1129406e19586470c86148485c8ce082df09a403e86431a2605bc69d8357059e406a0f9c6410c86022c0f9501b80c241e46a2c21306b234ba653c4d31aaa05be13490b0804b19040b78025011a107c1ee83e11a9a0f8c1ae83651a8a0ebc13b840b01c619042ea85d90bb6156c21b901b23c5009613b816f004a448469386410bb2156c0b78d5300fa190c8f88d3f06ae329c6a69131881201841b19130a3e319042ec855b0812038c040806104ce02e434386890f2e1e1c35186c50e1e45a46a691e380c244c61d983a4a24319042ea807d0c86022c11f824300520a3e14780d6804b05bc6a980c91a9a009469f8cb91a4e190c03e8357076605bc6a98363081201843208ca7074a422e2ad91c8994f0b3c6a9840901c60204030870f0e221e1c3bb86890d3602e41328d17112b0bc48d19110804b05bc6a683b306c6030c064840901c6009404080610c8232e4693826701721a1434386890f2a1e5c3c387230d8a1c3c1d2855b0ba2176c21b83e3078a0f941f3822b1a8a31f41229130904f0f741f083e306ba43420b7c27702dd060e391843682df01f432386450c8222540b7808d030505be32088950baa00940b784d300fa191c3218d3b18f214846708513104d31e682c835921852256012816f112a134c040841f1a92422c8f8489589a601f432088950baa31e404683e10056416263cc6410c86348c045828d047d225632086430192107c0f98d2282df01f432386450c8205bc046841f03070f741f0802b224105be0b7826718f2134c012808100c2190488880f301c6103405c86850d0e1a243ca87970f0e1c8c35186c50e1e05c4653840d0192033c0618d490766) (ReplayFast.packedGroup 6 0xecc64443cd82ea009404080610842107434080b90d0a1a1c34487950f2e1e1c39187190e1e0f346888d131a320d8c89c901c879b020403080b90d0e1e5c38c86c50d0a1e5433c841d01aa032401286410c8624b41d990d11a92350c1e683c90b0a002488d492d8102018405c86870f2e1c6436286a308421074012892d1a92350c67c83c8925b020403080b90d0e1e5c35186850f2a19b401283c30102018405c86890f0e1c3c64391f10aba46c48988cfa87870cac496817682eb05d41e18d38a41747a41e48d1d07ce23fc63943c382ea0f0a8eec52117f545a628884f2878700943218b2306560f0a88dcd2111fe08fc63b82450135350e13580c3019202041f183e507ce350c63b88ff00aa348488d80aa99f302048b483c39a4246c467c4175804a180c2fd83c321de15c40ba8d0b193a209a0bac3c321de1a04205808100c205d405c5139a3d20f9c1cfcd0511fe31b20bac40b076643bc34487870e1e1a1c3cb87190d0a1e54391866d004a19041cf8175011a0f741f083e306ba10dc89c91e282eb0ecc2058025010205d48f191410aba0f3c68b8cd50b6a44621cfc6470a4200943218d5b19ca321c289839e99130e8c1d3835d06c6199c8a08d548787009430185fb0786342c6448827197315c464ec55d1801322606a840b004a02040308641083e34ec1b18b91211644c25c8c70d0e1e1e5c3c387190d120f2405c83e704ca13de63988ff1a390f0e1d9840b010201841e1868101721a1434387950f2e19b43518b91090213dc067802502ce01f403086470c0e17ec8ee814505f6052403a819f191113de040806101721a2c3bb875501aa032401284f7197246c42448c9c97231a243c3870f0d0a1e5433683b3081605ae030816a8787107c20580250102018432386450a42482c05c826704d60f0c68b8d0519aa23fc289840118da0f9c5c8520b883e035420586410d0e1a243cb87870d461c3c8a9908b23c5482606786070bf647740a2815105f5477606a80c901021904321803301da03d4121817702e60cac8fa5153804a020400a836302ee0cac1e1402581c60092886cd21195609a488650fd80fa17ec3218605050234e41ab82f11a8f130c24e4d458a06141c32386070bf6190c13a83570a4a0d6424982fe965f02e487e812e912b02e434286890f2a1e1c336870f02d701d400483a2804b009403e816b0a0622542834b0185e20d5a44ac6470d2b130c29246678c8208ae04683e082d701f406a8643045600943338d3906ae0b3c2108827080e0204030816b236a0bc433dcd210cf632aa0b5c0250cce08ac69c864301aa01f41ac8d2d06ae0b3c2108827083a101c04080611a2209b4109816b017243ec8a9467b84d2441a333c22b004a1084413867b04d2107420380d5010201f403086430cce1a5469d835705e20b3c8838cac8d2b101c040822b004a1084413867b04d2018405c86890f0e1c3c34287950e460ecc1b183a3090213f428485dd0875199e11580250842209c33d826907661074203808100c201bc34a88951a26450469d8d450ccd225601284210456209c32086430b0a2c0234ac22b004a1084413867b04d2107420380d5010201f4030864302da02e434286890f2a1e1c357870f0d762cbc0df855d2262081444a8d3a8cf7009420e840701860354064822b00fa0184321867b236a348c68e836306ae0b3c1788cd7194203cc642812d031206348fa86950d3631bc02887950eee02a4391871107c6407233dc22b004a1084413841d080e020403086030bf615c433d8d472416482447f8d0504da4772905c6470c8a023c1f384010c862c3233dc22b004a108441384070186035406780c9010201f4030816d241619ec90488ff1a0a09b486c8cd6a41308ac0128421104e10742038c6f241231b2905c22b004a1084413841d080e348c689920984da05aa33dc03d06c60f9c04c867d0cf61e1c3cb870f0e4a4072903c2d923ff161454a422b81c608aa68fc06d04e6035a115c22b1a3e47fc012841d218343bc86051ff8816347e012807d045610742818509011a19041f0836506ba0f741f18d1f04ce020403080b90d0a1a243ca87870e461c3c80e8d4323ef0ee421a51c3811a19041f0836500560f74322827301ae03a4815422b8456102c6a484090455442e8a681ba8457347c115910b23563522885c22b2215459e139909ca21700946a78277221506e604081b8a217434484e8d4ea1a310846a7422b9a3e099c040806101721a243c3870f0d0e1e5c36286850f2a1c8c195802500fa08ac86885070a06120428483b307460e9c00b822d0b6a10ea868cd1f04ce434419583b301aa01b4040806101721a2c3bb86fd0d121e1c38786850f2a19b485c817580c205d2868c22b0b66347c19586030bf615c48d58d47a28244b2115cd1f04ce020403080b90d0a1e54391802500fa190486882730456355421085d50a06176c2848d46845701b468f82670102018405c86890f0e1c3c34387970d8a1a8c34287950e460cac012807d0c82190c8b483b3226240741d1855b07c60f141f3848123e620b41158507048a030c21080ab18fd434601286412216355421090d0a217347c133808100c202e434487870e1e1a1c3cb86c50d461a143ca8723065600948b4807d00c20ecc80e83a3078a12041168507037e108468c501d80c2)) (q (ReplayFast.packedGroup 6 0x38c01241b1a29634620bad2091a49009603e8175004a04d6203840b08122b5428191c31a91009609a817504e646d4040807d0c8606c41a18357059e0bc41a480250b6e000433d85070902443233dc08100c2349c5ef8269220116de03e8d4d0a0e43f42814025869206c40ba807d04e6190c1ab82f1059e0d0c09a91b5004a191c32084eb0b6e148441385d519be31e41e0c513114d0d2601283b316c906c609a817503620d248b38d39236a009403e86410c8635342818d4f238634841958b21069716146a44349810201840ba81b1228a02e433d8d38836304d40ba91b5004a020403e806107660f04346902d01721a1c3cb8719036234744138d3f1a2a140c8e18d3a83631a243c3870f0d0e1e5c3518175236a0094040807d00c20d2428385030902470c1d1834b002a06c21a4c3491a4d1a368b38174878304d40ba8273236a01b4012808100c219041e0902d01721a1c3cb87190cf634744138d151a76023469b467b8d161ddc3aa8175236a00943218b2309e60cac2898cd6878305d4139909d026b05d413991b5010201f4030864307820d5c16782f1026a1a3433d800097bf018485845b7810201842db826901721a1434487950f0e1abc34c91a317bd16de0308cfb194216dc359468d80c210846a68cab19be144c8d183c3984606ea09ac3c102ea01f4139864306ae0bc416791b5004a020403083b30d1a00041e18ca7083a336413480b90d0a1a1c34487950f2e1e1c35787190e1e1a6409a848109fa142468a81bb19c134561b191e8826b0e8c00a8363026a32b266cc17500fa09cc321835705e20b3c8da8cd7194203cc6428189239d329e6538d268787009404080610bf6181427583c3094209a405c86850f2a1abc5f1848917bf31c464c468d878205d403e82730c860d5c17882cf08421a346718caf01e632140c4818d24051a361e0817500fa09cc321835705e210848da80250102018432083c30d1a02e44e88223180927463218b228d1b107c1e0817500fa09cc321835705e2018434487870d321a3465680f323f11a3634487870e1e1a1c3cb871907660f040ba807d04e6190c1ab82f101860324036802501020184320836322620e8c1e4855b09120f8c1f385d123e63184338c28d01550f0e30285fb0942191c2908cd71942144c2448bde87830f0469c8175236a0f0401286430ce10f060ba91b5078240b4012808100c202e41e186870f2e1c643468d3f104e107469d836324151a360ba91b5078240b4040806101721a2c3bb86fd0d121e1c38786870f2e1a8c1e1827300da0094346832b02ee005485c468da36a349c20e834b8d161ddc37e86890f0e1c3c8da8c870696348a1e1c3c102ea09cc036808107861a342ad820b038633c2346c06101721a243c3870f0d0a1e5433683b3191d0f0e040806101721a1c3cb86a30d0a1e5433683b3004a0f0c0ba82730d190f060ba91b5004a190c1e08d390ce3479c69043c1884205d48da808100c20f0405c8671010201841e080b9084205d48da802518d62742645c06100f131ae323851323b90f0620f817504e6190484583c093a3479466d46719a7e099c69343c18d121e1c38786870f2e1a8c89891e322a634ea0bac07d02ea0f04330c4070816351456a43c18cc205d403e80250c8e351429083c118d633521e0c275068619041e091c1104d07f634286890f2a1e1c33686bb00c207f2330c9d102ea19c40008d110c8609d403e835906ae0b3c040806104da02e434286890f2a1e1c33686bb1a5a07f61098073000e07f21e0c26d0102018405c86890f0e1aec66c8c8b0cc20f046934cd980fa09d43218357059e0d640308cd9042641e48e94c8b8102018413690d293a319c41d98175000200944e88cd51916107468983631a2a09a468288ff18da06348d44d1582ea335413a807d06b219c400080c30192430c012808100c202e486c8687031a1e5c636871911fe47a46824c8b99aa191c2908c6b9a2e144c5fd49d180fa05d413a864306ae0b3c1ac808100c209b42ae80b904061a14109879519b233bc35791b30365080e10180b88ce305d421086470a420d6401286711a9a344466f89d11a5919c61d981750c8e108429085fb0c0e190c13a807d06b20d5c17f802500c231ac68b8cd50a2606ec09f86b317be1e1c24186711a2a01d40a5803f191531ae1d9842102ea190c13a807d06b2430c1ab82cf00c231ac6998ce322a2084c0c6807918fa19b447f87951a4e1ae465cc26520f131ae0ba86470842148420f827506b200940408cb904ca06e46358ce11a5e2746289821313a131ae1b19131004a0204385870d0f2a1e5c357871907920f9c67d91b111fe31aa67dcc7119ad32e61d9807d04ea190c1ab82cf00c202e434286890f2a1e1c391870f0d7632e48f18017040932e62d982750c82156c2e891cb0bb644621e6c8271972342a0dcc641211505d61e681b91a1605d40128cfb21de209c69c8cb98c0617ec65c4cfb804a0204210841d1a72209c69d855d06c644c4905870d19131e5c38c41b983720f36203840b218106e60ba83cd21de1a0403e8507090243bc040806101721a243c3870f125a1a1c3cb87190d8a1a8c34287950e46140c28486411a22353c0dc8cab0926352c1de843507c632246a48cf9811a0f72644c025010233e41f391e918ee23fc690492d80c2) (q (ReplayFast.packedGroup 6 0x5a4012807d0c82190c0d8816f011a0f846638035030d05be0d881830d0205a4012913700fa05bc45382711a9e0d2c6918643011201f40c380ed214a009489b8061010a10542c28d0519420b64096869b0eee1a2c05c80e119ad06c60c1868102d2009403e80610c82190c0d8850709020f1c04683dd07c20f8c01b803506ba0d948438cc3199e32ec89e8041075e10641d4870b0e1a1c4c3ca87970eae1c1432d86bf07020dfc8c28025226e14ac03090f5197a06fc8aa801905b60b54222913a878f05a403e81b10a0e140c0c185fb0c0a0f1c8528d46878f009454c8c8e836317ec0c186030ae21a040b4802500fa018432081b1011a0f8401a835d06ca421c6618ccf227a0ebc20c83a511b61c3c3c3868923b506c60c1911d004a1a040b4913700fa018430385fb0c86038c6488089214a061c453830301da09c433883c7010602e434487870e1e1a6449681b1091243da648c0e3223a00946678cbb199215742db48a78c8e190c4534c8f804a47b256ac08322911c666508c8519ad19c62fd86030ae22ffc56a4169880e033c064818300fa018432180e302d219c48da91e102de42940c3803301da3484655808301722f9c34482cf220919c60b481830d02038c20380d5019201f403086410c8605bc8528187006603b41218d211a2232ac04182d9043906c60308cb1192234620b7c025198d05a606a80cf0192060c03e86410c8619c40c3803301ee090c8f0816f0416156c0b4841d0766038c20380d5019201842db87191926020c01f90a282d3060c33890a502de033c32180c900fa061c01980d504162f9c167855b0c82090c8f083b301c6101c03081b102d2020c05c86850d121e543c3866d0e1e323a0d8c4230c86035432080c900fa19c40c380330486478407690a501c6101c03081b1010602e434286890f2a1e1c391870f0d32339c0968cae8363190c06a8641019201f433881870066090c85280ed23a2349a0b7c64301aa1904064807d030e00cc12180ed214a181c2fd830302de10740d84c238b0a32820d8d1e101c6101c012913700c2308c5ff808301721a243c38699036201842ae8cb119230b640964c238bf6180c2b880e3080e16dc689867b8cf632b20b7d0a50c0e17ec18186030ae2190c06a8641019201f40c380330486478407680350766038c2038025226e018421183df07c60f1c0b78169010602e434287950e4610dc21a8513180216d467243c78bf6180c2b88d5b1a2e32bc2ae867a82df47841d980e3004a44dc03083c717fe020c05c86850d121e543c387230e1e10d46a084ed196205bc68c4bff9a52157468243c78bf6180c2b891e101c6018456a8083078d2b566828ca10cf70b64574467181c6101c012913700c2333c1378671236a43d48b6841d199a02e434286890d161e543c387770e461c3c3aa8d4122d119c60128ccf226e180c2fd85711976157433d916d083a19c4600467b804a2a62338c025199e32ec2ae85fb0c0615c413780e3080e01842118ccd11b60f1e05c86850d121e543c387230e1e339a0c1c02500fa191c321827701c6060c66080892196061c01380f70cf600948c38cc122e20184203841f084234ec69f8d3906c62ffa0c1d0ef0306009420380cf0192038c13b807d00c2190c56a8cc70106099c8528187017232ac07686890f0e1a640968c9105b234420c1c0250842107c1e385fb0c0a060c6648d53214a32b425092048307308c8da8421080e033c06480e304ee01f40308643030642940c3803301da082c2ad91310b6e1c4413387771a4e328434d91f88307308c8da8025080e030c06480e304ee190465e8267030616dc1f183e507ce156c6618c650ba201543384c23804a108420f84070192038c13b807d0c86308c68987191992354c135808319b1308e20380c904ee01f43208643194e061c01982431846099c67dc26b1a09308e07182770c82308a653c025080e038c13b8641197609ac611d08b0b6d0f1e0718277004a01f43238643078e330404490cb030e009c07b867b004a461c6609171226e0184203841f084234ec69f8c231a71229e04490cb030e009c07b867b994e035a1e3c0e321de108420f8407019e03244538267010609dc03080b90d121e1c34c83c70cf63246012807d00c2190c66390a5030e32ac01980ed025a0b3c5f3467b804a01f403086430cf633246a990a5030e32b407691f8878f229c0418267080e018405c86870f2e196c20f80c904ee33ec0418025226e01f40308643198e34446a48187037e0f1c07680f7003200fc6484cfb804a108420f8407019201f4321867b1992354c6898cd9a14a061c65680ed191b0b648b048a784ee009403e86470c86038c45391b5197a04d404490cb030e03dc6468d1f194f03a40d14c8d804a32f48528ca10c86022403e818701ee323401f913700c2107c21087191a4e2b54611c3c717ff0ecc244807507462f7e86d866c8d1b009403e86410c86330468e80890d19229e87780e304ee032420f88a715aa1c64135840704ee19ea56ac02500fa19043218cc70d1a3482453c02500fa19043218cbb0d1a341238cc02500fa19043218cc91a461a3688981868cf7009489b83c5030702141d980610c8216dc05c855b0d0a17443ca85db030516de030808521f244c21a4cd0b104e180c2fd86410ae234e42ae8bfe804b) (ReplayFast.packedGroup 6 0x24e20fec513163d07ce03c80d321de07cc69d882703fa161468e91b119e107f60fe8ca50c0e17ec1818d0b01a643bc4138d390aba009462586030ae2191c320864306922cb4573816d05a625746958153033d07f668580d321de209c69c855d0bf6180c2b886470256426c66d84d30692161468e84f711fe06340d0894a83e717ec03c80d321de180c2b8860703e6344c6aa914103fa0c0c33d41fd8c8e06b467085211aa6144c60841f380f2034c87786810bf6180c2b8860703fa0c0c113808f11fe0f040f982db23560e7a16dc2d905b60cac65041f38c82190c0f9832b23fd0f062fd86030ae2447404086431a3232c46a78ce5238a0b6407980e5152645241d08a8c844f17ec30185710c8e191420081a1044e0f046368cd507ce063449e43c18c8a191c20083cd078e0f02113c6431a3232c463f8c8705b20f9c1958a8e83fb01e406990ef035a089c0fe40798c8601e4320808b04e2090c8d8813501d605ba1e6c6450c8e100416c8c6119560f9c2ae8b9e878319041e08ad0878f157463b83e715610f0657383c515550d2e3288c06844f05341ad41fd8bf6180c2b880251886316c629916b193905d62448b8a82df00a4010807a826b0094620409ba266026a03cc1fd026a087c30385fb00f20c0c01286030c8218142b8816f189634ec6858d39104e32942ae858506922b9c26982d31a7e34ac0ac849d11c105be2fd81350c0615c40fe821f0c0e01e41818643065605bc6898cad1aaa450416c8a9282df07f409a821f0c0e17ec03c830302ea089c2fd860502dd0b6e320864305b232ac658818315f5089e19586410c86089c5908a910b0a0d2c68c42278656089c16d834b235634621a5c2d9195632c40c1855d0df50b6e06180cf0c8e19143208643152a0f1454790dd0801089e01286410c86310c61c920718b507f609a86070bf601e41818d1d1a0a328416c81f38c0617ec690857117fe2ba209ac6070bf601e41818135198232ec64b82d90bf618148908cc7094233342448ace826b01e409a86070bf60c0c03e90f50c0a44948779121080e12840f98d3b1a1634e469f8ca506c612242698ac3138e07ec1d48187172107ce89090ef0656101c89289d1222207cc0798d131a92354c0d88c8c83e7101c26991111a2e338c07982d901ca087209ac6070bf60c0c68e8d231a0a328416c8ca10bf618148908d210942349c24484d3158501e609a8079043e07cc2fd86030ae207f432386410c86089c69d8d0b1a72209c1e6855d0b0a2cb40b690cf12b9089e2fd86030ae20cac1138d131a9235542ae912c844f191c0ba85030a0e124c29241758656190432191b902ea356a10fd1eb0dd907ce09a8079043e34ec19581f2843f17ec03c860321ea04d40fe857100fa1904321821f1a1634e4413855d0b0a0d24596816d223e257210fc32b224a46ac20380c31a3233940df80e501721a1c3cb86a30d8a089c122909f02e203c464a41fd804a180c2fd86410c86310c6258c5518b60cac2c2857115f6314a03cc07d03fa32d4072807921dd07f6877813500fa108403c8187036205d40728ce283630394670418781ca336a0bac4d323dd05a601280e5187904d609a90f519ae348c69484151a0a019403e90a11a5210546828065004a311434487870e1e34841b18bff074a0ec40a78d24826b09dc0128c4501d632f4691806b00fa191c66b80e500f2448406b85211a4e134c1e0407d80fa099c1328d0a80fb33ec68e4079a24a108420390f5017201e4210802506b6237c012807d004a0cac0a6916b13a101f60a68c4a80f31a2c3bb87550d0e1e5c35184071a3a348c65e8d211a4e335c269851309e212042418174804b05a40fe80e300f201f4321827f06ae0bc416791b5011a009486581870362229c0c480ed083e1c641348000804b01f40fe816901c601e413f864306ae0bc416791b500da19040468025226e018466390f5197a325c09a83b3043e02e41348223199e0d2c8fd421f80c21a1434487950f0e19b434c910900e901e60fe808d02d2009403e80610c0e17ec321827506ae0d6416782ff025642946518cbb198e084c1d980790cda1e5435c917d04ca09b465e91df199d07f6071816903fa01f4321827f06ae0bc417291b505b6190c10f807d02d20d5c0379024843f190c0b4807d004a44dc3208c8f197a088c10f834b0baa31e414687de869732d464b86470bf6190c3028421199a12842908b17198d0b6e0fe82db0363190c044807d030e03b401990cb031205a413f835705e20b3c8da806d00c2229c38c80c3080e020c86c80b90362326216dc16903fa01f4321827f06ae0bc48da8025199243d464b807d02d2190c1ab82cf004a018465a840901721a1434487950f0e1abc34c81bb026614242898cca83fb038c0fe42d585b6462a0fec16900fa181c2fd864303fa098c1ab82d5214a0b6e1ac82fe85ab009465d8265153232f20fec169004a01f403086070bf6190c13a835706b20b3c17f812b214a328c6648cbb010a07f433080b88363018434487870d3243320c1cc23196105be2838d470a0505a6012913700fa01843208643030605a466088270112061c8b8803502de020c13485851a760f8469c840701c648020b7c1690d1a09c468e4169830601f432386450c8205a40b791b504e6229c647808d07ba0f8488b8d1e82df))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2e0128c5a8d13009462c4687804a315a342c02518a91a060128c528cf700946274675804a3122338c025188919a60128c428cc3009461e465b804a30e224dc02518690f860128c308783009461d4171810203c40c5817085b714fc01c42d58b46193a10fc6db03731dec36741b18b5a193a0bcc083065605e40b841838b620fea0bcc22d0d8e1a9a096c7570dfd02e6169867480f701e430385fb00f6429416a407b80f202e484c909504ea190c1ab812d018a054c01091b100f604d2096c0b9025a05e40c1807906b209d432183570356190456981b10092425484c807a8363009461c8c4905a6310a0c1c12d0dda01e413a864301720d5c0d583e1035e0d6401286470be617ec320916b2222134c68b8d331a4e099416991a3152a1a6c0b68777122e1af40cf811b20f20554520863f061a2bb20bcc12d0dda01e413a80b906b2191c32081a1180a01e43218357035e06ac320911109a6345c69981b905a6245a096c07904ea190c05c8357035e04b40d8865b043d04b603c80b906b209d43218357018a06ac0968179035e191c2fd86050782067c0aa849b0cb600040c182db0b0a341468d8d2505a61214561465b80f209d432190af06ad0f061ac82750c860d5c06281ab025a034c84c864109de44bc14685d50002161467541b189a642bc16d417980f209d432180b906ae05e4857821e82f302e43238079034205e413a864306ae034c32083c10b0a00042ea828d03610f063308cd68373338c0c68c7c836327441108a2282f301e413a864306ae06bc0d583590c8e19141e2911109a6338c68b8d3318fa0b4c0c68401122104b60128c391892310c16981788173191c2f986070bf619041ee82ff036202e48d888ff0342051c096915f029e04fc31f88e112ce181c2f982c7129a0f140dc890b127623dc1868cbe8373134c68040b9836217ec30383dd05fe06e405c8647034219040a38668837301e486180eb21b902e603c85fb0c8e180c32281a1017244842b88001043e16146828cd718de34840c6855d12960f1420089368173191c0d081b10bf6181c1ee82ff0c8a02e465a8ccd18ca1004290851307ce0f0449a40b98c8e01e40d081b104ea17ec30383dd05fe02e40dc865b19c506e632381a10372196e26987b90783051c8af41b98192190469382db0cb631f205cc079036203ac2fd860707ba0bfc0d590c304ea021406b8407037233546718cd718ce019413284d30782337c05c83e706c61a3c1e486658e021c6a0dcc079036217ec30383dd05fe06ac86181b900f217ec30383dd05fe06ac13a90c3036203ac32381a1010a190c33083c1224a051c8af891f04464362330c6470c8a31bc0c6840107ce24ca0dcc27501d602142698d171a4e31f40328265031a037486c41b1804a06e40128c4300ca01e413a85fb0c0e0f7417f81ab21860b3c0428c4504ca1984332808701d206c406b8001080e05a462980b921f64552332c025187a30ec32386450c820684618818d08020f9c49c4661804a311461d8c3d0c8e19040bc8585010e032462d81a11862196e2ea818d051a1eb43d443dd86b201e21e6c679044f1e543504179804a310c62282650b0a06c462d412d8c8e1914200407d81de04b203cc35b00f201f4036831b17ce00cc84381a90bf64294302816702f20f740ac849b0c8602240c286470a42089c6708cad1aa2354c287848517d5089e0c491b5214a089c816818300c60f34204808501ca435a1eec07d236a009462a8c45044e161462d43cd99ae161467242db85b6349a0c3c0350735054e3208643230901f603c81531a76009462580890c8e190432183cd010a336c0b391871a1642941f086070bf60c0c0bc807d1a3a16144138277030e102405c86850d121e543c386af0d321aec32d8d2b05a60f7232dc0251896056469e851703750f3647f8271079913de0269022879b090c01981852326068a0a9c079214a181c2fd830306b60f3420a815289e3177c149441581d6438a0a9c647079a054c07580690112190c0d18185003e01ea1f0c06300ca327a1eec12d00ca19040768013210e08140698d0c879b059c0bc90a5011200946218c55187209ac16c81b118b6161462281b9a36231020d8c08500ca0094320864304ee05a420480b90d121e1c35d81b1040a06f40df8243188906c613b81b880f306c403c91b5043e089e13986410ad647220fec1c303d106c60d88d3b00f246d468e81fd104e16140128c4b01d6336c036822683630f341ee802518aa01e40fe8d55236a348c81690f50362103c1f080b887bb019c6a443cd83fa01e41e683dd235619921eed1b501ca335a1e6c079236a43d40fe83cd205a0f7419583e10c82190c88e80b900ce20ac2c28d4e87c31a2c3bb86fd01d601b48bf82cf00f600845f343dda36a40b46948415236a0f741ad86b50eee1a2c05c814d00c632821eed1b519ae464c8fa81b2879b46d40128c5b235631120fec1fd00f209cc320842123810f0607280df18cd07f60fe8d3b1a7e134c69f8c6b19b507f603c91b503fa354c80d8d2283fb01e48da835b0782191c29081fc878f455c11641fd8c8633ac6808cd30656134c0fe43c180da0c6c8c7439f811640321a4c069009a01ea16dc5851ab507ce34580b880f301e40f990af1532087a113d0dd1a76191c322864118e610040d083e7031a) (ReplayFast.packedGroup 6 0x34fe314863e9a7b021c044814b033934ee75081911c8534e60c5818d1c4534de0c78e5e9a6b18a4262863e9a6709e40e5820a9a5f09cc69449bd80aa02aa4d6c9bd135a0ddc4cf4d2d8bc617a42454d2b83a2074c3074d298386082a693c55d074d34960798b2e9a470144690c0e904a602aa68ec3b91fa9346e138823d0526167c2ca4d1984e2094468bc1c5047534563288b809a2701ac24f48678a56152a41bcd13106e0de44334d1386f60dd44244d1187ce0f947124c3d987a0e8a686c3b3074d2aae2048aaa8f1b011c3c64d0b8b46165a682c0ef01e6385a681cd9f0b0a3662597c063165d340602d803899f714ec317860e99e3030c06085d499d715642d685af015d339e06a80c302df05bc1054ce5834a03f40a24ce3a20204ca670c62b063218fa66fc0e90155336e1a682a70675336627380a50345335e210901499ab0c941644cd38dfe33362948546999710fc252845e9987046c1644cc1824632fe19082c8997313743274cb581ee05fa658c59f0c9d0e76193863e87270e4c011839c995f01541f88cad86ca0e52655c6df056d329e3058558994b0a841a04ca38e621d7c2a285e908b9328619082cc993f04fc64ec6310941326631882fc992f113423d4c958e161632649c44d08f132461c58558991f1e448c14c8d8c6204fc17e4c87846a0d0263fc5330b2931f63a6873308bd0496092847c851f14dc29a8038850f0a1c1474c7989921472379c1b90de531de085819298e708d42cb4c6f82ae067a636c235067531ae14c833098cf071411e4c65810a020c630c52b0b19316e22084da98b309ec19b917698af01943899127215a44ac00781fe98ab007c0f24c5389ce415c06b80870341313e02a80a8989733e4115836520550b16162805703d501de1d28bdf00ed312630b861303d5311629c8594825b04b41a34c4389c2068a620c041075e0e9461ecbdf00e930ee748855d1d1930e661c8dbb01b6397261cc0e101ba35c261ac4df0302007c0544c31809202a2611c1a501fa05fa5ffc103054205fa5f3c0eb1723013c80f4b8b85b2440a596c1e703d20a8c16447df8b421f7a16dc54105b52c86206840b1fed2c7e272864e962f020c1338d34878f020c133832b078d2bee26f83fa95cf1dcc1ca4ad388821352568c4ed03692b0e14f82c69557103c7484a99881a448a54ac06b0356035a549c03d07720fa403a91a501312a4633b86eb08752a3e87990be9483007480f4a238096407a4e8cd5921bd13c613b84f0938f09a4895494b86a2035a49bd0e1012d24d614980ab0b52403a413c1af104d24ce2eb85d5125b14e42cd491f8a2e10d248bc35f0745242e2e380d691ff16a432748f78b4a0982470c0f502891ac60da8099227e1ac246fc7730731229e16986a690570bd4176860e904f0a0c81947df8a66166a3dcc6930cf91eb68a681b48d7b1af435c432d85320cb23d4c3e901311e6e01e80728f3300dc0f54797825e42ec1024019a07a00623cac6110c9d04c624481308f1b116c0874787859e0ca41ab478589c6193a3c1c6630da91e061af83a48d7b1af4362830e8efb155c1cc471b8e361aea3bdd1af00e91de687986a68eef145c0da477386d20d9c307425f80a6097c1fc80aa8edb01cc85b86a68ed70fe432743018dc21b5217cc2f90c020c0204dc07f01351d8e03290aa8407019410145b7882216da32cc0670cb11d8608f901682f3099c0bc475b810646823acc0e323ed1d5e20691188d2303c4348475580fe469a3a3c64320891d0e20591e28e7f01fc6814025804a45aa39bc05722b91406012850080ef018403b407380c201ca03ac06100e908a6041822882e702040b94177810205da1d2c0670749025e03f8096879702141e543a380ce0e8a1d4c06707510e9e03383a684030194100420580ca08120ffc06503fd04be031812e8263018c098413380c604ca1e4c0850791026603f8098845b020c11643cf810a0f3a396c78d0f011c7e3c6873e8dcb1e34372471d8f1a1d82365c7990d95197e3c3865e8e2f1e1c3a346e98f0e1ba2349c7870d25195e3ca86568e071e5438b46f78e061bda36fc7030dbd1b4e38186d28d5b1c0c356471b8eb61d0a38cc75b0e6d1c3e3ad871e8d571d6c355470b8ef61dca383c77b0ed51c063bd871c8dff1dec3b146638f36198a37ec79b0ed91bee38087588dd71c0439646cf8eae1de2363c7770ea91b163bb86ea8d6b1ddc35a46bf8f2e1c1a2f7c7850bdd1aee3c185ee8cc71df42f740198cc6006232fc65f0031195e32b80188d73019465c46a781e6440a351c06d17cd1a8604590508d37022c82943d9811a0f62057c087015d02ae04380aa8597185c165420980da08221edc08d07b50f7e04683de8b2f19042cb421180da0842106c06d0419082e036820a841f01b410742438116090a11dc08b047508f6045823c847f022c11f46998116402a120c08b04810cf6321833c88f3185423c459b8c82166a0a2c06b028902a604380a8814f021c05340ad810e02b22acc6130ab111fe30a847e88f7185423d44778c2a11da23ec61508f9166632085988b3b19042ce45958c821652164c61705910b3630b82cc858f185c163463f8c2218fa19fc643067d0cee321833a8d1f02248014181811206020bfc08902fd0616044818480f70efc03d41538116054a346c6172075)) (q (ReplayFast.packedGroup 6 0x10fc83f905f08c13f0e18090030212128c32a884510fe22d42628379112610fc23087350e5e1bfc39d85451a5a0ecc7e148d99182236444e9017887e41fc82f8ccaa01b033c0658504a0170ecc1dc8fd0a00701ac034815a9f87033c06580690056006c2828e010732155c6e74f29819e032c03483ab1df314147044d819b02383e1d983b91d99360603488199b060eac6c048118056006c2a98398901310d432a84368f9716bc327432580d2383c1d98ffa86033eac180806d00d2006c0148e0f1f863fec1d987cb04263f947d28325063e20240f5430186020c143e8c06b00d2058a180c06d00d641ec18083271e523edc31f8fdf1df2189c24387d0901315d42bc8809102210bc40c81fb11b131061af8c409fef01b403483b1077a37627eac3791edd1e0e3c182b69f931f042a248098aea20227e2ccab19993eae06780cb0a053df6035844d0939204640881fb11753cfe35f837e901f18ac31f47d19136203c0fd87d09e53033c0658d3f0a093c9627284e707293c7e82f845c994f0a340f24809901207ec427471b8b5e077c65382c68cb3188438d907e82d719cc38883b302d507fe32c81fe9deb0a9c19e43cd81be063c26987a9079a3bd278bc35f075a0e8a580c27f16013c2e1f88f0786ca0f6277ac0f1031e05ca76cc1cd041105de26981769daf0db43074eb3817a02ec1b2805900713ac613282049d5f0e4402b85589d431b7c3c986389d3f01ac034815c9d3b01b4105802f01ad3a5e321864e9d2b1134318860e9d230de423287350e721bfc36f854b0bd60aea746c37910cd17962f285e71a8d397e27085209cbb0c5c83e4e5786ee1512721c2bb0db61b7437f87190a8e17a422f4e3586f2328a718c1a1033e01440554dbb8e1e1d926aac631092d354e2da852d0b0d061e00f81869aa30154057492d811a022c49647d38caa1f4a6a7c52b1a97151c655ccab0ecd34ee043808b0b5e077c1304ce9899618fa659c269165d31267c08ee705a63dba476c3e707ca38d2472c4c11a7d202e266863e8033006403e46e589be202a170c2e1018e031437248bf86f61aee35d88ad8e321172455c7190d7520d62d3864e902f139c200459d8b3616742cf85d68fe33ac474f818d1c410b8619388f505c21fc2409c8130db91fc647687f0901716a464147f98a8e1f0637f86da8f570a5c15c42e185c220d23aac4dd0976324a1beceab031a386a170c32711ea04ac6a882e1005e091400e91590112022c78b80c7005e08243d542e186fa1934095832711ea3544063802f0412091405d808d011608841ac82e109e21662170c8170f8222fc1708d4b09ba1fe2170c087011222b4170437d82560c9c47a8d51048a356c01788e506fa202c39b8c490ea9202e405837d018e00bc104808b0f570d646a788ab0f550df612280c7017632cc1be8292996708843fc437d8b3e0df2437d08122f1202e4058221048a031c05d8087003a00bc044829306fa16a42cf85a710de1f040f48d529017031c0178209048a02ec04680870116022471f8ed91e3e3ca41ac829306fa3c942d482d907ce202a641c08d010e1002631c52b0a8d239619388f51aa2355463187c9189208844724c639ab60c9c47a8d5106fa091406380bb0b3e0a4a624c08b1a7631240c6818f1d5d312669d80870116387c0c58e529157021c0458e65031a3cfa1bec08d003a022c017864f0bea0df4624859b1966318c64188aa996700740178c4901161f04641c22119d1318e043808902da318c64181911965356e06380c5011a0d5c03c4d559a96032406285250a4212ec2834d53812a38ea45fc8bf0f81354640e86531199353e7be8ee305b23daa6a6c3c509a9352e016801d064204a26a4c221078a3f2477a82d91f55351e22f82b91a8b1b7c39c48ad915a0b6474a8ed7032238c269ec5650c1d22b604380891e0a3a6c0c88e3c825704ac01680c5028a22b426288f4915b03140168145025623d4180c3271a7d04ae4768d3911da20d4180812b115a1f241a1864d011a022c8c88d3d0fe234ec11088e50bbe166269ec16d116534ee043808b011238fc78381911d3923b6146865111d922b618087c9018a031c1ab88ac9a73031c05d8292917f05b445548ada3220b82406c32106b51fe632988be825703140958151018e1b961ab835a825704ac45942e1810e0b8469c8eb3031e395a170c08701120b82095c52502550b8669d8f0a825703140168145115a324c180883502561eac406816d0dc904ae062802d028a324c095808701120b840a683210eaa05b4372865311021fe425a810b1c2e35dc74b803d01b61ef688580748dcb021c0448d3d1d4d0b86170834306b50b8630f829b0ca61ef40b6832f0de21b94170830b0fa5350e30b864e9a7b3c440c88e4a915b031406383572321204e38c845e8eab194c3de437d805a007430b861502510c063aa835b06fa20d4095808701120d0c40e819d0212046c180865310250c0618086530ff10c0630f829b06120ae418082e0901b20342598812903b021c04484e103411d560438089029206721bec835005a031469e814520de06240438089033a0684084811b0292051c2738d3f10e622b440e888d10020df418387d886fb110404680870116460c36e871908c60dd41bd837d11aa1f7c46e83c51d0237bc7e282210ea9350604380890339) (q (ReplayFast.packedGroup 6 0x361237dc9d100be1bec8ec4d7d8a2635e224dc8a5058a0b046be849b0a263ada24dc0691b0636f431e840d01c6017c015801b1b0e4764375849b072e0f8c21c85db0b0136f60368ec504d60d647654d87819e01fc0428e271e163b3a6bec8a502ae0b12248c0e1092135de39c86df057d22961628069114a11cc6be83b31d91229645280690cea2044689cc330c9d1bee37d84f491cf194447448a580d219d461982c5058200ac00d864d08de0e5426f83ed10fe239c1d98fdb1e5a134c45285131eb1239e03486750c9a00ac00d846f072a30cc43f83ed09be37bc6d484d3114a144c6da466b8cd61172248c0f309210b1616084eb005235dc47385231a26361c1de83b9058a3fba689c4eb0a460ec41d98d1291cf239c1d983bd1da1239e03488e71b0535de6bb83b3077a3f72689c4eb1a2601ac0348dbd1b36362628984891125361e2758d1300d601a46dc8e070a2e365c24288928583361c1d982c09aff06fc3b14887857e123e3e0854c85830b0424788871b0e0ef41dc8d7f1fdd361e443848f058201a46c38e07076e35fc6fd4d8780d20ec41d58dff1aff1494015801b08ea35ee26f83949aef01a46f683b11be134b62d5864e986700ac00d86150c260e62443cc33058201a444381571be5221e160848f1866221c034851b0756055c2648675188e23646f54cd3819e01b4034802b0cce220e03d8684906f20dc42e83771105221e6198887058130ce24782c102ae132480583b3064a3e0a468c3b31eb1233e1d98f60916b055c7ae488780d2055c6f6448f919e2322162c2c5091d19e60368ff71f7d123e1de8f9c858300ac00d848f1b020b041cb849b8aae3afa160c8cf091e01a46c18ec9077a3b4431e888711860ee46c0867905820e2c449849b116919e633c8d80910f123c0348d83077a3b446c084c90cf30c9475f449b8c3a18e43c587890ebe1cec6968548891f0ecc2474491831a19e2247c8cf00d236244688cd30f4612040368d7b00d635d46198d7d09360334065805f0056006c4e88d8108160ec41608d870732123c2488d790a9e183c072888719c634946bf82cf1aee0cd41ab4cd380d601a4261815c93a301a40368d7b04d60d646bf48e78762361a468c0691b1201ac619849b02ba234428d84c91b022366408864e91a301a48068d88919f1424086489b8e22449c81e912b001a04ba0bcc1bf02f1226630485fd093921e630b900e8f4b16042bf85310ab11df606680bd0bc216042d78292858b155c16243258056006c3be410d80d200ac00d8325021a37b41de900b1fba1e9476484730732155c7c147a5821a1cfe03580690212056a218c46f0c9d0436192806b021a21e4780410d821a0c9439f80cf019610c427f8ed28cf301fc01e80990cfa19e488a90ff224601cc0fb9102886304341808431064a1e9439f8e9f099e1164065802701de21e47b388990312062c0c08f36913300fc4e8810e8f7306443dc4879821a4032429c8531e1e063c72d48538322062c723473f8f4a0ef419281570e7d1e7687991028e7f14647b2410d89021e941dc8325084e10a4218806b0056006c0148879058204341cc8d811df603bc8fe8697227e3e4439f81e8858301ac03484bf02b9043642982c10056006c08683948583184c24083b9077a01ac00d80291fde3fc46c08efb0922123c07791fd0d2e44fc7c885510c1e0b040f2873f848a096439f8e84821b16b4309848110a601b4035854f1d3e1e747798fc11e9e3b14248848f007e03bc30791fd0d2e43946ac831b00d601b477980ef0196009c014889905620acc0868189031605fc791489980da0ca40b8887f1e451e762ab806b1dd2120418d83590f3a3e3243cc7a507720ef4192830110f1221e16c826b19c521e6015801b02ae3fbc443839910f20e5a443c5571f3921e67be838b0c5a15f23d2c32500d21e9428b8db88f4b214c2178429064a01a470487a5084e10c406780cb1c0e055c6c188790902141243cc06900d6365c077806d1bb22cbc13583591bf11e960348c5101021e7c3d28dad0b5221fa41ec5b1014a1012192c42f060220f41d583b300d20c947d58e00864b0ecc192887890ff032c013900f030121e6015801b0732155c0348fab1b9d213e094815a864b0ec4429884f1f560c923cec05f05b209ac3ce8ce290a7033c06580690a061a22427c84108de18543274849908a35e46ae818d1aed21164228d63031e3682422c19103163582420c02b003616a42a98396907b194c47347b981321ee40874461a01637b203bc379087e3c7c83f4007802e001c03b4301864e0c0426584608a8b010403a83810d7e19ba230c8570a8a15e42ba900302120c04262883d08c221fc217888688c30c0425188d9085e118241ec301098a0ee4794454586023f0c015801b0732033c0658069098a15142bb8853110e23441bc84ff1c020ecc7f845458602131480181091f86211425185451092233c44c9017110515168018301098a04242518545107a2104427843f08be334c39a4545a0060c0426281091f8600ac00d839900d200a42a2888510f2221c1d0828d03d23e441dc8dca8a8b0c04251837908ca1cd439786ff0e76226c2948544a03710fc83f489b91360c042518379019e032c03485451a5a0ecc27f8e00908b0c04251884510fe22d446084c506f215dc230c8931176) (ReplayFast.packedGroup 6 0x1bf42a38c650bd2136c43185a311512196139820e90bf1d7c360485d8066007c0f54201912a000c0088c3c800f001c10048458c1a0bfa420c8e102c920de20f827d0b22174a0ffc00703fd20460d785028f9f06fc75847cd80ae04a23ddc37b10cd19f633e8d371e211ed626e84788f67188430e8c268f4f2ddc2da8b7c8f470d0412887468f430dec1bc899c8f3f039c618477d84a2155c3b5c1c503d11cfe0d48cb48137037c207809a8d4314f401c469786c20f941e4467986820d5a32fc1cb0d41080e13582d104051746082906c8b9f2a3c353453f81c201ca24dc56b041d10e620e850287df168c29f83d50b290f362708d2c86e7173c06a85d0858317f42fa86030c12073403ec2730415017e02a80a68033006402f807d076601ac03483b11b3501f6035806900be006403e83b31b1501f600c83b300fa017c00c82c1021201ac034802b00360dcc6af819108720fbc1ca83cd08de068a21cc2c100be01ac03483731abe064403e8109079a109e27381a286e701a402f806b186e196c1b98019084e0fba03ec05f00320fbc03e8c3300d601a432d843887df0ecc24d432589c611f2086c44108b9033631e858080bf19e4160837300d200ac00d873f00be30cc1f780cd021a023c32f864d00fa11bc1ca832510fe139c42283cd1b61197e33c837307de017c0668c330d2d109e21386968873132446c410d80be19e408684c9102201f41b9805f07de033468942dd8ca223c2086c019058219e439f805f081603bc015801b021a120425f84c5072a0f8c32f80e505ba04bc461869f0dd6194421c465f80d20c946d8410d80320dcc33c873f00be0fbc0668c3300d21dac6b184270cbe04342178489113a2104327465f8e7e006403480cf0196224c244865e8ed70b74464465f8a0a36fa1f7c05f0cf200ac00d83ef072a0e5c26484bf0032197c432885f0912043232fc4290856224c46083a10ae622ea1f7c05f0056033c3338c3307da0fbc32742c583ca1562066c0cd0196456c03c405f8e7e19e41b98019058201a4452863d0efa017c3b587a5048a096416280430322087606e893680bf0064034873f05820dcc33c85df0f4210643cf863d114a334c077801b0f4e313407282dd0cbe017c041807f0f46378c6b684df1a41017e136806900be087416c83591bed1e9e1d580188f430eac701479f80da01a41d58dd68ed7033405e82928e7f0ecc00c466b888219aa34ec4570c1d19f60c8818b1c9519e616081091d3d109e015801b07ee109a212cfe91fc616147e341b380d6058204bc489025d006600c82c103663d6404b842504b23d12212ccdd00d21a0406680bd003624d4053412d8c9e17841494097807e396c06d812d084a19f404b82451e8a006c0149158884b04b40358edf01de00fc349810f1e8a116419283b91ec104b60358edf01de01b47a780cb004e0624429817f06520d647af826b05b22e2c096869c83670dcc1ac81b285bb142416e41b38e7e00641dc867905820ef43cf80ef084a06ca33cc0690d0201b4015801b0cf2343c3b58fba8f3f01a4340806b0056006c6548efb1dfe1dae31e8f250cbd06ce070803f190a06cc16c86b31fd61a4c7c6810f08b20c9239fc42505820424035806902ba128c00c83b9079a132426184cd0f661ed43e1843f0c3a19ac31c46978c7a197a212c2c101960624013801907720604212465f8efa193a213c46f072910960c5818900d21a0405e801b198a214c79880a907ee1daa1e6c2dd0f750dce39f82c085af09b41328fcc803301a416080191b720b5c284806900d6365c077812f21fe1acc6288681019602f400d80e5036a06240c8818b1ade36b405480a7186a409a16bc06900d6365c16080191b7203bc09790ff0d66039416e81b50312064416b8d6e85bb144c08642d780d202f400d80a7048a0b7416b8de485bb0394034806b1b2e03bc09790ff0d661a5c89a806d1bb2032c013808304ca06fc5979197084e0ca40da817f031636b216bc0bd0036094c05341f98322037404c41c189ca324a00cc06913a2006470383b71bf6149403ec02b003613746bd4019894601a44e882c1019e032c05e802b004e006c26484cd0032146c26f84e11c1206041ca83d9015236b46fd8e051ade011c1e64019858201a44e88db90032314434080bd0036148432784eb102237ec03e8189032235bc05485b1014d01f6160804700d203940358d9713a21424077806d1bb2017c0da86b30d2643fc087807d087e0dcc16b82dd09161cf43bf81c111ce1e9c32f401980d236e40348c510d0200640fac5a92011006603480e500d6365c077806d1bb2017c015801b072a37ec02388370ae607e43cf886b10ba1f340fa837303f600620fcc05f084a0dd43d088850f9e07e40fd821c8f73010c06e87b89af3182423e4d758f1e18e24e8c0691b72274428988c893a301a424080cf01963be2452c069086736dc1d58db8858b0eac6b642c188660b0403482c51bda1bee1d58dea858b0b1416081571b01126e035806907563652219c3b907660b041628fd102ae3b32160c2c50056006c219839508e6126c160806b00d2132425f83b31aea36246bc4433914a0b140ab82c10936105c452806b00d20ecc6ba84891afa01a46c189d107c6017c21981ef01ca35e20f7c1ef087110ce21986fa9b0701fc0428d5d07e2)))) (q (q (ReplayFast.packedGroup 6 0x184c14682c507be3a5c66384e71de518a6286828d0c52331c314808d19f20f7c06a80d3006e00d4011836503da33fc7238643175230846c3896a9c8f397c0c0893d12b6240c82e837b061a0d647c04d8789c20dec679864e99ff397c48746299de631fc27386430c9e30740f38629194633fa314c2890c86193c04683bf0ca630345fd89df061a318c676875d06b21d24314905c98ff307467c83df01aa00dc011836503da08f466d8c7f175230841bd8f971947144460c4c7f8ca630345fd8ae1173214ac1bd84410a9a0a5c30f90b2983b3aa45454a8f86f6328a286ca8f051a143416283df0af2331c8cc450d851a2a3c63f8f25077e301460e8a870882042c72386d50dba1d2438c84d508be118c286837b1826331c5d14c7f951e0a34543810b031230745178c2d0ca6304c6638cf907be2e8c061803500460d941bd8095015a04a47124a8f877e361c0858a8f051a31fc6638e910af228cc6048c1917061104258845f0e6a1cbc39c81b90e921b7c1248c5b057a086c7af4e9198fe331c5478d8702160efc75d8c950a563ca41bc8b6d1d222d9264ac3bf181a2ff464a87ef17dd3aee08583bf1812308460c852b1d23151c220875d0eca1d2438c84d50a1a117a63fc28d151e361c0c48cf907be03540698037006a0b1411e818119b60d042fc8e9709d2148c08584cd15ea27cc61083071d212a3e6c3810b0ca60a345478cc717f611044ef8b6d061a12d463f4a8f8216062467c83df01aa030c01b803500460b1405681ed047a04a45478ebb012a386a6c3cd871ece0a343218f8d0a86079c54587951e4a15dc1f6886513062a145238a5503f63f527c6ca8b1efb15e45404f679b0e062467c83df01aa034c01b803503020a3411e83410bf23a5c2748523099a2a2a6c3c65314f6331c1df83df14ba0a344fc82c5012a361c5404f5f82ce0a541a04f4586ee2d4a79bc21b18c13ca60858d9b10cd36266c487649e4b0a9c66d834d0c560c7432f82fa9e4700843514813887e204a78fc2970c46198a788c61b147d3c0614b82b69dff1f0415f4ef990261eaa779ce9f12d53a462518e9117053ba610d8cda9b770fac6dd854a9dbf014c0574ed78a560a5c769c3091a953b464aa842912613b3e65587ba9d9b0a5c18482b69d9710fc22f4ec986d63b5a59ec3791679392e5ce8e4b0db61bfc4338ec586f22d1275fc6111d2d361e1bd8d869d772e7466d852b0ff2392a547c10b1456285c66d852b06f627fc7e48a8e858b00dc01182c49d6302541f54ea98ca629ea74fc65312a9391e7238aee9d2b1b7c15e4e4b9562391e14b82bc86db0a9c1a6833c858b0db41b282c49b7f0e542ac4dbd80a602a26dbc7c10579366e3b287670dbe1c6415e85ed08c5362638c84649b0f1eec6dd83ea9b0b2f1c6c1c65317b936067548ebb031a38ba6bec37b209535ee31385709aef18b42b84d5b811a400423b847906ca045c01c498b86120c344c54d3786ca34da092c4e3071a049269bc4cb08ed34b683681a08deb1bd41984d2797b619445ee4d1d97b6344e32a8bc69a1f338c60b86511831338e32a8653185d33766098ccf8caa30aa45bc8b714f5033e019906c805700ac0674cc988a600e2314c16718b5033e067822a898313043148496998f137c2904cc58e321d9265ec4c3092d2da625984b516d132ee17e8ca9834a03f40c042b98f16420439882b90bda117a64acfff20ca332a642c41f0ba931fe6bb845e968f12b425b8b4698cb00e41578c5188aa183a626c44118b6419422e4c379a3a37c261ac5f10c9d30ce64a874e908321040b1479198d61e448bc4c318c4242ca5c5c1c50ab12c060858cca95270de48264a8f86121eaa4e8c38f126f07842ac48e9a2f630b216ec2dd11d124d63288a8891cf2a24471c651151523661c784049187018c67148c186360be245ecd7708c922ee0e58279048522de32a8a88915303dc09448a5896212cc2528b5c913b09f42ea48958c3e291a2e7c0e10b9d05ae071816a8173084c05c45b781c616da449c6151d29221620c8d268f53037c3d4487f81be2a4a3adc2670eb51d5e07287568efb016c3be469788121a5a21cc1a9087121de0d4818083f3010c0fc483d89ce20f2436c32719d121ae0d58b008da302040428cc9198e020c65e91b51976477c66786030bf61b4242ac643030a00d432090c901a608ac0d3807890970a8419d48478b4231fa160c567058120fe08d8e5c8fdf0c9c69a469984f21a623f2c6431ab51f8e2d5859f0b521f8c06180ab00460f7a3f1c59f0b5233e23bac55d03fd1dc6040808318d5131e26385e111d51c86138823c8da315742b888da8b1715d446d44c7898e162c47144c78b4a131c39086d30ee9131e3f185a100fe02141f5842b098e1dc441f44c78fc6162c21686d10c9a131c292477186f61dc23bac07f010609343f747718856212a263c7e3098e10ac32888548da31f8c042807f010622f42d285a10fca22dc12686d10e1e0fac1bb88468b17162c3b88c650ee9218e0e182088eeb1fbc2d788d68ee3162c3b8871d0fde16bc63188d68b17021403f80830bba162c3ba86d304951f8e3f185ad10ed1f8e3f188d68fcf0a9c17d47e390c61f9c2d285a30fc51f9e43187e70b6221ac43647e78fce21ae632852b0ee21c742a348638102021403f8083049a1b34364871d0e92) (ReplayFast.packedGroup 6 0x42660199098a2672b845f5913314f544e6331875d18c544de05084268d4b023435250f7a1ee305a88fc4e5223d44ce223912f852e1894396512d82ce067a892d0631ffd447e43685ff223d4486273911aa23f04742658478a23716a43ca51198a9a093436987668abf07ec2af51178292067a889c41d09fd444620f8ec90455443601b845694970de45254f37878a0dec0868c4d0e6a059c3858f370681441e2588c94a1eb1d243ae50e186f6043486eccc50a99432e1bd8f5e91c3238486e8d378542330a470cd37220e23840b38f2521c2411419387ef06b6339413a8579064e33745fd90f508821d34399829301d6056c0b18ff58212128c22f48e19e4a43848228d371fea15e445b8d1d17f6110419387ef06b609d41a8829301d603a40ce81a10212238432681632196128c14a910b88be43ee74a87389feb0a8419190fa9d130dd47fa83e71d11351e14b84411a8d419601b9064a20f15e468e50e1a1c2411488390dca2132ac42148aa6a20f15e4882c655174e10a45c050e1a08a41d4870510181861412661c321198543f620e8cf89ab3356438650fb8e8e0b1a87cc74909ad43363a490cc9ecf0a5c7b34d53878a354a87bc5b5182143d65cc90cd17f5439620e83daa1970d0419e827b219541361ba904ca1c7071439050dd983a411486e90e18ca6417a86ed0dd208a434c60c8bfb088246645708b6d2176343c14b861f096a043439786630a5a437e2b98c10a1bb34dc6c250d98e021cd2869c31b219d434662d8ba9078a30b2867c34d06b543362209004a1972e2c11e90c3804200dc1ca50c1878a256285fc21b011e093285dcb9906ea2db285cc3870ab142c630f861b1571236627385ad01422362828cbc7096e2d4a16fc2970c3e0b7a5d5c0c520a122965d588a5168e42c2832c03308ae41925f4d09506752eae5d590b717d12eae5d58bc5095e2d2285bc4a9096a2d525f4cb6b094e2fa2858cbb309562d42857c61f0c362ba2855c4ed14e5428e13890a181d20a4a84fc33d067e022c84a509d8112022c19f509b81d226f284cc17d1ab5425615682af0071422e06a80c3052541e630e861f1589043e08790b5036920d63098834a0cb184c32182ad0a6e183a69bc4e50c26190c32785a70aa634dc687505f975210a45c14d3789ca34da82bc063220d414e1a6831b0fcd414606881af20b9411630985ad1d7534de2658d36a077105c6204ee79f221224773503386ca0f7a816c48b0e3e1d32813c16706d9407630f8aee9d2308f466d4cab8bce32aa260c051014d00ae2608c79203a00ac7484d37823a11fa651c5ab1d2d00ae01584c11fd233e41ef80d3006e00d465184e503020a346ad860110d9328e260802b1fd20f7c1b58d368057130463c828d005507b62f582bc805740741ef836506d613047f1901d07be008c162803703da33e406180ab00562ea47798a33012a328c736501d9fd2130280bc62f0a7a183a806c051200703a4053402b8056130463c8c1c9fab197c19d4ed38c1217fc7ea438d89c602841c684049ab70d0419e827b047900ae2608c791fd20f7c01b8cf901aa0a3411e8cdb004600ac76984e51ab6128c3298ae1052e0c2430f8ff79d420ada769cfe91f3a33e414683df006e035411e803501a606041b68341052a194c3148ae10a563b4a4c4c309061a26227f4c6150b52138c74b4fe389ca047423e4fd5840e15c27e6c0d3030131e626e8c789f8f182c19d47f98db21c7415e87f90a953f0e1bb8b6c9f7f18b430747f986e2042423e44d18ff20afa162c5a70589130626884c117b113462688579051a13442608fbf0aee3c945e78ac117aa271442fcccd060e07ec42f82149f7f13045344fab999a2ef2268c4c109a2184c2d38e971f3a137c6c24b8b971608f27cec5a707be0a3416244d1898213446638d849f3308f47c6c351067513462608cf907be035401b803500460a3411e8bdd19b629a4061828d015607b40698d8517762f3c5c48a1d1582397c29582970612187c0c08941056e025436a8e3b1cda13443314f5f915a219a725c43f192b0de474688ad915a1d9263fc4e112bb06041a0495986ea31323f1c19904c11306260864d0a4213042d48e91098225642d483df19f2107c2bb85ab01aa00dc01185a703da0d943f1864d1b0e2574792821118fe0dec7c88f971f323dbc288855d182131fe72581090216068c49e495d992a042408581a312b525668cc84c10b5616a42d38c7e927308242b84629984214363298c0c898318a42bc8f5f0c521304286828d198e3c9472f8cf907be256449c841f006e008c1b2837b0d4607b42bb8f911f323dbc2ae895c9ebf1304314850d0c22259c75d8e9198262e8c2148b7c8c53143426086291cbe259a5c5c537171518a68cc84c18c52184474884c109be3a5a260ce910c52023467c83df01aa030c069803500460dac260901f051a3c9472f8145030204a482e835902b53a4631486110a1a3a4475d85791ebd3d9e18382b69ebf256c29585470eca1c644aa894d12621104794c4b106f21172748c6290c2215e46c3828d1d2e13a4748852b07be008c67c80c3015600dc06a823d077e151c3ae87670e921b7c7948c5b02ce0d0414a819d02120af2794cbfb172a10a45b24ebb8c86403a748cc0d1c8f2dcc2148b9c9b0f29ec67fca5d08522952314c50d0c52)) (q (ReplayFast.packedGroup 6 0x42162cd85c9047541e62648524a0eb0a8c1528038a0a30aa48285053835a058a828c2ab00714076140820a9fab304c7d3cb99078a2fea7d1c0fd02b53e4e31884550556183a7bdc4e5200200e408b84789d9f3b3c748ce9120a13d7e0aa819c9e6f18c48424817814a205a77dc13f05f13bb608d82cc9daf183417d4c9f993e133a767cb8317ba12c460c4e91896a12cc5b6420180ce08026ddc6330c1d03e607c80fb0c1d36de2d286410c9d333e27281a2878f06fc1e34c0f93ba07ec6074cbf8c362fc2630c28501ad30ce0cc864e92970d3c4a54c038b4a19045f0c4e10c9d2ebe8178c4b07a240d25a6cb4d096a12a45ad4b4d969a12bc5d74bb98bde13840508bb3894614925d5cc6710952e4e24782b695df19445794aed9b2a0ecc77d47f98c3a2fda3a7c61f15e51476270851c8d773dfc7d185851f4d1a967bd8f8b0b0a3e12331c41f0d49028605085ef09c2149426485ee8143434c69b8663014240745438aef052e0c247fb466381421aec3a782950bf20a841538bf515da198c56c8ccf1561198e5c984410cc61fe23a7c0a121a6330c5768bab15b21d3c1bc8aa697572e4c22086631ebe0de452a4b9394ee0c2414b8c3306f22d92576ca691dae2b0256bc78b0c711aee05086510d76434c57946bb814218d4693865115ae0a8435d4ad7814218d4693865119861aee54486bb180d1fe6220852b148e1fe452e48bf888210fc5f047f98c3e22fa35dc4410cc714ac33140a181420a542fc82a1054e32fc5d58bf50d762a2c3fc8ba118062bb41bd810d0e721b7c15b830713d91fe63fc874f0f770dec3dd47f997262b5c1bd8c33060e275235dc5ef09c22f5c5c38a670a562ee41e28b5106ee1fe46dd81090d752eae65f8d2711d230242208db6814302842f7893989c21a523a7d125021918de27085248143028465f8637185a302479b8ba88c6f028465f8bb317ae2e1c295893902ce2ee431b83c5200a1d343a7870b18c2086c66d8abf225e330c53349398bde13846ad83410342008469040a18bde138465f8ecf0b5214845d5850701aa107421083fb080216a45fa85f120aa02841cc857d006e3a4449c4bab82f62eaa767c8e917f22f7421f8db7992a2e0a67fc305058d338e191835a997f419c2f74cab8e0e1d0253ac0c30a0d2386266839c8f770de45a1472d86ee153231bc441088e2eca2f7c5ef11c2303432986368d77023c0d146378bde1aec4708c208bdf1aec8cc8a750f7618dc2f782a7052a1aec3968d0f15c23fa41848b991f8630ce89e82b694eb18dc65547bb8e5a1eec31b85ef054e17e414a86bb1b0a343c5708bf506123b3c5cc472d8bde0a8435d8c1c8c6f1cb431b47f99b6e219a396c6530f7641bc35d85ef052a0a84153852b0f76183439684e50ff21d346048ce317f23ffc7f48783878a2ea2396c4e5148a29c43128a75088e1cb43a6919d02ce41c22f7c5ef0c6f1aec8cc45ef8c6e41bc29585ef0c6e1e0c35d8cdb06da086c0b38d0f17d62fec7f4844717320f1461990048f0732fc67f852b0bde41e45f58bfb15c2111c3c14cff8bde32ae35d8c18971f32ac2a346a18c5a183c29dc53b0d4118de35d863723311c7618d835a8c6f1eec65f85ef0d7614ac5c78d8517f618dc77684410f061c745704b8f8a561eec65f85ef0d7636146878bfb171e2fd42208cff15c2198e30f86629ddb42dc5e34cbf8bde330c53d4385870a11f23f3c03703d117be32985ee8e3b0d3431887e68bdf1eec8378f930d7617bc66d836d0cbe059c829862f17f2309c8ce874d0e3a33322f7cf930d7632fc84c85ef1516059c5fc919d0e9a30b4223852b225e2bd22f7c747067a0d0427e8bf9151630b457a83510cbe13b4223852b052e18940a28f770bde3bb436f82d3056d3e4e35d8c08997f3e4c0938cbe9f27194c3ddc6bb11c2308435d87bb183133fe1a690748f7733fc69b86bb1f260a542fc82a7183a46646718af517ea2ea43dd87670dbe0adc18389f29f2733fc35d919918123e4c57a836d02ce42cc5d48fd521a142ce1a686bb19c62fd483ac5f10fcd3e4e35d8c0919c634dc60e8cff11c20a5c7c9816703ce27cc18382b70daa41d43a490d09f271aec6048ce3233233fc47087471ab6008401b907517520f7c1cd8f92a0eb2fd428c8cd09fab43d43dd4f258b521012723c45319f533fe35d8d848d071a0c21a4ccf86f61eec3c4ccc50219198e14b83090cc61e2431c4783852e0c243c147e786361f9a5fac5a91d751aee35d88e1181a1aec47086430caa307c8908e468d77447c3f786ba972b351423146cda1f21b5235dc6bb1e4a1b3483a8beb18262fec53d8bc7088e14ac5f58ae11732189414b90b30f752e3e89d8c128d9b1aec792864309ce446c66e8d1d0a562fec2209075116e2fac5138ae12266189414b86cd0bde093c36f808f057a04240d146bba23e1fbc792864320ea333c8908b9519fe2e3c88482970d752e3e5be8ba317b22fd425590e08d7714ac89c86bb171e10a45af46bb888214ac31284a51faa1aec1e28ec4972b2e5453b8be315b230145dd837b052e1894252843f0a561aea89ccbb517120f147ea4ccf8caa22dc6678bf717b62bcc14b852b0c4a10fc89c513d8f82219a59ec37b1679449666288669fab189422391249f270dec1e28f928fcf0a9c7ea87e6a2772fec5cc8f37178d) (q (ReplayFast.packedGroup 6 0x49c83e51af883a0f6267dc61719f546ae32085a30f2946a62e38596a34f0c5456151a5a06a125a8d1c317225d4686035909f01fa00e28cec33d0bf20cfc0458ebb0b4616c482e422f846e08bc2f75197839a08328c9c1e50d761a6a8c7c2d304261ae28c6c48507b93c5e20b8f16847f10441b183a283a708fc11d81d30b29462e07e8876a30f0d7c1d6845b06fd22762c8889ca30b14cc2cb456383f6158a42bcd451995006600c8856a2ff1c4481e812e80db01b403588c0a2fb05b48ce477b81c21dea478c8f10ca623228bbc60b0bfa0bfa8b8cc73046a3f1a639c5a518e545b667c85a91895451672e81ea82d7102c0b5505f8b3e417a4e8c5b113a132462d68c909137190c8a2480b8c560c7c405449180c612421ffc06311350ff61ff864d07f945ae1dc8c3d808201d200ac16b076640f48fe8015000a30f28b4d0a90bdd31861458c60a2cf16bc74b51638ebe15328b0c10b2305457602c83948f6b13243da515b84c20a14121515984a2336a8abc0d101a6175234cc5970d3215c28aac087011a100a0a1c14305fd454e09b82fe81cf039c05551518882118a228c45120d945361ef8078a29713f4211513b81a633e403c51398a6e3b0288bc03902fa427a65fc45306dd1ece3d98cbea1f30794874c1c31e6d33ee14f8cfaa17b088412450bb80ae0792854c64317c1426e1d08bf8a11f0e2c20250718712113c23e505f8b8a165a67fc1c519fd31463168c509fab022404583409d83169c76040cf819e08ea7c2c08d1f0910e628184391f9706bc19e4d5584e208fa6a4c64f231a0682692cc9f1aa91cde13882770b2d0656138823a827304e42d3819509c20a3439b41958272065414685a709ca1cda3d4c0450f511cde309864f0c063a5c7c787370ab1065609c85a70c2634940ca8e970c9e0a3439b4d1b838a090239bc1a1034645148b1873706b51aee15082c8832b0a3476786bb02720654661811b06420a940ce835b18ab069c83641958d76139c6928c55023207948de8037032a0f7c1ca81790ca62c9c5e38a271faa304c85d82211f95315627386bb1a4a04e40ce895920da069c68c81951f3a0d6c18281a50636423c2b98d4892b300cc62a46bb851a3b3c69b85ef0a66139c6928139032a46f40e280570ae606740b3833706b60c1418d82910bbe346c1df86bb12b1349609c85a70c26349474b864f0c0615647c7ccd30342068c044914501ee458c02c80791f0b0d9401c4d259a4a3dfe1908eec9e370f7c29a83650ab134962738139051a3dfc1ad82911f1e349478d81790ca629ec4ef8fd5061a3e1278dcf1b108d3e3e27385a70bde14cc0ca855904720cdc2ef8d1b033a0b1402c8dbe9eff3b3c27383050ae605e418d86ba9e37169c29990851d83008401b8dbe9a4b169c7ce82c50a6606546df83d9004233fe06a823a87bb03bc09741958a66169c2cb859b0b8e0b141ec4139827206542d3861309ca049c32786050c0e11f42ab82ca832b04e40ca81df00a6169c30983dd0c9e30ce3038cc287bb139c66f4195827206542d386130c9e0f743038cfe832b066c65041398c2604e45fa828d213630ca0bcd05f183104e609c81790c26169c272864f0c06156402a8c91227105e630985a70272139432790710c0a13940ca855708f904e620a85a702f20c1478d813909c2139c0cd8199051a0d6c0748289137a02ac2ac80210c1614cc16082411d8243e209cc5a71e3605e420a85db0c26193c32086030ab2015465780790d0a03a404281390a120a3405590a90bbe220c0b483e30ce21a2c204886b04d2196c03181ee827332bc03c85fb0c0a0c1420a81390d0e2294441886b093904e66578685010a01e430386410c0a133c09c8481217a0a341e0819f2152177c0a581690ce21a2c204865b04d2349278dc0531e36139c89c4f1b80a610542d386130c9e190478d828d03ca00dc0e18e5f206a220a78dc0532272184c2d3864f00a605e41828415014a079401b81c31e361a1c452835b0c0e3cdc0b181ab218d3c6e3038641099e3cdc1ad90c71106034c1154179831243a41ee84e109ce066c0cc8179051a426a0bcc5a70ae610542ac860b0a6a14dc299828d048205e41ad828905820594760c4cf1e6e056c09e86789b6b09ec121417987be105412083590bbe0b0418d817902ba128c6a4c6bb1a9228ca35dd0af0c721e2c39886531b6905e60a88ecf1efe3dd435d8ec11e3605e47c743dd8b4e1054309864f0c0619d42ac8caf07b943a620a85a70c26445c2708be10cea43a48a542298b0a08a288bc4150b4e184c89d819b032a193c33a85fb0c0a055c88b8687093a229289dd14b09ce44ea8a5c0530b4e184c3278ca7033e451601b803320da42f406991418cce01e289ec36b07b144ee029913981d20a34055495997062f745d48959181130ce32185a70c262f842f785330ab2014c0f28c33208d44ce0d6815c94eb02fc53a42fb85f60544181512f827e3cdc64c912584fe082a88fc19502c9426684c8a32a237122469251098a66169c423859b038a42120bcc0f102f136d65fd8bc721760432468c8d11b6943e60cd8164a1eb26a44e184b113b9352657a8b37185a2ea46a48c089f4718bc828860e8dfb00fc03a4139899e04e40888fa3020d162637e8588a1a3169c1209085108d42ce17f81010c1d42666168221166d) (ReplayFast.packedGroup 6 0x102c072801507ff34f46ae416f8d6606ea0a0cd2b0485032e05f81411c2a06b47168e190196053c715849b0a1e38bc20d8b911c4a13d4713414190c60504065416b8d3e1c541d341418282156c2b58e2f1c4e02fc5c88e25059e386420c835f01ca0eac1ff83a51c461c440d381af207a34140988e2c828302fc068816e819703440658d291c35032e6ae8061017e03442ad856b0ada38bc713841902d638540d581a51c46385c70c826f0102038462091bb2312389489a86cf0b82176c065820904f206f470f875b048a0a4a065c0cb018a317c62e820705de05046808e1a82d73574431816b1c5a06bc2e98e1882d7389c24482cf026640f40b55249a07e04ca24dc0d10276126a27ac4831e2e13d43638710a48712241d3486381a2218a47bc4191c4d174e06885d3059e218e4318e1a8ba735740708e232486174c71783ff1c4d174e06980bf01a2177c2b584f10ba634cc47b43ff84de10641ff84891c5a06a470b8d05248f020488743ff87fe230c04192458022387c1d4855b1a65490e6ae80e101a2070c4318d291c4e156c2b58e2f08323104712805b0aae4512920c251052548fe1678208a47b06ac0a250e7883a38b2638c0e318e10f2e204836107951e5e87381ba8ba30b041798c5f18ba0bac3078be71c4a0d7c20583ab074a1c4481e85d0840b1b3c2e0401380c60b64007912b2292453c0098204801f00340078796a47748a47105019881a406291cc1af0a0d48be05c91d586b238828e6c5830485435e2ad83478bbe175a05ac06901d6035a001c081016a000c70b83470ef60ca40c4817e9a23036405e8c8b00ea084c70d803b1c3a070c7c242f780de0c140ad9235027e036417b8e2722620ecc38a8677191601d41098e1b007638742ab922e85ef386406c80c3017e3894688916b077219dc37584350a12144c27f8e2c84cf0bc4711828105de0bdc91a8137027601ac1678c5f18ba023420f80d701b2386413392391c3d099e041826703e6435c8ea8189239a0d1c70b832902fd48e62c89110a46f020c133912aa46b102c7134d018ee63402919c0c10186175a918c3ab17ce3892917c1c322893c8e791901e8ba30b3c1aa834d0ba234148814d7f810635fa3bac3b30ee948b61d98d5d029e0ec4715522b829a05446ae83b51c5548a61ac8e229a7b13dc70d4c8f991e46022b4c5691a7937fe1d583b31bfd3d1e28b850b1e8d489e6c28e41983a042c77947f19c821fc2634ccf307d231a2760ca331933194c513439ba0a232620e7c037039e3b041cd522580b60e6a8d8c051025132261f291b10b0a1c9464483caa447016409451b187ca46c2568d03d21d61ad40978ad102e53efe07183bd0876475c03a4f039a6634bc1304c7d888231f426a4897820605fa245c44709151d460b687509103133426284fc87db0fb48ee487d889a3efa256c4ad095212cc44b44ad90fa12b44404ea7887e12a422f4e3f8b5a3c0a416c221011a021c0458089012a39ec71f83c502da20b233ec67d1d4d4556043808909ca0682781c4e3071645522cec28d01163f542f7860b20be1672755c01d005e07aa74cc5a512591b262d8900e8b1342f411085890d9124ce499859886fb0df474c4e4f9c9e3c0c0c78eaaa44345e410f90bc9d4b063c728485390a63a92681cd031b21167606480c7011a022c2ce521f9ba616146f04ca5811602246524d7989c60e2c6bc8c90a43b047466c521b811602343ef49378b5e0e4449b5219846a485e130921581d202a2909c53703b232428b3c61322cd188e34686bb00ae188a908cd330582165a907c5df0b01483630986110b0128ee3298a3a8f33016c3cc83988dc717ac15b46d78dae1b8a905c0e100e92f7e5ef823e8e0b436c38252098a523c7a903c0e322d52f164a9810b178923ee08588faa30f011c8c343038c5e0c0a198c29904420cc2311c235047207a22afc6230abd2c7e30a8b1ea40b0c1c14b8d4e9db315c476c82eb0c1d3b6613f8ed8a40708c41a0520180a202ba8ffc4e3071611da8fec421083a31127e5c1a91f9547ee030806300ce365a8fcc40b081e3e828fbc64d034147d601b802f005200845f451f3889a47c6318813f0939043e077810ea3df13840c040e78092039a8a0d14106ca01e2649c14919254186825843f20c147b609f8160a3cf10848f1505f8a72417a720d1e71c82063c78448378bbe20da8f5c4e508f947a62e28c44a3cf06447204e3d8322062c71e4ed78bfe3b5a8f2c27f04111dd620c87749d7309f41214e5989c611fa722ce45031e062c72c4e459c8a06447864ea59d4a389a74dce9b1c393a9e7158ea7031a3ae2756cea3031a3ad2752ceb7031a3a9274dce9b031a3ab2720ce55031639028f1c2830ba947863288968a3bf34ac11d4ff7895e18741868ff6a3bb107478351db8ad6082a8e9c6350b0103362ab80cca3a321541e051cf807a01d20aec75509ba13240b2851f02ba11e418d81ad020205128e5c29b065d472604180811c7d0ac601b803505621dca8e2c3c32205470626e90788eef03943bb4279839609e41044c5783ce07f43b1c29f062a015c164401798ae0e9400880170ec546e61608d2f0ab1247e1d8891ea1cb0d9487251858b4246128dac10b0f5546ce09f8162971f178c5c751b1881210da8d1d0750072044c16450e9862e0a7c87491a2824f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4076828304fa388c70f82d915a9009e24d80171c2a004470e802705a638840319228804f12040134063802e385424080111c3a0b64013c063002e385405880ed221e003c7168027005a032c0428e29083a29d406b4063801e38b406580d50a0d004613980b91c2e041401a801f004e00b40198c5f18ba082410585671f45003e019800f1c3a018c13f923f001e3874031827f002e385471384890172385c0828103016203b40198c5f18ba04c434f87150936452404180850022387c71483a9066e156c45d82110b260bcc30740639c46389c07680171c2a041c098869f0e2a43fc0078e1d0912018c058849b229248dc9224107801e041c70e400f802e385400782d9037e388a007ce2702ee38bc2ae80171c2a122405880ed0936003c8a441bf802e385416991d482ef005c70a8e27091202c4076849b165e00d404180851c3e38a420f85910455053620b911a817305dc71781bf1c3a005c70a80811c4e02c4076802d019609dc24d822d016a357405c840b1c420534887422d82ee38bc00b8e150102389c03180b1080e107c21091d91c5238b438a836309121a6c1d141778936005c70a81bf1c3a335c0bb4229a26238a20bbc1771c4d06fe019807d093615ac0838e271c5e05de20c80171c2a020407680b1221d053616c9228820f09cc019923e802f005c08382771c5d041e00b82731c3a019407e8e17010202c408388f7093646ea083c0fd1c2e005c13a8e2304e2387c19582731c3a06fc06a80b1006a44d411685830b0a08ac71440179c4e08a4717814d005a009c065810701ae03641438e1d0162157420c922d002d053601680cb020e053471182871c3a02d40bb422981fe04040838c5f18ba15a41a34107829a388c1438e1d020e34f40bbcd5d04264752083ce27050e387424d81071c3e101c0a68e2300ca03f470b8081016203b406582291c5e108420f8e2d1c5207cc8c490eb215a05dc3c386b88453101c058855d1afd041e20382871c3a019407e8e17010202c40f9912b23b243ac8938665020e38bc1e7841d1c4e38b42ae83c706be38945f382291ab90f1e20383c6879f03f470b80810162101c1438e1d00ca07cc87591d90cca041c717912b224e38a4713855d06c60f1e91683a4820f101c07680330842107c7138e2d1c52134c0bb8363020d05361438e1d00ca03f470b808101fe02c407680330686053424d8c6521d60f1c2038421083e47647138e2d1c521994269817706c60cac1ff83ce878f053408080ff18be31742b4814d0ba2126c07e8e17050e387407f8101246a176403280cb18be31742c18ed30c1e163c1e34ed3892a141a2e8c14d093603f470b808101620a1c70e8065006a03fc91a91d90cca3194875834301da00cc71690171c52134c0bb832b1c3e17442c18ed2a02f385c11580650b0616441e3c3c71c3d319624d80fd1c2e0a1c70e8065010202c491a81f2829b126c0a643ff8b06174470f414d829a38ba101c55d1c4d05361438e1d01fa385c04088f71c4e15740a68e210406084c1ff414d850e38742ae806501fa385c04080b122564454893814d245603346ae45d1867a090a143c13718c9041e1e78329239902c605882871c5d02c60838263006608241348e1f04de388c7138107016e02c4131803305e23854105855b202e17446ae501798823416712877d1c35319601982088d370ecc9188d5c850f041c131803323b5041e1318027005a00cc0658e1d04da09947178e1f1a0a041c11e82870ba9041e70e82651c3e09ac711869b066e00d40168027003e4254682826d1c5e00cc62f8c5d0b1e405c716923908aa319424a8106a02f38741328e1f04da38bc2c88e290b0609ac711869b066e385c19480b701da134c0bb86a90cca3b4e1e783631c4d1a6e70e80cb005a098c682826b1c46009c06b82651c3e00cc145869a9a0b38741328e1f04d6388c1368e2f0162098c07680330196317c62e84211c5a34141ab8243059e0aac70c83590b1e144c85982f5238a3852682c26d1c5e107c7148e2706c61084716802704ca387c1358e23016e03b401a801f005a0ca484a83371c2e134c0bb86a90cca0f3c2c187a31c35335e16982d92475218e1548ed3202d1d6e88a8063093648dc70f866d001a448c1358e1d0ad634ca3a1c0750766389a389c009000a440c70d869f1a5e1c542ad87431c4d1c36207826f2255170e0328e1f010643c22e0c41900ce09a404182298936386486a8c70837b09cc149840b083a170471491310e261b3c0de8e1f04d216142e141bd84e6091420e8e2922621c3489a81bd04a209e40e5825523fa456c1a68e2304de16da0decd330416387c0de8269045117062ad85c11c3a174e6978e1a8b83156c2ae8cd71c5d13d637584348937039470c40cb8196389a066c07500120e92065c0cb1c3a126c70a81ab1c4609ac0d28e170102386407281ad1c5a01942e08d5d076640642ed840b2256449c27a80cd0aba174c71740cd83fe0e94109835f1c3638840668e248ba7126c70a8e1901ca069470b80810196387403281ab1c4609ac0d68e2d0b8235741d990190bb6034c068855b0bad170624d8e15029e13d22b6c3ab122d13d624d8e151c3206b471685131c56148c1d88483027a2d5224dc40b0196387470c80e50936122471681af0352388c70b8d0504d60b64923449b9c32) (ReplayFast.packedGroup 6 0x13748cf84e309ba09c4177c653173109c623884a30ca613742158c1704e2303429583771cae1d9438783eb012a0bba138c4dd0856305c2b98c1104e20bbe1468a2684e3186c26e809513be0bbc53d8e5d15c20c2c1388d7485df186c18686390f161e3c365908104e209348bc8ae105d7086c66d8b2685d30c3453d42e7861a277a143c4e3127a137476842839f920afa140c033003e07a213ec5a5046a0982108c653042218e2138c6c303f60852137c641196109ae2e4890a84cf41d416542478ec6469a116c29f062e3232108c5e70bc62fec1088bfd045a29dc4eb830d1a9508b630c861d17c6187c56c861b1802084445788b3027e130c1048207234e08b4229849c845b0c5c10f822980ae01340b0421f8072044c8a242118c3630042b9834a84130a7c18b8f36840b0d9411542038cbe0c0a100c4ed17ed07fe0858c7c839b06a488941cba09247ba0dfc6130f9506f66ff83b91c0d063e3228558800319048f3800082ef0a641988221049a063c15e4175848e087c15b412d8b5e1562083c4a91af9032e0d785048183169411a859a817b16c440b40b98b6a14b42c440b781d2014c055900f09dd018e1f890328077103406f83e709a605cc35490eb0cca19fc1e480090131006e26981748023069c0ce400f81ca2a62003c3730bae107c2cd400587a6168c622400380060b3c03181071c39000e0318e1d000a006c05e80bb1a7a35740078c5f18ba174c05b8e230006387c1348e1b1c5e466c0e1856f000d000e05b8e2300c6387400880031c2a34f46ae801b01b2003c06581cb025a385c3b6803b1c3643b41289192816f006c0318e1d0022000c70a8d3d1aba001405b80d904de1c4c71780730cda1d6c3ce4063800a003c065826b04ca388c70f8177000638540318e2105a600141328e1f0036004469e8d5d01b21db40208d0480c7001413592288023001469e8d5d0022387413582132475004600280111c4609bc0318e2e8023041c0088e1a800b48d40024011803603040e1820b0c5e02f405d8d3d1aba003c62f8c5d000f0bac0084005803602f405d8d3d1aba003c62f8c5d000a001c70e810705d60bcc70d81c3002302e40088e2483670a8416541779c2e04b619b906c800f00140018e150036036469e922f1ab900160018e150036036469e8d5d00c2388c0038e1d05b20012003c007020f466c70d40b983863402003c2cf0006385400d80d91a7a357403080059c36001c891910f0cda00143a140078036000c70a80d91a7a3574041800d1c3e440c3be903d1c4a19cc8b54003800602e470e40039c4e001c86d801b0006120406c8d3d1aba0ecc2058885047e0e9c7178e290ab620dc70f8265040102e600390db0006120469e8d5d0ba6156c71392351a19001e001801b1a7a35740038e1d0ba618b433680d9017a02ec0078c5f18ba45ac70d8e252336070c1778d00800f19b400d80030902036469e8d5d000e084c70d8e2102a238ac1de916b1c4a1df470f82651c4e102c10040078036036469e8d5d1c4e0ecc64540039c4e003c0658145246a0b3c00d80d91a7a35741d980031c460bc41738e1d1c42084c645866d0cba001c00d80c30182041a001c01b1c4e003c0658145246a0b3c06180c10006387405c81078aba435c71740b98036036469e8d5d1c3601846208e250efa05dc70f4003803638647138d3d1aba0ecc00780cb028a48d416780d900c20ba42e98e210ab6310417b8e251c523444133866d222a38bc37c80030e19009e14f83190591006e05c8e27020e032c00d8e29004e387c0458d1f1c3a34f46ae91310e2a19dc1d9849b0b6e09ac71183591c42084c64540279c4e041c69e8d5d003638a40138e1d04ca16da013ce27020e34f46ae801b1c5202e406580271c5e09a42db401b803602e4065808d1a3e38747138107025a38bc13b80d700d638540d9889d1c3d06ce2058d3d1aba0ecc24d806104ca07fc1098e2106b2388c16c8177a46e453c3e7412d881634f46ae83b30936041c030826d037e084c70d8e2106b2388c0148e1f0b8648dc89380cc805309c4920401b8172032c0468d1f1c3a389c0838d3d1aba177c717826d037e084c70d8e21051a41641ac8029003601ac71181e903ca385416c8573062a205205cce27025a05dc0838d3d1aba06cc70e8e19017238bc21081bd1c5a1c4435a8c70817334f46ae826d1c36094470f85c10b6e02e20dfcd3d1aba126c3ba41bd9a7a357420f8228836705dc146864d1e0615ac71781771a7a35740de8e2d0b82387c1288e1a82ef041c06a84f1052638bc2ed81771c3a04c470d41779a7a35741d9840704da38642db8e29083a38b43ab82050e5504c6697919b0ae6315a096c0d518be3174096813104b6386a098cc5f18ba193a083c1071c3a04c42ef81768263041c70e813109e205de1018e2e8263041c70e855b0af6389c2ae8e2f1c36094480a8373083e1f7a083c55b0ba504160e6820a8173439c71440b188160eac3c040639c3615ac697402d8a661562013c2810ad63a7200bca410169004e03481b2802309cc713820b0ab615ac717840f09363102007ce270816003c71680110936009c71380171c2a02c4076802d019600546ae80b5083a38a40428b2e8023009c0088e1d1c4e005c70a80b10936018c717855d002609d47114063804e004470e80171c2a)) (q (ReplayFast.packedGroup 6 0x14ee00c853a8d430064350426b803209aa1cdc0190735386e00c8fa2851f00641474be980322fa2630c01918c1385e00c91a29c0f006488b4d7580323e124a5c0191295334e00c8f7a98e7006483a4c5380324142618c01921292dc600c8c52904f00644134b51803241623b0c0190ec12a3e00c90128bef00642fb40d78032035a01cc019007123c600c9000879b13841e6826f0141232616d8c728b931c3c2e4889c914703a4056489f8c2e09ba447c2692245222e5478ad690eb16c43ca48718a5230c466646998a721a62417c4e72355206e0688803817e0a4a3f6c7ed18c51ffe6708ff5004d1fb66ba87668fd300cc88647db846a3f1c06047bb96a21eec5b842db80320b6a3ebc5ad20551f462d4902a8f8f13c46b647c386be0dfa180c5ad060114462d1830189be350a16ecf410a263e22036c2131eed01ae13785ee80d30fa400d401980d200644648511060101a6478801980320c1470b87c70fae0b7400c83050fa2128c7038e170f8e222c034806b02b60424261889f087e117c39a81b919a60a343f4806d10360c1c3e187fe80db00641828e170fa2128c703888b00d201ac0ad81090986227c21f845f0e721b7c036834d105e1f6c30c87fe8fb700641828e17051a1fa43e884a31c0e222c034806b02b60424261889f087e117c39a81b919a61f0e30b811b03ea1f0c70c88708f8f01a40358019060a056c08487d10986385c7038cd305ba0a34451888f0fda1f6c753830d0e6a200c0dc8617023607d43e388751c3302541274e17899a1f42703c4c90fa1330620583a2961716bc58f47518eba1d9c8a386d30dbe05da19cc60f0672477a13dc4470ea1004e19081231942004c406907d198212fc07f816189ee056a009ccc10c1a048c190907d20d611ec009827b02562f9c0b0427b82463284660860d08f6016c152860110da381c01c83891615050613d814096172c2c6504e1581aa0d5a585c05b03d22c0e146858095ef2c2c57b842d16052c2e214842f1615381e1518cc0991b14a46464dff8986148a1becdff06f9060e3cf916509be060a6ffce4f0322062c71d4dbf8b2a456a6bfc35506b535f609f815e88af137422b4d758da642f26aecc1516d22f0a6a5c6e3021643ea058c3e9008a0eac1af80b10e0a0e0220bc4892492105a69ec07f010a3922688c08120ad34367b183e91cc105ae80382f2825f05ac0974d059eba3a0c0c68f2e843b01140c6821c91ff187447f4d01810601fc0428e7a88fb400423e414d8102053220cc067083244a266bc8bd08f50c5e0468cd7062d33a63288ba699af0dac67d48ed8a72183a24dc8ed09360fa471b4ccf8816103c2048ff8999310842834001800201e2658c7cd24461562646c6ff0a91322e18f862b19d131c61fb8c4e912f030420f8c728a830e8442942338b4a15041198596866b069c19a889698cb13b45af4c5fa10618e23c2c6150f0931762538bf898ab06ac1ad4c458f0e06725dccc5503392e4e041807f1cf12cbe07080db1cb50fee11a918480bf100402f83fa95f7177c8c24ad5a3fe182464846598956111c27686589533113425f84768abf14b42af4a4d883e0f62520c941096a24c2094c035004604a2366c16d08821b348c149239492248c0858b1493634124911479b81b61e6a2f1c60b0bc526b614c8d4e8f7303bc3dc49a388ca351430c41418c0217e4303860d028103fe07f923c9217040c0c248ff8c3e2b3a47bc61509c623fa45ec115024200e2459d09d20b91d0e2e4874284e313941384417882e490a43ec61510f922be3218f8e913b150c5dc40a18a8602821e5c3e507950bde32082f68adb102c2b6488584a6428a422c0eb1e450e1627183848b3b20742ce48378b522bea40ac0db239d1f3e25f91f28f97107c44e47b389063c5a3d0c6350f651e762cf91e88f1f01fc8e44787834a429a21cc41d08711e0615590b28efb167c84247758b4e36fa3b6c11d199d1cde2cf873685bf0c2416f476580ae41da05bc259016d17fe02a836507e20e5a13fc5ff108906f60de83b11bfd06f60de83b7077a37ea0dec1bd1fdd083e13f820e8ec73314825475b8b562c7a3a1c7430bdd1d1631283a10a5207ec2b047438b623aea395c1b9049d075610381d48ac718941d0856289af110483484d70e2f042489647138a6232421cec62707391c3e2d88e968e1b185465c46f989be1492371c10b08c91ae62a387c10c3116d66138c2f0b6a30b2354c62d09390c5e18b91a3023e41f234dc4e308ed19964ac87cc8c330a6415e45e385fa0bfc13f81048bb3154c2bd45d78646174e16386010c7d1746073815a8b93168c75d45c3869a0a9c646402d8b4200b2114c13f211a08a482890f883db1d7c84081ed0a8d17063af90810dc6151a2dbc31f1a69164e072910e8b1319444f945838c6a343a00ac40b002915be14c8b92840b107410244f187ce37f224dc8ed1df90ffe1ff849b136112e61bd8a4c893726b41ff837513450ffe3d089ac879f042c45e43c984560ff21e3c321058d0e9e20b8489075102ce25c87450e2e436c35983a3016606d21a3c777216a1e32195c0fb19910c6627c852285ef16943ca42f381ee0602143c051015109c613884e3050e132c5d4428784e20a1c2658b82850f09c426e842909963062138c4dd0c6a466427184dd04e2194c7d34271850e) (q (ReplayFast.packedGroup 6 0x479c2914ba58ace174c71b85670946174c2bf87ff0a6225ac25185d3101a0c848278109023e055433a830117ba1c6c4e58bf88e374854190871b0b5e077c13390c30d1a3ae413049cb887e117c39a81b917523864519424b88be1cd40dc8ba91466426404a824a8fff349c3ff8c9518411ffe21f8bf884cf0c8438d85af03be099c14581bf072a0d9463890c30d1a36fa2e9c3211016133486a85d28acf159c687475d88522e922b3c3210ace175c1ce837309ee1d7487b8fe71bea2db41da8fe08ebb159c32a85d709ee0e745c083210eba30dc2ab857a8ebb12c42558bb08acf0c8430b84a30eba469c72e829f0c5605540a5867505fe07c469785670aea183c21e8e4b0caa2e044e082150d821d7c3988c630ffe2f2a3aec75d12aa1d744b4842f12611d764e5875d0aea128c725cb6d176f2fac6068e4b178d1d7667183210eba41cc150868d06a2044c5db475d8eba402e32a8b809c2b1954100c201180d357630b85711db2466c30682c68ebb15d42178c1f0eba0de45ed49cb8642272c83982a10d1a044c7c78351176f06043d149cb86e615ec190880313961c6c2d781df04ce0a2c08f82870a9e0e5486183651b7d1bee80586fa962303548a148bf835e3854065475d90ce1d743a48b11117e441a588cbb1162245f45db49e3810e02341fe49cba09e338a4e0c9c113c6392c4e54bd182aa234255dcd5d150d16d62da90b4937f2aec4df81fb17a135766ae88e921bb128c3f7907b0bae435627b9071864241744064d5d9aba23a2827c6bb059a415c27787f09abb0c8466e839d0bae15ec2ab84f7186e2df266ec4cd19b934ee1bc90dd15252da619091a71cba0a7c0ed814b1f1e449417f4b678caa2d9a5a7c6551825200e1ad90c504ea200a090cb691aba2d3a08bce3f0716045a00ccd791c7e0e2c27185ad20e2101402980192426029c061822b209d045671f8d7919220454090828e84cf099c69d81df0e360b1c08f90d4a173042c15f470f89c61854387447b8c1211ea65ac5e908c50b2e045808704c1099e0ef85b10596099c30590b884cf077c69d82cb04ce182c4e84bff97fe32d234dc4bf089a1a6a7d3c4c30df12d5e7d38b56a1af12bc72550d5870e31ca85ec5ad0f4942de1f481eea16b0dcc7f3410f81ca043a859c4e522cd0a6e31a829a8b93139c2e441cf8386073a098c28d0261247e072891e802b038400a45118c821442457c647115d34f60408d3c82830ccc0a040ff85da03fa1c2c44f0709054e322815304c142b632380490096068a10fc21f03d532262048c88a14f0c342684ad181e62b420e7c021039d428e2d29218923f102c48f509da13a46825f4d09d17d1428630586010c1a0dbc6428570a13f183c3b9846d22b92c261bc83771611425631a8d2709522fda6aec6351ab942168428b5f09522d4a842c4af096a2ed283cc2050941109e04e8426a0ef138462180f7034141d613a90a0a0d706bc8624cdf84b2337a82ec16301ea48f282ccbf7088e301a752c6df1ecd07fe1e281fe81eb059407a816280d7190c0354e9b8c8642a40354b47968e12cc85b4e3d9d3638f47528f049e23187c78841178c12045c1474d4d888235320d9c68d054206ca82bc335034e32d665a82c8a0a303940f7503d98aa0d6c0d784a0a03b06bc0d5849ea03302fc0618b50a02f034411e884b86a2212a809c5e90a95403e26486f8a003059c04781a09feb18d46c24fef852e393a5d5c0d106a22eaa7e9c2991c9d3f263298ae09a970a646a54fc78ca6277a7d3c4af096a2eb27d1c35116a13e3e0ab835a8203040417e4f8580a6015c0d14f7b8c6a349a7bbc65113e1357625b8d5c9ed342f40dc87349ec723c445e87b4822f045c8f54f5d8c2619042998f929e733a4c79c818d1ed13cbe699901d0b2d171e2e38f069e570c6c1aa813b05f12d1e5a38bc6879b190c1e64f23806e008c0f44f17803e02aa0e9c1d30b3128ae4ad8a2b012a2e72781c0bf2201080e153834d06da336c65482029dfb18544788e1a96af2d5c2548b4a9da7007c04f8bb89da303dc0c24cbb854e0d3465d836c824f0c540934e818556454a73dc651183d0cb685e86f3065939e609b80389cc30d5406b4e4f887e042c8854ad788a61a82378cb830537393c5538e3705c20a6c58386f12382467a378d19f16a624c45b98ad7094612a45af86f907262d141bd86f10686203452a8e578216221a378ce5723961bc436c91b514aa2034190831916a2069c7954ad792622d4c30f8e6106862b5c84091b5101a2952730c9310c3e2b5c37791cb1caf05b45b2429b8536393e553830b13551dfe1ad90c5035e397a14dd19f1c3e38dc553861f160e2dcc5a9829b0efe227e25186368eff1dfc62f8a548eff138444f8b7d0a5618e43c5877f1c9311045b24e3b814a139c0d04e379a2a2e0a717c5cb0b9a035a716c29b1c57088437a499d967e07ec4ce4e29852e3f1237ac3c5088e05b437a84da80d71d6c30a84e500d506ce0d987469c4f05ec6304e259c4a0f9c1f28e7c9c4b3f4c1f48e808f8f1f1c6b8c3e507d235c2711cc5305fd38860d3819e9c3f139483c41b383020bcc14081b295471944551447d954619445524019803211f218bc019062d335e00c8cd68ecb00643b248bd803222f270ec019213d08a600c822884cf0064133421f8032087a195c0190655) (ReplayFast.packedGroup 6 0x15ec12d919b06221914303864719aa3e3c58884ef110619762028cf88623077c2c0857b04b6466c0ee81d7062117566718161a47a0582188c6270622335430582a50ae20a142ea90a120710c4619081131f1e09d41ab8bcb1aba031429d425b899a075c159813315760c841678e5d0622052c7c786e722b2415c87984ef04b6197444486ec8cbb1e5418b83fd09d10fde09685af07ee193a2b2c65114610fde8ad805507ee485224dc4f70e3504ce09983210e3613dc099430186420b3408f82c705461a34561856484cf0c3c35e86e71b221de46d3424b8cba1a94125830f187a0b4c7778ee30b0a3baa125c6e90d8a1acc33989c1174904ce1908133058e0b3408f868d1586092c8e982670c0e182c180441784260c2c0368ee11ee230f420b426786422b0c31a8266826704cc5ff81df0936203413a852314ea0a4a24dc583049504ce5ff8321049618d4267880d1c1a044c0ef8275052602fc16190430aaa04cc8638d4318fe431210bcaa308c207c66ef8c39061d04ce5ff81df0642092c31a84cf09de203413a82930aaa155c815857f03c6383408980bb051e2a3c06c80c302960b0c084904309460b3c867862f19e2415c17f81f114ea312c1b7843d1eee04cc3e382170d821cc422f8b8882671424698813309362d12099cd73008201d4336867321e61ad4353813303763c4c2448f0e9ae735a440a866d0ce643cc35a86a703763c326b4ce771d0e16147454d3187722bb446791c501e63cd479385851e6530e636286730dd21acc0dd9207119d2ffe8e9824a938306ec6f180dd187235cc2c28d688acf09448714267899e0dca125c567060a092c133871ba0420b32133c4f70497159c182824b1586099c182837284cf159c182824b059a047c133857f0b020b1c303868d158614c4267830186021c6c4014565a17a0e1c1708e168497099c2b38305049616040ef85550afe14c430b8d0f101a09d48218e0d05260b0c08980bf19e215944018c7f1d2d1596317857086e7058c62a8840849713bc2c081e30aaa076c0ef85570afe14c418282b304e6466c32f8293059e397466d80bb017e030c06c831102122ffc70b86e70dd229d487986b306e61424406902b1896148c178836f094610f4125849b03761a9c71c83e91e19092e5c3824b12750dce45284cf037a24bc3e98f3884cf159c182826709ee34c2133c565138215ec1b98567060a0b1c561868d0c16181c166811f04ce200a68fcdcb1ba235946e18dc90aba02c243fc2131e7a398c7b78f15031a21fa189c3130a7e0d9432ecdcd1ba216146e2453f9b960eac6e4431398ba0d945db853f062600f43738e331cca398c32e918e98bb377c29f803d18b927062b383050aca0b342eb868d15863e3c5e589c098cb30f410983130a7e1b9c01e90db1c6639ac1d38e6c987b0ecc7b84bcb9622478a4e0c567060a159416685d713823e3a5dbc2131ef23dac2c28f7293830c1416386010c2e182c30686071db11f4e5b28c6516d915962b28ce28c7f2e0432a8b6c8acb159c1828daf0c4e18fc2ba82751c1a0b0c0a585650fa615ac678915705fe00a417986788fa70c147068113023e216c29d87d3051607f46bd47d3860a3834089811f10b614ec4d582c304ea13bc31380290526075c3e980d706aa42442b847d38ba60c14706811f02260424313863f0946156c30b82b30192034c20390390a760d740c08d7b0cf207c416783110dce1b1486d8673074a1a0446f860f087a27043608217102a2cbc61e8e848acb159c1828e0d023e044c6d785750aca02ec145853b03fa33c46bd45b59bae0eac6ec45658ace0c146d786270c7e38340a582c304ea00a42da85650ad60bfc3e991b7218d1f4e30b860f23c6034c34786788b6b09d414981d70ace0c1470681131b5e189c31f814b0586042427785d30aea0acc3e982cf22b20bfc1aa831120ae1b9c87985b507822226353865a8b6b174c313863f09460c5c8a58d1f176e22242da88d2976f19545db49c18ebe1cc4631845f179619545de47d384ea0a4c0ee80290c4e42443e986030ae11f4e12283050c4e18fc251861711be35ec29d808d0136363c10987d31381026e8fd8d6d1b7e376c3e383ab008a0b5c04d8e0a9c1b0b2407f815a9b5f159c1828d9f828a338a0a6cd731b3e36bc7058e1301be05320a2c14519c241720a2c57b03b6078c0ef8275052602ec70b8035017e13bc2e985550aa2155c30b81449c0713bc2e9857b03c615540ed81df0aa2155c182861719c609d414980bb017e385c0de8035028b18ec5b490c7028a1e540ad82c30c1e379e274836b07f901ce0398ddf8426363e1dc83b31f7535b66b683ab1add359e6b380df1b1d36966f38e110b0a38326c7cd8f1b4a37640a68dde8f4f1e9c5c04ddba43e376a6f1c0e1037536fe6f18e030b0a37f26d9c3b915d901ce18986c50ce6038c039453f86261b14339853f174b1e6c5d24d8981ba06ea02dc05900b60b32698c5d702aa0b3262ec0411cd12e961d98e5a914f362c6d988a71b411bee33d83ab0d01118637d846093ab0ef41d88dec8f0b16b43c242018402305a4e5c9b5078a27523ffcb4521962dca2dac3791b123a322b3c5670ba62e9471b85d30b6a31745ee45b5864220342e987ff1a6216d4180853117ba25ac5fc904f0212047c38d89ca8fff349c62e87fe986f)))) (q (q (ReplayFast.packedGroup 6 0xc8401386410c2e338c31d8069028a0b0c29c85750c1e1b0429c85a51d321d841b5859a826301641cc4069864238341ad40278642126c013405ba33e2e0a013c32100d2469c16682c7054a17540b1832100d20b3416382a5234e181c02d85e11a86175408f8291051a029c3468d5505461a8c2ef80270566133c7c7851b0a1205343c78b1122da06cc37889ab0ae604c41fb81c88037364c6f98ded1b5235ac6f783e7003507263528f831f1615745ba4131a3f61e3c6e1813100da2edc7708f7109122d6a0d9c78f23f607240ee83f7036623446fa8d6b04ca0cd20eec24b13dd06ce1fb816187663e0a098cf4b1f7239bc7d4840f04d20c4a039c2d304cd01a6190806920fa0b24152816080d3016c2f08027022601a40a6814b06420d6c1b9834d20ad01a602d828d00d2052c190837306b60bd462a82c30e8e01cc02b81dd022604241448c67026213bc2ef80270bb61b1428485230fa2124487e8507080e06cc2c987c716862d0459c8b3b095236920d9c1b31bb614046ee46c5851a015c0ee82c3026213bc2ef85e10c2e229442d86871a86119430485710afa379c547446580ae40dc30787650a6a07a20d9c6c51ea23d347aa8e511e920d8406d8c8880d30b0c02d828d0e8e01cc02b81dd02120a24633813109de177c2f080270642058c26787d100d206cc24886e70a121e3c62583df080e00dc23281e903f615cc5ba8aff140e24ac5ac8b3f1c5a2d82373c5090642176c62584070b27084c2c980db01c239522c9c43b0e4e445440a92071cf912464d3896f1342267c4c889a91ed23a9a0d9c5090cd2350c28d8c4b080e06cc6e98de104d2359a0d9c78f0d8a3d3c7828edb1ea63d547288f4901e6122406d8cb280d3016c013832102c6133c3e8850906b647ec3c785df0bc20a342ed88831a86146c21186bd16a20d54378857300d226ac37382650f8e2a6c2c9849103651b9e37382131eb23c2476e8f5b116a389400d46e781c2378c35986b7222a1bac40a8aab087501a603486c51bb61f1c5a040699e9e3c1476d8f531e9a39440348f508d8b03846f186b3222a205403a80411ce11af6428883b10421f843d8882d10850536190835b02c6053426745d5a47a46422c9cd631b82103c06f81ee892309940328d0109220b4c6cc8d9d08264142248cd0108ca2444555840f081a063479d446580ca099423283131b16368406f8d1088cb358c6b08d5f01ca344204dc2130d7a0c3c36286730f360ee473b407380b60a3402b81dd0586044c09884ef0bbe17840138321056606f42678f8f02960534039809a83bb155c0ee409b813611820a6c855034e47bc6a1409b826614248fd828d0512319c3a3878f05c2026c6b6826508660c4c2038b51035e103c0a6409b8266026c212c2d31b6501ce02b805b051a0a24633813109de177c013832105660b3c86790570f1e01cc2be8557026611840de8065099e052c5b485090bf620d428d809b1ada09940a68433066b103c189c0dd19010996132826d1bd10c4637386e921e61acc6c488a6813704cc10981f10d7a036c0708e5280e70a342b9862f03ba0c440de40278642016c30b82b30c6a174c2bb8579004e469c163868d059a175c30686070c020a9415182e10212047c2518f8f0296465c01c828d02820cd414885df014e01cc5be878f01360dc41c983e3039226fc232872f0e760c4c1fb88d11b8e3b9478c91f90922399a1fbc2131b4637146c68db123f203cc13282d30b250c4e4e489d913ce274c21f84ed20fd072661e8dc28137118462e853e80e718d403989ab117e07241b287d3084a01b404d8dda8393072404d8ee51b8e3e047a08f1923f2399c1f484908137084c6c682d3013507266e1887f1ed901ce039836506261a92039c31308c1009e02d857906420a341408073004e0582039c05b051a01cc86e857900ae07745be8579051a015c0f48037005e0a042bb8d2f064206f409984610c763e3c18889bf03920fdc3218b110ccd0fde30b825ba0621d920e4c28d00ae07a401b802f02120a04277861711060ff43b2843d08be1cd437f8ba306ea1f1c2a6821313c101ce03984a307ed06ce1fe8e25133901ce190825b00b615e42ea832100e618ec188828102c305841ad409b93f62a7c3f68a8c80e70c8402d863b0af21754188919b0c6a015c1618f8f029607a40ee876b006e07242ef84ef0366185c1598b1107920f6c441860f087a01cc3ff8b4b15f21fb45024073826611840398dbf01361bb43f68b0880e701cc01e80411ad11bb668187c705a62aa22eac28d00b516d6190849a80b70c8402d871b09ee016a280cb4d17e62f5c2538b7a8267363c2da405b8266016c1fbc32104b733841b94133826623a202dc05b06421a348d3880300b60f1c151860b0c0e0c84346861707ee16040998cdc83bb1f9c1cc405b8642096c02d81330c2e155c2bd8581073200dc01a81e903ba0614280829f05861752280c39906ca189c46f86ed11021404602425b826645ec099825b16f62de42668b6684b704cc12d87791852133c27787d708562e823bcc25b056604cc55d85751c05096e12d83210ef206ce5d581b28ef30c842c0857b0c4e1b0640183118642397414f8c5702960bfa12dc1df0af6160412d81dd8c4e077430b864320e6329415081131f1e14ec30783510d1e1e8a12dc1df0b02) (ReplayFast.packedGroup 6 0x16045dc8ce281373dfc039c321003601cc472809b0c0e0b1c10481130642026c116801a8413077c58141138642026c2fd860500360d6c81e90c68137026c03983210036130c8d9409b81360534148828900e60c8400d835b0986058c18c8a9481370c8400d807311ca026c10480730642006c08984c302c9044e04d814d00e60c8400d86170586015c4068275052602fc10f85f70986044c0b18523092a119210fc76b0502130c1c18678813701cc04d832100360a1440684c3203a092a04dc3210d1a200a039c01b0fde026c19080730036087c146822d8c0e0b1c2778661045a155c1f091d1031a191c322867b080a0fa449e422d8c0e0b1c164805703f9087e04d832100e6181c1638605003616040ef8013045a04fc1aa81632116140c64f41d78c8e191432080792282197204dc32100e6181c16382c90036087c3f285fb0c0a075c1eb841d0135087e00d87ef064201cc30382c70412190c401420983be16020ebc685233601ea039c01b0fde01cc8d3820903be075c132801b0c620a7c12386170026237c4f190e9053e185c723821e865724b419a4209803601cc8d3820921d10c062d18c8305b50826039801b048e469c687857303fb07f410441f79f8e27ca039c14d1a1e0c8400d80730d760b2430686010136078e588835a813740f45a840739a1e09940a681e3065617f419085a9051a006c180805709de21941448481056615f40ed8e17070e177c65f83ef07a22e2c0fb8b5106b63b4462a81af00b61e3c04d807286570c84687814d03c60a3400d83010afa0b0c30b85f702261192180c01b0d1a0b34163860d0c020f5c1ad903d1622140a0f1c01b0642078c18082c9058e015c8cd832b0066177c1d34301803618b4305835b0bbe35720f1c01b04ca0c8418081e30592015c19581db0b01078e132830100360a942c081e3151e182c2c08557197e0f548cd83a704ee4282201c3f70fe10c0618085808657185c161832b02261a82132c01b0fde09921ebc3d7094101ce0de814b00e50fde42482131c7909961328d0e87af052c24b43c78bbe108a1d3c62d0a7615c2132c01309d217846a1409b82661184079821305a610cc0e482651ada037420688c280e704cc23080f305a6026c039439d8aca28ca1c1c5250a4613ec8f7436f89f613e45a8436b939627b20b5c36b077205aa1b5cdf707663faa19ac6410a720c8a188c85310920ebc722800306220634751432398a22b5c01c43119d6a0ebc75b430f8c8214e443e42e1806a0e62133c267085210bc4d9426793b610ac4d7406988ee19342ac401b80360c8403484f70599006e08d801a8497469c3468356842f2dfc5a1842d16d501a600d811b00d1006e009801a83ef0a846ad901705e507c62e2869883bb169c29b855882d70eac6fc403b93aa00ea0b0d1a907b105160a28dd481e72bb41dc80f2829b3294170411f84ea0a4a079c3ab1b2d02c66ef853e815f138c201401b8b6a006a013d05f230a15f200dc321004e006c05783c719421a3415282a3023e167c14685df032a06ca057c3210b3e01a4146835b00ae044c2ef81b30116071468c876b1c2e3e8c1eb884680531dac0d9401b8052469c00d907080773f741d98df08037009c01d85812436190401483c70b420c8434682a31942047c152802d1aea211c180921500720d74267880d1a86146c82b8e371942052c2bf856b0ab616041808321056602bc0b0801a815f02bc05840cb9eee27ca057cc65082e3dda01dc0291942047c1e382a3054a0c8434691a7004e19042e9803b0af60b842d0802d00721e541c384e88077156c0148ca10bae3e3c13a83c70546469c8f283210d1a415c0a585d30c0218d408f82a50c16009c2b885cb01960d5c40180c50b4a00e41ae80af0b36221401d89ab0fa63e2403680b080770f1c15191a719423e3c8f2814b06420acc0798bd102c236a46f78d6b1be600ec6c9414587663ec2079cc650163373c6e68d8d1b4636c401d8d64815f16943e583d5242d00ee079818d0075001e003859680530c840138641028a07740ed81e3049615fc6528e17015e00a41b940af8d7633ec0b5836c8053185c01381dd049615fc0a282a103c632940ed8e17029a0d7432086bb0ab615542a8855703be150c15984a3099e052c2848511101a350c28d80af219e1a8c014833701b207c44d5826703ee35ac6f580b11bd907de159855b06ba07c435d81090542009c3208617061e085c2b4836f077e11f40fb8311008201d433786730d7e0e0c1918d0518fa249a191d03b1e5a39fc77b8f59031a2b42188ce7d1fb23f4403f8418842f0c3c1ae81f123f60dac10b81f706220c5e2048b20862334f41888e250a890c467ab83131cf9085e10b8aa4861f3ec47db903b1f5d099e23e830b170507c6230813304ce07c46b68311061e0b4c19141f1826610940f84267826647ec6ef8d6d0866072403f81bb0d661abc89390ff04ce0c5c191cd950162365a18bc3a70d4e36b2133c1f7001d092e0ee85751b3d07760a282a1004e190430b85810af60c8c29c86270d76188c07c884b12b9072670083ab1c1106ce2cb8599011a0b6a0a6c6410fbe46141b58568828b0c8401386411a3205340a285810afe1f7c0ed831706e505161908ce3073a05120a6cd190642009c320814d0b0215fc3ef81db03be0c5c401414d9a32)) (q (ReplayFast.packedGroup 6 0x7435e901f04e309c40de44a58636125414888a3172217f4239866b094a3a7a2fec66b1fba37c41d9919e892b0d3466d836d0cbe105e65482f880bb18d402e81ff851a15fa02ec05d0c6a343c24a805d0632105c45182e30c6a169c89c82890ab2082c3059177225e308c2678e9f0cfa051c0de919e80bb14ec18c841700361254451847d05c6169c89c82890ab2082c30585fd0a6a3cac74082ff02fe0f7c0ff814b029e01720ffc52309d61a9433e8147037a2d145a98b6516fa07fc52a46a5926224f47448940882f105c31a8d0f0632105c00d89b105c618d41488b910b75105e29d83192186006c4d8829105122e44105847d05c640cc441835b0c26126c0ad82ed05ea153c20b46a18ca2239c69382b912d1125623e82e30c6a336c39090c30a6e1252118c64304623bf225dc4dd0a42149425d8a748d3b18d432888e71c6e3ddc5fb8b3505323fda34cca69061a27120eac2a903a90906120839f10c51a3609c857e8cf34704687466b9b0e0b9e32982e68c4f0c344fc422d82aa08b22ebc34d1b69157e27090771a59017602e80390d7a0c443e4449b898635f223ec2e308fa00b42af838924360e4462985330c82224c24d85998ca6467c2578bea8937126c2b98598893718d42af857f0bae006c23e82e30c6a00b42af857f0a6619041c4921b0722314c44987a10c4e1e2c37785a102722f9c2ef92110cd60c6c8c2821b0cf23aa4186849b18d6275c0b689028cf313f47f28fdd1be20ecc3e9466b8bbe4614016838907220d3411c909d1181189e31a86390ca617de1738c1c8b9b128c2e688a48bcb128c45289b1063647b22e6c31b236516ee0b284cf027e056a2afc6350abe04e42ccc47d0b05157e2d086410c26193c23e84e88a7718d42bf447da38211f2250c30506b511f6171847d003618d418c85a1005a19043098be1051614cc90d828d094226c42bf8be70c5e0d6c1aa8e2f0ae221ac0ad447d863211f417190cf0c6a00b429985a10afe430c21285cb0b9a3c1c11d859a88fb44e41718319219e11f218cc31b05c7006c17183190a750b8e171831915dd126e4cb899308522642171c3191eee18d417183190936387c687451d8b5e14dc147809f22b5126e24d83190b05126e171855f0632126c7b385b50daa128c3a4851d0ca213ac5d38bdb18563534603455f85c60c642c184b38b4219043098be0895312cc2da449b8bee0c6631a813905c70c644c7831905c6006c2cc431985c60c2c00d830913050b8e18c82e3158219ac14682e3063219ac2b99139041a228c4e28b89128228743138bd4888b006c53442e3888a12d41718aa6888b1114171891d0573042c2f282b90c71111600d8a4705c70b8c00d8ea900360b8c487801b05c6187c22286390f161cc4254897712ea0dd424d44a9803619ac1718319227211142b9820d051a187c31c878b0e62228c52e89f914aa2a14826809503f629cc2618e72888b006c221c4b514a90b8e18c82e3088600b41b88a41096a392431642e38cd60c6417184438c3e18e43c59081236a16d448142e3948212d42b991b50db61b543838b7d0dc212a425a82970c3e26ac5bb81fb0a5a157c78f856105c616ec221844522fe0e8a335c65115e60c647bd801b0ca22a2432889690c3e46d436f87930c7212d468a465d8cd618e229dc6510a7518b60858b952369189e0fd80951cc517de00d89348baf184c016846f04dd174e39586da8b6b187c7508f66863347042e985b5061a0c2418c45b5803616d41858a3a8ba747048cf85f70bae174c8e085d50ca63f247b386db0d8615cc1de821903f630422fbc5d50ae6174c8e085d70ca617dc31c878b21023d9c7e445f78c36187c56e45d7a382006c75445d5a382160a2e9d1c11f8d16d6329897c8b27164c1858599861a291a2c9c9830612263a2c8c10b123915a686c8eb08a772bcc1848a888a0704344a644ad96da10ac5cc44a58fe2308c0ad44a1a146015413e449b821a1b8c4bd44978ca2048224ac5590b4e15fa0b0c185219200cc068823b02c112462cf81f088fb065457d44658ca22f6c4458ce88867194459a4425a30a211c11d80d51e0d10663208418842f16b410b44198b4214cc10b432b8b4a0caa20bc5a7042e41242ac440f897e325a1f7c5390ae10f5e1e980d6854b330c08d832119420a941ad8bb907ab014c66f43a78caa2af21c1c21b066b0efc3ef43198ca6261a140ca1f012a2e32014c28100510b5684d8b82842f0b542ac41e3842e1eea0b0c16103c50bbe06990c88497092c60d40039c8a3ab400142d58ee61a72164c26b0b2d0b1e1a08f8d05e50b0e21982a38772233a150c0d11f310a7e5bd8b43078a2d8a132d0531081092e5948221145108b607381a2843f16441204217842e2f341ba83791735085e1bb8379170d08265cb821683d3190416a41e38b3e1df42ca41df895a223446284a5114105366048ba9184243845ee411385de2ea205bcc19181213b45fc401b8642006a039c5a70ab1006e24d801b107e01ca04dc5a3000d006e0398c3300e60c8404d828d0036077c776409b80e634dc03983210136185c08982cd0aaa056c05b8c448227046c039409b80e6330c04d81131e460534039832105420b0c639805303c62d44008835a822701cc661809b05860a8c0f48053054a0a84089401b80361fbc2c0411380e6) (q (ReplayFast.packedGroup 6 0x11942e0878a88cb2e3c31c40cf85d607c437c84a3112a18e43c5875f198e20742738543019e0284543877f10ce31bc1b881a908fe20da067c6f90b52415466384e70c6a07a439b85f9019e3f2c7d3850723fa15f2067c81d20321dfc63781a9019e0b220f8c5e70c6a343c0f884a30c6e0baa0f8c5e70c6a343c2a185d10bce182432885a50e9e07c423246098bce24d22fed1830e2e4602221c4431c0d080e0d48e5e825b080c096906c8bcf0a342f2c5430ba3079c0ae42eb8036164c175444384722fa2175c01b05d617f42f386531f9248144ef42eb85d617f42c142eb8bca179c2fe917305d63fa42e8865320be2c9c10d84428bfb0bac80785e48bcf17948e08ea88bcb17942f1c5e31d5117962f282eb09be17043c585e70bfa187c5d986388bfb2b042548aa68bcf17043c5891d0c3e290431c45e585d6137c44a8bb314d218e43c58e3514a9178e7e4861f0b821e2c748863888ff10745a842eb8a86006c23f82eb19d117363a88c6288ff12ec08342eb8b260bac23f86531f923c0436d86ff1f86153223fc10708fe079c0f884bb0b4b194431a8f7715e6481447444bb851a079a23fc1070c6a079c146847e85d7041c31a82eb03cd118e1bd8462820f057408384bb234e0b9e1738ea88b233334536410780ba12ec0ae83052382041c186816321a60ffc481899b210a352c4e241078976469c02e8a810976469c0ae830502c629cc52e8a6914aa041c662872c8a7b26244bf830b147912ee0ae801b0b2512e63ee830d100d0a9669b82a483ab14f40ea4339a2ea0ce2254c4b50571125e1468d0e88ff349c159837b0a9a1d9c36f8f010976164415f44798ca20a3460f44438f22194c74f82db82da2fea13ec653164d05760ae828d088508d613e828b010e027c11a894b112e182c16d817d190d113e060889707b1110e02e91d283e318540f843978c6a0bae14688e6846b08d43ed833f22e2107c71341f18c82169465c415d80ba125c8d384a9088612e417585c10f16194c6748b9903e21d9c36f82b7057e179c084815d0c7107c66318ccd17462e7c2cf862f03e10bae25484b9092e469c22186150c6a0e5c3298d0f05d61394035826f164e26b460942eb897212a424b83971932194c4aa8095089e1d9c36986df049a45e4175444f8e5a467a1cbc497234e12a48e0844282bb13742518479089e11fc1cb804f02b912e624b91a70c6a307424b91a70952110c70f805d092e469c2548a5d13f218d42e684b90ece1b4c12688e70436336c5248221150e16d682f857c89731cb452a4443888612e45c485b50ece1b7c8bc90d3161916d6762854c8973110c25c8ff50ca60dec2b7851fa1a62c9a25cc51f088617043c584b90ece1b7c15b85e7113e18e228fc4430a3e2e2449e82b9096a2d1228fc4bb0db61bfc25c44bba2f20afc8698922897318242a6444394d2297453b844321c112a602e8497095218d418d8cef19da179431444a980ba125c8d384a90c6a18a451584b90636399a25cc4bb015912a64ad8a81179e178c15c41f18c2a137474b81f0892f006c25c8fc700ba125c25c84a90a1a3264329863514f62e645708f671a1e481436d8c130372190482f859f04362c7c126809512a912a600d84b91f8e12e402e850d1fea147c5cc8ab10952297228fc37b0ca6153453d8ae11d4a1d9a25cc01b097201748e089c513ca26dc4c7837b091e147a25cd1c10036017425c85b500ba18d41c9865f0c1233d467985e597c217842c045b595022b9444f85b48973006c02e85e509721e2c32f86090bfa128c26188ff0c71197e5588a5d17122d1425a85b48c130dec7a245fd80ba0e4c2fe8f951e8629044518e690b9a064444344b98ebe170425c854c8bfb241c4ff8a1713f22874085837b214e17a431645e595022b945e785b50bc712d45b944b98972292c52b44b98e5a12e22e8c6350ca63f2460e8e2918211736487809514b9171e75e92011ccd147e78089828a3b12d469344978c6a01742be44958986147a23ec13f23e23274261904088d7186c62f4417889a12fc66b43198a6616842cd85c723090b8e30486030bc508c666d836d1a66105a090c6512129017602e84a308fa0b8c31a8121027218dc23585af05161e945c885cd21660e441c48231010e094c6698033063111ae02e84a3024218d409c863705c6125424b412180ba11ac17181210f9e1662235d1c10243006c02e84a305c618d428e88a5027e226432881210b4e0a44235451d80ba0b8c84284a58636058a24ac31b023a1db4073816488d715645c885e48633147401c81d50afd08c62d787a505162e44118857e8487139418d811d033e068c3c385d0825b3c5c2af405d8c6a017409c8d0f05c604b4869831b0929080e2708e30825b18d4346805d88fa0b8c02e853104060a2c0968c4f1722090c118c5af04c2022c298812d0c5e184c49b83890462456c45d8f1b110634ac235864e8487080c2d7805d0a6204b41458c4f04c20a14171857308fa006c8618243219e0c1424d420380ba15cc31a8d0f00ba11f417182030632125224dc6350d4112562b982e30036058c34e41dd8c6a239c1868f7682c704fc24d84c32042058a02ec63503fe01748e086351a1e006c171847d00ba470418d86130b4e0a4424a84a50ab20774301860b0582177c8978f2b0c9e3e7427e842316a2) (ReplayFast.packedGroup 6 0x426414c86f482c30c140bf8007020a04e41188573020a14cc0bf8007027202dc27e82010b4e08ac0168389181225ac59b81610d7908ae29985a7211a442405a83d91e560354061821f9a2e0b22100c5a70716138c11786890f09070e50d8a1f120a3f4c500418f873e163c10f90d082ff001c6874105800e046c31440b98bb6343a05ac1c31e5d001e00385770aea05f2003c0b5000e15e40f34007816a079c2ab85550aa2206c4ac908d060a41ec31590cf10da1fbc30884a121260d4c68b8007020a422c14980e907920f6c44180b904b62ee205cc95902fe1f3435083f70172377c3e3893c820b01340a78e22817302e45c040b5a0f618ac308811b060a02d42bc822b0fde21b4867871d05220a24440818f020a3a04100841502aa2ee2100c20113c9041689281050042226c32380ab0341063e89083d7203e19840c7868884570c1405a8579023618ac436907b219e0d6c1aa895b11024324115916502aa0df2115c11b13ca0c141008213a24a0bc40108033109d0806109806d031f144c60640b5860a18ac308822b1afe1fbc436871d0af6422c1a98505052602d407482e70af61a84100912505820414861818e8403084c0368513095a0802173c4e70b5a35220d8c4e7036108ae182907b0c5615ec3f7886d1036433c845901506b60d4c14980b501d21414315861102360c14864832105c6056c17381290d4208ac197915d0ab21914082887f1a3d0cbe2d684011962191c07c432182960bc4350837d00da38544aa42e78c2218ac17186410b42001c082827f23bd0416082820a83a7256c0e98a80820b1fa408240b9969e19545138b2701723042135c387071e314a0e9c10b179d05f608d8177981a195460f411b8036046a0a6c3c51d1d046e2db811b05ce23d208dc2e70b6e046c545412d9b36153208dc14d0b6e0b9c182811b051a47046938e3702c634ec5fc411b829a16dc173830502ee150c0f390d30a120b3c0c484e106b635fc70f8343065e14841488b51104e10742af812d106e10542d485a5023604d45f0847f0afa00d42b8906d05e205f20bbc16321a6074c135862f0922434c8e0817704f7140413d417798c61d9c0bb832108a2179c58944518a561ae42e686c48643251c313893e84f72cc44b28bf31fa62f5a135c5430af9090e14c827a83a7434c59b896b2382349c08586190db61bfc2a683791c6d05de37b86df0da624bc5048b7b02ee2c120a6c5b7183a1b8c2db82e70a860c141908d7f051a434c144829116a2079c1218c191466150c59b87ed2332167c13581d3083a0f4c7a3814c84870a3412143218dc616dc1738305051a0c848698a2512a62c942e691990a86173c2be43219de60c846c1810b21a62cdc30c86b90dba17a438c8f2917050c86869854303ce1a743e78b370a86190430a8ef3181202dc27e816d1e3a15f4228890b06411146803845084630d34118862f19751b8e2db8d0e8dc3042c4e146c59436042c48245cf8c5e12422dbc80b0b9e0a342db8c8b0d8a1ba468e46a18d4227c2304ca93191a1cd22e7c62b20f6128c3f7886d0b9e434c37085770c122f1c3738b6c8c13006c37186e714aa2c1c5af8b7705321822373c3791a7615343c48be28dc72c545ea8a69176a1b8c5a946e18fde1b8437386e996da34ec5f546e7961e2f0c50c8b490fda2f04417842b17091b863f786c59a3a402c69d865517ed173e869907b003618ac43687ef09461b142e786e112522d545278afd1fa62d222e7c57720f6434c315886d0fde128c00d86e716a629542e78b5e8dcf1b9c1bc8d3b12922c746a58a728dcf2c545ea8a69176a1b8e14c85290cb22eea362c6c516da1b865f58d3b178d1b1600d88b71a3a19542e78bf68d8318ac308803304161e0235ec16d1e3901b60368dce84273cf41098db08d773b9c7cb46a18caa277a197c4e111ce28cc59b82990d4218640848c43033e023c0b3824f0de60cba350c6db0daa06e48a3824f20024602155c4fd0d41050e15581428d4b383c40c46a1816e3b5234eca33185a25ac54585cd166d1a361bc8a568cd71d7c666465f8a72172c2b84627887e129c64a4609887e21c22f3cd3b1635178e7c883b30a7d08261048c150eba2dfa1c2c16d16090b5616a8c2685cf006c18282e72382058c1c245cf9a762c1c7e98930870b0e145348a731a7629521c2c30d1356271469d89ce869f189c4b94243a1a6090c272811d033e1db41eb8385082a056c3c3834d088617ba190c62f11d90c0615482071e6d0bee12c876c809f105480f804f08090a963178c5305f60bf41038e78845f105420241f18112022c04391f704c105f665b8c3f19a2173c64d413b8276056a08dc399026244da002ce2f0009033e175809b054a150c175809b02360c8477683d719b22cb204dc59301350276862835a81370bac0f880cf243a033c1758e1f019e0bac30a81f109ce07a404d80cf03e20bac2c185a911ee404403c811d0eda018c192409b819e0bac8aa81f109ce04743b683d7033e388404e809b0bc622740be8301045d026e17581f109ce033c08e819f18b20f5c2f1889d1fd205f41a783010135178e17581f109ce033c08e8e21218916962d49054819f033c2f1447f8bf630d2117ce2f045d0f5e08c9136845f168c6858595045e0f5a067c2eb113e11fc49a81f10df2128c14680cf08ff))))) (q (q (q (ReplayFast.packedGroup 6 0x155c1fe812e800f001406480c7018a02ec018801d02361ff43ea8eab061a235431588e1191622e41cc884d203e001c2bb865511a5001e74e80b0800b006c00381010b5e01f4309830506b60d548698509059e00140c4855f17c2300c07c841504b2198478d9025036e220c1e086b305e243fc4444005860a001c03e810106b60d542d790d32192054c00285310c5e0a2c0a1828d2382202c12280a30f4a078427b825904a205fc07d82f10ae230dc0a581dd041503ee298861302b604a465880fb1c364744330867b043a0f820bfc5cb2309028e31785af0aae430c5f38c4f1362456c0ad82f10cbd00162d78143080e0a2c869828d0a12137c00280a3037e407c29086d10cc205a420e8001175e06ec34088850d5e019c447867082a70a34405857e820301f4405811b020104ee1a1807880fb01f424b8006820b184c0d8407d860a001c082861300fa15e46bf80f9025f44145cc8b6d0856305a07cc5b1014a139c6a440ad80060eac429407d800e0a34003810502fe054c056813b02a601f40bf8105000e0c142ba85af03861e9427b813f0aea03e409485ba81f30784298855b0902184c01c80ed1eba03e47c983df0ad61a0432d86fb223a04ba0e1c9b10aea2f9c2dd413b827601f20a9c07d02fe0c14003810502760c0409f813b02a604ec29889d10aea16bc3d281c308a604a423e901f0b75070e2d7853113a2184c62983230c8e096420241538a6227442ad86310902184c167838704d600e41cd832b064611541aa907920461a148e8865b18c21a9c203869f0d021c541b183a882771fbc2bf40ada18604ea03ec07d020a15d4687407d8afe05fc03e8105000e0c142d780ad06b6054c2ab84f709fa13a43ca86890df61f4a0a9c023006e16bc90b85d709d20bda056c305000e04142d7807d0a6a0e1c2ac814304b20f441fe407d8afe05fc0038305020a18ac86780ad038600840f081530b5e01f4016915b082a07240588b81095a10b45a241c984ce26aa0a9c5af0042078402a815309d21e520e1cc53072a0722056c305219e001c08280ad014716bc01081e1071e028c0e140ad8c560c140038c53015a072609d8039026e3a0489282fc815b0c142ab8be7026a153c2ab862b0c26085c05683530d81070e016915a82ff322c687417d83920ecc1dc8ff082870d6c1aa8c60827716bc29b81d90ab104160be828d000d04060828c20800b0d6c1458355000a318207cc631028502b6080860e80f713742648f6311e20e2423b4007800e0c140b1817f015a084c02e80070c6a070c09c8305238219942b9834f02c21a6407c83bf09ee34bc0b2813b00f62d4441a851b078d03e6115830d14e6297407c890e8457273c48180f9136d084e003817f038602b431a81390462084c663900300460e3c81a88368427001c0e1817f09be184c13741c383ba02b20bfc0ad0236041207cd04d06ea15a2056c1c3000e0c140bf80ad06b635fc86783531cbe03e409c8201a116141a07cc4f90abe03a406b40ad800e0c140b18007038602b4298817f0c260c142b991c101f20804109864d0c8e1e941ad908d12b213dc33284571056056a109c007038602b42b9908b1036141c290420b9c6e0c444b542018ae60c1486789b117ce0594251837111ce349c59b8d4b12d503e61828007038602b42b991c102fe16b407c87a509de1f5a07cc573211616b426f881b0a62184c1c3838f01f2408c10040f98c5e488c8068e8101f2470c81742018c5e05940ad82a505e2193c8778570815b001c182816304260c1400381c30b4e096c14491c1039e3cac5a8817f219e02b433289b106b6156401683430bbe45dc7ce81470296108c0de84eb16ba24bc5298b0504862d8a056c213060a001c0e185a70496096c14491c1039e3cac5a880ad219e05fc10090c904160d245c8827b005a3e74115837d128e24fc253892e845719f449f892f1d1224ea105d0cf051247040e78f2b06b62d440b2815b0a3604dc17a82ed04163e741e3420b8c2608ac20c41cf8b4e46e40e7820a8403148429283050b4e470405690cf16a21074210827b2192080213dc349029e2e4467391770ab1080614485a70c26080489c820b1106193a100c847060a155c6948201080624bc49d8ddf0f8d08064b8890113d227b410089cb187638f212dc1c30426169c003830509be331c11891650496017c260841d02762d42125d019042508c666385a70c261f448178387083a199c0fa421382fe15fa100c901012a26d20e1c1c30c5e046c182817f14fe28a48678b290b02124460d824b06b60d0c19641c38afa05fe405800682f316842ca416193560c3452a40b585d2277a003c0b502c2001c2fb41618ca602d2082c9e5061a2a0205ac007183a001c0bc800702fe04140b080b502720c1409f85730402070c697827f1a49070e182813f0c2618c42b982e30272070a100c573027e410410086650692056a100c6130c6204fc17181c38b4e15641c7826b070e2f9c1cd82131e6d02d62b980b5000e04e427e84cf114a0c1411880b7038608ac7d240b5800e04e427e84cf114a0c1411880b7016a070e1828231114a133c27e80b703863e9413d86651a360aac7e78221124502d62e785330b4e3e9405a91091e560f4c5a841618f9e0c140bf8007020a04e411880b709fa08040b08ef3181246645d48bf9166e) (ReplayFast.packedGroup 6 0x52c77881551baa133c7d88015091222047db40099f62120400481551baa052c11d8f4a801312047d88fb5043a375402183e31e96102c1da891f0e4e449c88a80090745010e7d883b5017e00f48ae83651f66010c11f8e6f0e22313c35a8f4b03121dda10ec059007a407a04ccb5f076a0262109cd071a12193a08ec03d144502fe7d880bf1f6a0ec47a5851716d902fe08e83e3017d04762398faf01b211640aa8dd50082481c33786bf0f863ec206cc3b902aa375205fcfb108e63ebc22c803d07560d7c08e8155050e37547378041240e0fa479f866e8133407c6ea4043876a2f7c40a403d846200f47db8f4b0a26103410e80d9013210d439486b5036a010c7618f4b017e084a04cc3e904ae3eba021c03d1f6e3d2c289840d043a0364021819104823ebc12b86830131095e06183e307ce3c1c7d9424187d21a0c3d4422b9baa01043bd403d94ea3d2c11580e91cde087406c803d0482095c7da424184823ec212bc5170f7909462048fb28497121c0a38ef08487102c1f4880884831204249823b802a3bc2004c009241508c60748e6e845703ac6ea421d81d6051210bc14f1de1084e0c4818d05e63c82066c40b01c610d43939127222a033204dc005013614f2105c4a72035081e03c8883212243b40efc0050ce903de32385af01ee077c2ab82570809077e30386030bf618140ef817481ef180c4e880bd0b5e03dc1308ceb03bf2f9c09a40f78c8e16bc2ab840509de02f605e8557107902f605e84e70c2602942d78cd91c7603dc1eb828f0ab222bc32740bd811a02f20ebd1610daa1d248a38c5b070631aa0eac441220d070e2e98f66836f152c0d8c7191969063e10d833509b505fe87e8e5e82eb184c2ac86450c1d05ae2ab839282c7246c0858abe82c30c3451c4153860e0c2c5384151939a0c244bc41438106271a099c6c513ed04967c281e4820304cc0808023025e00d401b8125110504ce0808023025e00d401b91e500f204966ba86fa8203008c097803702021a8c3208643024a2f2c8ab8cf100f209dc33141258c0617ec320868b0ae21e9a080c1250c8604043788577154e008c0978037041a19a4320813316de26945ba801b240a2942099c1fb135504be3218415203e030c84b81d68203190c2bc8b63027224bc1c28100824b190c31a829b1a2a04e40808643160e18d4321829b02722d940b689308203180c07c91d081f7211c54340f3803629540798307135503ce0028aa6818b0c7486740b78bd6151a02bc00501f500ee52a9179160d000e00182c507be46bc1ec831b018614cc04685a701a60b2406a85790272190400286131dae0be46548ef51a2e08ec8ef805d227218c463c80b71f11000e2bc81390ae602342d381010076155c2a880c5051a423476f83df07b2035406180d3080e107c1a482c9043646f468b8057067a0a5400180f314161184099816b05a225b418689f481e703cc0b08931168a02540ba8a5481e7164c2304003865242bc09c8543000603cc0b540039262000c71e88531092481c071835f188219b42a2855d044e0fa47268d8102e23432079c305026606f418884a302a218e4079878b05b2420415b89088237177c1289184818b031406183d9051a0b12062c03b0aa2155c0808579027215cc04685a7069236f4146908d07be0f6406a80d30592086c8de8d1700ae0cf414a835b060a03140188133123625840fd890081f72a944d4830714a503165048a53168624bc04a817480770a342d38f1b005a15e409c8f0701862e4418c85330c82017408085730c26046c06281d12272477407d846d213e11cc23a86330932324c4f98a8b170600ec57a40fb9e0e030c6278125089a03ea092c7b5024900ee183803a824b0df4779411b8b4e3c6c016857902723c1c0618c4f06ca477432081011c3a01641c8833d0c1a180402e85790ae620d42748cbd01f504062bc81390ae6169c30988551952040478d8533005a3c1c8ee836506320354069811b03021a3c82483390c6610c424f41018aa2040408d8035030a049443b802a824b177c1fd411b87be0f6422782ee820342344ac8fcd07b103ee07d89e9135224042a089cc81f70df448d8947125e25841d081fb1ee103e62d384f717ce1562031c0cf0c5e018c067883f01f2001417d815c81f3033c00285e480c7169407d812501f2033c00288f700c601e4811867505ca220a031cfe300c61db207dc5a901f2139430a85430c0a18341c68c83019e23c410380fb222215c207dc5a9071a139464188f10c0a185405e91690482075443c81e681f303e430a859f1d3503e606786410eb6173a062c18f084902ee6f78df309a636a2036c61300d902c62948560814710241f287588113007c170407d854206046ad406d8b5a4022018c8490766214a003d1e112d5001600d8005000e00c42ba84b911e900c600280c9018e031405d83051d3a00c409f87ef02c63bec13f87cf10223492018c005000e486c044836d010e0074045802f00620a342bc81e500da2074372805d10e620c446e87c50fd602541108e6480db001c00280c9018a02ec0638e9d003a00bc14681e500da15e4044836d0272077c25c8831100222843e28fd3111901b62bc80050192031405d801d1c7e0174283901f0fb202dc0364031800a00c440581dd11e900c60028007011a021c69c85af0596)) (q (ReplayFast.packedGroup 6 0x3ec40048ec30082375401f80e100ea19b433b86eb222a06b4007c08700163ecc208836321b60e940338085007a448c13180d708423ee40a185b91f52003c21b40418146003600684fd1f5e002c7d98fb108220024761850901ca0f9400a84351baa1c94394913f0d6a07e473791c7030500367d8800b1f6600247618481092608fc0218ef0801700247618f4b00160164737400b80160fd41f9821280173d2c0048ec3007a039400580d3083a3edc0288513036a06240c580a91e42007c0c0400b801a3ebc00580091d86016c020848109263ec4778840b0756245c021d03f07b901067d8805b0016341c0208dd501ce010c28d8db721f9010e0208dd50f3e0624024840b00ce016c7a580e500123b0c0e68f2101e213fc0d78fad162e34847d44041881600347d7835f00ce010c02d84eb1e9603940048ec3008e0efc9038c410cda436c113856d0c42010428481cd1e420204078818b0d2205cc0b886571ffa111c14c852f20c501060068faf240e19cc35a805b1e960394020850680b73d2c0728fb70a2606ec028cfb1001a3ebc3599115240e37548938fb7008a15b2021c00d1f5e0eac7d8400f87c63482006c0091d86003408e8e6e801b015401e83f1015226f41b28d09072a2c2c2ff400b828e39bc0078049001a3edc7da80091d8600f47d88483001602a41f183f11f5e15b43829186801700347db8fb51f62120c0048ec300163c8407881471cde06240288faf00b603645af400f801a3edc1df80be801b00340a38e6f001e02940048ec31f6a0fc47d7845b076e39640058f21124a0024761818b1e95003e0a38e6f001a0fc47d7803d0086003c053404380a63db2006c41d001a008c1ec400d801a3ebc0a38e6f007a02a4007c1891e9600247618fb500163c840788346801b051c737803d1a0e26f41f68db721c9002e0a38e6f011a00f40058fb7083a06a406b800d031221dc864801f006a040c053903504ea31b2006cfb5028e39bc0058fb7083a3c2c7d780091d86116c023800d1de23d2c28b810e801b002c7db81471cde462c88f81471cde002c7db918b1e961e1c07e841d1e163ebc0d4803d011a035c7da8049001a0f8c1fa800f206a08dc22188270365003e1db80091d86116c023835d06fe3ec43848727123d00360a38e6f00923ed40058fb71e96145c3c380fd083a3c2c7d783b700123b0c22d81a9011a039c8d78cf906ba3ec446480b309023322005c1471cde3ed41df80091d86142c05f80dd1e96052c07281b50d661adc87f86eb231a3bc40d280fd00163ebc1f880d90eae036c046803d01ae06441ed400b81ca142c0da86b70dd61acc34986af011a0efc0048ec3007a0edc3c687570016003406d8043001d03760a38e6f077e02fc7da850b081a06243cf83e307e23ebc1db81c1086a1c9c89380dc838303947a540bf9baa038c05f41918092039c01c82770465052e28780091d860d741b28faf1f62116c1d684830165051e0048ec3023b01647a540ed80123b0c02cc19100b102fe7da8fb300123b0c6ea803f077a142c20680751f7e19b486d80db017e3ebc06ec7b31f61036e7d9841f0bba3ee205fcfb50a1637541de840d00123b0c01f80750cee1bac21a83e31e0d016602c80a3017d03661d88fb080b337540a28f4b0a320162066c42d170102fe06f8faf0f5219fc35a8f4b0a3206d2051c03d1721016e051803d0012016a051c4bf195d016e1f88c4f038232ba028c7b31ab21e32022c4830912085c7da404180123b0c0d48f4b1e42062c0da4015a40e475c0514009817e3c847a580411f5e016c02880090a1200f400a80e5019a39bc022818d0d61033637c8286817f02fc02d8523001102fe02881a905e5010602d8009019a3ec405f80411f660fb429140bf9f62016c1d88fb48083014401e80cd18e239bc004805b1f6a14242088363008237540a38ef1090e3d2c1d180dd0f2d01062088051007a03346388e6f102a19dc37580090a12038c05f80410869033602d8525001102fe028803d050e016c7da80090a12038c1de809880b700240aa8dd50a1234247d881450816038c02d8faf08e602fc1f180cd086a156c3939115102a39bc7b683f909be155c3ca857c817f016c7d780e300a20024284803d189e45747378365102a3ecc33b83e709e9016e02880090a12005490391d70eb10146004850903123d2c02d8faf01ca06d43599115240e01446ea405b80b639bc004803d1a0e34247b6825f17c102661f183f104a210d202dc009031214240288dd51e96051402cc0db0f5a2052028c00902aa18da021c26301ad01061f38e6e802b00f41f183e9050e39ba004cf4b0036005405f805902963bc402184c5007a05546ea80091f5e010403084a30212342406c920716be19b433790f30d7e016c02884c1050e46c445483e301da3c8488180810c4a02647d983f310e90266381836107961a5c1c0837f0cae14ac2209069053a22aa02dcfaf240e19dc37580e11cde090c7d84059802a00247d780d903120554115404380b6005400480d91f5d00560048faf1f6a04746ea83bb00b6005469f84fc802b3edc69f8fb500123ebc00a8dd507761f4a00ac0091f5e051c7788485076e2d7a004c03d00b23ec400480151f6a010c7db84830131010e00a80bf00123ed44528fb107622d7c125880f04c9005605f80091e96) (q (ReplayFast.packedGroup 6 0x2b3200ec02f003a079206fc005063a19d206ec2bf050606c436e40d995aa0172051c61b0145035e18d85c281ab17cc42a86450c8e226c09282591a92069c6ab81eb0152190489d40d380fe0c4a061c6430b9204145b940b38c8204048a640ad9a2a000c8cf4093981e2b7a048c4a90085021e1e2816d23061b6c36a86dd0e161d248a386ab200a136463581930bd211242258223044a024c04885870836288203ac5330b42442416283d901aa030c069821e80c30c1c0fd8008808b0c1c02240598502251a01ac35b060a0852011cc9100b9005686980ce8007000c056803500b6005400d8059000a008a02cc003015a00d402d801500362a1c4c5802392ce2a1c5ec84a916f9005602c8035015a15cc011801b002a0184038807514aa2a1453b8a6914ba186c1ba865c80eb0ae45c48bd51776186c29683c50c721e2c840876f1d9a16347748ac080c3006c0118059006a02b42b9801500c201c6002859280c3018452e8a55149229dc534816d2181018615c8bd508d62c52011c0750045016e2bc8138802b02b42bc8139128215e409c8059006a01742ab8015015a016c00180610e6a1c0449e8071126225341e283eb0766006c7ce84f080c3018449e807186ea24c2030ca410a0500d62bc80150ae601d46ff82d48047128c291401580ea01640018015080e33e418b40158bbe02b42b9807500b2000c2d385db0a12148406b801500e200d47de80e3004640cc7dd403580c200d42ab90331f3500d628480351ec2038c011406184da0b5c7fc85671e3500d607080610a12008c2848fed1e360f7c67c856707aa00d40698e85172647bc8ca818d1e6101c600a8059015a15cc2d380d700b6000c2ed85091b72382c7028dd91e3640cc072806504da159c1ea8dfb1ade2e4c85b401580b202b42b980d700ea397c02d85db0a12021400a8db91c163764072806504da07bc1f383e51ade37ec0748c4e802b000c02c8579002a0a7c02d807500e205f42ab8f9e80e301642b980030af2005414f8087184e1424038408787723e842ab8ff280e315e41b5829f00e2021c2de8c2c810f018404285db231207cc36786c709e61e0c2df4023a40e0ee454840158046021c02c805d0aae15cc00185090bbe159c69780b305ae3ef400a8fba8167008c2ef8ccf010e016402e83d5165e000c2b38d0100c2155c2ed850922461c8c05982a3087502ce04380610a12008c02c805d07aa000c2b38d010bbe333c59791230d5e378a011c05900ba000c011408780b20174001808700470f7c01b802301b1021e02d807500b201742ab8dfb0ae6000c2ed85091c0a021c04285df0ace0f546978e0b1bca35bc6b88dd901be09a405940ad80ea31e203ec37516bd016e27b8be700ea148c0aa8159059a130c02c91c12272397c2bc805d0006169c78d84150ab2182c14680eb00b6007c80f405b80fa061402d8e2500ae02b44b5405b80b6296a03ac0750af20074017805911ea017406cc01b194d035e13981ce80eb15e41b780030036035c2d38a8b0c2603745f0828d0512016402d80d9035201d206cc5a70c263a5c26e828d0512016400180e701b222cc0e58b8a81cf169c2b98291051a0a2400186130c9e0d6426e851b069a18cc832823d06e6407c07c801f0c1631fa02dc05b166d037602c800321fa190c03c81af0af22d4409c8b3700360a3427c805b1515035e02c800321fa017406b84f7040d035e146805900ba006c30985a717c20a4414484f707aa155c41a84dd0a361994899805d0a3606f426e866512b2035c0c084f91262421433e405b85322ea46168bf9181225ac7158a3280b315e409c8cc709be000c2d3861300b6193c23f86050c06181c07b8175040a016206dc1631489016e26f85a70c26193c07b805a81b30cec19f82af23dd02fe30e8c5e816701940f740a981ee06fa051c62117f1025e29a85588007000c30984df03d1021e70484131c09000e00d8097010e14cc32085a70c260a3416285790ae6177c90880a3230a008400f819521a63a5c22b8003066636ea051c09700360a3416285330c82169c30980a319721dd2051c5df230a046c8de409982da075a043c087012f177c42340878036021c27c8dfe810f14cc2d383d91e0e0b1408d855880eb06bc459405b8aae3c94029900280b316a420080e900bd0156002801b14890146002865515e5012669f901f003e012c91e815e808f15dc68e404590ca0022021cd1d1b0a010c00d8a61008a2ad400280c50aee2c3c5df91790f823eaa022c043177a26ec00d8a611ece1b6c37f8577199a2efa021c5791b09010626f84e1020d00fe2d78260807b047c1ad400f94f227741838ade801b1494687400980123d2a005c48109f9002601f8ef1001a3ec400481450762003a004c00b1f660d8c88a912701ca00247618cc1007a1bf46ea400d801a144c072816e807f003428980e50786002476180ef001a025c7d8403d808a0032007c14f1f6900360068fb500163ecc0048ec301da039428b8e6f001e375401f8015077a482c7d786770dd602641ea8f6c801f03b4007400d801a03b40a2800f882a39ba006c0091d863edc0208dd5007e038403a86770dd619b411390f3222a00340058fb31f621044033808501da39bc02a803d1de203bc8819123001e06a40d78f211f5a0d140b8403d9f6e00340768e6f00aa) (ReplayFast.packedGroup 6 0x141468a2700c618a431c861b21bd03c6329800501e22fac30e85990c7103c6002811d01ee18e430e80f1003629ca08ec00317de187431c84af16e5021e2d6908e80fb01f4043410380fa465207dcaf7164d03d62be80030afd03ce1bd800b028617ac2f6854b198a118a073d1470e9205b40c78c6a81872b7c56684ab154902d64f9800b8036002a03bc1910091015e19b8c4480ab0ddc3464051819e39ea025c0031d5100be186817b060e001401787ef002e15e45728ac1154e34ec567402f805e0c1c028402f80920c1c00284cd15c1005e2658048801701dc024800b06160c1c545400b80ee01240028af500ee012400586530169002e03b8049001600bc182893901e6148c27d84f9002e059407a91c1244606f200bc35b04ea03ac00b400b80ee002c29180550016000c03b83050186120400286370092077448d810304ca012c08e400b80ee012405a865301fa01dc02480b500aa030c02b800b009200142178af109da15cc61383a11ff5030e024800501862a740a8800e8187012400280f3095e129c8e08abe80ab01dc024809b00aa01dc024818480ef03f400284a303061fbc26584cd01f6030c570800500ee03cc07281a501ce0e9c32a837903aa2a4c8708aeb0e6a2ab441786ff123215242f58e4e80ef00142bb81ad09da06bc51b8a3f146a01dc51e41af800a2a9c0028577035a13b422381af15722adc294907f0cb21cf415a81ec835f00142bb81ad1a762b920d6cb5f158e2b2455983790a5211044568548818703ec0c184cd09961fbc25180fd060e06b42bb80c316be29ac52f83790882117439a86ff0b21030e2bb830714f6295431284ed088e0c1c0d781b114fa07ec1d080c320fe41841df874106ea1c1c52c85630ac216a42d985270a5a165454341b18c4a0c1c1bc906107422a120d7ca6314ca1d14655907e835b060c1838191899a22da07dc183099a1fbc25180fd0af203cc0c8830714f603ec32a8a6e81f70c1c2ba80fb0caa2a0a07dc62509da111c0fd83a1018641fc1df87410e0e158c2b085b30a5a03ea0c8c1830af213340c841a58caa290a0c8c00500a22b820c1c183030b0c1c002830d15e9060e60e81830136000c0ee4183983a130c01784c90306299c0c2800311cd061669d8a7e8307001451a830b00ad05ee002830715e902d600280b515bd04f609e809c806b0d0c01a40fd96ca06144eb80fd181205ec0c182110f16420400d8f6714ed061600d8a7715b203f4604817b030608443c5908122f2434c591418381fa30244eb800506162b6207ec0fd0aee060c60340fd82f630040c28bfd03222b64002831f1a6a2f8c1d080fd09963f7207ec0fd177506464eb818517fa300433587690e8a1fbc5f14185830615e460341838caa01fc5fd411791b2045c011417b8306302425a84b7095e2eec5fd8be320de05ec3e782ea8307128c024417b97fa000c1a54173813626320b8c6e11301054e42b82be82a312ac02b40ed800a296c4da8307155d00be017815302a100be002802f13090346068835102f6067c0d0919d1a460cfa066c4e10342080c2af4083999a309c82f821b0491020652d890d012a27da03ec171003601f40408083019a001440286531196000c46b8791002a20ca066c0cd000603b403e40cd819a01f20b8c07d0ca223aa076c6531195038e66d831501d9033606788d6818713b47ff84470c420e84255902c810b07440ca407d80fa23cc03fc4cd009101f646588f3003622c402484cb098e1fbc25186110102021403f80e30ea61ab437b81730ee205c4061887b189a31dc03e8ebb0f6d030e02484cb112213b422387ef0092132c07187530dee1dc40b886ad0e9a1c7c39984a3010201fc63b80c311b641fc42c40c38c2215d42bb81830f5e030c066883883073ca482687bf0e8621a20b9c0e30e9a1c7c39987f70fe61fd422384ed1e52082c2c587fa82e3038c3a6871f0e66208c412881f088213b4794820b0b1620a2071c081010a316c7ff887a80fb1fbc03e886080c7018c05fc005019d018e05f80cf02e2049c31a806301c630720b8c1711d3d018e05f86350ca6343c0318c1081c718d47e28653052e0a6428f80e2817f033c8698173168e060c06780050c6a194c60e8b27017e2faa0c1c0cf02e220fc74f4173848a150c0678173234e091c0fe4173819e001431a8ea90b821e2c76780f082e3006c32989df03120bac0b88c1318c61d9c36f852b0c6a343c00282450a8629ec0f39179214e041c593810b1fd236120b8c65303120bac0028015164e05c46088ccd0ece1b7c8bc801b14f505c63298635002a2c9c687818905d6001482f821b003629ec16d879081e3001423240c9819e1432063c3531cc102360788a7a8117022c04680c7019224ca0b7c0391862480a0b1c5e3077214fa0b0d0230ce9057e2cb814b949a166a077c0ef12a9051e0fd8fc0828b123c7804049864e01220a1c37b05761b6c36e86ff036d04966658bda823f129c765411d94ea407a08dcbf115d22f545bb89eb087e129c1838ef88207057c0b28ce50205043e4b1810b17a901160fd8044809334fc83d905b06e603ac0244103882a19f207ec3790c1103e62da858081ef42148e0859881e3460c59340ef89da2532076cd190c46159a073c65515c5039632a8aca81c7033c56f40e18c9a1f8a017c00502c2)))) (q (q (ReplayFast.packedGroup 6 0x18e066864300c5040e014870f0199035684180f0819b033c078878b210201048bc80cf01e21e2c059875f18c62cca059c029051a1904031c029036e160a020c01b072e00a606780f10f1642040028041002a280c014917913f100a605980cd008228bc2cf80cf01e21e2c3af8543234e091c01485c5199a28b2020c01b00c6033c066800501e21e2c2e080b30d961d7c2a181e70ba22a1c0208ccd0a9a2a141b88f25217e417a066c0cf01e21e2c3af8c6281671594067800501e21e2c2e080630e621d7c3288a891cba04246318c2b0a222e9c009809b17b50296038803a80cf0a3414280d501fa19040c481bf014a094c05981c70cc219c40668689004a33e46428681080e05a434580670a2609a408141c781aa10540df40b381aa06fc0528415214a45bc0ad8305063602ca0dfc6470c8a1904321915b1136068206ac6470c0e330c12c80d50341033632190fd00f20d640ef906a817b02f48338b02817b00ec70f84e10b5e06fc05e811d019a027c20a81c702020e5437d41c7800a0c6c0b041c18382002c61086370946069406541c1860a00143bf411f8dba1c6408f803a837b129c01d41bb8b52045a0dbc5b109be045a0dac0f1015d06c66d584d31bf900860108ec8835f00840f441ad80422f820d2c02107990616010882a82fb00840fa417b804209ba0bac0210561057e01086c882870084854413b80422b9a09ac0211a9104be0108ca2823b008474b41178042193a082c0210c1d03be010874281b300845f080748193008c2ea40af80a20174057811700a202bc011805f003600ec02e84e70b5a18d432888e71a1e349c822810508fe4154808874f096a2cd430381750c7204ec3c540af80a20174011805f003618d405780d91af21c4c2518109215e18e43c590810ca2239c3d58af2815f008c02f801b012300ec03ac6350a3a126a038c6350ca630740488e9e804701442b9801b0c6a008c09c803b0006047402f81850c721e2c840865314f63b340488912806306f401d402380a2169c00d863500760a3409c80710a66008c84680af00623abc8de815e8063008476f8557211a14cc90d85730b4e000c0af8075237a08dc02681bd097e3a5c31984fd08ce05f419c803101dd02be02880710ae60a3400d85330046155c85786350272169c001805f0076138c117869b0c66032472c8325094610f431c878b21021d2c09791bf015e0efc09a865314f63b34489413581fa136c0b38310825f000c27e80fd0fbe0efc0be86a5058603bc0c584da819300844ac908d243619043b28469037901c6028828d0c6a04e4148807109c60064260808680e3014431a828d0272000c02f801b0076017400e908d0aae03f403884a3096e03dc53d8c97082e04240e281c7058e2c9c5cc88c712aa01f46094071804201442d3801b00be000c2b990af00ba050c74b855705220d24138803a80bf006c0384051819205ec7d3817b025e033c09a801b034a2d5c0e984df01fa033c02885a9198e13ac53a805f077e31f45e7413582f6403c064412f804205ec27383d7034a006c0f380510b52193c097813482f7069400d817a834b033c23c40df81be42b481141918b56205a0b1c377007504fe0108bf481d710ac01d407b83c207642d7870d0fca01ea04dc37b2026118a037c3b90075013e1de803a804300843098611241d008630986110afa04fc30985f10c22185c2c0828d03ce01bc1f78c3f0c26185c0f380eb17ce1054027802080df184c3088581051a01bc42280050636058a037c6130c2e079c04d402198d201bc01d80210c26184430a8a0d142a284450990d7141d04fe30986110c2e02b42c0828d03ce33da056c3b3007501be3098617048a079c03782450076192c30986110c2a026c0758be7082a013c63a81e3076e041c1168c7a813730fc01d83b319ed01be0378cf700762f9c1d98c3e80df33dc679808f0c961924202803b075a0ebc122864b0c26184430a81e3020e33f41168c3e8043008430986110016185c04d89f28043008409f806f004202b42f885f905fe0d64181406f804204fc0378021063633b427b8c4680df008430986110c2e01bc18d815b19da2c0c8d641638c26185c0f38cec809f192c324804e806f0de401d4021a41a02b42fa828d0bbe35dc01d86130c2e079c30a86a3108a008401b839902c502b630986110af900ee056807f015a00ec2bb863e80772ddc056803b0af206445c0403b803629545b980ad1356002c666885f0ece1b7c55380c5007501162ad8044832302b40248655099a2db207ac12101e902b60568b731706033c0568b8301e21e2c00d800516e6170452a40ad815a2e0a08ec4b50239063e23784ce830b187c30d90b11e2224542548aa08307194c3c58a7b10de2c9a0bdc09b0ba1059653d9179164d02ce33a8359016503be0778948805710e40154115822a133a08dcfc915e9043e087811a82a30e2404b41439d52317c13e4121a1a6048209dd0812306042427386ef00da310c1f8813b0bf902a626f80a8824304842b9800501e21e2c84091790865048600d8ea90036000c49a411d896e010a078c63501e2343c0788651000a470425287f9024218e2078c11d01e2130c078811d06361be48d9863709ee041a08ec0f10ca618d4466828d144e018c314811d09463b3c18d801b0452036208ec6350ca6) (q (ReplayFast.packedGroup 6 0x36c86985ef00d6167c07e812d03c6012c14b814b077e1e740b4885f03ed052e569874d03ee1b640df414380c634dc60e413381b6018c2f790d30afa343c29c905f0b8a09e46bb40d19a1e018e49c80db00c613840688e5f09c205ec1004039807208e40a581b280c7060c06d806280bf036c2d1805e825b050c6c2408b8c8606b42ce808b0bdd036e05e84968183030404a8ab0815f0e7404a80f0815700dc09640818046042c0574079a38201fc03c80ab0216020469340ab803601fc04088e680f301e403f80070103470403c801b00fe03a40058003051a060c09981e701561be41c9815d0a9a3e043b3831b0da61b7c06d8f010102093a074c171024102ae26184a30036000c03f828d03ce01e48e081830156002c0be839302ba3e04074831b01b503a60a2854d14d21d8c53940ab81d202ac03c88550bf60424470915f000d03a600d8003015601e442a85fb23820424470828d0306457c099864100a2190c3f680be8157105403c8855078217ec330818b11c202ba03cc4e10a4201e408484e1033e18dc05e81a92116130c28340798212397c270819f035220745a8841d0156190c8438079003e0d64588800502c102ae270819f0c6e128c0d48291000602f4621817d0156007c83681a5099a060a01ec11701d2097401e41e381aa13b406c41e1800607da0efca5d0006058c0c141dd8306020c050403b875600ea0ecc3bb0075075e217803a83ab0e8401d41d1896200ea0b2c00502c905ce0028172839f002c26841cd801626b2007c005001d072e0059220838f002c2b741c180160862043c4e3010d06fe00582b6805f00bc72140ed94ba03b43d541b79eb218f47b241b5937a2ee2066c299052e03320d7cd9b22a2152c39c85eb1d290656214803a8323040c078802301e6033a000c0011789062600081c083070004610417f800243d2040c001010102d600080b48107000404140ed800203b206dc00101b505c600081708187000406140938002024a02cc00100b1003e000800e8267000409941698002309a0afc0010411057600081e2827f000484c412f800240a2093c00111dd04860008900820f000455f4103800227ca07bc001143503d60008c2e81e300045d440e380022cda06cc00117f103560008c18819f00045ee40cd80022a5a064c0011625030600089fc817f000449040b380022662057c00112d5029600089b4814300044fb40918002263203dc001123501d600089c280c7227c050405f800222748228c2080a30004616404b80022bd2020c0011465008e0008a8a802b137c0d740018ca2010401180010c82005460f859f035a1432020c023000218d425981390b0500ae13c820d041e47d2011c023005618d40ff4023802a006c02080231501010600d86510046012c544402980063072011c0290036008c0f381b50f1642040204035928a042c5d640298036008c0f380b3020d008e015853b000600a400d805f0046060c0784029a1a6008c01590d30052194402f8af3184a3b3414b81fb0db61b5c16f86c30069010600d805f002a2a040e982be805700ac020805080bb137c08e4041805600540008041054e0aa473d828d032a417a020c02b23a60104000862f21a61242020c0010c8201040db801b000214e4317805d0c82041444b913d01810176078878b00560054840805f165645e45404041808200ae09085730c6a343c01d80c90002168400d85730c82017c06c400180ea0174000806301e21e2c840805f00550176009805c80eb434c031c0010046160a02ec0010c6a343c00d80630002017c02d80a48057194c0b2400180360174031807b11b20244252803b00ba018c03d802b00ea137c2d68003015e40440d684f7211a46f4261849508fe19c434391a5000212d4342858517b1024603d807500ba137c03185ad01ee024405781ad023a13dc0f2877f0d0e226c63740918c6a03d4031407b80c618d404880f5019101d602e80a900c50176031805d00ea02fc03d80bd0123006c031800300be024205fc063003603f400180f10f161dbc05f812119d203345448a871aa62a12066c0fd01e21e2c3a5908100be45e43288c2b20b22cd48139004817f01d403187cf01e21e2c840801b0006017c31a80bd0ca2239c69390b912d101d603a84e100c601740bf80bf0aaa081c08b40bf89c208b431b407580c6000c31a807501e21e2c3288ce90aca23a43658969012a093410d822119b62cd203ac0630006017c01d801b019201d2015c02b019102ce807804080c7018c00a895b017e2f3c00a803b003602cc54040bfa3820102059c05f0951018e00a80631cf501c6033815e80c700540318b2b00a2010402f8015017a01c40ae85d11e460c5400983df244a2e741ea8e2480e3010407e805101e21e2c3a5873109c21be466384a309d6135c078878b2102017c00a8bcf22f2049c5404063808204fc270812f00a2017c0ae80e30ba1010631a80150c5100a63298028805718d407a4029802a277c4f280031eed005605f80cf002a03c43c5875f02c6153200ac651002a010401480630056019c3ad402b80562e9a031c02b0082004c586802b14ba035417540418082033a02ac0bd1a1d010601d80f10f164204015801b002a458c02a9179161100ae01480cf00820acc01d80b3019a190c153810300c605f4015819100e1) (ReplayFast.packedGroup 6 0x5a40098d51031e07dc005801902b21a2408b4019800200347ef8e8303aa0162009c0010afa003c00185a7002a05446bc805b005a0f7c4518012802b001c007857d0002169c0018169001a423400e89590aae154407e80150c8200647f490d3023a00e4319804d00623074000800d03c6028c2518467020a0a5405a82b70daa1cec06c81d50915006600a80010afa003c003908d00b6442400c808700a60a440534023800200340f184d50e9a1b6406681bf03ed006652683d919fe009a00ac0010afa003c00180fd000e423402d801907be3b7c009c0510002003427e81e300520534089400f8cf20002003c0130003006c00388e30001001e00380b90001001e003812f00f2003c078806d002a060c028852b039e040a007c0eb0001001e003800b0b120002003c001001e0acc2ed8023019e343c0038081073a458436d81b9012e137c04880d9092a13ac36680fc804700042ed8d27001e00042ed8d0f000e458436d86ff00460054054805118c6060a011c0010bb6343c00782b30102049c00380f10322060c07e807d01320142007c0010bb6015415980010bb6343c2c4839d00f2138400582bf0db606e4124824f011e068440d8135001e04fc2d080150322060a007c1670002176c68780790192017c07e8051019603c2000c0630046003c03480010636033407a828d1d8207dc0df86db0dfe06e402080510272020c0c1404180d20102031c01b00463072007c01b0046489c031800f01f901060e580e2801f03d400d8023183a361408d8041001d018e18d800080533b0477980950225000600d80f5051a01d40f3806b01ea0a34014800100c6000c869811b008a15cc0b4406b81ea000c00d828d012600a40358d851de63b0436a80e3013603f2049c075003603d4146813903cd00a607a801b005203d400d84bb00eb006c0118c1d00ea002c07a8cef0126028427381ba814303d401180750016006c1468d851de6390475e900d1cce02847a0818d1e321cfc7c4851501a9028600080fd03c613f47c44093804601d4005801b01ea0a340498ec11b0a044c7798e41012a171a049c0f500b603d401181131b0a01a403a800b051a060c079837b02120d6c7c08291030e06d2011c0930142006c01140a181ea000c0c180790155024e03a801b01ea000c0058079030629a415f86db0dfe024c63180508127000c0c1828d01ee01e400582bf0db61bfc0dc808280eb03d404981e103ee03d4146801b0306018c00080b300ea260c03c80371345024e0318075003603d414684a3014207dc03c80928143000c0bf40939306000405982990306024c05286f903ed018e00d898301ea01d44e781f7000601e403181bd0141018e001828d12e61384031818902f602cc9108050814310fc4c1812108be393c39c82970dbe05cc15f409ba28e11040b680e701a1024603c811f2305021622f8d45011901ae0358005001603a4048406ba2f202fc15f40698192036c2f7405d817602b47ef8f2d09a63f6a025c04b1bd602b47e8404b807601bc6f64001800201ac06485ef0c9a1a52000c001009601a42d4805c80d3000402580030306035c04282b3001a01e407e809b15622e2407684410db61b5437f920900d205a204dc00300f2060c006809b052e041c1bd81ae8137060c03c800d019e024e1bd82bd1b361b7438c809a8097021400680d70002046c07e804b001e360c020c1d1016a351a007c2b312aa010c00784410f56351c31686db0d860102025c2b30101010601b81d102fe07640c181c10ae6024a000c0f521a6021432180010082012c00585888097176c02580071a1e1eac36d81b9014201442c487ab0db61bfc2ed81c318c602bc03681828143176c6878015012f38640784001810a003403c86550001020604080ce810b006c321800d0142243c53488e7183a000c03c817d01fa29740ef91510e6a1bfc0dc87011d620f140ee805080d315cc0c1804f806e1532006c04f001a01a400981e680d3025c0968013001a47040c187cf00d20c1407c81231fd20304042805080d347040968013001a060c3e78069025603e40918be70d3504ae8e0812a80d3470425f80690257002c09681f680d301a47c34123825a044a07cc19502462b82042c12d001a15f414680f9010a0c3a091c163032a051453d40c1983a03346a7407b851a3b02027c00d025a2c0a019c0c100f50036096800d0266006c3e7800d0eaa15cc43284bf025a00cc2ab811b03ee05a40fd8c1d1ece1b6c36181c1009e3dd2019c40f001b003409184bf0066169c226847f0939003609684bf00660032091c033027a2a642a9811c812f04b433c4069809e371a019c7cf089a193423a8471028600cc03480970c1614dc091812b1179048e7ea8416806713940a480330246138c26e812d051a057a0a4c143027b05243e7813c82871f3c09684711132050c22686a90afd050e23a864d0ab213941468143024600ce01982ad208e07147c68180828711d4326855909ca138c14680fd09ba042409181db183a3b040898ef30122025436e86ab032605b40714123824642ea048c2bf057a002c14b809082671d54687412d897a0122068c33100a101f603c807d01f9032603185a100d502fe05f810b0191032e065800b057e349c86686d480d701ac32181ad1a1d01ae09c806381a2018c0c181430266))) (q (ReplayFast.packedGroup 6 0x4e00080c50016005403f87ef0092128c00d8043011a1b7438c845f087e2faa008c001002601fc0018955001a195400085790021007e030895e802700040068579002a01fc0098018803b001c00a8bd30032011455e401382163472006c0010026002c003800300320124251801b002a003400e837101123e0c9118ebd003e07544ab83cf179100760068f8100763e0a009c007003615ec25d800b00263e047c180ad17ce371a009c0010092058c01b800d0026055420a814f1e823af473387b91dc9004e0378dc6801b001c2bd801b0975001e0008003003200542bb8575000e27c4005800d00fe010c4a88c0b006e395a006c0010fde000400380130aea15dc00689f10016006400e8bed006e037200ec9f10016054c00c400d800200542848046800f0004003857700fe1a82003c0010aea000c00d8015003a074c00a801d00f2003400180190036248c0038d12803b000400585750006006c00a81d7003a008442e87990f9a3b1c01b8022804300042ba8003003600540248ebd025205540988dc700de3e0200ec0010aea15dc00e8176801b195400080c50aea000c00c80490946005400687ef00fe010c56d8be51fde253a006c0210016006477f80010042006402484a3002a0034011c07f0085008600085750006006402484a3002a01e432a804302161fbc4a78943006e008a00fc001003200543f78034802700042bb80118006006400a8bdb021625a2007c0790006006400a88fb008500268258b01006e23f2003c037038d000e003801d000600940038009002a05ac00484f70095002600080270006001c009806706b600543f7800904a6027c01e81990336056c0d580ff0682003c00881370139004600f923c801f41241ca836906ce061491e40098002009c0038013051607c4033835b003600540248011005a0424004800f04aa1e5407e819700420e4c8618395195a456c423863b104e05d4002805c8043004c0138003000e02f4014400f8006001c00980bd06b60d0c00c826123ee07240b3800b191e03ea004c013004e000c00380bd002a002401f802a801300040098235002a0314024835b004e00b408880110fde001c05e81f100ce050462c80fd02de13f431d813b00420024007402d834606740ad805701c1009e000801305160d6c0248155082a407c01381a31da60cdc070401386b609d400190890002000c003807f00260054015c3930053012c012c00b0391004e001835b20ea004c00080031036001c1ad8275052615d40128015209234e403f8011051e32b401485ef246605e2014c003100500960008007002a412486188af06b6000c00280c51772176475981ad01fa1fbc781906d00b9004e009801f800a012a009c02d0002000c03f85ef10050046000801f06b61fbc08c815b1772031491e4009801206c40568f90801301bc01d8e0509a636b2003c00106b609d4038807f01de000c845829310362dc4213811120d9000e000800309ce448406f905b07ae001a001c00300021fbc004800b139d0026000828d0fde01fc2bc801b03ce00541c984fd005e0b740218b3d1819000e1468001003615e40f38481002a0e4c2bb807f20b60a442f085df0022022c062894b005603f420384fd0012002c1ff80130006003a009c0010092053c35d4009800201fc27e80490946006c004804b002600bc032841504da00ec73f81b71fbe144c0694011800215e4024863b002a0e4c2bb8011000a35fc01280291d0241b4013804a805f079c7c04029800a339c0254027882a3d7a012c001000a0a4482d8049018e012c0aa8d408023000482d82750af200541c98577009221941ab81ab004a002c025841502aa0042012c0150036079c1c983ff1892263a003c001064e19140809023000d007603f80008033000400c801b1efa0072011d04b0e6a1bfc02740198002006c03f8a7b064e008c01b801901fa13f4013802521563f5a013c00100460124251803701fa043439a86ff003a006403f84fd003629ec19385770a8600543cc859109da3e24012c01b0016260a011c01508890076000801b00ed00663f78000802f15e43504015802e0002003c0011d7e1e54588906b000e03f4333802480273f6401d8fe0801f003c700803b1c11003e03780ad1fe1003605b802e800f069c04e400389da277a000c0012382343c001800700020a3400785731fd20034317849100a2060c0fb8c1d039a038a006c0030002003c0038fe9002601443ce83bf01fa003422380231839004e00080070006003c2b981831fd207dc00580c0801f003c000828d002601a4272817b00a2060c03d8c630ece1b4c09f824d011e1db2009c113001e060c003828d002601ec0b1854d0ece00a436f9119032a3ba40b24013800e003c0c181f7001603e4089400f8ae6000a006c001001a0362001c1ff0afa00040078003002607dc005801508e6055c0aa804a802b15f400a84f70aae00c200ac57d001e000c000800d002a045456a4015801e15f40008139001a004c0018169240203640ea80291cd5004e07e8015001e15f40008013003211ec039401980260004006857d001e000c27e81e3002a35e402d81691aa207dc0058019063605a4000800d10ca00747498e7503f6030a00ec001001a016401981d5028d004e000800d0afa003c00184fd03c6169c00a8d7900b6) (q (ReplayFast.packedGroup 4 0x400587ef139e002c00a89c50012002c0018019000a2c044814005800a002c00180190e721b7c00391b51205001e000872f0e761cd4383843f0012001431282cf001600543f780070006006402484a3021e075424682d30caa27c42bc80b113c90026000800b00fe277a002c0010016005403f80490946006c0068009001e010c4c3843f000a03140424009801a002c4c780010012002c062800500060064008890322c2266a008c00b002a2712004c0030016005436e87190022271400080190092128c00440118002002c03f8016801b000400580150fde000c00c8049094623e44dc898502160014062899523061b7438c80208017000403f87ef001a004c0058011003e2b12008c0010016004c03f801d15c1002e00080230022002c00a807f0fde001c00c8049094601845f8801d0086204c3d540238026001c432401f80021fbc2bc80e4803b19540008011001a15e403f8015003a1b7438c8ccb1a3900760008013001a15e40038865003a001c001801915e6002c8da801e80270004008800d0af2002c00c80c50026075c011802523062cd2012c0150dba1c64092402380020034008801303ae15e400a87ef0092128c01186dd0e322ec4010c02108bd008e000800d0022004c00c8579018a002c3f7918303ae2c62010c44101f9) (ReplayFast.packedGroup 0 0x1064e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37034 : (runProg 6 (evenMask 217) (s37034,get4 s37034 0) p37034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h18 h40 h63 h64 h76 h80 h84 h88 h94 h96 h99 h100 h104 h109 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4308,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z5233,Z941,Z941⟩,⟨(R Z1974 u104 104),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2957 121),Z6860,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4564,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5407 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6104,Z2189,Z2189⟩,⟨Z3378,Z6995,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R Z4919 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5528 u100 100),Z1392,Z1392⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6392 u18 18),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3613,(R Z7275 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R Z647 u109 109),(R Z5086 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1735,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1735,Z1735⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6740,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3837,(R Z7523 u18 18),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4376 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R Z5284 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6891,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z291,Z4616,Z291,Z291⟩,⟨(R u121 Z1268 121),(R Z5449 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u99 99),Z6188,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3441,Z7059,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z481 76),Z4977,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5562 u109 109),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6468 u99 99),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3679,Z7322,Z3679,Z3679⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5129 u84 84) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1773,Z5748,Z1773,Z1773⟩,⟨(R u126 Z2803 126),(R Z6764 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3935,(R (R Z7551 u18 18) u99 99),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4478 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,Z5323,Z1074,Z1074⟩,⟨(R u57 Z2089 57),(R Z5976 u18 18),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6922,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4662,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1316,(R (R Z5472 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2274,Z6260,Z2274,Z2274⟩,⟨Z3509,(R Z7091 u18 18),Z3509,Z3509⟩⟩,⟨⟨Z531,(R (R Z5020 u63 63) u127 127),Z531,Z531⟩,⟨(R Z1498 u94 94),(R Z5659 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2551 121),Z6600,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3721,(R (R Z7401 u18 18) u80 80),Z3721,Z3721⟩⟩,⟨⟨(R u1 Z827 1),(R Z5154 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1876,Z5770,Z1876,Z1876⟩,⟨(R Z2850 u63 63),(R Z6792 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4108,(R Z7615 u99 99),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4519,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),Z5375,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2160 u58 58),Z6036,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3322,(R Z6945 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4718 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1364,(R (R Z5493 u63 63) u127 127),Z1364,Z1364⟩,⟨(R u126 Z2390 126),(R Z6328 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R Z7202 u18 18),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z596 76),Z5049,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1666 1),(R (R Z5682 u100 100) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),Z6715,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3778,(R (R Z7461 u80 80) u99 99),Z3778,Z3778⟩⟩,⟨⟨Z909,(R Z5179 u84 84),Z909,Z909⟩,⟨(R Z1923 u109 109),(R Z5793 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u116 (R u88 Z2917 88) 116),Z6817,(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩,⟨(R Z4208 u100 100),(R Z7753 u99 99),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4322 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z5256 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2961 121),(R Z6866 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4580,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5416 u63 63) u127 127),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2207,(R Z6116 u18 18),Z2207,Z2207⟩,⟨Z3385,Z7012,Z3385,Z3385⟩⟩,⟨⟨Z440,Z4937,Z440,Z440⟩,⟨Z1398,Z5532,Z1398,Z1398⟩,⟨Z2454,Z6412,Z2454,Z2454⟩,⟨Z3635,(R Z7297 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z652,(R Z5096 u84 84),Z652,Z652⟩,⟨Z1746,(R (R Z5716 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R Z2741 u54 54) u61 61),Z6745,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3858,(R Z7528 u18 18),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨(R u40 Z2041 40),Z5869,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z3047 121),Z6895,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z295,(R Z4635 u109 109),Z295,Z295⟩,⟨(R u121 Z1276 121),Z5458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R Z6206 u99 99),Z2245,Z2245⟩,⟨Z3449,Z7067,Z3449,Z3449⟩⟩,⟨⟨Z491,(R Z4995 u100 100),Z491,Z491⟩,⟨Z1447,Z5575,Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6492,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,Z7337,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5136 u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R (R Z5752 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2812 126),Z6769,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4056,Z7568,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4490 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R (R Z1098 u18 18) u24 24) u30 30) u54 54),(R (R Z5339 u63 63) u127 127),(R (R (R (R Z1098 u18 18) u24 24) u30 30) u54 54),(R (R (R (R Z1098 u18 18) u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2100 57),Z5992,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z6926,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4670 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1337 u94 94),Z5476,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u76 Z2281 76),Z6272,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3527,(R Z7130 u99 99),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5028 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1577 u15 15) u32 32) u63 63),(R Z5665 u100 100),(R (R (R Z1577 u15 15) u32 32) u63 63),(R (R (R Z1577 u15 15) u32 32) u63 63)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z6632 u99 99),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,⟨Z3733,(R Z7411 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z847 65),(R Z5161 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨Z2855,(R Z6798 u18 18),Z2855,Z2855⟩,⟨(R (R Z4120 u63 63) u127 127),Z7654,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4531,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z6046 u18 18),Z2166,Z2166⟩,⟨Z3328,(R Z6951 u18 18),Z3328,Z3328⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4726 u63 63) u127 127),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1375,(R (R Z5502 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2396 u109 109),(R Z6354 u18 18),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3583,(R (R Z7208 u18 18) u99 99),Z3583,Z3583⟩⟩,⟨⟨Z605,(R (R Z5055 u63 63) u127 127),Z605,Z605⟩,⟨(R u65 Z1695 65),(R Z5690 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),Z6719,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3786,(R Z7483 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R Z913 u84 84),(R Z5185 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1937 40),Z5800,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2945 57),Z6828,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4246,Z7767,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4342,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z5262,Z969,Z969⟩,⟨(R u7 Z1990 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6880,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z262,(R (R Z4587 u63 63) u127 127),Z262,Z262⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5423 u109 109),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2221,(R Z6144 u99 99),Z2221,Z2221⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z467 76),Z4955,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1417 u12 12) u32 32),Z5548,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z6424 u99 99),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3647,(R Z7303 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z663,(R (R Z5103 u84 84) u100 100),Z663,Z663⟩,⟨Z1758,(R Z5725 u109 109),Z1758,Z1758⟩,⟨Z2761,Z6752,Z2761,Z2761⟩,⟨Z3863,(R (R Z7539 u18 18) u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4416,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R (R Z5311 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u40 Z2048 40),Z5956,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u121 Z3060 121),Z6901,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1282,(R (R Z5463 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2253,Z6232,Z2253,Z2253⟩,⟨Z3470,(R Z7072 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5582,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6556,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z7370 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R Z754 u80 80),(R Z5142 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u40 Z1823 40),Z5758,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u126 Z2818 126),(R (R Z6779 u18 18) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4076 u100 100),(R Z7590 u99 99),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4500 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1103 88),(R Z5358 u100 100),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u121 Z2119 121),(R Z6002 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6933 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4682,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1346,(R Z5483 u109 109),Z1346,Z1346⟩,⟨Z2308,(R (R Z6294 u18 18) u80 80),Z2308,Z2308⟩,⟨Z3533,(R Z7154 u99 99),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z582 76),Z5039,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 Z1582 96),(R Z5670 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u116 Z2590 116),Z6660,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3739,(R Z7417 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5165 u84 84) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z5779,Z1898,Z1898⟩,⟨(R Z2873 u127 127),(R Z6805 u18 18),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨(R Z4154 u84 84),(R Z7741 u99 99),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4546,Z160,Z160⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5388,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2175,Z6064,Z2175,Z2175⟩,⟨Z3353,Z6963,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z5506,Z1384,Z1384⟩,⟨(R Z2423 u15 15),(R Z6368 u18 18),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3593,Z7217,Z3593,Z3593⟩⟩,⟨⟨(R Z620 u15 15),(R Z5071 u84 84),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1712,(R Z5696 u100 100),Z1712,Z1712⟩,⟨(R Z2665 u99 99),Z6725,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3805,(R (R Z7494 u18 18) u99 99),Z3805,Z3805⟩⟩,⟨⟨Z917,(R (R (R Z5191 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨Z1957,(R (R Z5810 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6844,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4252 u63 63) u127 127),(R Z7800 u99 99),(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4358,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u18 18) u52 52),Z5270,(R (R Z994 u18 18) u52 52),(R (R Z994 u18 18) u52 52)⟩,⟨(R u7 Z1996 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z6886 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z269,Z4598,Z269,Z269⟩,⟨(R u57 Z1242 57),(R (R Z5430 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u99 99),(R Z6176 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3425,(R Z7054 u18 18),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z477 76),Z4963,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1424,Z5556,Z1424,Z1424⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6448,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3663,(R Z7310 u18 18),Z3663,Z3663⟩⟩,⟨⟨Z687,(R Z5113 u84 84),Z687,Z687⟩,⟨(R Z1762 u100 100),(R (R Z5737 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2769,Z6758,Z2769,Z2769⟩,⟨Z3875,(R Z7545 u18 18),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4471 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5318,Z1067,Z1067⟩,⟨(R u40 Z2054 40),Z5964,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6917 u80 80),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4652,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5468,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2264 u12 12),(R Z6240 u18 18),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3498,(R Z7078 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z523 76),Z5008,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1490,(R Z5653 u100 100),Z1490,Z1490⟩,⟨(R u121 Z2544 121),(R Z6576 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3715,Z7392,Z3715,Z3715⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5148 u84 84),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u40 Z1831 40),(R Z5766 u109 109),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2832,(R (R Z6786 u80 80) u99 99),Z2832,Z2832⟩,⟨(R Z4092 u109 109),Z7596,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4511 u63 63) u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1114 88),Z5367,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨Z3318,(R Z6938 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z334,Z4698,Z334,Z334⟩,⟨Z1358,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6312 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3566,Z7176,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z592 76),Z5043,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z5675 u100 100),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨Z2611,Z6700,Z2611,Z2611⟩,⟨Z3757,(R (R Z7446 u80 80) u99 99),Z3757,Z3757⟩⟩,⟨⟨Z897,(R Z5174 u84 84),Z897,Z897⟩,⟨(R Z1919 u109 109),(R (R Z5785 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2877 u127 127),(R Z6811 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4184 u84 84),Z7747,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4554,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1167 71),Z5401,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,Z6080,Z2185,Z2185⟩,⟨Z3372,(R Z6975 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R Z4912 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5522 u100 100),Z1388,Z1388⟩,⟨Z2432,(R (R Z6376 u18 18) u99 99),Z2432,Z2432⟩,⟨Z3606,Z7254,Z3606,Z3606⟩⟩,⟨⟨Z626,(R Z5079 u84 84),Z626,Z626⟩,⟨Z1726,(R Z5702 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2703 116),(R Z6733 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3824,(R Z7500 u18 18),Z3824,Z3824⟩⟩,⟨⟨Z924,(R (R Z5207 u63 63) u127 127),Z924,Z924⟩,⟨Z1969,(R (R Z5816 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2953 121),(R Z6849 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4288,(R Z7822 u99 99),Z4288,Z4288⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4310 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5234 u63 63) u127 127),Z942,Z942⟩,⟨Z1975,(R Z5833 u109 109),Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6862,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4566,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5409,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z6106,Z2194,Z2194⟩,⟨Z3380,Z6998,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5529 u100 100),Z1393,Z1393⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6400 u18 18),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3620,(R (R Z7293 u18 18) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1736,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1736,Z1736⟩,⟨Z2719,(R Z6741 u99 99),Z2719,Z2719⟩,⟨Z3840,(R (R Z7524 u18 18) u99 99),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4383,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1038,Z1038⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5865 u63 63) u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R (R Z4618 u63 63) u127 127),Z292,Z292⟩,⟨(R u121 Z1270 121),(R Z5451 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6196,Z2242,Z2242⟩,⟨Z3443,Z7060,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4978 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 Z1433 96),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6472,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3689,(R Z7325 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5132 u84 84) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1787,(R (R Z5749 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u126 Z2806 126),(R Z6765 u18 18),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3947,(R Z7553 u18 18),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4484 u100 100) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,Z5324,Z1075,Z1075⟩,⟨(R u57 Z2091 57),Z5980,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6923,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1322,(R Z5473 u109 109),Z1322,Z1322⟩,⟨(R u76 Z2275 76),Z6264,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3512,Z7097,Z3512,Z3512⟩⟩,⟨⟨Z535,Z5022,Z535,Z535⟩,⟨Z1553,(R Z5661 u100 100),Z1553,Z1553⟩,⟨Z2560,(R Z6604 u99 99),Z2560,Z2560⟩,⟨Z3722,(R (R Z7403 u18 18) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1877,Z5771,Z1877,Z1877⟩,⟨(R Z2851 u63 63),(R Z6793 u18 18),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4114,Z7627,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4523 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5376,Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),Z6038,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,(R Z6946 u18 18),Z3323,Z3323⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4719 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1365,Z5496,Z1365,Z1365⟩,⟨(R u126 Z2391 126),(R Z6340 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z7203 u18 18),Z3574,Z3574⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5050 u63 63) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5685 u100 100) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2638 u52 52),(R Z6716 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3780,(R Z7467 u80 80),Z3780,Z3780⟩⟩,⟨⟨Z910,(R Z5180 u84 84),Z910,Z910⟩,⟨Z1924,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6821,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4211,Z7756,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5840,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2962 121),(R Z6868 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4582,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R (R Z5417 u63 63) u127 127),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨Z2210,Z6120,Z2210,Z2210⟩,⟨Z3386,Z7015,Z3386,Z3386⟩⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨Z1403,Z5539,Z1403,Z1403⟩,⟨(R u40 Z2459 40),Z6416,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3642,(R Z7298 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z653,(R Z5098 u84 84),Z653,Z653⟩,⟨Z1755,(R Z5717 u109 109),Z1755,Z1755⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6749 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3859,(R Z7530 u18 18),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4405,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R (R Z5302 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u40 Z2042 40),(R (R Z5870 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z296,(R Z4636 u109 109),Z296,Z296⟩,⟨(R u121 Z1277 121),Z5459,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R Z6208 u99 99),Z2247,Z2247⟩,⟨Z3456,(R (R Z7068 u18 18) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z493,(R Z4997 u100 100),Z493,Z493⟩,⟨Z1461,(R (R Z5576 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6536,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,Z7354,Z3694,Z3694⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1819 40),Z5754,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2813 126),Z6771,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4064,Z7572,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4491 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5352 u100 100),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2102 57),Z5996,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3205 126),Z6928,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4671 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1339 u94 94),Z5478,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2284 76),Z6280,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3528,(R Z7138 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z576 76),(R Z5031 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z5666 u100 100),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z6640 u99 99),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3735,(R Z7413 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),(R Z5162 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5776,Z1894,Z1894⟩,⟨Z2863,(R (R Z6799 u18 18) u99 99),Z2863,Z2863⟩,⟨(R (R Z4142 u84 84) u100 100),Z7661,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4534,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5384,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,(R Z6048 u18 18),Z2167,Z2167⟩,⟨Z3337,(R (R Z6952 u18 18) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4727 u63 63) u127 127),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1378,Z5503,Z1378,Z1378⟩,⟨Z2401,(R Z6356 u18 18),Z2401,Z2401⟩,⟨Z3585,(R Z7209 u18 18),Z3585,Z3585⟩⟩,⟨⟨Z606,(R (R Z5056 u63 63) u127 127),Z606,Z606⟩,⟨(R u65 Z1703 65),(R Z5691 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2646 116),Z6721,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3789,(R Z7489 u18 18),Z3789,Z3789⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5801 u63 63) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6840,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4248,(R Z7769 u99 99),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4344,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,Z5264,Z978,Z978⟩,⟨(R u7 Z1992 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6882,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z265,Z4594,Z265,Z265⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5426,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2222,Z6148,Z2222,Z2222⟩,⟨Z3415,Z7031,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z469 76),Z4959,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5549,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u40 Z2463 40),Z6428,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3649,(R Z7304 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5104 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1759 u100 100),(R Z5730 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2764,Z6754,Z2764,Z2764⟩,⟨Z3864,(R Z7540 u18 18),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4419 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R (R Z5312 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u40 Z2049 40),Z5958,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3069 u127 127),(R Z6903 u18 18),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1288,Z5464,Z1288,Z1288⟩,⟨Z2254,(R Z6234 u80 80),Z2254,Z2254⟩,⟨Z3471,(R Z7073 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5004 u109 109),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1484,(R (R Z5583 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u121 Z2538 121),Z6560,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3710,Z7371,Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5145 u84 84),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R u40 Z1825 40),Z5759,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2825,(R Z6780 u80 80),Z2825,Z2825⟩,⟨Z4082,Z7591,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4502 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1105 88),(R Z5361 u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u121 Z2123 121),(R Z6004 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6934 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4684,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1349,(R Z5484 u109 109),Z1349,Z1349⟩,⟨Z2310,(R (R Z6296 u18 18) u80 80),Z2310,Z2310⟩,⟨Z3534,(R Z7155 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z586 76),Z5040,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1584 96),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 Z2598 116),Z6664,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3741,(R Z7420 u80 80),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5168 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z5780,Z1900,Z1900⟩,⟨Z2874,Z6806,Z2874,Z2874⟩,⟨(R Z4164 u84 84),Z7742,(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4548,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5389 u63 63) u127 127),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2177,Z6068,Z2177,Z2177⟩,⟨Z3355,Z6967,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4731 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R (R Z5507 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2425 u15 15) u63 63),(R Z6370 u18 18),(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3594,(R Z7220 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1714,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1714,Z1714⟩,⟨(R u116 Z2693 116),Z6730,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3806,(R Z7495 u18 18),Z3806,Z3806⟩⟩,⟨⟨Z919,(R (R (R Z5192 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨Z1959,Z5812,Z1959,Z1959⟩,⟨(R u121 Z2950 121),Z6845,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4267 u100 100),(R Z7802 u99 99),(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z6887 u18 18),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4602,Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5443 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z6178 u18 18),Z2238,Z2238⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z478 76),Z4964,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5557,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2481,Z6456,Z2481,Z2481⟩,⟨Z3670,(R Z7316 u18 18),Z3670,Z3670⟩⟩,⟨⟨Z696,(R (R (R Z5114 u63 63) u84 84) u127 127),Z696,Z696⟩,⟨Z1763,Z5741,Z1763,Z1763⟩,⟨Z2770,Z6760,Z2770,Z2770⟩,⟨Z3881,(R (R Z7546 u18 18) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R Z4472 u100 100),Z35,Z35⟩,⟨Z1070,Z5320,Z1070,Z1070⟩,⟨(R u40 Z2055 40),Z5968,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u116 Z3105 116),(R Z6918 u18 18),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4654,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1312 u18 18) u58 58),Z5469,(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2269,Z6244,Z2269,Z2269⟩,⟨Z3501,(R Z7081 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z525 76),Z5010,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1495 u94 94),(R Z5654 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z7396,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z5150 u84 84),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1833,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1833,Z1833⟩,⟨Z2837,(R Z6787 u80 80),Z2837,Z2837⟩,⟨Z4094,(R Z7605 u99 99),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1115 88),Z5371,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨Z3319,(R (R Z6939 u80 80) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4707 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3568,(R Z7189 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5046 u63 63) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5676 u100 100),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,⟨Z3763,(R Z7447 u80 80),Z3763,Z3763⟩⟩,⟨⟨Z899,(R Z5175 u84 84),Z899,Z899⟩,⟨Z1920,(R (R Z5787 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2878,Z6812,Z2878,Z2878⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7748 u99 99),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4555,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z6086,Z2186,Z2186⟩,⟨Z3373,Z6976,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R Z4914 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5524 u100 100) u109 109),Z1389,Z1389⟩,⟨Z2434,(R Z6380 u18 18),Z2434,Z2434⟩,⟨Z3609,(R Z7265 u99 99),Z3609,Z3609⟩⟩,⟨⟨Z628,(R (R Z5080 u84 84) u109 109),Z628,Z628⟩,⟨Z1729,(R Z5703 u100 100),Z1729,Z1729⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6735,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3830,(R Z7502 u18 18),Z3830,Z3830⟩⟩,⟨⟨Z926,(R Z5210 u100 100),Z926,Z926⟩,⟨(R Z1971 u104 104),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6856 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4291,(R Z7827 u99 99),Z4291,Z4291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4311 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z5248 u100 100),Z943,Z943⟩,⟨(R Z1976 u104 104),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6863 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R (R Z5411 u63 63) u127 127),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2196,Z6108,Z2196,Z2196⟩,⟨Z3382,(R Z7009 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5530 u100 100),Z1394,Z1394⟩,⟨(R Z2452 u127 127),Z6404,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3632,(R Z7294 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R Z650 u109 109),(R Z5093 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1743,Z5710,Z1743,Z1743⟩,⟨Z2735,Z6742,Z2735,Z2735⟩,⟨Z3841,(R Z7525 u18 18),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4387,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,Z5296,Z1041,Z1041⟩,⟨(R u40 Z2031 40),(R (R Z5867 u63 63) u127 127),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,(R Z4622 u109 109),Z293,Z293⟩,⟨(R u121 Z1271 121),(R Z5452 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6200,Z2243,Z2243⟩,⟨Z3445,(R Z7061 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z484,(R Z4992 u100 100),Z484,Z484⟩,⟨(R u76 Z1436 76),Z5570,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6480,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3690,Z7334,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5133 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z5750,Z1788,Z1788⟩,⟨(R u126 Z2807 126),Z6766,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3963,(R Z7561 u18 18),Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4486 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z5984,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3197 126),Z6924,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1328,Z5474,Z1328,Z1328⟩,⟨(R u76 Z2278 76),(R Z6266 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3519,(R Z7100 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z545,Z5023,Z545,Z545⟩,⟨Z1564,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1564,Z1564⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6620,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3725,(R (R (R Z7404 u18 18) u80 80) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨Z2852,(R Z6794 u18 18),Z2852,Z2852⟩,⟨Z4116,Z7646,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4526,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6040,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3324,(R Z6947 u18 18),Z3324,Z3324⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4720 u63 63) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1372,(R (R Z5498 u63 63) u127 127),Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R Z6348 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,(R Z7205 u18 18),Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5052,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),(R Z6717 u18 18),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3782,(R (R Z7470 u80 80) u99 99),Z3782,Z3782⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u40 Z1925 40),Z5796,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2940 57),(R Z6822 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4227,Z7763,Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4332,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z5258,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5842 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4584,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z5419 u100 100),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨Z2213,Z6124,Z2213,Z2213⟩,⟨Z3388,(R Z7016 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z461 u12 12),Z4950,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1409,(R (R Z5541 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u64 Z2460 64),Z6420,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3644,(R Z7299 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z654,(R Z5100 u84 84),Z654,Z654⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6750 u18 18),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3861,(R (R Z7532 u18 18) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4408,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R (R Z5306 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u40 Z2044 40),(R (R Z5871 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z3058 121),Z6898,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z297,(R Z4644 u109 109),Z297,Z297⟩,⟨(R u121 Z1279 121),Z5461,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z6212,Z2248,Z2248⟩,⟨Z3458,(R Z7069 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z4998 u100 100),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5577,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6544 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R Z7355 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),(R Z5138 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z5755,Z1820,Z1820⟩,⟨(R u126 Z2815 126),(R Z6772 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4068,Z7588,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4492 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5353 u100 100),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z5998,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z6931,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4672 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1340 u94 94),Z5479,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u76 Z2287 76),Z6284,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3530,(R Z7145 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 Z1580 96),(R Z5668 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R Z6644 u99 99),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3737,(R Z7415 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R Z5163 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z5777,Z1895,Z1895⟩,⟨Z2864,(R Z6800 u18 18),Z2864,Z2864⟩,⟨(R Z4146 u84 84),(R Z7672 u99 99),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4539,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5385,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨Z3351,(R Z6956 u18 18),Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R Z4728 u63 63) u127 127),Z387,Z387⟩,⟨Z1379,Z5504,Z1379,Z1379⟩,⟨Z2402,(R Z6362 u18 18),Z2402,Z2402⟩,⟨Z3589,(R Z7212 u18 18),Z3589,Z3589⟩⟩,⟨⟨Z609,(R Z5058 u84 84),Z609,Z609⟩,⟨(R u65 Z1704 65),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),Z6723,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3801,(R Z7491 u18 18),Z3801,Z3801⟩⟩,⟨⟨Z915,(R Z5188 u84 84),Z915,Z915⟩,⟨Z1955,Z5804,Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R Z6841 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4250 u63 63) u127 127),(R Z7797 u99 99),(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4350,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z992 u18 18) u24 24) u52 52),Z5266,(R (R (R Z992 u18 18) u24 24) u52 52),(R (R (R Z992 u18 18) u24 24) u52 52)⟩,⟨(R u7 Z1993 7),Z5850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6884,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z267,Z4595,Z267,Z267⟩,⟨Z1235,Z5427,Z1235,Z1235⟩,⟨Z2234,Z6168,Z2234,Z2234⟩,⟨Z3422,Z7037,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z470 76),Z4961,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1421 96),(R (R Z5550 u63 63) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u64 Z2464 64),Z6436,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3651,(R Z7307 u18 18),Z3651,Z3651⟩⟩,⟨⟨Z683,(R Z5106 u84 84),Z683,Z683⟩,⟨(R Z1760 u100 100),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2766,Z6756,Z2766,Z2766⟩,⟨Z3866,(R Z7542 u18 18),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4420 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5315 u100 100),Z1058,Z1058⟩,⟨(R u40 Z2052 40),Z5960,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z309 7),Z4650,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1291,Z5466,Z1291,Z1291⟩,⟨Z2256,(R Z6236 u80 80),Z2256,Z2256⟩,⟨Z3472,(R Z7074 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z519 u15 15),Z5005,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1485,(R (R Z5585 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2541 121),Z6568,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,Z7376,Z3712,Z3712⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5146 u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1827,(R (R Z5760 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2826,(R Z6783 u80 80),Z2826,Z2826⟩,⟨Z4086,Z7593,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4507 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1106 88),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u121 Z2125 121),Z6008,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6936 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4688,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,(R Z5485 u109 109),Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6300 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,Z7167,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5041 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1585 96),(R Z5673 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 Z2599 116),Z6672,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3754,(R Z7422 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z859,(R (R Z5170 u84 84) u109 109),Z859,Z859⟩,⟨Z1903,(R (R Z5782 u63 63) u127 127),Z1903,Z1903⟩,⟨(R Z2875 u127 127),Z6808,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z4168 u84 84),Z7744,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4550 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5395 u109 109),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2180,Z6070,Z2180,Z2180⟩,⟨Z3357,Z6968,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4732 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R (R Z5508 u63 63) u127 127),Z1386,Z1386⟩,⟨(R (R Z2426 u15 15) u63 63),(R Z6372 u18 18),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3595,Z7232,Z3595,Z3595⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5076 u84 84) u100 100),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1723,(R Z5698 u100 100),Z1723,Z1723⟩,⟨(R u116 Z2694 116),Z6731,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3809,(R Z7497 u18 18),Z3809,Z3809⟩⟩,⟨⟨Z921,Z5193,Z921,Z921⟩,⟨Z1960,(R (R Z5813 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2951 121),Z6847,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4275,Z7804,Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5276 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u71 Z2018 71),(R (R Z5859 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z288,Z4610,Z288,Z288⟩,⟨(R u57 Z1250 57),(R Z5447 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2239 u99 99),(R Z6180 u18 18),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3428,Z7056,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4965 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 Z1427 96),(R (R Z5558 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6460,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3675,(R Z7317 u18 18),Z3675,Z3675⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5127 u84 84) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1764 u100 100),(R (R Z5742 u63 63) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2771,Z6761,Z2771,Z2771⟩,⟨Z3915,(R (R Z7548 u18 18) u99 99),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z5321,Z1072,Z1072⟩,⟨Z2083,(R Z5972 u80 80),Z2083,Z2083⟩,⟨(R u116 Z3117 116),Z6919,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4659,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z5470,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2271,Z6248,Z2271,Z2271⟩,⟨Z3503,(R Z7085 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5011 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1496 u94 94),(R Z5656 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2548 121),Z6588,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,(R (R Z7398 u18 18) u80 80),Z3718,Z3718⟩⟩,⟨⟨Z811,(R Z5151 u84 84),Z811,Z811⟩,⟨(R u40 Z1836 40),Z5768,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2838,(R Z6789 u80 80),Z2838,Z2838⟩,⟨Z4096,(R Z7612 u99 99),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z87,Z4514,Z87,Z87⟩,⟨(R u88 Z1118 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6030,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3320,(R Z6940 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z336 7),Z4716,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1361,Z5489,Z1361,Z1361⟩,⟨(R u126 Z2386 126),(R (R Z6322 u80 80) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R Z7192 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5047,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1659,(R Z5678 u100 100),Z1659,Z1659⟩,⟨Z2632,Z6713,Z2632,Z2632⟩,⟨Z3775,(R Z7450 u80 80),Z3775,Z3775⟩⟩,⟨⟨Z907,(R Z5176 u84 84),Z907,Z907⟩,⟨(R Z1921 u109 109),(R (R Z5788 u63 63) u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6814,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7750 u99 99),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨Z194,Z4556,Z194,Z194⟩,⟨(R u71 Z1171 71),Z5403,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨Z3375,Z6993,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z4915 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5525 u100 100),Z1390,Z1390⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6386 u18 18),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,Z7266,Z3610,Z3610⟩⟩,⟨⟨Z631,(R Z5081 u84 84),Z631,Z631⟩,⟨Z1730,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1730,Z1730⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6738,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3833,(R Z7503 u18 18),Z3833,Z3833⟩⟩,⟨⟨Z938,Z5220,Z938,Z938⟩,⟨(R Z1972 u104 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2955 121),Z6857,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4312 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z5253 u100 100),Z958,Z958⟩,⟨Z1977,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z6865 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4578,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1212 88),(R (R Z5414 u63 63) u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2198,(R Z6112 u80 80),Z2198,Z2198⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R Z4936 u63 63) u127 127),Z436,Z436⟩,⟨Z1396,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1396,Z1396⟩,⟨(R (R Z2453 u109 109) u127 127),Z6410,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3633,(R Z7295 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z651 u109 109),(R Z5095 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨(R (R Z2740 u54 54) u61 61),Z6744,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3854,(R Z7527 u18 18),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4396,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R (R Z5297 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u40 Z2035 40),(R (R Z5868 u63 63) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z3046 121),(R Z6894 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R Z4624 u109 109),Z294,Z294⟩,⟨(R u121 Z1274 121),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6204,Z2244,Z2244⟩,⟨Z3446,Z7064,Z3446,Z3446⟩⟩,⟨⟨Z485,(R (R Z4994 u100 100) u109 109),Z485,Z485⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5571 u63 63) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2507,Z6484,Z2507,Z2507⟩,⟨Z3691,Z7335,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5134 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,(R (R Z5751 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u126 Z2809 126),Z6767,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3967,(R Z7563 u18 18),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4487 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R Z5326 u63 63) u127 127),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨(R u57 Z2095 57),Z5990,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),(R Z6925 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4669 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1336 u94 94),Z5475,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2280,(R Z6268 u99 99),Z2280,Z2280⟩,⟨Z3522,Z7129,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z574 76),Z5027,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5663 u100 100),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z6628,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3727,(R (R Z7408 u18 18) u80 80),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5157 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R (R Z5773 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2854,(R Z6796 u18 18),Z2854,Z2854⟩,⟨(R (R Z4118 u63 63) u127 127),Z7649,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4530,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2163,(R Z6044 u80 80),Z2163,Z2163⟩,⟨Z3326,(R Z6949 u18 18),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z361 71),Z4722,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z5499,Z1373,Z1373⟩,⟨(R u126 Z2394 126),(R Z6352 u18 18),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,(R Z7207 u18 18),Z3581,Z3581⟩⟩,⟨⟨Z599,(R (R Z5053 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5689 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),Z6718,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3783,(R (R Z7471 u80 80) u99 99),Z3783,Z3783⟩⟩,⟨⟨(R Z912 u84 84),(R Z5183 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z1928 40),Z5798,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2941 57),Z6825,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4239,Z7765,Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4334,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),Z5259,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5845,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2964 121),Z6878,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z247,(R (R Z4586 u63 63) u127 127),Z247,Z247⟩,⟨(R u88 Z1224 88),Z5420,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2216,Z6136,Z2216,Z2216⟩,⟨Z3390,Z7024,Z3390,Z3390⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4951 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5544,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2461,(R Z6422 u99 99),Z2461,Z2461⟩,⟨Z3645,(R (R Z7300 u80 80) u99 99),Z3645,Z3645⟩⟩,⟨⟨Z657,(R (R (R Z5101 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨Z1757,(R (R Z5724 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2758,Z6751,Z2758,Z2758⟩,⟨Z3862,(R Z7535 u18 18),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4414,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z5309 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u40 Z2047 40),(R (R Z5872 u63 63) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z3059 121),Z6900,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z298,(R (R (R Z4646 u63 63) u109 109) u127 127),Z298,Z298⟩,⟨(R u121 Z1280 121),Z5462,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z6224,Z2250,Z2250⟩,⟨Z3469,(R Z7070 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5000 u100 100),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5580 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z6548,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3707,Z7359,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z751 71),(R Z5141 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,Z5757,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6778,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4075 u100 100),Z7589,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4494 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1102 u18 18) u24 24) u30 30) u54 54),(R Z5356 u100 100),(R (R (R (R Z1102 u18 18) u24 24) u30 30) u54 54),(R (R (R (R Z1102 u18 18) u24 24) u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6000,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6932 u18 18) u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4674,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5480 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2289 u100 100),Z6292,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3531,(R Z7152 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z581 76),Z5036,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 Z1581 96),(R Z5669 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u116 Z2589 116),(R Z6652 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3738,(R (R Z7416 u80 80) u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5778 u63 63) u127 127),Z1897,Z1897⟩,⟨(R Z2872 u127 127),(R Z6803 u18 18),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R Z4150 u84 84),Z7682,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4540,Z141,Z141⟩,⟨(R u7 Z1149 7),Z5387,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,Z6056,Z2173,Z2173⟩,⟨Z3352,Z6961,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4729 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5505 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2412,(R Z6364 u18 18),Z2412,Z2412⟩,⟨Z3591,(R Z7214 u18 18),Z3591,Z3591⟩⟩,⟨⟨Z618,(R (R Z5061 u84 84) u100 100),Z618,Z618⟩,⟨(R Z1706 u99 99),(R Z5693 u100 100),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2657,(R Z6724 u99 99),Z2657,Z2657⟩,⟨Z3803,(R Z7493 u18 18),Z3803,Z3803⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1956,(R (R Z5806 u63 63) u127 127),Z1956,Z1956⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6842,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7799 u99 99),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4356,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z993 u18 18) u24 24) u52 52),(R (R Z5267 u63 63) u127 127),(R (R (R Z993 u18 18) u24 24) u52 52),(R (R (R Z993 u18 18) u24 24) u52 52)⟩,⟨(R u7 Z1995 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6885,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z268,Z4596,Z268,Z268⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u99 99),Z6172,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3424,(R Z7053 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z473,Z4962,Z473,Z473⟩,⟨(R u76 Z1423 76),Z5552,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u40 Z2472 40),Z6440,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3661,(R Z7308 u18 18),Z3661,Z3661⟩⟩,⟨⟨Z685,(R Z5108 u84 84),Z685,Z685⟩,⟨(R Z1761 u100 100),Z5736,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2767,(R Z6757 u99 99),Z2767,Z2767⟩,⟨Z3868,(R Z7543 u18 18),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4470 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,Z5317,Z1064,Z1064⟩,⟨(R u40 Z2053 40),Z5962,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u64 Z3077 64),Z6911,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4651,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),Z5467,(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨Z2259,(R Z6238 u18 18),Z2259,Z2259⟩,⟨Z3475,(R (R Z7075 u80 80) u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z522 76),Z5007,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1487,(R (R Z5586 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z6572,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7380 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨(R u40 Z1829 40),(R Z5765 u109 109),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2828,(R Z6785 u80 80),Z2828,Z2828⟩,⟨Z4087,Z7594,Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z5363,Z1108,Z1108⟩,⟨(R Z2131 u109 109),Z6016,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3317,(R Z6937 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4691 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,(R Z5486 u109 109),Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6304 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,(R Z7173 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z588 76),Z5042,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1605 u127 127),(R Z5674 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2602 116),Z6692,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3756,(R Z7445 u80 80),Z3756,Z3756⟩⟩,⟨⟨Z895,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z895,Z895⟩,⟨Z1909,Z5784,Z1909,Z1909⟩,⟨(R Z2876 u127 127),Z6810,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4182 u84 84),Z7745,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4551 u63 63) u127 127),Z164,Z164⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2183,(R Z6076 u99 99),Z2183,Z2183⟩,⟨Z3359,Z6974,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R Z4910 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,(R Z5521 u100 100),Z1387,Z1387⟩,⟨(R (R Z2427 u15 15) u63 63),(R (R Z6374 u18 18) u99 99),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3596,(R Z7250 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R Z625 u15 15),(R Z5077 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1724,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2697 116),Z6732,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3823,(R Z7498 u18 18),Z3823,Z3823⟩⟩,⟨⟨Z922,Z5206,Z922,Z922⟩,⟨Z1968,(R (R Z5815 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z6848,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4279,(R Z7820 u99 99),Z4279,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4375 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5283,Z1027,Z1027⟩,⟨(R u71 Z2019 71),(R (R Z5861 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,Z4614,Z290,Z290⟩,⟨(R u121 Z1265 121),(R Z5448 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2240 u99 99),Z6184,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3430,Z7058,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z480 76),(R Z4971 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1430 76),(R Z5559 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6464,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3677,Z7320,Z3677,Z3677⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5128 u84 84) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1770,(R (R Z5746 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u126 Z2800 126),Z6763,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3931,(R (R Z7549 u18 18) u99 99),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4475 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z5322,Z1073,Z1073⟩,⟨(R u57 Z2086 57),(R Z5974 u18 18),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),Z6920,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4660,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),Z5471,(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨(R u76 Z2272 76),Z6256,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3505,(R (R Z7088 u18 18) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z529 76),Z5019,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1497 u94 94),(R Z5658 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2550 121),Z6592,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3719,(R (R Z7399 u18 18) u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z823 1),(R Z5153 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨(R Z2849 u63 63),(R Z6790 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z4099,(R Z7614 u99 99),Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z88,Z4518,Z88,Z88⟩,⟨Z1121,Z5373,Z1121,Z1121⟩,⟨(R (R Z2159 u46 46) u58 58),Z6032,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,(R Z6942 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4717 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1363,Z5492,Z1363,Z1363⟩,⟨(R u126 Z2388 126),(R (R Z6324 u80 80) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R (R Z7195 u80 80) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5048,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6714,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3776,(R (R Z7454 u80 80) u99 99),Z3776,Z3776⟩⟩,⟨⟨Z908,(R (R (R Z5177 u63 63) u84 84) u127 127),Z908,Z908⟩,⟨(R Z1922 u109 109),(R Z5789 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u116 (R u88 Z2911 88) 116),Z6815,(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩,⟨Z4200,(R Z7751 u99 99),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4562,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5406,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z6100,Z2188,Z2188⟩,⟨Z3376,(R Z6994 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R Z4918 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5527 u100 100),Z1391,Z1391⟩,⟨(R Z2449 u109 109),(R Z6390 u18 18),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3611,(R Z7274 u99 99),Z3611,Z3611⟩⟩,⟨⟨Z646,(R Z5082 u84 84),Z646,Z646⟩,⟨Z1734,(R Z5705 u100 100),Z1734,Z1734⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6739,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3835,(R Z7508 u18 18),Z3835,Z3835⟩⟩,⟨⟨Z940,(R (R Z5221 u63 63) u127 127),Z940,Z940⟩,⟨(R Z1973 u104 104),(R Z5828 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2956 121),Z6859,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37034 ok37034)
