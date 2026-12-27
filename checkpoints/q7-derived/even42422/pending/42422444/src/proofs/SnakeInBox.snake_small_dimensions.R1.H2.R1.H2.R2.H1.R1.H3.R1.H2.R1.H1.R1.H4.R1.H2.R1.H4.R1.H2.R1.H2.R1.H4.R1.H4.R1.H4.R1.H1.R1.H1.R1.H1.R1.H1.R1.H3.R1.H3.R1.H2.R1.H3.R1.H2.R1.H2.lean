import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s22263 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 5771788312) (lf 155653) (lf 155653)) (node (lf 846773498580123812) (lf 1026937269984608340) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8120901719) (lf 7453376400973216923670) (lf 8120901719) (lf 8120901719)) (lf 3293463)) (node (node (lf 221195) (lf 704584) (lf 221195) (lf 221195)) (node (lf 9076626847213796245654) (lf 5682263782215928414216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8634112179769926238370) (lf 1071967772726902858) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591)) (node (node (lf 100066162565254) (lf 8634112148975479734316) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691389105) (lf 6493920523659648335884) (lf 106115691389105) (lf 106115691389105)) (node (lf 129207784521898) (lf 1071965575314260038) (lf 129207784521898) (lf 129207784521898)) (lf 3375485)) (node (node (lf 1351717) (lf 9150539923744552026166) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 891800697082265620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040055) (lf 9328836660))) (node (node (node (lf 1204363) (lf 1053958868151468056) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 9150639022727563657306) (lf 11879702695) (lf 11879702695)) (node (lf 16644776148) (lf 7453232287984164061210) (lf 16644776148) (lf 16644776148)) (lf 3227943)) (node (node (lf 385035) (lf 16643981398) (lf 385035) (lf 385035)) (node (lf 105016045559979) (lf 7453160220494521352200) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892455) (lf 972878685588357156) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 120409073901723) (lf 1116994970222805044) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 7453178237092054122508) (lf 6644359235) (lf 6644359235)) (lf 16040911023) (lf 100064886702104)) (node (node (lf 88859811120685952352403462) (lf 1116994970222919738) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 8781397857995132813332) (lf 7449731147) (lf 7449731147)) (lf 1121531563521802424) (lf 954865384912748602))) (node (node (node (lf 9463472261) (lf 12885426228) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 1103490770289606676) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253801626) (lf 1044925284241702948) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391797)) (node (node (lf 10134659219) (lf 1026915279751774252) (lf 10134659219) (lf 10134659219)) (node (lf 105565801365676) (lf 828752500516749320) (lf 105565801365676) (lf 105565801365676)) (node (lf 131407143297191) (lf 972878685722574886) (lf 131407143297191) (lf 131407143297191)) (lf 3424613)) (node (node (lf 10805829787) (lf 1026937269984591924) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 8560054939110678544396) (lf 14295802051) (lf 14295802051)) (lf 1007699) (lf 11543863340)) (node (node (lf 90068884532267570048622602) (lf 105558888218688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 8191264177221939052564) (lf 1744981) (lf 1744981)) (lf 16510599358) (lf 1026937272601968724))) (node (node (node (lf 1237127) (lf 136351656640566) (lf 1237127) (lf 1237127)) (node (lf 1387172460461703188) (lf 1103492970789290026) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2883678) (lf 127555698163816) (lf 2883678) (lf 2883678)) (lf 3211583)) (node (node (lf 46732801155093) (lf 94563771940908) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575583) (lf 882806691161735176) (lf 12953575583) (lf 12953575583)) (node (lf 136355080093924) (lf 7969903260431649685546) (lf 136355080093924) (lf 136355080093924)) (lf 3359091)) (node (node (lf 2617548835) (lf 1117021358502264884) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 7231799298206673846292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108019663920054450) (lf 15704612970)) (node (node (lf 26941055131685) (lf 116554004594760) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 6493992586751244533782) (lf 52232775720983) (lf 52232775720983)) (lf 3326217) (lf 12214255640)))) (node (node (node (node (lf 548875) (lf 136347495333912) (lf 548875) (lf 548875)) (node (lf 846773498580074636) (lf 8634058127770183745620) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426882073) (lf 8781559988681230073878) (lf 66526426882073) (lf 66526426882073)) (lf 3490073)) (node (node (lf 1269899) (lf 15704342600) (lf 1269899) (lf 1269899)) (node (lf 12886417590) (lf 828743704423596040) (lf 12886417590) (lf 12886417590)) (node (lf 59930162274341) (lf 7453232293481722200100) (lf 59930162274341) (lf 59930162274341)) (lf 3342663)) (node (node (lf 48929945346057) (lf 100060390408244) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171361) (lf 7305577262904345001996) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693613) (lf 1044957171689521246) (lf 7315693613) (lf 7315693613)) (lf 3473789)) (node (node (lf 10773348927598900822020) (lf 9150566945342316298294) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173196812426) (lf 1044923084413141012) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023607) (lf 136348502523956))) (node (node (node (lf 1597587) (lf 1026940568519524376) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 1103463281693196296) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 909828290133966874) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 1433739) (lf 136354072559706) (lf 1433739) (lf 1433739)) (node (lf 105015911276715) (lf 7305604282303086018568) (lf 105015911276715) (lf 105015911276715)) (node (lf 65428391780423) (lf 7453376408669798318116) (lf 65428391780423) (lf 65428391780423)) (lf 3440987)) (node (node (lf 981886983952621706) (lf 1035933474257109044) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15235326147) (lf 891800696545394700) (lf 15235326147) (lf 15235326147)) (lf 16040911023) (lf 9328721944)) (node (node (lf 1035923583015338118) (lf 8634031091878768312378) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 7231916391796985692180) (lf 1728595) (lf 1728595)) (lf 1007725) (lf 105562176553024))) (node (node (node (lf 10000375941) (lf 14630469684) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 87970997559318) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 999890387479543846) (lf 1810651) (lf 1810651)) (lf 3522869)) (node (node (lf 10403111059) (lf 819749695013699628) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211743) (lf 7010510420318724866056) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076843046387410583718) (lf 7453340380972290916390) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615)) (node (node (lf 10671579287) (lf 125351037157428) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 8560081960708442816524) (lf 14295801989) (lf 14295801989)) (lf 679987) (lf 12214951990)) (node (node (lf 129204361732267) (lf 8043735284817523802176) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308434414017740820) (lf 738678309885607958) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195139) (lf 125353654517846))) (node (node (node (lf 13745036271621) (lf 12482953274) (lf 13745036271621) (lf 13745036271621)) (node (lf 34638307680279) (lf 1103509466550960216) (lf 34638307680279) (lf 34638307680279)) (node (lf 6913040483) (lf 891820489096872004) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 116558232961156) (lf 1116987273641525292) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325103) (lf 1044936277747367944) (lf 12819325103) (lf 12819325103)) (node (lf 61030076604459) (lf 972878686393663536) (lf 61030076604459) (lf 61030076604459)) (lf 3506547)) (node (node (lf 3422871587) (lf 8412553067204515938358) (lf 3422871587) (lf 3422871587)) (node (lf 126457193447558) (lf 8559964871516177481748) (lf 126457193447558) (lf 126457193447558)) (lf 958549) (lf 94567328546860)) (node (node (lf 59926403964941) (lf 119852807929928) (lf 59926403964941) (lf 59926403964941)) (node (lf 65427317907527) (lf 7453232285785140805654) (lf 65427317907527) (lf 65427317907527)) (lf 3293453) (lf 14227767320)))) (node (node (node (node (lf 1106053) (lf 116553870278680) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 8634112170965712289876) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 101165808435226) (lf 66526426865737) (lf 66526426865737)) (lf 3277083)) (node (node (lf 3020038157) (lf 125358553464916) (lf 3020038157) (lf 3020038157)) (node (lf 136352328261814) (lf 7969660047360073564168) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108474425541) (lf 7969759141945038684196) (lf 128108474425541) (lf 128108474425541)) (lf 3342667)) (node (node (lf 1261056275853246472) (lf 1035927976698888244) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 869299194305118368) (lf 8559955859918876213260) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13503516619794991923246) (lf 8560181067388035842110) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 119856096296967)) (node (node (lf 125355869642914) (lf 9150620988537844842550) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624713357) (lf 7231862348601457147924) (lf 13624713357) (lf 13624713357)) (lf 1693419988264583272) (lf 954863185889493046))) (node (node (node (lf 872488965) (lf 100067101294636) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 1103500665089097736) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844702937114) (lf 7453367395972985421850) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3309867)) (node (node (lf 95668115947654) (lf 136354877866086) (lf 95668115947654) (lf 95668115947654)) (node (lf 855787295844221098) (lf 891800696276959240) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108608643271) (lf 828755801064947750) (lf 128108608643271) (lf 128108608643271)) (lf 3375457)) (node (node (lf 156132396138508) (lf 5771952180) (lf 156132396138508) (lf 156132396138508)) (node (lf 14161633475) (lf 7453223273088327909388) (lf 14161633475) (lf 14161633475)) (lf 1908913) (lf 9328836632)) (node (node (lf 1400875) (lf 1053944574500323386) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 7969849205141493235732) (lf 6107586627) (lf 6107586627)) (lf 1810621) (lf 9060401224))) (node (node (node (lf 13221666949) (lf 16643981364) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 1103492969715548186) (lf 12550856883) (lf 12550856883)) (node (lf 6376087631) (lf 101166882226224) (lf 6376087631) (lf 6376087631)) (lf 3522871)) (node (node (lf 14161240211) (lf 9150404810258172526636) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 6494019600652427411464) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66527500755045) (lf 8781559997477323096102) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 14966579351) (lf 1026940568519524404) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 7453367388276404027404) (lf 56629748359235) (lf 56629748359235)) (lf 2007251) (lf 1105992)) (node (node (lf 102816082649251) (lf 9150539929242110165056) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510599237781) (lf 101165808402454) (lf 121510599237781) (lf 121510599237781)) (lf 3449251) (lf 1053962168901124186))) (node (node (node (lf 9740205143286557491204) (lf 116561118134336) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015777091751) (lf 6051162634893771505672) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772459235) (lf 1044942876427747396) (lf 15772459235) (lf 15772459235)) (lf 3506497)) (node (node (lf 47832447000599) (lf 8486457131592242069548) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084410014100092207262) (lf 8191264170624869285896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 109412288176132714901618730) (lf 972881985465417790) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3408249)) (node (node (lf 12013838499) (lf 981884780365283382) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 7453178241490100633620) (lf 48933166964745) (lf 48933166964745)) (lf 2007253) (lf 94567328825388)) (node (node (lf 97318390292645) (lf 1035947767908483144) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 7453277321781414592534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303) (lf 15435874328)))) (node (node (node (node (lf 1597573) (lf 136347495497752) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 1053967664244621398) (lf 7449468971) (lf 7449468971)) (node (lf 5973286937) (lf 972865490777735194) (lf 5973286937) (lf 5973286937)) (lf 3195173)) (node (node (lf 94567463469188) (lf 14630469718) (lf 94567463469188) (lf 94567463469188)) (node (lf 11585104751532957909034) (lf 6124994647185017716744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099005867797004484) (lf 8560081973902582349860) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3473749)) (node (node (lf 6107389979) (lf 981886979388424244) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 6272568601973985820684) (lf 1597507) (lf 1597507)) (lf 16040943847) (lf 94567328481304)) (node (node (lf 10846928735012479320070) (lf 8633941019886220738618) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832672909) (lf 828753600833699860) (lf 14832672909) (lf 14832672909)) (lf 136905775456441) (lf 1053942377691824182))) (node (node (node (lf 2483134469) (lf 119858310889516) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879504) (lf 1103472078591655956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610245066907) (lf 8781559990880253329434) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 1204243) (lf 94562832252972) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 1044923083607834632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135805324288199) (lf 855785095410728998) (lf 135805324288199) (lf 135805324288199)) (lf 3514795)) (node (node (lf 6375596059) (lf 128649974579252) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 7453232280287582666764) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 125353654517784)) (node (node (lf 58827831894059) (lf 9150566947541339553850) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 8781532965983954173972) (lf 14295916691) (lf 14295916691)) (lf 16577716415) (lf 136348502523976))) (node (node (node (lf 188423) (lf 12214517814) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 118757994225752) (lf 12550824083) (lf 12550824083)) (node (lf 14967070879) (lf 107764488863812) (lf 14967070879) (lf 14967070879)) (lf 3473723)) (node (node (lf 1677893637) (lf 8633913990591875072044) (lf 1677893637) (lf 1677893637)) (node (lf 12953575611) (lf 7453250292487068925960) (lf 12953575611) (lf 12953575611)) (node (lf 15638257893) (lf 8560081977201117233194) (lf 15638257893) (lf 15638257893)) (lf 3285391)) (node (node (lf 12886220958) (lf 1053967664244621364) (lf 12886220958) (lf 12886220958)) (node (lf 56630687883331) (lf 6124994653782087483412) (lf 56630687883331) (lf 56630687883331)) (lf 2023603) (lf 15301927012)) (node (node (lf 8633859947400709554314) (lf 9150566950839874437184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9002984002601856041108) (lf 972865490509299734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178761) (lf 1117019160754192486))) (node (node (node (lf 9195012228) (lf 126456722931776) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669463) (lf 828739306377019400) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007363) (lf 1044943975939375174) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 100615985488019) (lf 1116987273641639980) (lf 100615985488019) (lf 100615985488019)) (node (lf 21475369008) (lf 720657313635139596) (lf 21475369008) (lf 21475369008)) (node (lf 129207851638955) (lf 909835988728627270) (lf 129207851638955) (lf 129207851638955)) (lf 3506553)) (node (node (lf 15235080355) (lf 8043735279319965663286) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 792721505279934484) (lf 57730333745161) (lf 57730333745161)) (lf 8121147447) (lf 100064886702132)) (node (node (lf 103915728511141) (lf 1117018059967332424) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106603593) (lf 999900282413105174) (lf 48934106603593) (lf 48934106603593)) (lf 3162391) (lf 94562832187416))))) (node (node (node (node (node (lf 286725) (lf 125351036878872) (lf 286725) (lf 286725)) (node (lf 792728653582860428) (lf 1035944469373567060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973401625) (lf 8560181045397803286550) (lf 5973401625) (lf 5973401625)) (lf 3326231)) (node (node (lf 352267) (lf 14630469704) (lf 352267) (lf 352267)) (node (lf 9076653869361651826838) (lf 720657313366704136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 999917875270238296) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 819742003734659206) (lf 9150638997438796218412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389089) (lf 828743704692031500) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071985919098699946) (lf 999917876880851032) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391869)) (node (node (lf 55528894341157) (lf 1026920777310191670) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 909815095591780372) (lf 14698504387) (lf 14698504387)) (lf 16712130791) (lf 119856096297012))) (node (node (node (lf 1335435) (lf 1117009263874179096) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 9150621013826612281444) (lf 12819243183) (lf 12819243183)) (node (lf 2031833) (lf 828755800259641370) (lf 2031833) (lf 2031833)) (lf 3260711)) (node (node (lf 647199) (lf 125358956118106) (lf 647199) (lf 647199)) (node (lf 105016045559963) (lf 720660611901636616) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029942616135) (lf 1044936279626416164) (lf 61029942616135) (lf 61029942616135)) (lf 3490135)) (node (node (lf 120409073868947) (lf 105557948629044) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 765699906978791436) (lf 13356277955) (lf 13356277955)) (lf 1958063) (lf 102263641554968)) (node (node (lf 127005338427555) (lf 954865381355978810) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989319) (lf 6494019607249497178132) (lf 6375989319) (lf 6375989319)) (lf 1007723) (lf 102263910219834))) (node (node (node (lf 10000343173) (lf 589876) (lf 10000343173) (lf 10000343173)) (node (lf 12953460911) (lf 972858891627593748) (lf 12953460911) (lf 12953460911)) (node (lf 990912328639266970) (lf 101166211137574) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424565)) (node (node (lf 10403094675) (lf 1035922479140732972) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 6272640657369000624136) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 999900283486847014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)) (node (node (lf 10805829783) (lf 1035944469373550644) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 828759097855049740) (lf 15369543875) (lf 15369543875)) (lf 1007667) (lf 1105972)) (node (node (lf 90068884532267569981440010) (lf 1026926274868215872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 8560262109091584475156) (lf 46734814781461) (lf 46734814781461)) (lf 15973728446) (lf 1035944471856726100))) (node (node (node (lf 1368199) (lf 105565599039546) (lf 1368199) (lf 1368199)) (node (lf 11363716796102272647188) (lf 134704671424600) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 23623090264) (lf 891817190561988670) (lf 23623090264) (lf 23623090264)) (lf 3244351)) (node (node (lf 5704687637) (lf 981879282807144492) (lf 5704687637) (lf 5704687637)) (node (lf 105015911309487) (lf 891813890416492552) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925227) (lf 8191264189316566958122) (lf 1925227) (lf 1925227)) (lf 3391859)) (node (node (lf 2885984291) (lf 837769591081353270) (lf 2885984291) (lf 2885984291)) (node (lf 13356253318) (lf 7305586274501646270484) (lf 13356253318) (lf 13356253318)) (lf 2007157) (lf 16644104312)) (node (node (lf 26941055131661) (lf 1026937269984591944) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 7453223278585886048278) (lf 48934106488855) (lf 48934106488855)) (lf 3178765) (lf 12482723864)))) (node (node (node (node (lf 286739) (lf 954863182198259736) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 8486529211176512684116) (lf 1433647) (lf 1433647)) (node (lf 5973385289) (lf 8191327228716233981974) (lf 5973385289) (lf 5973385289)) (lf 3522841)) (node (node (lf 1400971) (lf 16643981384) (lf 1400971) (lf 1400971)) (node (lf 136352328261814) (lf 7010429355525432049672) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280644) (lf 8560036937906308562980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211)) (node (node (lf 48929945329673) (lf 954863182198259764) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557105825) (lf 7453151215494289850380) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639370194860933164) (lf 1071984267011932264) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3506557)) (node (node (lf 125905692565667) (lf 8486529194683838267446) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663173) (lf 1071944682177413140) (lf 1663173) (lf 1663173)) (lf 16577781943) (lf 136348770959412))) (node (node (node (lf 1597603) (lf 1053967664244621336) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 747672312786239496) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 999900282681540634) (lf 50033349713947) (lf 50033349713947)) (lf 3195179)) (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (node (lf 105015911276699) (lf 7453178234893030866952) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808136231) (lf 7969885242734605287460) (lf 61029808136231) (lf 61029808136231)) (lf 3490139)) (node (node (lf 8043618172539877081226) (lf 1053947873035026484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 909815095054909452) (lf 13624729795) (lf 13624729795)) (lf 1958121) (lf 116557292929048)) (node (node (lf 1035927981061849222) (lf 981886979388653626) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 909828289731313684) (lf 5839167571) (lf 5839167571)) (lf 208915397509228) (lf 1116998269764829248))) (node (node (node (lf 11074117765) (lf 15301640244) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 972859991139221526) (lf 3691421747) (lf 3691421747)) (node (lf 1810645) (lf 101166479573034) (lf 1810645) (lf 1810645)) (lf 3359031)) (node (node (lf 12013723795) (lf 7822239236948668891180) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 7453232278088559411208) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266164902) (lf 7453367402570055188518) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383)) (node (node (lf 12819095707) (lf 126450683002932) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 909828289194442764) (lf 15369543813) (lf 15369543813)) (lf 111830139851395718072385586) (lf 12483354682)) (node (node (lf 102815948431523) (lf 8412670166292385923136) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486509076) (lf 747685509140365334) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227907) (lf 128652189450326))) (node (node (node (lf 9739988966106397196292) (lf 125356808634426) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638307581975) (lf 1044953869060997208) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 909834887606386756) (lf 7181475939) (lf 7181475939)) (lf 3375425)) (node (node (lf 116558232961156) (lf 954857684774584364) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 1071957875511640072) (lf 12819325087) (lf 12819325087)) (node (lf 109412288176133265261609034) (lf 7453340386469849055280) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539315)) (node (node (lf 6644097059) (lf 864791188845625398) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 720660612706942996) (lf 48933166964805) (lf 48933166964805)) (lf 958517) (lf 819749699509993516)) (node (node (lf 26941055082509) (lf 125351037157448) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 6494019608349008805910) (lf 52232641372183) (lf 52232641372183)) (lf 3326221) (lf 704536)))) (node (node (node (node (lf 1138821) (lf 5771952152) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 9150639019429028773972) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 882793498230161434) (lf 48933972287513) (lf 48933972287513)) (lf 3293467)) (node (node (lf 3020005381) (lf 126458065109076) (lf 3020005381) (lf 3020005381)) (node (lf 16644571321) (lf 8559955857719852957704) (lf 16644571321) (lf 16644571321)) (node (lf 128108474425509) (lf 8560054952304818077732) (lf 128108474425509) (lf 128108474425509)) (lf 3375445)) (node (node (lf 1269787) (lf 1053942375476805684) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 8781316788803793485836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1648378493627121710) (lf 8560199081786545356862) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 136348502523915)) (node (node (lf 125355399856260) (lf 9150639002936354357302) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810629) (lf 7969732111551181389844) (lf 1810629) (lf 1810629)) (lf 1693419988264583256) (lf 100064886964278))) (node (node (node (lf 1409359877) (lf 102266124582956) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 1103463281961631756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610379350171) (lf 7969885237237047148570) (lf 122610379350171) (lf 122610379350171)) (lf 3326251)) (node (node (lf 1140957193) (lf 136355146301546) (lf 1140957193) (lf 1140957193)) (node (lf 855787295844221082) (lf 909815094786473992) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108608643239) (lf 7453250308979743342630) (lf 128108608643239) (lf 128108608643239)) (lf 3408225)) (node (node (lf 1302559) (lf 119852807815220) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 7969732107153134878732) (lf 15235375299) (lf 15235375299)) (lf 15973810352) (lf 119855827861528)) (node (node (lf 32438747504683) (lf 1116994970223034426) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107586579) (lf 7305793440084505690132) (lf 6107586579) (lf 6107586579)) (lf 16376365244) (lf 119855827861576))) (node (node (node (lf 13221798021) (lf 102266795671606) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 999883787524096026) (lf 12282388643) (lf 12282388643)) (node (lf 6376054863) (lf 891809493980594224) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 837764093523214380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893667069982) (lf 828755799051681800) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57731273498697) (lf 828759099868315690) (lf 57731273498697) (lf 57731273498697)) (lf 3506539)) (node (node (lf 14966841503) (lf 1053962166686400564) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 7453376395475658784780) (lf 56630151028807) (lf 56630151028807)) (lf 2007219) (lf 14228185172)) (node (node (lf 129205167055019) (lf 981890277923536960) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307415701) (lf 882793497961725974) (lf 119311307415701) (lf 119311307415701)) (lf 3514795) (lf 1053967666190827620))) (node (node (node (lf 9740205143287027277830) (lf 12885606464) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015777091735) (lf 6124949611188743929864) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 909835987118014534) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 84022336846697872777953286) (lf 8634031084182186917932) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 8781559980984648679432) (lf 1581121) (lf 1581121)) (node (lf 131407411962059) (lf 1044939579503476798) (lf 131407411962059) (lf 131407411962059)) (lf 3424633)) (node (node (lf 15235063971) (lf 1026920777310076982) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 738678309751390228) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 981879286095626284)) (node (node (lf 97318390292621) (lf 1053962166686400584) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 7969786155846221561878) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260687) (lf 15704342552)))) (node (node (node (node (lf 1204359) (lf 116554004594712) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 1053968763756265558) (lf 4228243495) (lf 4228243495)) (node (lf 8120901657) (lf 1044923084815794202) (lf 8120901657) (lf 8120901657)) (lf 3227941)) (node (node (lf 139275) (lf 15301640278) (lf 139275) (lf 139275)) (node (lf 11585104751532957909018) (lf 828744803935240200) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1099005867797004452) (lf 882806693040783396) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3490133)) (node (node (lf 32437673615379) (lf 1026922976333217844) (lf 32437673615379) (lf 32437673615379)) (node (lf 4765294659) (lf 6493929530858903093260) (lf 4765294659) (lf 4765294659)) (lf 1958123) (lf 9060122648)) (node (node (lf 10847144907794593103878) (lf 102260353335354) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120959836651660) (lf 7231871355800711905300) (lf 120959836651660) (lf 120959836651660)) (lf 136904835801273) (lf 1116992772206690358))) (node (node (node (lf 4630618117) (lf 128654404042796) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 1103473178103300116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 101166076919844) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 1543675923) (lf 954857684640104492) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 6125057697579801018376) (lf 12953559227) (lf 12953559227)) (node (lf 128108608413863) (lf 882806693175001126) (lf 128108608413863) (lf 128108608413863)) (lf 3539297)) (node (node (lf 4228112407) (lf 136347495497780) (lf 4228112407) (lf 4228112407)) (node (lf 11953868501719538221060) (lf 828755799320117260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 974931) (lf 126453166161944)) (node (node (lf 58827831861283) (lf 8634103149472806371386) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698569923) (lf 7453376399873705295892) (lf 14698569923) (lf 14698569923)) (lf 16040845503) (lf 136348770959432))) (node (node (node (lf 319495) (lf 119858981978166) (lf 319495) (lf 319495)) (node (lf 837769598262853778) (lf 101166210785318) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967062686) (lf 108864000491590) (lf 14967062686) (lf 14967062686)) (lf 3506491)) (node (node (lf 3556974613) (lf 9150422824656682041388) (lf 3556974613) (lf 3556974613)) (node (lf 106115691372719) (lf 828759097586614280) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904835916005) (lf 909828291207708714) (lf 136904835916005) (lf 136904835916005)) (lf 3309935)) (node (node (lf 12886220958) (lf 1117018059967332404) (lf 12886220958) (lf 12886220958)) (node (lf 98530627489893313900199942) (lf 6272568606372032331796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859795) (lf 15436144742)) (node (node (lf 8633913991695816810634) (lf 8486529200181396406336) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 9003002017000365523092) (lf 999887088273571862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529) (lf 1117021359777448042))) (node (node (node (lf 1122438) (lf 128655746220096) (lf 1122438) (lf 1122438)) (node (lf 7010591510958326464662) (lf 7010393326728413020168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007331) (lf 972888580924571722) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 819742003734659206) (lf 8486529189186280128556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421881) (lf 6051198665889813790732) (lf 106115691421881) (lf 106115691421881)) (node (lf 130857656139978) (lf 972886383511928902) (lf 130857656139978) (lf 130857656139978)) (lf 3539321)) (node (node (lf 12013887651) (lf 8412670160794827784246) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 101165808386068) (lf 1663051) (lf 1663051)) (lf 7986798679) (lf 102263909990452)) (node (node (lf 97318390243469) (lf 1053968763756265544) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 7453340372176197894166) (lf 66526426882133) (lf 66526426882133)) (lf 3211543) (lf 954857684640038936))))) (node (node (node (node (node (lf 548869) (lf 126450682724376) (lf 548869) (lf 548869)) (node (lf 846773498580123788) (lf 1053958868151484500) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526426882121) (lf 8191264178321450680342) (lf 66526426882121) (lf 66526426882121)) (lf 3408153)) (node (node (lf 614411) (lf 15301640264) (lf 614411) (lf 614411)) (node (lf 9076653868811560468630) (lf 6124985639985762959368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930430971941) (lf 1044953871544025176) (lf 59930430971941) (lf 59930430971941)) (lf 3260743)) (node (node (lf 13745439023113) (lf 837769590141796404) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691323553) (lf 7010429357724455305228) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315742821) (lf 1044953873154637912) (lf 7315742821) (lf 7315742821)) (lf 3416479)) (node (node (lf 10773132750418740527108) (lf 1035927976699150390) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772246211) (lf 972865490375082004) (lf 15772246211) (lf 15772246211)) (lf 16712130743) (lf 126453166161972))) (node (node (node (lf 1597579) (lf 128649974693912) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 9150639028225121796196) (lf 16040468655) (lf 16040468655)) (node (lf 16644776148) (lf 7453250302382673575962) (lf 16644776148) (lf 16644776148)) (lf 3309863)) (node (node (lf 81605370723245044590002182) (lf 126458467762266) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103916399648939) (lf 6125012661583527231496) (lf 103916399648939) (lf 103916399648939)) (node (lf 61029942616103) (lf 7453340379872779288612) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)) (node (node (lf 837756402512576650) (lf 105558888153140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 101165808320524) (lf 13624713411) (lf 13624713411)) (lf 16040943847) (lf 102263909990424)) (node (node (lf 127005875298467) (lf 8043735281518988918842) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 7231889370199221420052) (lf 7449731143) (lf 7449731143)) (lf 1007707) (lf 1116994971229945914))) (node (node (node (lf 11074084997) (lf 14227767348) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1103503964429336596) (lf 12953460909) (lf 12953460909)) (node (lf 999919527894007962) (lf 891803996422455334) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473717)) (node (node (lf 12013707411) (lf 1053936877918650412) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 6494001586253917896712) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394278) (lf 1044936279760633894) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539301)) (node (node (lf 12819112095) (lf 1053958868151468084) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 7453277316283856453644) (lf 125908377182403) (lf 125908377182403)) (lf 811091) (lf 1138740)) (node (node (lf 96218878664867) (lf 1053947873035092032) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544308436063486623812) (lf 828747003898052630) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162371) (lf 1053958870366240852))) (node (node (node (lf 1630343) (lf 12482838586) (lf 1630343) (lf 1630343)) (node (lf 1387172460461588500) (lf 1103500669115629636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2883672) (lf 909831589071503422) (lf 2883672) (lf 2883672)) (lf 3277119)) (node (node (lf 10000416900) (lf 1035922479140896812) (lf 10000416900) (lf 10000416900)) (node (lf 105015911309471) (lf 909828288926007304) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030211084363) (lf 8560199070791429079082) (lf 61030211084363) (lf 61030211084363)) (lf 3424627)) (node (node (lf 3422855203) (lf 7822257256844736544822) (lf 3422855203) (lf 3422855203)) (node (lf 126457193447558) (lf 7453160227091591118868) (lf 126457193447558) (lf 126457193447558)) (lf 991349) (lf 16644137080)) (node (node (lf 24741897609229) (lf 1053958868151468104) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 7969732112650693017622) (lf 52232641470535) (lf 52232641470535)) (lf 3195149) (lf 12885426200)))) (node (node (node (node (lf 548899) (lf 1053944574500093976) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 8634103163766457532500) (lf 3288719403) (lf 3288719403)) (node (lf 8120901717) (lf 747685509408800794) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 1663115) (lf 14227783764) (lf 1663115) (lf 1663115)) (node (lf 136352328261814) (lf 7305577260705321746440) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280612) (lf 828755800930730020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244363)) (node (node (lf 1261056275853262868) (lf 100061329932340) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288670369) (lf 7969660049559096819724) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 7453367415764194721854) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 125905692565637) (lf 8634103147273783115830) (lf 125905692565637) (lf 125905692565637)) (node (lf 1810635) (lf 6272631656766815633428) (lf 1810635) (lf 1810635)) (lf 2039929) (lf 837769595577647158))) (node (node (node (lf 7158066364012550996100) (lf 1053968763756265496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 134702523547656) (lf 12819226791) (lf 12819226791)) (node (lf 12765696389844703002698) (lf 7453340374375221149722) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244331)) (node (node (lf 1433735) (lf 136354743648356) (lf 1433735) (lf 1433735)) (node (lf 105015911211163) (lf 101165808287752) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563847118798918) (lf 8560181053094384680996) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211615)) (node (node (lf 1812111373) (lf 1116998268757737524) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 972865489838211084) (lf 14161600707) (lf 14161600707)) (lf 16040927409) (lf 116557561364504)) (node (node (lf 1035927981531652230) (lf 1026922976333447226) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 972878684514615316) (lf 6107603027) (lf 6107603027)) (lf 2007261) (lf 1116998270033264704))) (node (node (node (lf 13221601413) (lf 15435874356) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 1044917585177280534) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 891806195445710890) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 14161207443) (lf 8412535047308448284716) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 8191102041038283653128) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870067985174806694) (lf 8191264187117543702566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 14966579355) (lf 128649974693940) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 972878683977744396) (lf 125908377182341) (lf 125908377182341)) (lf 2023669) (lf 12483387450)) (node (node (lf 129204227498147) (lf 8486457142587358347328) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307530437) (lf 765699907649880086) (lf 119311307530437) (lf 119311307530437)) (lf 3252619) (lf 136348502523990))) (node (node (node (lf 79791760533807327459983364) (lf 136351925076026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512784544503578646) (lf 5460866824533992112136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181492323) (lf 972885282389688388) (lf 7181492323) (lf 7181492323)) (lf 3408193)) (node (node (lf 14228299908) (lf 8043735273822407524396) (lf 14228299908) (lf 14228299908)) (node (lf 12819292335) (lf 7305766411889671651336) (lf 12819292335) (lf 12819292335)) (node (lf 109412288176133265261609002) (lf 7453376415266868084784) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619)) (node (node (lf 11208532131) (lf 8412580088802280210486) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 6125012668180596998164) (lf 57729259987013) (lf 57729259987013)) (lf 2040053) (lf 94562832187399)) (node (node (lf 59926672416805) (lf 128649974693960) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426780905495) (lf 828755799991205910) (lf 65426780905495) (lf 65426780905495)) (lf 3162383) (lf 14630469656)))) (node (node (node (node (lf 1204357) (lf 125351037042712) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 1053962166686400598) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 891800697484918810) (lf 66526426865689) (lf 66526426865689)) (lf 3440925)) (node (node (lf 9887652990688889487364) (lf 128657088397396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 8781316786604770230280) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 828759099465662500) (lf 125909316706469) (lf 125909316706469)) (lf 3391829)) (node (node (lf 3959676955) (lf 864793387331960884) (lf 3959676955) (lf 3959676955)) (node (lf 869299194036617376) (lf 720658413146783756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1648378493358686254) (lf 8560262135479863541828) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1105944)) (node (node (lf 1026915284114751620) (lf 7822284280641524072506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613965) (lf 6272640663966070390804) (lf 1613965) (lf 1613965)) (lf 1693419988130267224) (lf 981884783653765174))) (node (node (node (lf 2483101701) (lf 11543314476) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1103464382010146836) (lf 1450033) (lf 1450033)) (node (lf 121510733373595) (lf 8191264180520473935898) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 3288473613) (lf 819749693805723692) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844155546) (lf 972865489569775624) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407277777095) (lf 828759099599880230) (lf 131407277777095) (lf 131407277777095)) (lf 3440993)) (node (node (lf 2080595991) (lf 125351037042740) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 8560027917512914272268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1007733) (lf 119856096296984)) (node (node (lf 32438613270563) (lf 8412697184591615311930) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698586323) (lf 7453367392674450538516) (lf 14698586323) (lf 14698586323)) (lf 16577847519) (lf 126452897726536))) (node (node (node (lf 1105927) (lf 12214403126) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 134703463268422) (lf 12282388627) (lf 12282388627)) (node (lf 52232909938767) (lf 909823892490108976) (lf 52232909938767) (lf 52232909938767)) (lf 3391803)) (node (node (lf 1220629) (lf 7822257251347178405932) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 7010528434717234380808) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500755017) (lf 7453277332776530870314) (lf 66527500755017) (lf 66527500755017)) (lf 3342701)) (node (node (lf 12886220958) (lf 1117012562409111604) (lf 12886220958) (lf 12886220958)) (node (lf 56630687899719) (lf 5682272796012252938260) (lf 56630687899719) (lf 56630687899719)) (lf 2023651) (lf 1106006)) (node (node (lf 129205167022243) (lf 1026926274868330560) (lf 129205167022243) (lf 129205167022243)) (node (lf 9003002018649834406084) (lf 891800697216483350) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3547567) (lf 1053967666459263076))) (node (node (node (lf 9195012228) (lf 119859653066816) (lf 9195012228) (lf 9195012228)) (node (lf 101717107859607) (lf 6272523563778688778248) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789603) (lf 972886381901316166) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 9150539918246993887276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028272) (lf 5534689831825006821388) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962027) (lf 891820490707484740) (lf 131407411962027) (lf 131407411962027)) (lf 3449251)) (node (node (lf 11476983971) (lf 1053942375476953142) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 747685509006147604) (lf 48933166948361) (lf 48933166948361)) (lf 8121147495) (lf 1053936879865249836)) (node (node (lf 103915460059301) (lf 1117012562409111624) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777753) (lf 909828289865531414) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 16643981336)))) (node (node (node (node (lf 1335431) (lf 1026937269984591896) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 1117021358502264918) (lf 7449468967) (lf 7449468967)) (node (lf 16644776148) (lf 7453223280784909303834) (lf 16644776148) (lf 16644776148)) (lf 3162407)) (node (node (lf 253969) (lf 15435874390) (lf 253969) (lf 253969)) (node (lf 11585104749883086422042) (lf 7010438362724686807048) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099004218327990436) (lf 891813892295540772) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539285)) (node (node (lf 85232590957989897410068490) (lf 1035930175722176564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 7453160222693544607756) (lf 5033730115) (lf 5033730115)) (lf 16040943791) (lf 9328558104)) (node (node (lf 10847144912192639614982) (lf 981886979388538938) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 7453232284685629177876) (lf 5302214727) (lf 5302214727)) (lf 1121531563521933528) (lf 1116992772475125814))) (node (node (node (lf 2483200005) (lf 136350985551916) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381430800) (lf 1103486372243030036) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 999920078253867210) (lf 909817295420342308) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873)) (node (node (lf 1812111379) (lf 94563771777068) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 6272631650169745866760) (lf 12685107373) (lf 12685107373)) (node (lf 131407143526599) (lf 891813892429758502) (lf 131407143526599) (lf 131407143526599)) (lf 3375461)) (node (node (lf 6375596055) (lf 116554004594740) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 7453250294686092181516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 974899) (lf 128652189450264)) (node (node (lf 90067113590792198824411146) (lf 9150620990736868098106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 7969885233938512265236) (lf 14698569875) (lf 14698569875)) (lf 16510730462) (lf 116557561380948))) (node (node (node (lf 581639) (lf 125356540198966) (lf 581639) (lf 581639)) (node (lf 29140480991253) (lf 134702523793446) (lf 29140480991253) (lf 29140480991253)) (node (lf 23623090264) (lf 111063023747146) (lf 23623090264) (lf 23623090264)) (lf 3522875)) (node (node (lf 5704458261) (lf 8412580083304722071596) (lf 5704458261) (lf 5704458261)) (node (lf 12953575607) (lf 7010555456314998652936) (lf 12953575607) (lf 12953575607)) (node (lf 16712016103) (lf 7453340383171314171946) (lf 16712016103) (lf 16712016103)) (lf 3342703)) (node (node (lf 1573025) (lf 1053968763756265524) (lf 1573025) (lf 1573025)) (node (lf 98531217785703672605851654) (lf 828744804740546580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 15435874315)) (node (node (lf 8633913991695749628042) (lf 8634103152771341254720) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834291348) (lf 1044923084547358742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227913) (lf 11543085080))) (node (node (node (lf 1138699) (lf 136352327729216) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 7453115184498247565320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442819) (lf 999910178688843850) (lf 15772442819) (lf 15772442819)) (lf 3342661)) (node (node (lf 86871553228934) (lf 8634103141776224976940) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421873) (lf 6124985642184786214924) (lf 106115691421873) (lf 106115691421873)) (node (lf 130857656139946) (lf 999907981276201030) (lf 130857656139946) (lf 130857656139946)) (lf 3187075)) (node (node (lf 15235113123) (lf 8486457137089800208438) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 855771900063236116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986798647) (lf 9060286516)) (node (node (lf 103915728511117) (lf 1117019159478976584) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603545) (lf 7305793441184017317910) (lf 48934106603545) (lf 48934106603545)) (lf 3227927) (lf 100059182432280))))) (node (node (node (node (node (lf 286731) (lf 128649974415384) (lf 286731) (lf 286731)) (node (lf 846771849111306380) (lf 1117009263874195540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106505241) (lf 8560199059796312801302) (lf 48934106505241) (lf 48934106505241)) (lf 3424537)) (node (node (lf 1155211) (lf 15435874376) (lf 1155211) (lf 1155211)) (node (lf 136902151184567) (lf 6493920521460625080328) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731139018789) (lf 828753601907441700) (lf 57731139018789) (lf 57731139018789)) (lf 3293511)) (node (node (lf 48929945346069) (lf 864791188308672564) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557171377) (lf 7231790286609372577804) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742765) (lf 1071975470918910040) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 10773348923200854310916) (lf 8412697182392592056374) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772377291) (lf 999887088139354132) (lf 15772377291) (lf 15772377291)) (lf 2023655) (lf 128651921014836))) (node (node (node (lf 1335443) (lf 136347495612440) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 9150639029324633423974) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 7453277323980437848090) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 1302667) (lf 128657491050586) (lf 1302667) (lf 1302667)) (node (lf 103916399583387) (lf 7010456377123196321800) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731273252903) (lf 7453367401470543560740) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)) (node (node (lf 981871590588432522) (lf 1026926274868150324) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 882793497290637324) (lf 14161584323) (lf 14161584323)) (lf 16040943791) (lf 9060286488)) (node (node (lf 819750800901554310) (lf 8412670162993851039802) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 7453250299084138692628) (lf 7449862223) (lf 7449862223)) (lf 1007675) (lf 1116994971498381370))) (node (node (node (lf 13221568645) (lf 704564) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 1103509461987557396) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853205) (lf 909818394931970086) (lf 14832853205) (lf 14832853205)) (lf 3506485)) (node (node (lf 14161191059) (lf 1116987273641361452) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 828753600028393480) (lf 35738356211759) (lf 35738356211759)) (node (lf 8781695141208057757862) (lf 1071957877524906022) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)) (node (node (lf 14966595743) (lf 1117009263874179124) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 7969786150348663422988) (lf 15369674949) (lf 15369674949)) (lf 811059) (lf 12214919222)) (node (node (lf 102816082665643) (lf 954868679890862144) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308436063486623764) (lf 7453178242589612261398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3187075) (lf 119856096297046))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1103500669249847366) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 1044939577892864062) (lf 1859683) (lf 1859683)) (lf 3309887)) (node (node (lf 14228299922) (lf 1053936877918814252) (lf 14228299922) (lf 14228299922)) (node (lf 12819325111) (lf 972878683709308936) (lf 12819325111) (lf 12819325111)) (node (lf 59930564976683) (lf 909828291610361904) (lf 59930564976683) (lf 59930564976683)) (lf 3473779)) (node (node (lf 2886000675) (lf 8043618185729653817398) (lf 2886000675) (lf 2886000675)) (node (lf 15436669062) (lf 7969669061156398088212) (lf 15436669062) (lf 15436669062)) (lf 958565) (lf 94567060111404)) (node (node (lf 59926403964965) (lf 1117009263874179144) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834326425623) (lf 828753600967917590) (lf 47834326425623) (lf 47834326425623)) (lf 3244301) (lf 589848)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557948629016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 9150611997831264501844) (lf 3288719399) (lf 3288719399)) (node (lf 5973385241) (lf 765699907918315546) (lf 5973385241) (lf 5973385241)) (lf 3244315)) (node (node (lf 1155085) (lf 119860995244116) (lf 1155085) (lf 1155085)) (node (lf 16644513974) (lf 7453151213295266594824) (lf 16644513974) (lf 16644513974)) (node (lf 107598678076771388835266596) (lf 7453250307880231714852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293515)) (node (node (lf 1261056275853262856) (lf 1026920777309929524) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 869299194305118384) (lf 8191020978444014092300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076833839) (lf 7453376422963449479230) (lf 61030076833839) (lf 61030076833839)) (lf 3383707)) (node (node (lf 94569074278532) (lf 9150611981338590085174) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663117) (lf 6493992585651732906004) (lf 1663117) (lf 1663117)) (lf 13872496543863466164312) (lf 100064618414134))) (node (node (node (lf 1089541) (lf 11543150636) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 891787500862357512) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002650) (lf 8560145018799807512602) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260715)) (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (node (lf 102816351084699) (lf 882793497022201864) (lf 102816351084699) (lf 102816351084699)) (node (lf 108203214782563847118798886) (lf 8781695104366632828964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 19059130388) (lf 116553870278708) (lf 19059130388) (lf 19059130388)) (node (lf 15235342531) (lf 828752500785184780) (lf 15235342531) (lf 15235342531)) (lf 1958065) (lf 9060401176)) (node (node (lf 8486322024707295297670) (lf 1035930175722405946) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 7453340371076686266388) (lf 6107619411) (lf 6107619411)) (lf 2007229) (lf 116557292929096))) (node (node (node (lf 11074183301) (lf 15704342580) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 765696606900404250) (lf 3959873587) (lf 3959873587)) (node (lf 6376087639) (lf 909820593955225642) (lf 6376087639) (lf 6376087639)) (lf 3424567)) (node (node (lf 12013756563) (lf 8633895976193365557292) (lf 12013756563) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 8781397851398063046664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1908841) (lf 8560199068592405823526) (lf 1908841) (lf 1908841)) (lf 3441003)) (node (node (lf 12819095703) (lf 136347495612468) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 7453340366678639755276) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007267) (lf 12886007872)) (node (node (lf 129205167038635) (lf 8634031095177303195712) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510599237829) (lf 792721505414152214) (lf 121510599237829) (lf 121510599237829)) (lf 3318163) (lf 136348770959446))) (node (node (node (lf 9740205138888510980100) (lf 12885491776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101717107957911) (lf 720652915320127496) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 999906880153960516) (lf 15504023779) (lf 15504023779)) (lf 3440961)) (node (node (lf 47830433718291) (lf 8412670155297269645356) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819292319) (lf 7453340364479616499720) (lf 12819292319) (lf 12819292319)) (node (lf 109412288167125515646877738) (lf 909831590682116158) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375481)) (node (node (lf 11476967587) (lf 954863182198407222) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 7231817312605183361044) (lf 40136939708425) (lf 40136939708425)) (lf 2007269) (lf 954857688331354156)) (node (node (lf 11068532857727317475340) (lf 136347495612488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 7453250300183650320406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535) (lf 15301640216)))) (node (node (node (node (lf 1335429) (lf 128649974579224) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 1035953265466703958) (lf 4228243499) (lf 4228243499)) (node (lf 8120901705) (lf 909815095994433562) (lf 8120901705) (lf 8120901705)) (lf 3522845)) (node (node (lf 11610988677) (lf 136353669906516) (lf 11610988677) (lf 11610988677)) (node (lf 34638576050203) (lf 720658412878348296) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474179749) (lf 7969786163542802956324) (lf 128108474179749) (lf 128108474179749)) (lf 3424597)) (node (node (lf 3959644179) (lf 102259413696564) (lf 3959644179) (lf 3959644179)) (node (lf 869298094524989600) (lf 6051207673089068548108) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13503516619794991923246) (lf 8560262136579375169606) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1138712)) (node (node (lf 125355869642884) (lf 8412580091001303466042) (lf 125355869642884) (lf 125355869642884)) (node (lf 1810573) (lf 6494001592850987663380) (lf 1810573) (lf 1810573)) (lf 136905775456473) (lf 1026920779927552054))) (node (node (node (lf 4630585349) (lf 11543429164) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 134700913033236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 8560199061995336056858) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 3288473609) (lf 837764092583641132) (lf 3288473609) (lf 3288473609)) (node (lf 846779546229620890) (lf 999887087334047752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 131407277777063) (lf 7453277330577507614758) (lf 131407277777063) (lf 131407277777063)) (lf 3490145)) (node (node (lf 4228112411) (lf 126450682888244) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 828753600296828940) (lf 1613893) (lf 1613893)) (lf 1007735) (lf 125353386082328)) (node (node (lf 58827831877675) (lf 8634058113476532584506) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 7969876226739257507860) (lf 14295916739) (lf 14295916739)) (lf 16577847487) (lf 128649974579211))) (node (node (node (lf 73735) (lf 116560447045686) (lf 73735) (lf 73735)) (node (lf 12550824099) (lf 134703731703882) (lf 12550824099) (lf 12550824099)) (node (lf 12913148743045081579550) (lf 104465953980478) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 29138736029715) (lf 8043618180232095678508) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115691405471) (lf 7305676339897124077576) (lf 106115691405471) (lf 106115691405471)) (node (lf 66527500738633) (lf 7969786166841337839658) (lf 66527500738633) (lf 66527500738633)) (lf 3162479)) (node (node (lf 1319070) (lf 1035953265466703924) (lf 1319070) (lf 1319070)) (node (lf 56630151012419) (lf 720658413683654676) (lf 56630151012419) (lf 56630151012419)) (lf 2023635) (lf 1138774)) (node (node (lf 6862972516324592599178) (lf 1053947873035206720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002018649834406036) (lf 909815095725998102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3383707) (lf 1053968765970890854))) (node (node (node (lf 9195012228) (lf 125357211287616) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669479) (lf 6493884492663606050824) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772475619) (lf 999907979665588294) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 84023517546408279781031942) (lf 1026915279752052780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 21475369022) (lf 5682263784414951669772) (lf 21475369022) (lf 21475369022)) (node (lf 131407411765419) (lf 1071964475802632260) (lf 131407411765419) (lf 131407411765419)) (lf 3473785)) (node (node (lf 12013854883) (lf 1116992771199664182) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 765699907515662356) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 1116987274916986924)) (node (node (lf 103915460059277) (lf 1053967664244621384) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973401685) (lf 972878684648833046) (lf 5973401685) (lf 5973401685)) (lf 3326223) (lf 94561490010136)))) (node (node (node (node (lf 1597575) (lf 1035944469373550616) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 8634112174264247173210) (lf 11879702699) (lf 11879702699)) (node (lf 1777876) (lf 828753601236353050) (lf 1777876) (lf 1777876)) (lf 3211559)) (node (node (lf 385041) (lf 15704342614) (lf 385041) (lf 385041)) (node (lf 105016045559987) (lf 7305586267904576503816) (lf 105016045559987) (lf 105016045559987)) (node (lf 1099005867796758692) (lf 909828290805055524) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359063)) (node (node (lf 102815008776339) (lf 1053944574500094004) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033746499) (lf 7969669056758351577100) (lf 5033746499) (lf 5033746499)) (lf 1958119) (lf 100064618266648)) (node (node (lf 10847144912193109417990) (lf 1026922976333332538) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 7969741118750436147220) (lf 6375989323) (lf 6375989323)) (lf 1121531563521933496) (lf 102263641669690))) (node (node (node (lf 4630814725) (lf 12214255668) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 1103489670777962516) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867162) (lf 972867690203643940) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375413)) (node (node (lf 1812127763) (lf 981879282806980652) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 6493992579054663139336) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941383) (lf 909828290939273254) (lf 135805726941383) (lf 135805726941383)) (lf 3391845)) (node (node (lf 6375858207) (lf 981901273039798324) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910847266820) (lf 7969759128750899150860) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1007715) (lf 136348502523928)) (node (node (lf 90068884478223274941366282) (lf 9150639005135377612858) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981901281160872082) (lf 8560181044298291658772) (lf 981901281160872082) (lf 981901281160872082)) (lf 16510730430) (lf 981901276328181844))) (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (node (lf 1387172460461703204) (lf 101166210834470) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 23623090264) (lf 118759605141592) (lf 23623090264) (lf 23623090264)) (lf 3162431)) (node (node (lf 29138736029701) (lf 954857684640268332) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953575599) (lf 7453277314084833198088) (lf 12953575599) (lf 12953575599)) (node (lf 16712016101) (lf 7453376411968333201450) (lf 16712016101) (lf 16712016101)) (lf 3482023)) (node (node (lf 1335331) (lf 1117019159478976564) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 7010438369321756573716) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1728691) (lf 15436177510)) (node (node (lf 1417261) (lf 8634112159970596012096) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 6272631657866327261206) (lf 52232775721031) (lf 52232775721031)) (lf 3293449) (lf 426008))) (node (node (node (lf 106507) (lf 14227767368) (lf 106507) (lf 106507)) (node (lf 9076653869361651925142) (lf 5534689829625983565832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442787) (lf 1044946174962630730) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 100065692762246) (lf 9150611975841031946284) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691421857) (lf 6272559594774731063308) (lf 106115691421857) (lf 106115691421857)) (node (lf 130857655943338) (lf 1044943977549987910) (lf 130857655943338) (lf 130857655943338)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 8634031089679745056822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 882793497827508244) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986667575) (lf 116557561364532)) (node (node (lf 103915460010125) (lf 1117021358502264904) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401673) (lf 7453367393773962166294) (lf 5973401673) (lf 5973401673)) (lf 3277079) (lf 4832264216))))))
set_option maxRecDepth 524288 in
private def p22263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78c6eb81c29ce31abc3334e6f8436016c09b8e3f1cde3642312cd91023a184e30986249cdf188437686629cdb32fc735c26b17e91a4633486909cd302240a680b09ccf050c0584deb9bd6070a692c08b1a4939962158d269cc7021c05845f38be602922e7c5cf012901d603a80fa80f3010403080789cc3077c11c467f8cfe176225dc06309760d9a72fc38f04093976052868b0bdd0e0618f83809b6b36d40524e5b842a3642345c6ff0d15392e10f8e4a9cb30c340aa4db7814a36dc07a4e5380c6394a72ac1370102395272bc26b1b35395605f826b1bb1394e11080b09ca300c404a4e4f8d5e1b6c28a4e4d9bba18b22e6c0b7073a17322f8c5f10149392e04580b08be317c46ee806e8bef17dc0524e4987a61092723c4d903250e0627483808b9b0dcc02b85cc9c8b0fac6ec45ed8bda02926c9cd93033538ee71d80a49c87166c14646e38e0a1b8c2a54e0d9c1a189271ec0571c79390612283129c7f0a5c1674e3d806a01aa6cdc05700021abc31281990016000c6cd400180ae177c30080009b6b36d40cf4e3b8be6199636c86649c731bf431b823c9c6f077c1234da5801e02946d285c88c631abc3184e35818238c2719c04f1a9d03fe03080fe9c6301840a880fc9c5701840608e2a8cf71bb433d4e2f81823652716c0611c57050c07e46898cd21a22714c6670c271abc30945cf8b9e0292713c16f031d38962f780a49c47381417c4e21848a081270fc58d051d3876030814f01f5386e05f80f2837b0a5c0de4e19875e113c2174e17810606f232ac7050ca9385636c862e9c27166c2114e1180ca0d8e19183629c1f013c0724e0d8d5e17a2705c14702b138260fd82469c0f021c0fd8d9c9c0b1bcc33748079042201c06e89449043036c07188209c071644700c5ab0de21c143814dff815636f26fec0611bf7030407f45d38ba61a6a353c7050d4d194e6dc862c8baf175c32946f38dea1bca6fcc41b0fe537de2fa80a48d2b1c1434a4d4b8ad6093413046298c52352c11b4df582ce373e6e78d909be7093412f4df18aca093414d86530e1e1bbc2c84def816237b600980769af315ac6bc4d9580c2053c6ca4075802a01d26bcc24d1af137ae0528da50c5537a637e862880f7017c03d4de782a602c26f2c167095606826f1c6ed0c4137860a78ddf84e604026eec6ed0bb9040603081009bab016c6ea4ddb828a36aa6ecc059014a36dc07b4d7984be35e414d4dbf8e1e194a2f2cdbf0bc9375e3158dbf9b7e08e2021c04300ed3756019806a9ba71bfc2f24d8f9b1e08e2693c54b0b56349c3704dd18106016c0b38dc51b9f06fc6e6c61f1b971bfc3154db59b6a188230ec05b1b89173e2f686fd0bc5171e0f582388133021c0208098800b187431285c70b9e176434380048d0717c405245cd814a17b42f885c70b9a17643418005800a01ba6e4c6ed0d05371e30e8dc582ce066a6e1c31f07d60d82000c06b000203ca6e0c04500ed36fe37f86389b7b010c03a4dbb811a02c26dcc6ed0bf936de2fe8db58dda17c231ec5cf0c790016002835c9b67012c0c74d8d810e36322fcc6fd0bf136c60318271034d36be36c86109b5b010403b4dab860605526cccd990c3936a609a80f29b4f1bf430e460d8dfe183233fc6fd0cfd369637f85ee9b470c041234da18096367e04380989b3b012c04c4623818203ea2ffc5ff0db2188a6cdc0f300d617e46ccc6fd0bb1065e0458196871302341c44d978b9e18926cac27301f5364e31280a50b9e17d20cbc22903b506460c88017032d04a604481289b23059c0cc4d8f814a18dc37e85ec9b1b012404c4d8b899e14ca6c4c3d301d1361e00c802b031d011e02380768e031c042d5412b811204aa328c51f0b7d17562ea86509af335e4329417982ee05e42b045d38ba61be26c2c57509aa163a6c1c119025d360637886418e0a19026bfc57b06aa0fba6bec5850ada0a1c2d04d6f8ada35ba6bdc1730059175e2eb866b05ed192e387864a8c871a5438286b28ba3190c17b85d10cdd35e6387863e9aef098469fc5ab1a7e190a2c9c5650b2535d622485b29ae703c413646e58dca152a34bc6f50d2d35c62c085be8c13174c304465b8d561ae432d46a58e1e1a926b7c4dd0b3935b6217854b0d521bd43724d6b87de35a6349869f8e1e1a7a6b3c2b3056a095c0ec4d659ac2158230ac6151ac71bd43214243848602c26b0c027005212026afc17d045607626aec57f080603c41f84d5b8452075a33bc22703b10ece1d683b30676003c33b86fd0b8935662c786b588ba1bcc37a86b4893315bc24c4d578ad20fe41d583c49aab05bc0fa81d69aa70b641594d51811a0cac1c44d4f818203926a6c2390c3a352e37e86369a930af415b4d4782a2116a6a2c2bf0b65350e34284b98db217fa258c365096212e42b04d418b561b0469fc6f50e0d05ce0b881730ac134f603283629a77050c0aa4d39828e116a69bc14302ad34d605581589a6715b42c085a09a6302bc0ac4d2f828e055a696c06506460d9203bc05f00ed34ae2d582f50e061c143364d298af2106c2c94d278e1e1c02692c22b03b5348e0ba81d69a4315942c8848d0de21afe38286be881315942bb84090b25347e06881269a3b15942bc859287730edc1dc802c9a37169c12782c5053134660ba8227035d10b62d2844f075e10b22c7c5650b1d) (q (ReplayFast.packedGroup 6 0x164079437d810a0df2131c56b04c509862b5826084cb15ac13243cb8ad20f2a1e4c56907910f1e2b483c684bf15ac12f41c38106070a2c8c5650b210a662d38298885f1694217429d8b4e0a7214dc5a7053516562b28594878b15a41e241c181060702245c567091512362b3848c8daf01846de46d18dea1b92364c6f50d911a8637a86a08c9f1bd432746078dea181a360c6f50d811ae638286ea801f1bb4007461b8dda186a2f6c6fd0bd9171637e85c48ceb1bf436b46738cea19ca32ec6750cb9192633a86488c6b19d431a46178cea185a305c6750c151ade35c86b68d571ae435546a38d721a8a34dc6b90d351b3636f86d08d971b7c36546c38dbe1b0a2e5c70f0b951b1e38786cc8cd31c3c363450b8cd2142a36dc6690db919f6334867c8d5f1abc36d45c98dfe172233cc6ff0cf1186637f86188b571c342d547038e1616aa375c7030b551ba638485aa8dcf1c1c2d5454b8dd6152a370c6e90a951b56373854a8b971b842a5450b8daa142a007c5cb001d17262e4800e8b8b17140074d4d852e04dc10b82ce9a47016c72d4d1f817e01646d44d198ad637ca676c5a51c3133360458d5e8cef022c33b4c098116356a603c08b1aa9126e2b7849a834f018c0d341af80c606ba0d5c063035506a603181a8835b018c0d641dd811607720ebc08b03ad076604581d883b7022c0ed4c058116348a2cec56d0b390f5e2b883d68207018408140fd80c203f224fc56f093d12762b7849c87bb15c41ee43d98ae20f621eac57107a90f6e2b883da8b3f15b42cf45a18ada16825ffc0891a3d049e0448126824b0224092436780ca0d9a5f8c5831add198e1958d3c8c47018c68c40a5846202c203ac0a500ea03ec6324621951e04b453e45dd967204b45ce4365828601843114075814a01d469b8c5480eb029403a80fb189d01d603a80a50cc6311c60b806106ca37ec5c143658422020c0b38297038618b437686210bba172c02d80bd156602dc0198dc5001e01bc250831906a20d946394b45816e3752598c821123d198e05280fb8286040203ac0a500ea01e460b866300c203ec6ff862a8cc70304315cb2b025a2e0a03ac061028601d211bc1bf0c561bfc31c8663046d0da60f181e1166102960528369199233ac6168cdd1b5a2d3c107808102ce078c0df862b0dfe18e405a823886d30da46138cb719aa2fc4222c081026e0a5c10d816704d6070c31586ff0cc20b521b4c2111b5a0da42228bef167a09ac2fac5f51b82323a2fac0b500b605840f58d4d03311116108808302ce17d45e38b1d052e070c31586ff0c722fd40f180b5088a08da314c629037d216e1448c5c8beb09ac0b3808300b608442fa8b2103c6373a36cc077008a30722fac26b02ce020c02d8211052e17d21b4c05f18422ce40968dbd173908ee09b805b04d6386a052c23b014a33246758c2d19ba2bbc05b81670102083c3128dcc86c7016c1b183690bb2128437e8dc686c701ac01b83631a19197e00d802906c9189604381df03c2367465245fd8102197a052c23b014a32dc6598c21052e04dc62382110bfa17ba308cd39199917f631586ff0cc22d122f7c083038607040af816303be36cc64442d3817e04dc05b8057052e020c10882d3023a11546668d2f188d115622a80f70c0239c416a445588aa38ec16a42d380ae020c30786110dda1b642fe862f1c36070408281df1b1a2e72052c23b00b6086c169826b178e2fc45508bef010204dc14b8167038618b431586ed0dfe177431085ef0cc2066c25080a5180a2f5c09b81470c4a198e17981548c4b086c16840a5816e02941d183a7180230246968bff006e01bc1bb852b180d114602480e485a7086c02d82d31556309c6128bc7016e020c0b3813b1b22366c31081050dda2dc43168d8d03be06fa169c21b00b6020433182d2888b0bcc14442d3826e086c66a8bef15b202dc6278d9b020a34bc22282d302b908ee6fa84510c4a32dc6598acb18422ce41088083052e02dc0f181c10c561bfc31c8c4710b6084411d4b4584220b4442dc2f302b918961358e73178d11466fa885b1bea1894040813708a232dc6598b3904220a5c0f181c10c561bfc3308e3f15bf0bcc0ae8c4688a304dc040805b0436114456f8cd517e22d1414b8167017e02cc01881c30c5a18ac37686ff0b9618842f7800f0342029418c8357094233b4333c06506d1114610d805b01021144331c29702ce17d60e1862d0dda18846c84451884e2fbc56c8c4f1a72338c05b845085a7109c17982d31a72338a169c0bf0436016c09b808105a6198c33386ed0d5e17f42fa80f708aa0292228c21b089e114472a4df5999233ac6168cdd15de2d3c107808102ce02dc0f18dcd9bae06fa312ce770c4a216e6108c271642309402d821b00fe078c6fa46259cee020409b8e75026e020410d862519aa2fc414b8167017e197e08e8e150385189610d81370c4a0bcc6e680b705a638e432f4445974e216c22283bd076a039a6e6c13701022b6455082971c7e02fc714811c8c4b373405f862502ba313a312c21b00b604dc04082970c49373610d805b01022fbc58e82971b22078c6e681c09cf3146c2e14e779cee30841358bc69cef020409b8e731ceb32dc6598be91672084414b80bf03c604740e08e159c2a1842739c081043609ac5f88aa117de2c7405b829702ce) (ReplayFast.packedGroup 6 0x17be135813b1b5208540b380bb01e617ec6e581bf03ca1b620e0c00b0002070411f808f042a059c3158ab318ca0a5c0e1862d1b7208ec36b8bd6847f023c10a8167025a08fc5778621052e070c316862f1b72199411d8ccf1a762a8211fc23f00862eba11fc21502ce0a5c0e1862d0c5e36e4332823b047e34ec1868ccf175508fe0218b6483830004005821502ce020c02d81c1047e18442f78aef14fa0a5c04381c30c5a372c6dc8e2504762a8403080b102a22bc41d3852f15e517be10a81671b5a17bc5a7423f8382002c10a8167047e2bbc53e8297010e070c3168db904762a840308e66847f002c10a81670002017c6d68b4f052e070c3168db904762c740a18d3b01621c9418582b483fb04dc09a8bfa8383000411281c10c622bbc53e8297047e07f4406463188a2090404c4611826e31922f7c62b052e1b5c0e18b1d0c5a17766dc823a847f026455941c1800234c411f830d16960264572400b8002002c6448c46801730846648cb3052e085c2ee8acb0bde2ce40598001025a311c5ce800b0c22091c0ef85e9038118460008c47061a32fa005ccc900ae02bc0058ccf02a9002e6648137052e085c04086610cca18346e585f3038618440058427023917a631885e90dd5333e179830d1a9a099c1b28e6c8c23089466883a70c21203615a84ff101917be2f78c469997054c17845ef8002308465985dd0bde3324644c3050be917be5658e07191200d410b82970bde18b46ee8071199614c46674ce783fa16ca665c377199517766108dad008617720c3c2231bcd02960a980a480eb058c0df8075030d08de18d835a8003000411b8ce69b8b053c03080a4805f0854372861d03be365c6cf85df005e01c26e1c0fd1b7b00a469e4db588e214026d9c14f0e1d36a60218b709b3b093414c4ce39c5e2c2a62ac44b07ad000600082371bb6315211bc001046e338c6274d93828a377a6c8cdbf0e01357e2b685b29aab0fac07b4ceb8cba152a66ac45b1a7a0cb4221470982a6116a31bcd5f05e10da65a58283825a2eaa11bc63702ce0da405b8709046e0a0c5954be980d600c45a5485b82ce369c6f481990386099c14a82f0846f1c241b48637000205140b38d55016e083404181e3046d1c261b480b70c6e0004675870910b62e0c5f48cd490b704145eb8de118b91c26675836910b61c226bcc31b18e535be1ca8c6a90b7216c61e8a570096363407681ff1ab7112c2d9470999d60da442d8c3d009618dc0b3820d17062d142ec8de90e1206fa675c00119c705140ab485b816e08340f08ade8c53172c31f43698c6e059c1068083000233ac1b48b2b03c602d442d43698c5202d453e8b4b02ce08341818dc106d206fc3168de31ab518a60b3820d0106338c53e81e30c51357e11885bc9ab7066413382888c5306fc314862d05e6378c0cc826705122b926aacddb169533ae6758d1f9b5a2aca675c0011b5a376c572485b837e18a431682f31bc60664133885a99c73704671428383c60a0a671c16706d20a0a670cd230bfe347a66ac167050708341414ccb872a332a351c6a30dc132de0a78100984f0e5c2d946378c6e311a5f4c1df1b192b7e0b18035037e3934035470b8b5619cc17b432786520c9c2b04637997e376c00045f5828a0552169c20d03c2058c141cdd7037d01d630d862c800301d41698001184e33546758167042e0a5c133870a800300041418c4e8b8f1c0c35b845c88a3010c315400180ea0b4c1418c2500022cf42288adf0bea02d46d38637041e171a56fc20f04ce06640b085f58bea323a387c0c101f917d60968e33174d114666e827b17de099c05a820f026e17d456c8d9b02123384228815c8beb083c2fa428385a6059c107800100ea099c1418b2103c606fc386c62d1bc6348a141c167041e0a0c0e181bf052e078c5a7400185a601d4133800119d6309c66a8217052e059c385c1c3050718b46f18198800336b416980750002309456c8283189d1c260ef8d9e8507083c05b8d370505114614384228507337409b808104ce2fbc05f8d9b020a2e9c6978ce308a200a412a82850b16199c66f83a31c8900061698dad00ea00041418c648e0f070c312cdcb0cc10a0e0b3820f04ce348c30f8dcb03860a5c60b400182ce083c13380011a46187c6e58625037d00061338d3702ce083c691861f1b2e372c0e181bf052e077c5558bc71b1a02dc09d8001020a2dc213dc27b0ab20a0a169c07504ce30846648cb3196e0a5c10b82d31672078c0e0862f0cca2b7c6a642d3999232cc65b807504ce36b45658c4718420b4c5f48143026e0a5c10b81550bde0bcc3178665059d115609f84548c53083431445cf80fe173a382c05b1b251bfe02d8db4876715e46f843b187620eca258c0650961173604285cc800b017400241bd810606f21c0c08507011bf602e8de48deb0e7c6e146ed80ca02c2375c07f1ca11b9610a8dd08dbf169c6bc46dd809e063a037c05700dd01ae02b806a80e3015c038406d80ae01b2039c05700e513c62d184f089df168c27744ed8b4613b2275c5a309d510c62d28430891f159c247419980b6066204ac07f012906fe04181be823b020408e435d80ba0d721bfc08506fd0d6e02e835a86c301741b0435f80ba0d7a0cec05b0339068602d81a08337016c0cd419f80b6067a07bc05901ed03d602c80f481e7))) (q (ReplayFast.packedGroup 6 0x55410a816700b6020c09981450286051c5778aa115e20a5c05f826b08aa17f20fec1fd06322b920fec1fd063230a20fec319031107ee1828aef03830a5c3838cce831336b41b4407180e2311a0b0c0ff1a7a09bc13c8073865e0cb42b04071997e00d618c8000805f020c10b82971bd5002e000800b00e6027c0178a61184a00d456c80b3189e2cf40388d8d072e07ec1ab815b191e05140a1816119ba06245f74071984a01c47038c8e80e32e9c019808702c2070411181450dda337c038853119c901c61b984a700e236640cd41c182c233740c48bef15e6336a0c4c26b047617fc0cc407999d60a6201ac043005e0624612402f80e6000403c80b3005e294460b8b21072e0d5c0ae402f80e601e4059809f001600040178b2b006a07040b38297038618b46dc823b1c562c7201ac035038332245a7403582ce0a5c0e1862d1b7208ec318402f80e601e404d809d013e002c00081c103fa322462e8223060238bc7048bd7187a02fc01a802e83fb0704039800b02ce027c000835118ca0a5c0e1862d1b7208ec0fe8bd686a3059c6c681df037e18b46f18d2304ce0d9418c8e6d19dd0c66186815c838301cc03c800b0002070404d809d013e32245c18c5d006602f4017c223060214c463f828300e200bc2ec8bd7029e216a141c3771add00be0b3805b00e200bc2ec84a10bf2171407a831906b20d4a0e0c07300f2002c0b3809b013e016c0e08c6517060a5c05e8033038618b46ee8de3001e0c64038861d06a212841a941c180e601e404d809f001600040e08bab017a00cc1418cee86af0c2c2d9428382ce016c14b81c30c5a37746f1800f00e2187418c83510942199c67c41c195e6027c04d81c1017a00cc14183570136027c1b18019009a3434329816700b60ddc03885d91b4e171430e831b18410d8e1b186538a62344a1b1c09f1b3e077c1ca8075090e3432141c16700b60a5c0e1862d1bba36e46f1800f00e208ec30e831906a212843338c0083832ebc0e08b6480f301e403d8aaa80f30004141807906c618660218ab28beb348c13380fe86c701e4000800b00e60d8c2eec04315c90d8e04f804315e617d203cc00b00e6027c0008079047f347c3154079847e17741b18b4b00f22b921b1c16706c617d22eec16715e617d46d68b4f0bba2c722fac16715de2a842eec2970476194c0e14363969602640ef81bf0c5a33bc2ee8bf4838309ac6704073800201cc0e08cdb060217d462741c180e6336c039800b0382000466e821b184a04dc72b8bef15e6313a0fec0491a9d07060398ad9184a010c0c4cba71b5a04b459e4073801600040e0818900e607f4590803100d617643728c2883fb01cc6148223042a0c047048c1d1c7a07f42ec813310b507f611182150106016c71e85d90bda216c53e81531869046e182815880e701cc09c821502ce020c02d836303fa2cac63e803100d617646d38de90c3a070c250811b0b8a16ec18c8c8109560d4e3338c7283fb0d8c0fe835286c707f403986190266088c10a8e3d0bb2216c1828c5c83fb01cc09a813304460854180885b0bb238f40358031006607f46718b1c83fb0c041118e0917c6364c61e407380e60d8c0fe8c5c86c701cc0fe835384460854182814510b617645f441fd82ce08541b1835280e707f40398c5c96a701840a780b080e701cc2ec86e5842a059c6f48353837e077c1118da280e738f403983530c33381c64f4353844608540b3808300b60c04704824703be06fc3728dcb094238941a98367195107f60a2808704461c540584189800207f40c48133182e39646144189838207f4000800b0312186256fc02701c918666168b21006208540b3836300d6070c2ec8da71a460b146148c17061a1f920c4c21502ce381c60e8adf1c7a077c2ed8d9f0c3219e4024804d16e230c40c48531186d0cfe18385b2831300d424383770312038c19f4b5184ce0402318c63115e60da259cc4df05252bce0a18e588c632c740968b6486af381c65241fd8382002c10a8167000207f409b8631169e00c41ab4631826e08540b386311b1a2ebc019835780d617646f48115038507f6000800b038207f410a816706ae0d8c0e18297169e00c403585d91b4e348c133812d175e0d946324363842a020c02d862d1b9637746f18e2500d601cc30e803700620d4c2508b511a5a2d4a1abc001001607040fe8af3042a18c4030821502ce020c02d8d8d175e02f4019806b0bb2369c2f685c50c3a0c641ab83631a1d2bce10a81670106016c14b81c30c5a372c7038ddd1bc6389471e806b00e6187401b83530942329c6968ca883fb08540b381fd17f60a5c0e1862d1bba38f40358be300622ce20fec21503fa366c1358cef04ce2bcc1444c218942199c6874af385e62bcc5fd8e6f1cd60c345eb4b399c0e2c72579c2151b3609ac677830d18c918c60ef81fb15be32920e0c00103820a0c5558631182d29f61d3852f187118c602f8223028a37ba141c28315ca2acc18085f48bdf18c47124283850617ba228c01500ed0a0e14184508daf11c424c4451811e1142141cddb00860a0a2f7c5ef0dad20360a78223060209cc17846d98a3613fa36bcdad08a1198609a8bd68bdf05141118ddb0bde2d2a318c2471b96077c0df45ef80be398a0e0c00b000207046168aab182e36b459085ef178e34ec310c30d1851) (q (ReplayFast.packedGroup 6 0x2d7e1308b5b8c921bec2c94b57810e004c045802316ab064c1034b23891a2a2e36186448f1b0afc6144783849609823c0cd3f1a311dee2b785b28e63022c6078731025a2dda398c08701162c8a392c3ad078d0ff61fe871701b61d12390c24f0ef50ff61fe872d0042004c07280a90046069c61b87490e423194392472d811a02242238c3c8e431d343a480210026039461b808b01121cb4078875687fb1c74398878d0e421de43c8824d04c2191c34d83fd0f251cb63c18b5706062d7a38ec7810e3a038c396478181ba036c3bf47318e62008400980e5186e022c044872d0f421dfc12782610c7e192c3de877b8afe03c43c1826c8e631cc43bd824b04c2191c34d87808f472a2c084826b173d1e0637687a28e63008400980e50152008c0d38c370e621e046324a8b951604245d84781849e022c044878104c218fc639878301e209ac3e3811916d91e0e5ad829716a91e0604487830f0204640788b5498e7093c3258dbf053604643e38c6b8afe35ca632c24f01121c7439a8261023218fc5aa8b6d1b7e09ac14d4731811a022422484430752093c3a282610c8e1a6c37683c7081e1cc21fec3ab07fa0f1a62ec3c7189f0984623c6490d3930f61da84429873004c011818e986f029c0108102949f169c0458089053a293c6c84c358a0e06dc14e84ed0cb31b3432c4c318dd21b0c2454c0f811602246074c2d8026008c0c94445888a13b2614c08701163882612c1190fa130862d386b8982f023404586d897eb169c5fa47998c92305a3cbc08d0116141c28487991b6a1e5a2e9c5d3078d307633283c4982f1bec2c84b2d825a2cb2600c22702ea06a25ffc377090e22125ddc22117752fee29c854507dd2fd628381b70e022fbe6df829897d305ec0be856097c710b4200844f178f1a9c2fe4bc1810608346fb4bbb82da06a25d7c30d048d2eae1d0831f09560d825d3c0bf14c12d960a582ad02492d4e0a280b0969f087c0f88b4b82de075a59ecad90162022415b4b0d961a042457a45a185121682595c20f04262e82590c42906f92c7602780e895e7088c1234af18d6e1c0a289c4e90a252b660458ab3845202c2555c38b16152a8605d80bf15ed29f62e485da94c301646db4a5783c6059c70b4a5180a6125c0c9485b80a600b20dfc20d02c607840df480d82920324081470f9ac619ba383c46909191bb61d583f7078d03b6061812481cf03b400a80e68dcb156c24c46d5876a0f52343c22b180d0cae19586668cff092c324825e8ccb1a6c381466189be1262329c447076a0f5a318c3b507b518be1da834707b513be37486cd09dd18b62338621868e127230dc6571ac6352a2f7c3fb0bde0f1a30cc47109f518462248387087917f6359845c8beb11d401645ef8d361be42c945dd848202c22e2c2bd0b6512fe29180b0897b381417b413181c604c2257c2a30b6511561fd81fc888b1b34374436985860bda1b2c1cf09f90d8e2d585370b250d4e238849a86331c041268dbf05390b56700858e859f073c158427985b208fa137c2c3047f146c2df423b8de61b3a0fece010b25070667686a903131bcc2c9400780b61a1c6e48d970d06001c0cd4185802a063a079c449088502f625786cb0da901d614b82d480e30d7433f806e80d3051c058404d806e02dc1bb806e806b11dc27d402f88722ffa005c13b04d603ca000c0010016313c18c8cda8017002c0008071005e00d403480b303122cac62e8c17042a059c02d804d00ea2f5c71780c118ca0a5c0e1862d1bc617d203ac049042a11146328223060214c47048c7f187a367c0ef839500ea121c635404d982e07045c1804d18ca36544068015019635246cf404d817a295c04182970386036c3168e070c36003c61e818503be367c00a804d02c235e46354189863230a418c8189169607ee13c815c83130c640fe8b4b028608ec043822316a500d601a8c17006a186411f411b99ce367a01ac11b006a177208dc035185200d40c48ae4805f046c60b811b03f601c4005800104de00bc1678db30cc208540b3808318fa14c463f852f19020e9c2528704859f38d43308bd7059e042463d81530b7632041d28c7319aa0cbe1e8841e805f0004038811b065e18440b3805b18ca31f401783a70a5e3202197c11b0c220004005807103f609bc1a98151065d0d4e3878611065f0cbc6324351884e116a197c167042a0a5c0e1862f0cca2f5c13582d4859f0854041805b1bee1abc2dd851319010a0e25e84bf0ac109be0e08c5d1bc2070410a816700b6319414b81c30c5a377416781510a6209bc019812d18fe2cac141806e84df059c10a8c65052e070c3168de300b609bc30e830589420d9a167c61118ca00bc14b81c100c20c140968b2b059e021c63e80b1074e089464043058c22319414b81c1059e370c13742cf9c62116c05c84270bf907065eb81051705046e0388001023618840aa80af028a050c0a38c2d178e30d453e821502ce016c041813b0bdd046e000800b00e207ec08d815d042a059c182830d038233ba13cc04901da112c2b8835682370c640fe814302360c640fe8143047733bc11d815484df2ebc5e08bbb026e0e8c01741fd83fa2fd211dc167042a0a5c0e1862f0cca04dc17982cf1a6e39aa0fec105175507ee0fd8ab30086305c6d6862a83f701c410a8167000207f40218aab03f6) (ReplayFast.packedGroup 6 0x2e42288c063173612ac10e83a500c22d8405680ab00aa006c00e8085063e144427184e9174a07640ef82bd1b1e35d409a812716dd2cae0318b9b177212ac10e83a5015a00745958bb5063e144427184e903ba2e92595c063173614c45d480b717720874056801d071a0e3c2d98b071656075c5d281e30c3a383437547758a620e2c1ca83930b6632243ba8b2b0eb22e2a595c0ab03be0afc0ac8b790c7302dc10782390c72374c3758af88eeb02ac031806100aa006c5cb8b59173a2bf405b8b2b073a00c43ba81df057e173c0928159026a30323bac06317422e74056801d03ae13fc5ca81e309d21dd2644c0ab00c60af415d815916ea2e2e5c58b83095608741d280ad003a0c7c28884e309d207645bb4c8188c61f32611c4971845305660a812d165131fe032806117aa04145c04c7d870e13ea3e6c41707fe1f32614c587185131ce18f837c974f04d45d34c3d803600440724c118c82097a551ca8314df29bc0968aa29817118c2114a8b843a083c575852d15b51d4e006800300e11d3e1258507022d1d2e2c0859e862f0afc12283168e8f1614143859e8e870eac1e246bb9516097a231c7150e8e30f414480ab02b616043a5805f18f62ad403180610e9e1d0c2318bd90d661aec08286410ce6098417b824905860a123a3cc3d050e302c3a580ab0036004422d87550e2a1d1c3a18c110ea603943294c0b987a1d2c0308c7b181631cc3a58c7b0156056c6414c7b8eaa100c38a4c3d8e9634ca615cb7b020a2f42601c01b002203a25f6c05f156d1d6605581568ea316142cf474b987a0fd42cd874b0ea20a1c5f685330a3e1d6c3ac806500c2017c3aa8c2b06aa2a7a5fec4a715091d6661e859b07ea1d2c5f685330a3e1d6c3a8828718060dcc1bb84d30eb230ac032806117fa0d1c20f4c038b3601940308c7318060d543aa4c73850e30aa3a5c4630d66190438a85810e860a2462e874b01b6352a632c2d905760c4a62ec06300c20b9c1288284987b107c2c0859f0ada02ac00d801109ba14ac22585bd08b60ed461e877301ca04941ed838b088530f6055815b0ea21d5461e83550eb530f60328c5a98571c543aa80f10e8d30a603280630a3e132a612c46f0991308e008801d03251a8e2bd86a31afd30461d58c0f1ad235725f6c52f0a622fb2607c0e10dd92fb66b885810602167a5ebc20f0e090016002819a979b156c2af817e978b0af41594bb1829203f21b5c31b06d60d6a5cfc21d03350f6600c801f004a00ac1dc83d896db11dc2814b3b8b1216fa529c213016a1a0a527c439025520760bc81a68a230dfc28886af0d1d03de09a80bf01ed200e00b80e48fab08540d047cb895613a43e4c1670336189c36d85108f8f12f42ca47bf8d2e19ba3dec6e90f2f1b34275479581fa0a123c0c78101b6038c40e4781900603744a047798b4a093c08c8d6c8ee70aec2d947718a3e1dae2c385bc8e6b15d42c7472188d6122a29dc53b0a7a317238cc58905ba1702388c14515b10f0e2a283c3091d1a1e2388db50d0e13ea328c3870735192e23881c909f9114e67b8aeb06de34021fec56b0f010b2e5638cbb06de32f20daccb1197e13a466341b38f1a0006000874c822f15f42368d2680030b2c00087648127161c328409183d62cea000c00101220ff4049872d022d024e000809107fa024c08bc0a701121f1c22d879481270ff438c4001811a0224226800108921102000c09107fa024c3e38779011a022404580010852029c044872081271f1c3b8808b011206dc08c8c228123029c3b5845b0c960ff461b8025011234f40ab87970e6a03c45e28139011a021c03e808b0232045c3b9871108a62f3458a8bd717aa06cc0da809101260c7c6d24735889e1cd23cbc08918561e5c08c87348f2f03c45fc4795823230aa3c9c52b0b791de60548023034d1dae1fe872d0e3316042cf8449011a021c012801309be0d3c1cd46e184b61582325c5a70ed61e5c32587950e5a1e442b487030d361e4c37680e30ef1192e08c84270ed61e5c2d380a70112116c3c98ced089e1aac5298702859b1b8434d83c48597192c2b285a70e320b2c3cb87910e021cb43528795023233b43c942cb8e32192c2b285a707fa30dc16585090d721bc41668d1d08021ef2166cc3707fa192c38c85650b4e0b2c28486b90de216ac32e824f0e5a0b3414d81191a3a10043e342cd85861cb461b83fd0c961c6416680a7011a022c22d85c10aaa1402166c5650b4e0b2c28487010d4a093c2bc82cd0e5a1efc3e88c2519da1f2a3dfc5a70a121c04363824f014e06dc2358bf509da0b0c286846188b6170a166c5a70a121c0404680890f8a06dc2358a4f0b9604641d480f30f7d0b2e2bc85650b4e0234043807d011602243ea87030d721adc3788d290b26100416587cb1b6a1f22165c24f036e2fd46118bed1676336c16682cb01222e9c1cf84608fab0234043808b0a0e1f546da87c508960d1c1cd47198c9615942d3840d0e322db42bc85930de21ae428385090fab305c3ea4b6d881a15943cb86b90de2164c2bb87928ed3143416185be8e3310342b285a70e321ae43788d1d0e911c66046808b1b6a141c3b0464b986e1dac325876b07fa30dc396877301121c6408c8bc501e21dc2390c1571821192e3b48719049e0084009808b01121dbc07480e104c218fc32587210ee1)))) (q (q (ReplayFast.packedGroup 6 0x31c2410c78116d220824cdc3cb188e09922e7c00b0f5d0ece2b38b68863315ac5b44117822611240d8808d06f6173c5b2838b022e2eac2a685550b660afc0fa849d172a266c18c856b012616245008b691416269c4bd8a0f13c613541d94a019352283450989e512fe135c1d949cb94020ffc4f143198ad6272c4e783191329266e48a8941128a24bc4a385670a0a105c3b141178b9e2e741c58a45011a2d94089844903622ec42a685550b660afc0fa8a3b093a045c20f8a350ad2102c1fb89eb13da0c644cd4117976a29042b480930b122ba408b4bb58ad216142c1811717662ba648a84650ec61acc32a8ae89767102c1fb8930822f249408b4bb1811a2eae5b285c0974b08ac2994a3781c628da5cfc175044e077251ac0e3170900ee5198a3500b200ea5cec017002a07740578124972b16042e04a45818603aa520c40b081a0fdc4f74a3d88160fdc40943b3858a0eca51dc14102b1173e22482bd055a04fe2d9854d0b8100ee5228a3d147e28ec5208a29027e00ec10d83a30166173a32cc65909e10c66282831896cb08a45b2814b16f3006c0584b299282251448a856716512da62d18b298a0a2ca25a2c3c7165b152413043198b4e0c62594c46b09dd2bc6700859495d3298c282891b1a36243a531c91f1a36244a492c92b0a0a249a48ac5a70b46247a483c28b14c5045e2b4892b122a249449489070b46093c1d5811694cf103420788088767169c1d94075842e01d204ac55d14cd00e601c80948ca3112432841bd842e06f21c0c39d07011bf610c86fc8e5f05343974ae181922ec2375c0b30dd52b6e15d8d52945b0534516402f829a00ba27ac4f519992a561138c0495270c941ed4a9189560012547c43f0abe0ada546c22b01612a2e2ac82b083df060c0f74a8782da069a542c25104f92a0616e8b3a94ff08840d64a79804e00540c94a6785660ae415e8ccc8ea705b40d540058ea600123eac1670fa929565968c1894a730ac5564a4f8b1611bc2614a2d81a2293a3acc3b5087d03b60a680ec8cef05d433b45e5844206a21bcc24b1a4d05ae2558b9e80170de4005806100be1d640b5836f152d05ae3ac806100be0de4005816b152e0dcc019806100c61d64516839517962f7458a8531184602cc5e78bc903d6083c2f24a2d80c21d645e947cb88960f6a1bcc3790016108c5da84628eeb1a5435984648bcb179404a476395e21192397c43b024d1c560c7849c8ce315c431cc56d083917e61c685b286f30de40b581050e290de60b583790016041c39745e98d6e19c21bcc05f0eb22ad219fc44d18150c0609e83eb01e9002e3ac837902d6019462d800b18a60c040328a55072e0cfa180c065165202cc0308bd500c6311406a8c7f182a0c04631813b0c710c0600d80ab024a0a54056806506022d946268e3700c601946228167042a02cc2f48e16801705ac032806117aa02ec0318c4501aa0de463f80ab00362d1410785d91bd217e40058c630ec62ca460a8b65024a313414a8a568ec705ac1bc806501aa31fc0318c45168a177c31e820f016e00447308d9e8deb107453344cb8932114e2ad83da86f3019402f8759156105ae032805f152205ac26583790dea017c2298759155d114e709805f003600441b680e515250de6265816b06f20194031806100be01545168ae3158e2a6c57083a315d204f41f5831b0a5614c4545845315b612ac1b086890ec629e41cb838f0b662b945d287cb03ee2b4a3b1c07f041e02d42fb46f5987a2a32288c0e51701132e37a83770a222a4403287631c26132a3b1c51100ca1d6462d409583d6025237ac51102d6019461e8bb28a230dcc1b7816b1522144470987748a231d6462c416b9522006c0088d8900be2de45ce833706f201840b583eb14fe0dcc2888b6882d70de45bc8b9d066e05ac1b985110ec50cfe056833f19ce091a0b5c05f074602ac031806100aa006c53f8a8502d60e2c1ca813d151e29b418f8a531526129c37a86810d160df42138429024e2a02529c05f00c62a1402a852b0a622a545438bab1b92294a5bcca91172a1d645bc4b638aee164a548c06115222d8c1b88bb9187a2d9a5dcc37916c62ed61f5875496c701940308bb5187a2d8a5dac379176a2ee25dfc5911b0209825dcc065003600440728bbc976b0f843aa4a91987a017c63d8a909753059c382461d842a18725d2c0111b3d2e862c0859c973b007c00885710ade0d3a5cdc58918b92e5e5fd84ac96b72d6c6a54b9587a6300a574cae906da2b825c8c53d04c12e2e37886410f052de60328b8082d701fc0428a6d07222a3a0b4c16b02d2172a5b7c58f0b961bba397c3e30e5d0de602f837908c6320461e842315212d86235850509192d66237849a96571a2c30f47cd88d2122a31cc21b1cad0de623187cd06f2118c31c47758eb231c2265c75918f10de626580650eea2cac1bc837716b21d6463a4b5988c60194724875918d12cae23187cd00ca118c2118d168eeb118c1b7837306e21dd42118d148eeb0dc41b984cb08c639243ac8c8489971dd426583730ec71d645c4475b8c820992265c77508c601945df84cb18521d6a265c4d50ec5131e2658555098d1dd623187cd0c73133c3b186b50b291446298852b00c6004400e877517362ee45d480b7165614445da838d071e16cc3b98b07057a34d431c81eb031e) (q (ReplayFast.packedGroup 6 0x15a41d9892d124e2494494840d0d721bc439a43b396d215a42d185070dce1b0435c86f10cda0ecc5c8893b12b6134c4af4b918ad21ae4378840d03fa34742ba891087672e444ad895f07661c1c0f082f8972310342ca4b698b46231c46088c3116a141451c45f5893e126c1a585f496ab14143b14b4587ea1d8a596c40111d52ca65d586ec86270eac18987829527137c2c28a8f883e1672545c5691839299e0718563082227da531cc4f181d04c62d185690a0e16ac30b86e71ac6038c13282610a8e13bc0d881e503c204c4695811305860ae2243c26504c2152429e83c9090e1642523c7830a0e34fa522c55f057128fe2088d1c947b16042de4a178b4615ac3de86e70a1a358c2de85811302285c47a4a398afa159c2688e028f2f1e5c3224a378f06233209fc2bb027d28a62d1895712b611b437485810d9a16f428684ea93ab15d44ea4a178306284e125825e8e2b00ac00c8714942315442d9467f8cfe16aa38ac333064a1c52505c40d140b038c2b149b193622812500c40d0ac51cd626887348ac714ec2b149df88de136424d4435877a048c21f413f85b204fc2e0843513af156456d49d589a216424e8c6470c921a6c2d585410791273e17389cd8b1217024decb2d079126c620289e4839713740e549af8ad607f2332c66507950ece4ad83b312c100ee1c6803a935b2a2c2e049a38a0a1ae24cac50d0f7900ee4ca82bd0076268c0a589ac93470af44d182b0932b0af401d8995135b0adc4d1c5530b8926564ca812700520e224cac449132a15bc2e2499580760af44ca838f002200745aa49998b4611ac28289979a8212324cac03b057a02342248a8f0242177472f47bd8b4611ac28287bc92d3112c1c583d5076e0ed41c4494d9a9609841258968928b135445549399b021652495c08d005a0394549491f882e247620d8814922b0afc6af48218aca159c4ad47bf8b26119437c44bd858a12f23dcc44b0ae217123c0c00b0f711d6e00587a88e1f15942b587888bd317a417c46d381aa098200fc01f07111966711859280f300a400c80e8807701e401d865883e7168c23685750dc607ca368c58709991b3e1c48333064a126232cc65903ba08a411585c28d9305f40b7849a8cb300ac1c4462981c6158a2ebc24b0c521e0a2b1c59306331bc4320869516890c4e62383c683e71bc42c841f18d721b9c3788d63172216420e5c583098506262078a3c822f1d6c378403b80f200ec0e5838d022d052638782f8822f0e24192833303e2127400f8029003203ac1988117057a06c41bd8d5f0b6614c42b185530a9a01dc5e282c30e2205240c48b690f0228e451f8a2917fe291a0c4c31903110526189884e807701e41c48029003203ac1928333057a35440d8837b03be0ab409381490282072c0f981f1093a175c32c856b071a14c429785b300ee15342618c01104200ea32cc32506f614c41898a011289175e1c68d5e839701e40e582bd071e08242eb856f0bf1195e1d589148baf0b5c1c444f18d4a1ac218cca370ac10c4e5228b6912a2256c5f1894885af00640c941f58a9a16ca08bc2bd038e02341228389003e00a408b838d0162351416b85531789045e156812702820c4a03cc449022e10fc1d485510aae156c4e7807908920dec6a281b10ee216cc2e085bd03ea0b0c286865709e20c6432c849b09be1b3c36488670bae3672364c56b0b4626544e889cd049a36742bb86c88d9f15ac2d189a3140e280c1268d9d0aea1b262368cea8cb315ac2d189a70cb2247450544f1927a250c236857b165213c424d86cf099e1b2449783550959195e4a289a9140a28442b585a7049a36742bd865703121b442348a0d078b137c24d4079822e01e44e78449087e156c2ab855107520dec3698d4503621dc42d985c10b7a07d4161850d07891a4e07186ec878b1efc24e849b066e133c26f891f07ee0f1434c86930d361b346df86f909e2367429c846d0b1e26f248fc91f01c60f2248fc6990d261b346df84f11b3a11b44d747bf8ad22da448f87bf0cb326b450b8d9d08da196248fc5a313aa265c4ed891d849a3674236857b19d51b4e1bd8449087e0ea42a885570ab6273c0d887710b6617042de81f505861434369849d09360cdc26f891d14ce0f1248ec6990d261b346df84f10a8e11b414c891c8da706c42b48b691292255c1fb846d09e21b4c232c6b708c901e608b89cf089201e421f478787ee038c3ba86ec80f31e1c2ad85570aa20ea403c491581c617ba03cc4491a8a06c42d985c10b7a07d4161851f00f2127424d84df066e227c07185ef079226fc349824d17dd19761aa8bbc80f315a403c87bf0ad228644d880e30b4e093414c86570cba358c34b85ab04c612241e440799332275c4ee89df0b4e09342bd846900f11e1e2ad85570aa20ea44a684491a8a24ac2d985c10b7a07d41fb851f12ba15ec3c3849d09360cdc26f83c51272258434d86f91b091e1e3c3856903622564234891505de2b6248ac91f122a298c4898657049e1b424e7c449087e15442e245ef8aee17ba0c4c9cf1426281417b85770802062433747bf81c60bdc3df86ec97172e2c68e4bab8d3a19243c144bd897a34725cec34b16cb063424e4ae99ac60982522c5650ad2251a51ac65d053913be2d184ee9403256449c8a0109ae25823bec00b0ef928064ac89390672) (ReplayFast.packedGroup 6 0xd041ed448f8a12123a383c4d10e0d07f62b381fc891f159c0c186e70d82358c132825f01aa151c24783da838310040e049038a12141448141fd830607f2574c51f0ee2299e0c3853294c7142428288f2948f1a7c3774a418b0613742cf4a3f942e18fa51bc45b172928a620f8ba0944f0a243a5448f866e123a276c46b09d91c862d187208c0b19043024369889a0da45ca46618ace1982511c0730ccd28860708c4e941f1264029818e93c3283c4f08403102107062bb81c0943b08ac2304a1b819a03fa50bc6a5085d283e1ff84191035281e013802b077d280e0708a6292570b644954a01889a11724edc24b12a511562bb845493af11342e049d18d6a164a4e5c0e1103114f61d6842e83fb0d8c324825f0a8614f40fe48939126135443f49af881625da0bfc95b0561007600e817f03a202c24ccca41102626564118403140d264e0708bac93231004498490d8af215dc486498f931e1ffc2018930931f10641ff880092db106c200880092d31594578495f85660ad4045895a92bb022404582b49027106c20084171025256e12b82590059256623a817e92570ad4159808b0ab224aa4a9c56b1aed252e4eb891292830b64188493f858617021b1c6fb06c524f61c4839a925b087c0ec492b85b2359c15a8925845616fa27ac2b109ea1582489c2d90b81244620c876292030fd41ee46d38752152436948f982260aca47ac3a907a9132669e84c88da71b4c1ed48dd82e6063a468c25105ce0aca462c25105ce0ac2448c579135d1aa635c866d05f11a861f786a10d5112be25785370a862d7a35dcd210de2151c60844058a7a1aea08bc1170b2900ee01d801f080a22423dec5090f79224601d842312d1007e00f844b071200ac0148019066224aa202c03b0ae20ed4223843f0b02101241cc56b0ec51f4e11085328f7b060c098447b8b1611ec2b04797830620f23b3c2b7056608a40ec44af8aca12ba39ac57108961dca37bc18310710b562b282d48b0b157415844af935e1b9c29e8ae8880b12bc2e0437988de136424c413f88da04fa199c0d507ea0f5a11dc447076a072e029804f07b500ee1bc803b112904c62b5867e807704c401d85cf03960de4098837b0dee14342b587bd1121072e1bc823b026225042b38d5106f60e241998405132a072a202c379047604c44a085050ace16341bd84050ded13ae2b682510b0a15821d9c55909910a7e1d788ea847704c427583b306f204c401d89cf06f608ec5078505142d08ee4e78771053e0dec2bc86f70a1a08ec283856b0b4626bc3de89ca8d8f094415c46298802280a1d9c379128e04c449f837b0ee2250c1d984eb12810ece4ea86f10d4e10b449e4379826213ac098801f011a2da40988771139e0ecc01d86c70ad21cd43148a271326288448184690afa16941d6850906f118a609883b30ee2273c01d86c70ee218a42ba8577143518a620686288e9f142435c473594162892363c95312b223144b0895d122616942848a38876704c41d984eb8076173a1d9c9cf0ee20dec01d83b30b0216f428687350ad21ef42d1856901c61d3c28387010b561b1c32484eb0f0611b44c5474f81c615a447b83ab131d1cd62c085bd0a1a16343b8856906f624b21d9c3b3026200ec4e787710ad20dec37b850d0f7a038c50587970a0e23fa37bc01f011a28a42e143b3826200ec1d982bb05b2170c4d685230dee0e221d9c03b07651c866a087208def00ac0ec4661830626622e7c715071110162868924827f0d5426a8405027d04c609884490bde2e44291808d0b9e02c22f7c12105d610fc189c5570b8108ee47788f511e2141423589d5047613aa14fc981119625ec4be84d10a0e11ac0c185751a4104c6224803b02620a7c42789cf0cc2038c505899313fe0c4c50e429f8bde0a7a189c3f9062504fe09f85928bdf11245c8850d139e1dc41bd86610bde141c07185a30ad216ac37386e90c921a5c366878309d6151423683c7130a0fec4c8466181c615bc2d984df172a2e8415183f5087e156c24d849903020cdc4cd45ef81c619843c186470c921a6c37d86f7075617bc1e383f911d11bde47c8a3f11c1198607188d1119210442b1429f88921dc45c885230a1a273c046837b053e141c2d185690dce1ba437986970d9a13ac233846d129624dc4888d57147e0cdc330895e853f273c3b88767118622d445c88bd08da0d5437b829f118d1bde2be8a3f09aa04fe37b86cb095904c601d873506f604fc0988449139e02343a787d3172a357c151843f0752038c2b4877111ba24040c1895b0f06274419c888892b715a413289d1067225d2480c0e30ad2233c3c189d10672239a46ec5a90a12240446785d788d215f42eb47d381c615a43e985091416264c3c189d1067227fa3e9ca0112051d3e2248b910a46299c3e98a25053f256c5ca41318ad211245c8850d139e1dc45238b951abe0a7c151843f075204c42d187bd11ba276c3a7896c8263273c3b880e30ad21ef4098898f8b4628dc47d88cd0c7e11b4125857d0b951e5e511898f08da1e5c3c14a478ad21ef45234b918b8616f42ab854d095e10fa523c5a301c615a450588ff148e263a39ac735109d2da65ca8a2985d2256e17580b08e6b15a43b8837b0e6a16342c085bd0a1a24b646089258f7a28a2460c5050a0e230239ac13f0767273c3b8837b0b46))) (q (ReplayFast.packedGroup 6 0x3cc076843c87db060c1f647558a4a130a36fc1190dbd1d06116827110391cfe26e8b688e6f112c1a383d48e67053459f472f8b0e1494262472b8ae2111c2d94727947a061c6b847238aee113c6ac471f8e860eac6b5471b839e0ad4158855d019e1cbc280451988ee302a01ac51900691c4e0458a8c8e1f0e9454846bb84560772337cc530b810f7622583dc85b7117416d8b3a8cb7304c0968b268c9f22b43cb88508c9b1dfc3b781830f8109de0d681a904ee05e207ac0bf01e9031e06380e48c0f2fa40eb45f197d23022018c03100d90a6e127829a8a230534092445d82a20402217ca810001106e0ba8227034d0d76003835d001b0024006870488130e1c0794405845e06b21f6c3ed0a7210121f6c6bb0b210fa6227845e87cf147c26143e5834a063a1f1c0dd0795080623586c30d9a0804246436b857e39021b4c053168d0d6e32d842e86b32e841fa833f8d72171c3368368864312ac2528cfe851b050404480b084db0c7c1ce805d010a04d42fb8e250d22372c1be81191c2d097602b85f0833b05e40d5417d8116021c101874082d30e8c1b541498116089c05840ef873a0c7c1ad40d783b6075c0be84fa815b0bfc2d940ab827a355204fc47109f9026e28d853280df146c27e4061888e1d62008c7b10eaa02b40088463174211343c9401180c2004406b80ad04ce02ac0ad809a80c3004406b806101e21cfc0568063013e01bc16c8bf901bf33041358cf081af10046534061815a00441338061051e2fda056c01108461df439380f10eaa118c22685c10586113c2bf800b049609b4326864f0caa1a543378c0f0f5e1ecc22383b5087e044c647879f12260bdc3d440a19a96311c376409f80222d8c37c86b70e66117202ac2c313ad0046055801108b61134231805502b6108c04f871f173601ba04fc06100be100c55a809b17361df43c0840300160f8c3cf409b851a317a02ac011089a02ac22d800b00aa1e3c2318b9b00de100c04d84090f11026e5cd806f0eaa018c03082dd050a092404d87a50aee106a04dcb9b00de1e0420180ab00c2017c1f18157156901be38d873f02921c8a02ac33f0023002c00887190f1d00463ad80ef0156056c393806500be006c008805507d62ac4082851080ab03bc055815b00ca01845ea83e507d2017c54b8a490e4e1df41f3856b0806002c02a83ed05ee19bc335860702d2043406f80d7013601bc2ec8da703320674050835914f9026e2b58061149205a402f8a9700ca2f540568055013e026c05b80b303322f3c58a861f1c1217245e4832104ba172a1f6c755127d0f9e032806300c22f2c1f58c4487c715dc5ad4149849a169c2b584010aee2d8c5ad86f101aa190434a86531a321cac0c083ab08aa1d0c3718489066e119c24e873681df118c077873f08021ad2077c7550156100c07783e31906056c18185c081df118c387800b01560194031806100be01542108ca919661e6c389871917361eac0ad8b870f4a03541e985a702922f6c55b8c4918ee31bc6a580b707ce03bc1f68037063618fc0b48a7c9967100c2044ca98806118c3c486b58d6a2d8a5f6c58d08452e1e055806102b62fb45c3810517b52fe6133828e87c701940308bf91a060f8c67e4ca788061cfa652cd0519f6129c66044098d6a1022650c449087d327e08c8cec992f038c3c147b180161ec2393c00b0e4d3246125841a8e67113c0788732991f093414d441b88362d7a3aac755191e10042b987be991f16043c04c8d820a2ae2644c5a7049a172a571cac709562b8a53eca7d00dd174e2e9858e840313b40c081b10401320628d861898ff091429942cf857a0b3a229c4530939130626089e080eb04dc03a44ed8a0a13b201cc0b500711b5622386d4904315ac41047a3820a1e8a5d3c081174d01160228d7a829305246a5474f8ace1d3a332c5690cc92886607824d144111e623c8d3c8a53161c29485be94cf1dc428f809309b2299a63dcd830c2b18546a54b5f81b62d7a631c30f18bb08940344c5385c20b7c058494185762502573cbad15ce04145fb4a9589fa2a542664c4f810e02341cd4c4d811202342214c3d8aae15640694c2b88e60d1424c49818aba155413f496f92de2602611c2c50ba1307623a818b09351b2636481dc825705040954c19840e082412081dc98230d141db83da981b0d1c1bc4c0b8a3213f25f7c08901160ada048ccd3012232325a3c08d17dd2cfe0a982b296672ccc66b8b4703ca325a599cb3303c207ac59f4b339666078c6484c058152091a14cc1b705312d366508b4d03d633a2601c05309312ffe206889297f702bc1234a0f8aba05c45074185804e06125f7c32500592f8e05d80f497a709141044ab597b2041455a496184520772463c961118d25be20b896e8ba3174412f4bbd8526317a4b7c96f081a25da5dcc58b175615825dac03300d92ec6066856092c324840db89609757094c5d541f38aca07ca5d5c2550059278611781a8935f13544214981935e26020c4c18913c1031e06280c70ac12e460668284965b095413e4995932a103c5c84411965a10441fd88e0936310344d84b9190320fe44134b6995d2024a4e9c3ad0756274a578c2890b3d285e50b8700924b0ba429185be853f0eb414f489185d2249415843d7849622441fa83d701aa254a202c405091923d619b88f48683) (q (ReplayFast.packedGroup 6 0x128425b8b0916220e8c1b9835e8eff051c57c40ff84ea03fa3afcaf9028a051c28685c286bf0fac1af407580ea2bfa3abc531160100260048aff06c21284600475584ce069a3a8c07714d903fe0d3802701fd1d363338323160d0686250822715fe0884580822f162601641058e4f178103de0d085ff01ed1d1610181e11069083610681e104711cf60658bb0842f020c10b868280e701cc69e4327864e216a39dc13b160609d457a463395c22bda0dfc4e9037e18cc36d82188e7309c458147318cc62c22394c08317511c762958b108d5b0e941d08b090d53198c58544b580ca12d4588807d0a4201a2326c1330201186e30d8c8e8ac7168c2b1462b98be2ab40848bd08bd717ac0f281e1163517ae58b81e317c117a62f480db01ba22ea2f4c7fb01c61fda2b1c5a50b4e26da289c56d120d142e3ef80e30fd1139e0a580d28433086428944af941e0642243c0cf024912162f4845e88c7305c28d877f147a113423144158026008c35443b388de147c2c383b309850f9e07184868793156c2ab83e685e3038c4a941e98e92109203ec07d0e8903a652a8b8480fb01f407481e90e921ce426b872883d3036c03e80130042039435682f10e62021c1e484af15f207a420a850b0bd61bac03b8a82882b004c0118483090a064c5b943c981b61d4403e42f1902601f2074c013004203a41e486ad0e3a01f42b2808b0e6218ac2b1874d09a2105428c873d0b46139c35c870312a61b9c378869b049a092c6b184870f421e4413282f10c99105639d84150f85158e3568013004203a438e8b8500fa163421043c98ac601f43568013004203a43d9871d0aca133c1e4873d8f8a105439e43c98c561cc42d184e70e06254c373869b0a9209341258d6304ca060424f833707921e841be87908ac701f4356871d0f661d542b187c48eab004c01080e90e3a1d46315873109ce12ba315c08d010e02243158b708e9b1ce420a87c08e93112c1a38c4e8d5b029c0ab46a9831e277a33fc44f0b8d0ece7088378856b009401083be80fb009469e807c842b07940f18b8e82ab02340458b6c822b15642ae84c2816b0afc15d800080fb02d43b283b300fa0df43a6407d856a0ecc33f84cf0ea209c438b874504ce029c046808700fa0084009808901ca055406d826d0e622dac57c8b8316ea0e7408a80b3094e085437f467f856a0ecc044808b0d8e1d3401080130e8a039438b80a70116022406d815516d62ddc14b8b7c8c4b029c2f9c72d08b50ece1d982b505110ece267874a856b133c3a381b305b224fa05fc5a70d5102d605f80b5014e008400984cf0eca1d1c6f6815501ca0ad43c2873b01b62a0a15ac0130042039401180a903520ad2178c08b011209446a442b5810e02245378bfd04d902fe05f80b5099e147c52740b5816a02fc26782b50152004c04580230112091c4a081b305fa0adc0c7855d09350ad617881b305b20ad2178c7650b02133c57840b59bda02d2136cc15170102d605a82f107660b6413643b3810e022c2f9426d8026008c267818f04da289c3bb42f18152029c0d982f084db021c04581b9901606e453881e114ed06e60f181e5157d02d605f87b3011a021c0458089099e18946f686ad0f3a1f6c3d6867f076630dc3d38755058a2a9c56a8a7b15de2b7454e81b9036e06ec05a826c87671ecc0548749076519fe05f87b30fb6168c3d6879d0152022c0118089099e1f640d787570ebe1e9c15c82b50f1615743bb849b0a0e060433f475f8eaa0b142538ac88eaf28bc2538a2a8d5b1ab405f47558116022456b875715511d265438b588d5b133c5d086ad0ab612641e6841e8d5b029c046808901e628da312c087011624fc00082bf040917ce15e820488af02a4053800105e10ece263808b01120ae404a83b2817f37b405f437d81160224081c2e70d8d02fe05f87550e921d7c3b284a3094e099c05480870026022c0118089099e1d2c0d4819315762b0c5528a73159e058c0f28103159201d431281bc820709cc2dd8a9906fa2b3205fc7550e9202a401181af011a022c05f81031596275c56784a30db21f5a05fc0bf0207129c3af40bf8042029c0548023035e02fc0818a98817f02a401181af011a2b2c1ce808714e60224552808b15860174053807d017e04d41be8acd0b762b2410b829708b6109c08e8daf0be602d42978ac486fb02245528135011a2b2c18f839d07d610a422b837d0d592926046808b0a01275e56184e9159d25060d9893f8116022440d47558eaa024a15ac08b01120af415a481b85760ad23aac4cf0eaa206c3a587db011a022c5698ae50a3e13a4575481b899e147c05480231b62131a405ca75157a07ac56847558b0e11dc3aa4757852e2bb23a4c4cf0eca029c01087571016040c3a48a9f01e21c5a405c0a70e8e056c558480188461b52229c44b068e114a3fec02907761446079851108791ece045808d1b691ec61a68b648f5f11d40c586208f571ff4071880a8f5310ec69c47a58ada15c44cc47998af21e6450945478a8e097a1f6c50907d901ae2ec806a8f3f04ec5f147218a0a1c823cdc80101c6206a1bec68b06f91e3e626845a8f1309340db829c8eff146c3bf478189be1dfe39385328efb101453f85328edf051c0a0894a8eb70b645ca8d710576318c4a04331866210dc1c4475981aa352c1fa893881db) (ReplayFast.packedGroup 6 0x1cec12e4071817208bc58983a5044e016c0de807b14da128425981a3019a2c2c1c58b07006e0c6c1b78070819b2c4c57f823500f629b41bd84e90a0622241b78b0714a22bec10181e1107502e603180ff1b762c2c03180ff06f605240588aff00fa1c7458984e900fa1c7427f876080b7016c58040ab84ce193457a405b81fe016c581407582f206a2002c3730009016e72c8af880b312ec584401b88e21272006c0ff00c6052457f85d90cea01f4058822f16260e8410c4009946600a46de8b0900ea2bdc06780d100120e941d1839d16262c3c585843b071213cc354400981562bf40048b0f1b7a2c2407f801b037a1304580816b044a087c22d8b1315fe12ac3ea8b2b0019006e02d8af500122c3c03a8af70036008402c813b15f22c1403482df147501660558afd1b7a2c2402c8b050982088c114823116022bfc589808302ce12ac5eb405980b62bd40558afd04d601640048b0f00ea2bdc00d8e6880b302ac57e8009161e01d457b8dbd161200a402c8083010a2bfc585822b08760e2458984f909561b443ae405981562bf402d8af500b208f43418de301722c4c1158d2315fd02e66de8b09047a12ac0cf40ab80122c3c260822715fe08bc5898083047a088458081bd00b62bd402c822d160a04ec2fb8691001a03fc22d400d80ea2bdc6de8b09084e10ec1c08b0a8013003457e8009045a1302004cb051b7a2c2405c805b15ea033405586030d1236e40068afd027a0fac02c823d01a6376410b800881a706f45808221098103360068afd02722c040de826700b62bd409e8027035606840d3400d801a2c046de8b09019a2c4c25584c11b7a2c2402d8af50172087c1118aff160a09ac0b080aa819b00340668b00801b00540068750800f12ac003400d837a016c57a813d1b7a2c241f5807515ee08f40148027000e12ac2538b1316220034041808515fe2c2c11584f703ba048c1c4400d80b62bd411e813d160636f458483eb017229846ec8b0d04ce09ac57c8b050606390a003c007001a0d8203ac07501a62c4c066c01b004203fc0bb4075960213040de80d3162601d457e805b15ea04d46de8b09047a02e4014823104562c1457f826b052e03340cd811d073a109c58585270711034e03a8afd00b62bd409a8dbd161208f425583a5098203dc58081bd01a609ac0cc8b0481ef13046de8b0900ea2bf402d8af5026a02e407f821f04462bfc5828167052e09ac07b86fd161e187c30683510239034e6de8b09074a016c57a8135047a020403a8afd09561bfa03ac02700ea034c0de85e51601034e03a80d3004e0454113822d15fe2c1409b819a822b01d431940d39b7a2c2400d802101fe0e94589822f016101d60138075045a1ce40d3407581a62c4403a81bd0ead01d62508b0501a62c4425984b7022a36f45848b13074a016c57a81350102016411e801b004203fc6fb8e7100ea02c20cdc05b15ea020409a823d00b237dc7388d4d05e6057457c4075844e01d208acdbd16122c4c1d2805b15ea04d40408059047a02e4014826702722c040de841b1c4a37dc57f860d0d5e0a5c08e842709fa0e2458584e90a2d034e02d8dbd0226133c069822f0981034e61e81150986156c0694199844608a45808aff037a1ca20b5c05b15ea006c01080ff030e2c14729826b15f905862ff87d4827308840138754826f099c0d540cd8c1e378c0b3826b0331016e01480cd0ebe130409c8b13045e2bf402d822b15fe348c133867680b7130409c8b13045e2bf402d80c915ee08c4582822b15fe0a5c0b38225160206f409b8081047a02e4014861f1bc6372c3068683038604741ce84e302c103362608139162608bc57e822b15fe059c1128b01037a08c458280c915ee0334065823d146612841418b090efe184c0cd4139898204e4580821f04422bfc57e82750c3e05ac250861c82d709d430f84c102722c041108afd043e2bfc0b3865f02d62c2213ac0c915ee130409c8b0104462c1410f8aff052e088457e8167026e08f405c80291b9618340e1811d09c613a40b0c42707122c2a09cc13915fa2c0c13a8676827300a409c83a502c104e60de813701922bdc040823d005203fc69e8b0909562d4437f41378982032457b801b004203fc09c8137161e2be458280a505b6056a3bfc137047a02e40148167052e1ca430e811d073a187c2138b0b1b960e2427181c28ebf199c58446a98b6a158233bc0ff020118ce01381a88983006c01080ff01610d765e28677057108f607f802104162de210ec5bd0aaa13ea07bc21d07d612ac07b421b960a04ec57a81370c6505de11280b082c334f458440ff82ee03fc588875f0a562c4a07fc0ff016e2c043af852f162503fe11e80ff15fa04cc0b08b09094e0dcc1ae821b09822c120b0c0ff15fa08f40998a330cc62c2c04284c1160a1aa457a8d3d0052058458146a9843609ac18286fe8983051457c435f97d2077211ec77f161e0e8c584839f0d5106f605b817780f629b20bac213047903fe0ba80af01fe2c0a0bac1750ebe2c4a0bacaf5015e05d40d384c104ce2c2403d8a6d15f22c0c0a08147028a2bdc5508b0f160a06f4055417582da05d457f817715f205040a28af705722c1414b852f15fe2bec580820303c220ca0dec5fb0c06372c344835f02be05b40ba8afb15fe06f40ef81e1175e2c021afc1a90982))))) (q (q (q (ReplayFast.packedGroup 6 0x168c28d89ed13fe37e44ba8423102e03c452546778b4e219233ac55518f909862b482608cd314943b5420f8e1a083a19dc73d01f90c6e18d833a8ba714dc2a085d28cbf12ac683465987560752326c28f062918f616e82848c63111c318409d813a01b231ac0b70cb1037e06f8bf68c0f0eac5b740638d7a1b146df86350c92018a157c561055e181a31dc88b115a134c45844ad845212b231bc45d196e2e52265c3470896132a0b6c47502da126a0f0c1e1165d0ac615e82b08c670ee41ed4629875e2722313c56107770ef41dd802c8557052c15584868c3f15c46ad461d85b20aec15846159c620a12309c18307f9183e47087f91192085c45c460d9a160c846624215842a000a302cd4301e917fe4098403103117de20688568bdf073c04f45eb9026209c20c89ee8bcb15642ae84c48bbf240c47f85071449133603984cc8bb31cdc2ad86208b9b0ffc1d7844f0d4516ae28d85bc8ad31904279454781b631ea29fcc470e4914f62d285a7123114862b387208a2f053409441f18aca07c228ac5c10a071adc50044f9978e14f227bc9af109913ce359866d05ee015422f44e9810e080a11ec11901c608f2261c119147e352a1adc35b0535130648280e312c912ee25d80dd01b6251a25dc82301c6202225bcb89191a2f72092c4871aca049211ec615047912d664b89a689670a4c03a44ad8ab2154c2af835e87df15dc1d7844f0b1e291c1f744a192ba359a107c20f14ad0ece26c83b289030e0c3fe447f857a1c6a23dc47b0125106e057841a87bf0e7463943118a9e0c421a0c44b068105a623b872e806302cc018405f87be05a2022c05f008911562b48454803b095c00e42cd8ad20b321b1c56506c5019e03387a288f730a4574441b85be28721e5c2bf17a50e9615d892a874311642f7425384a611ea1c0c4d712890da62b2856b12a9028e21d80a2826b013c6bd405181ca039c02886d481eb04d407a435188760e22188c5550aba288a187c22d03590c1626f874685b7147c54042d38aea0a0e268850905a90a06089844284fb046450b427588d2134c2564071857e01c2131c0e3079508f6071812e8473275461086f0844f11241c183430735087622c821c844b159c2b489e28197032c12d421f8412080c15e86ba8437112c1ea419b87a6066a047c08f0bd62c6210cc1851639085e078813680eb09fc140822d00e9083611681ae833f067c2e042078af207be2b28e0283ab169c12786e2838715ac37485ab0d8619242a3848c837f00342ad8408837b0eac2bb85d2834f02e42408d611005068e1ff867e834315ec34f8669172d067e188830f18ba16fa0cdc05100f20d3a047c08f0bd62f7c0f58bea8333023c0f1809082f308b4665417782ee0374071880482ef207c06d894282eb146c540416b8c6e17020b3c39f16410586053815882931b9c29f848a82730afc39540c381860504093413781b604343028782823b161c2c084e0822b0e1c36c4107855a28b207fc153012503de0e782bd040d034e2258d5e81a3147405840cd86921f2a05cc02900320392055c40d0c51001e0038b49166a07845a040a3829a116a041cae701062d740858a9a810704240838a8880e30914187406b85760492032cae104fd018e126850503061e240db81ef025a098a02dc1cf0a010166016847f03aa00361c38500801715742aa827c801308c45a94007800e33640f28c98800f07ac0f18c92800b26645d64003800a000c584806500b6003457e820f00f629b40de805701fe001c38e807d016208ac57f808300121a0c3948ddd094201343a64009800e000c584806501fe1c7403e80b10462086a003c00316120c140038b0b1626000c58480ff00ca002456c8aff09d2003457e800500b6083c3e4400981260d9a003c0030e6100160018b0900ca03fc3568b13000a2c3c1cf8b0b1b76148419540058d5a2c4c0018b0915f212d41b34003801203fc00280a300050016005800500b22c1407f8af91b562c0a002c00d15fa001c03d8a6d00b6083c0cf86270db606f4002871d0a2a2c4a005c00901fe000e07e8002800f12ac253871d1625000e02d800d15fa083c03d8a6d037a000c250800716261c7400283a3161e34bc57c40078006128403d8a6d00b6003457e820f037a03fc38783a500161ca457f8ad90125000e57a805b001a2bf4107807b14da06f402b8063162612ac1d280070eba1c1437f85ed000603c4035406380b6003457e820f00f629b407f871d094e0dcc2e68b0b00e22bfc30e8da70bb2018a038c7b50e25016609d80aa801b02e41138aff045e2c4c02d81bd00f629b402c8b11001a2bec169820d09d218ec5858ddd00c70e2c0268b06801b016c05c822f16260164588807b14da089c57f820b00c606f4004816d001a0da45838377009a03342ef80710c7a05d411c82f315f206dc4328e0b0075033628c832b110e128c584407180f629b41c58b0706ee2222006c16d00b601ec53680b9044e2bfc1178b130152018c0048b0b09d200340268b0700a600b419183291612140c1b9888880b301640388aab0172089c57f822f162601c41d2805b019a06fc57d40cd82da2942038c07b14da2c1c1b780710172089c57f805b046a03343a9874515f5033603d8a6d160e0dbc01b80b9045e2c4c1d2822715fe020c1168b050416016c0de807b14da) (q (ReplayFast.packedGroup 6 0x93c2bf856700a20ebc3bc84f5089a39e44ff403f8ad200fc15d8632807f15a402c8259007e142409c8635058e035c471413984b200fc284864311a604640e088e0807f15942b48051007e1c6422687030d6e17ac22f403f807e09642b2856900b2014409c82390e0236fc13e824f03761ef449983b5088e0a0c427846b036e13bc14e837b05010a0e02887bd0af209844c882830c2506ee4718447037509f60288971121223241da8447091d08e6028899d12c6245c1da844707ad04e60d9805900a204e44ce8971040e08e416441bb80a222e447183b507ad00fe12c85650ad20144432829b02ea0b7438c8a810126113428681c902321c04374827d0d4a36fc36185450a9210c414e8085007e30d442789fb03061c1a01fc5450eda239c47281bb09a21f341d8803f09190726540852305ba1c643c681c88537219412c856500a2190c08c84770e0236fc14d82c3012628e4309c051126e1ef4472447780a2242430988c884c3146c2c3847704c200d227ac46b036e13d2321c0590ad218d615f861e84b324d44cf89eb0aee093440a825916bd18ce30f80588bfb0b042d942398aca08e22b4c15d0bd6108c5de454b8ad2352a27aca350a9513b60db84ec899b108c62f42178806085a22bc33701aa24021f8c2dd08ae149a1a4cd390b81096648e89f8847b1ae4279421d843a24ea112c55b0abe133210ec18311d10726034836a814300bc093825909e9016643f8189039215b40508581124a08942fe821d089217141d0823d00b20b1a11ec44900a21b9c34b823d06920cdc62780b0843b182c10e850513da213c4f980e307e21bb2313c93107d224ca305c5810a3608fc51e82eb08b517f64f587871269004600886328beb004431343bb80220eea09ac0110269067e008819e8bbb004439f40d180220342193c011064d002600880088baf00445dc45d5802219ba2d4c01114cd161600887268a9f00443c0454180221c4a0bfc01102fd149e0088c52851b004414644bf802212fa27cc01117551156008895a881300444af43f7802217d21f9c0110e210f9e0088e4a8787004456c43b980222cf21b1c0110bb90c960088e6280d3004403440a5802202920c3c011030d090e008824281630044058402d802200b2157c011077107260508225064a0abc0e489ee855f26641d582af12761a0c37683e70d2a11342fe42af86c6142428282af0786028e28d8365039e15742aa86d91a92028c2de43f18c860fa21f3c0510ee2273c4fe85d712ed0f0e45c865711c10d8e02886b90dce1bc46b1869707ce11544984279899e11ec31d422981c603743ff40a190fe028413c886481430894050888104521414444422987ee087602887628143045405041c9941624c208ac0110a36305c1c3811501ae08740e480b081af146c1c3811518fa035c2aa8229047d0d2628480510dce2a2c33286c107560f0c0c18930847b22e434988e083fb1d1c2958a80814321fc43281fd1266038c05089e883fb046411e8bb3069101be008878d0a3601bc6a2838d18a607f427d434989f2113c498406f8022305c28d854d0a9e08fc2de806f02a62aca194c1dd0d7608a42df432593f2282c49a42c9899e11ec4f842c78a12141447342af909e28144ff4279926a205451089ea84c3198c54a410f821e026a12ec4d1110d07f62aa823e821f00442c48b3b030e16f2086c4cf08f5040600884090c220e1c15680a509fd03660e7858500b501462d180d900a2213a072c4490b89014602885a301b227942a189ed1406205a06cc6770d2216042b6852700b3146c33a823e80a3149c22383b500a20f6c1a480110a4e0ed4223805107b61cb42b886770b4601640fe8c1112b603644ff8581099612442b040d983fa168c40b8101138a1edc29380510ca60fd42a185410a6e16a41b185930c16175437780e50d3e16244ba89ed01e231ac164810d07e20fcc08782c701b20e8c31a825c83fb168c40b852700a2194c1fa884f03fa160406d826080b319dc2938571076a1cb4223805107b6194c2e28059064a0ca422184230b0209e415786d880b30044204812300b118be223862e8ca30bdc22f82c3089a39e229ac47100dd0396223872d076a039426541fd8b4627dc4ff8527088e014432983f50ae219dc2d485c511ce07f442740e580221bc435f86f307b60cdc2b886770b4616a429a84cf029227dc608834d0922256c2b040518a4e1a442c080d500a20fd41e980e50092194413040e58a4e1a4402883f50cee160406a83b501ca048c20482618202168c2a189c504c2213a028c527088e0ed433b81010d460e1c221812300a11a8e0ae85a3102e27b42018a588d23108c2f5810102ba2962341c9cb13cd19d6224838709fe0a842d945278b4a220a13cc2e90a4e16fa080c5a50202168c4f986830cee09e42ac85550b6a2b6c2ffc0a309f509e62d281010b4627cc13c8676820319dc16c8675020117ae2ff85ea8ceb146c33a823e82031a443418459089a168c29b810113fe37e46ac41018022168c4f6867705b224fc3ad881708060a1c2d1881713da25d408080f11496166c52646918b461a4444484cf08c51a4600884cf0d06116433b82d9127e168c34889ff0486026a348c011099e1a0c22c844d0cee0b6449f82430136168c4f68df90d691a0e33b89cf1296203416c85c3172a) (ReplayFast.packedGroup 6 0x17fc11f4529947a1c246b8427f8b1209fc71885c0841b196c5bf41af835e0834294460b8b4e168c4df41979a4a065c2df41298252052c0a685c08bff332c2de45eb9b1a24f22f2c215171914060098025804a0d3c62742c79492156c62641798a4a161c33481790b7d07562ba8579058d06e623481d4811f023c08281b8866b157c19a44f7840e13da273c567132d0e161c285008443088440e42318a6608c46e284e70161175e1368aa306de196c5bf836f170101d6237807483bb0774102431788ea1272004c009062d16862d085ea8b97086c3a482ae8b43204c2a544a588960e6a084ccc102122f9a251c4a3094a129c68044a3997a128c66340098f1a00222bfc37506e233d22bbc1a505a915a605781568a9710641ff8826866b157419a45499a02331c2538d0a8097114c3a483470896304449e804b00221ebc6cf454584a2120427c413f8aee04fa294c22f0b7d148668c896689ef10344bd44d1992e22520a4c5910de21bcc35f81488553156435d82a90b7d12f625e891a8917274c268446b8b4611ac24588f50b950fbe2d183ee89eb168c2b289a289e30cdc290429190260a42277c18b093913360ae84cc89d7141c4b4429182ba163414884cc89ab108c2ec43ef8a0e1ae2172c35507dd047e010811e83770b940dd44b38ad632221f8c2d907e1097612e863a87df10041f744ad88021c8a06cc2bd01b112062248480876f11cc25942a9855212b21a0c3b7068111162d184448293159c0a441a38b4a068a00ec0230039066611a819887fb169c1fe417f92ba05fa112c55704490ee617582e90771134631489c689930ba429444c7881a242a262c5770af2260a23bc55f0ab220742f244438af215d44c5440982420d74220855f0e650d760908442823f0af4014801502fe10240e3811f01610d3601d8440834b15d40d24345881a250a163c40d12f90a0e14188cd0a0a233a141c5070a12263213bca6311de141c50641a58aee15e44c2410d821a13dc13b810d08ee06942bc8c9084ef043427b8277021a097426a80c1099e10c426583f501aa2e2c42f4277821a09da13ec24b05e109de27b8a0b11250696060885481db03b432940a1829a0282086c07d021903f6057845a81830d142c482830ade163403e84cf01fa09dc60e818d1856069427c802d055e15842468495069a0304318827c834b11bc03e84cf1856126426481a5058d09de07e8283068a16242678185141e09dc13ec283068a133c615858d0846204c13e807d0b52162416e87191a8e0d72164c347093d09de22382c9092a09da07ec34505060d1c07e44b3868612621edc5890c2a1c62191c46f184a0c8c264434587b601f414185a905da16242b78345092a014c1a184f90ac20f741768589099e170425983bf004e12345c844b380fa123e22c80b0868b0bb403e834507bb0bbc058434585da01f42d485890b82133c1ee815106890fde0a8828487b701f414185a909ee163420e828307ee01f42d484cf17fe224c24d83db091e030423b82931325123e2c6807d050616a42678475091a15742ad856f06990fde267807d0b52126c23a848d0aba0bb42c482dd0e320a1430a80f901610d362c4863d09650d1603e80b085db0bb42918b3a858f0d14163414f868e126207ec4cf093d01d62aa855d0ab615bc03a80c101fa02bc0a783f685f70bec2d942c788de0d341634277899e30ac2b7807d0932156c2aa8276891b06a44f087d287ef11d40d4800a86bb01f4267835d0932014c27c83f705090d762ae835c876315741d8427d852609f223ccdc1008e127a23bc7e709aa1fc2218c3470dca1cda1fbc16d13c231fc0c743dd893e12642ae855506bb11d41ae828487b701f426783d7893e0d0c1fb43b1941e126a1c0c31700fa133c004cc7f001201c21aec9e1177614ca1adc2bf07261dea087c51b021d0a0e141825c8403169c10040c7834e031a12ec38104ba0e0444240ed876a111c076428385b60a0a19fc6f710910b8e21183dc859315c41da8560858f15c415785d685670bb4058429b85c60b9405842838b1a0a4c211881304f901961288a8500ca0d72140c4c708f2131213ec15d18bd09e6460884e84ef04d41ed425982a602c2100c5a31375035e2258d4480a31414100403f807e01440fe80d6847312fc6b8421d8a4e08fa06bc855108601663f382171101014601f858100b2035c492805105ce273c049823f0376094417385810ae228dc1da84eb1ac203f4142827704fd06ee1288151029a0d741424051807e160402c821d0ae2035c22385c50b4209641fa860f037614242b380510fce2204201833e843b08e406b803f0b0216841fa860b04b20b1c2b3821c84b325cc40a8935042e27aa11cc0d70f7201620ddc1bb12d5087602888830cfe220206bc059007e16042b880d7043a08e41da8259022a0494030844d0ace01443f388811112100c28285c684b311645ca814b00c108e643288830472151c3f342399262263c31384f1193d08763b886250bb906ee4e08923042e203a09cc45b02d5035e01f85811386267c49a89eb102a036c201854a80c7146c11f8e790ab215542ff82b2807f15a402c8735007e27e43dd85691342190c47485091276087406b89ff08d6018c13c848c81af26840ba811512ee27d408c89ef089e0ebc06b82c306b5035e04989fd08d2))) (q (ReplayFast.packedGroup 6 0x10c65f831f073a00e452e86810d0a1a2c25c837f060203d43cf84e31986307c65c8089014a017e0da8107055a16e4307404d97ce32f40218cbf006e2e6401c8ac7006601fc026806d01dd013603f805f158e2f9c0218cbf197a0e741b98cc5006e2e6405d8c43008632fc042803914ba0e541c9804d166e02cc5308ba70276307c65c80ad147501fe02f8ac717ce010c65f8cbd073a310c1f58cc300fe0d541b98d39198a109c295804d07be1794663407f997a310c0218cbf007234e4213839507be2cdc3468ddd0061017e01b8b99158e00cc5f380bb008632fc65e831f073a310c01c8cbb0596017c6618d39084e0f7c346867b00e3036419e406d8d0a1a2425c85e1013a2f8a02bc4dd08390136298852b0099010e6218043006e2e642f8807f006e2e6401c805717ce02ec3d48cc3027a0a341058663197a0e8c1f58a61016601ec563405f86020fac3018689046d015e0648e2c809b331c1098cb4806f00dc0734043871e2cda01bc037008632f47088a5d0436155c2af80728087310c01b8043068e33040238ac706e200fa021ccc1007232ec36a8d39018638ac6618c1f17ce0f84302805e806f0f0401c804307a62b1c65d80371886013465e82cb063619f42f0803100da2cdc05b81fb1969013605c8d3c8073310c03d8ac7021201ec5638c4302ae050c5f38105173205140ae856901022cdc52e8071065e0d5c3b98cb5009a1bac01c81e3190e2d2c658404d9886055c0a28cb914ba057403d8ac702862f9c0828b99065e0d5c65a821101ce0f4c65d8d2f198604cc0408b370166015c03f85e70bc637742f6804d074e33142958cc68103310c0ab8dad158e015c1ca8cbb188604cc0a08147028a050c60f8cc319722f9c0408105173207ec65a838f016e084465f831d073e39740b34109998204240858e2b173117c60968c1e8bcb393c34745cb8b0228f466585be877f361c0c283be82b713bc0ad458b8b061672114c2291022036c4974585908a036c3f4454381e60c965e683ba850b2e7c176817b0e320ca40cb828502a205bc19283ca8a6f03844cd408f8a6e2e82001c08f0006179229ec01715bd001621280048a771e5c45644af831a062c0164171858212bc15c40cb82e2032a29ccb4f0a6513a66e0804709390db6274836d06ee2ac219dc151067514de26f803e8a23281c0b944ef828a051c5ca44e998d20dcc55744e78a5e161226bc30f080a35c2266c5a1099913463138c9a8093012412744c784aa35920d3c1a70ac10e8e65e83a3198511fe2d881ff0735115e60e802d031a0f5a22ac47509dd0abe2ad87b1055d10de2248914801b15bc2388b9d0019104653582d487db169433f43e58ade162428d823f0a6a16f430c82ef05ce17c421b845a875711241c3851086f311b422243238b160de426c89df0646014c1f2438588e231f2188c3111a5a12621a0c343069613e20cfc2bf033d085642781831075000e001821503d62e8a10ec21d0fb90c6608c8954817302e41a042d788b61c62103c339040d0b3628482cc84eb0fe413a42d3864a0812103c3550af61d0c38f8699089a1b2c10385bc859b060c2734275875615ec166426187fe171a127cd9f094908760c187de80cb16241738064840f143413a41ef94f22c720e7c51b047e09642de41b9811613a208acd1911b100ae01582d681db0e1c07640f7857a073c07b8097070a021c22a83b902fd040660b851b022a31f42ad8555020208fa06bc0d7052105262c684e081af035c26b80d9890600fa06bc1b901b2112c06b85050b4605220dcc90d01ae14142d181ee81b3035c28285a3040e035c28285a30b1a25bc4b440d781b215c406b81b881b306e4037821d01b21bc210ec9b10b2903660dc821d00de190426880d8843b06e4037884e83830b6423f41b98372070410e83ed1075087639a8001043a146c2ab85550ae613ec2938e79089a0e2c10d83f513a107060dc8735109e045410e853d0ae625b42c786f10e9e22dc45f8119038106e60dc824f039a0982127c1cd109d06e612781b904c30fb450588f28373159c24182d30af204541f6826108220c642c788d503721bc2169c11508ae16942fb8261063214dc169897c849f213c2638579022a14f4130824f0a120752263c8b5098e241428485a712d1036615f8a0b0c3e25fa02dc38700b603642ad81008a6f0c644654457941625e2200c4010ca105264b4814908ae07c2244c0e304ca12244de447d85ce14ea232c6f9082e11920a4c565029214e429b8c3083e307c429b8543177d0aa61a385ca82f705ec15440f984aa03e21c2c47d070917362d285cc87b70b741ed421d982e087227bc4f712d111fe0e7847f1359070645e81c1117d093e45a88b7118622f445d824f08d215941fd86068c4f2b041b78c9c8c4b022404684408c2b169c2d189a88c27039c2d18807148514ee28d8b3a84f72cb4718827a833f0b742c4819e8633038c29d83190b1d073615d82d900c5033e49c8c96801b0e1c63e800d039a00b41dd80f30c22033c35442b3829a02c207cc58901f105f6043817c800f022c003417d966605f2003c07d010e001c0be429f85de0aca07cc2ef01f20a120dbc1b717ea1da422241b991de23b4478829f037107560ea89688c1f2fa419441d583aa07ba025c62f009505e61c3868682d305e40b445ff8a36) (q (ReplayFast.packedGroup 6 0x168c4d140d18a1a0132061c56f0a3602f62fc8618817715bc6a240b789da1da414c40ad896e09cc6334075852601d2055cc7918e20dbc55c40a5814e0b5c0d9409f939e06ec25f85be813b002c1c44099897e11642ea408589b6162a032c29300c9016e4e7829118ca0b6429685c280af08a40bb83550f35014e601849a8077125c19a84ae806310bc602402d8a72027a00cc4a30c19005e45888a106aa222a005c05b0892002c0c8877b0202005c01d834d087a0a8c18940178016016c22481910032005c2b7877300a6063c01183a1097e02c42a782ed0061006622684490016016c0c8877b0ade1dcc0808d87011a0d4419880190926137c01682510b12158200cc019015a05c200cc16f0139005e6d0839a8017040422480170ade1dcc00580190112048c1eb84df00630a2c266402d85222184459883d10a2168c28380308033112400b856f0ee6002c14889df00b60d3404c828b116200b402b855b0aaa11cc042819d0cce003c00c84911166222c41e88510afe168c283883880af277c224856f0ee60a4404c88b10c42127419b88611166222c42888970b4611b41258275114100b600b800b089215bc3b9834d01320a2c02b8e0b0059015e4ef84490ade1dcc148809911620ed41a3862100f603cc3318317010a06ac02b409989be0f1424f855b012b0e2c079402d88920d3400b856f0ee6002c145802d155a005c224856f0ee6002c14584e913be112411386670ade1dcc14888b100b6156c2aa8085033a003c00c8531133210745a6883c810b16ec04a402d80b60264556401d95260a4a005c0850892005c2b78773003a313c24e849f05362ce4005401d84a2112400b877b07160d0c1a5801d189a03cc153812312b200b200ec449002e1dec1c583430696029402d85570ab610e40dd801d02060bb40ec40a58c4a10d4220843d005a0a9c5e64085802e277c600810302420224021c2ed0161005e2248017015602dc052838300760d4404287730086030c05d803b0662034470580bc81a3021406885590b060c3c15c40d1903a08840ce822f09ba14ca061c0430892005c05580a500760e0c1a880850ee6016c05b80c3052200dc32740c9907e20c40c1885c8187005c05580a500760e0c1a880b701770a6c36340438086005c05580a500760e0c1a880b7016202ec295853105d208ca05ec28b187502ee05682b90ab22492056c5bb030e14ca021c01701560294224803b07060d4404281530d8e0cc405782b90ab2207402d877317f6051c0a88295071e0a240218c5718962f446288b2504d6083a052c017016e112405680af0242029412c8440816f112401240ad81621324058801700b602b2059c21d0fdd02b617689250ab204742c0861d05160974148864f194502ae2248387058e06fc27f812101a10096009872d004902960908a4506b902162d78553056d005e05582a50b5e02141c3803b014a005c1c38331071611241ea8631100213742cb81a6802f02ac15d82a50b5e02141c3803b0662029402d8383015a02bc0a381d917d2005c258834f00ee02dc2708253016502de2cb85990312317a056c0a5015a047449240b385220a2c32784d1111502ae2248085070e016c05585b30aa61d9c0e8803b0e6602b604580b0815710ec01d40a580b602141c3809d03a2022c247803a813b07644968ba4810b112404285b3054e1104150809d08b2150204ec0f30aae16fa042c55108920d742a685530b5e022c44880b080b7016c22482bd0b661dec5ab8409010a071c05840858aa60af41dc82b080b7016c15e8449087616cc15e85530e662f141e182b680b71124312805b0076112415e8a110879020606e80db121501fe08684ac80e31f1c2ca82c30a2a1be2036c5271ae1017e26f8ba080bb2fec1f3405795c62baa026c2ed07ba2cea020c2ed039d00f612282bf05ba1c642c482ed02ea0dac0a3828505a500e6406845d143610fa01bc5dd09ad00ce0d68587103900c6125856b05e2276c2e38333112d00a6458817701562eb200cc3210a91003e00c800f1a7a0cb41b38029197601ec563803706ee0dd46628cc10f96015a00cc00f1a7a006401b8b9900f62b1c01c8a5d00662ed401880b7166e32d41cb811a8067010c65f802919760c7401b8b9900f62b1c01985db0cf201c2014ce11001f310c69b8cbd18862f9c00783eb1a5e330a007c04d008632fc65e800f0bf61a2c1ef84270052330c2148c1f188605042288126805332f40218cbf063e0e745f3806d06c2003c2fd868b06fe11b41ef84270c0239c40268c43028e00f42a08cb100fe16ec65c8041183e049c28b801500520aec0bf404185e614340218cbf006e2e6452d8a5f08563534096857d04d22cdc05e80410702367a01eccbd008632fc18f839d17ce01b41b0800f0bf61a2c1bf846d07be1804738804d006e2e6405d805d010a296c52f8cc7036a143c25484e51b82321c01e85c902ca017c7328c1e80ff382c621405f80ba010c65f8085006e2e6405d831f007a17240af8c43028e0e74345837f09c60f7c213805f197204ec0ac82f305a20a54228812a80bf0ab44b0400f808632fc65e8be7063e0e740268037173202ec02e8c43010a00e418080f50f3e330c60f8cb91b82321c01e805f06fe1a34007816307e632c202fc089014a010c52e84e300bd01b601b8b990176) (ReplayFast.packedGroup 6 0x153c14585350b52188c0078c81065600a4458899901f500a63d9851b0a9e266429a87b30b520f943118c810656146c2c6828b001e33ec68384ab005103c647588f111be0b9447640d3815e0b7c2918460818714d40618b4b08360b02063c0c101e101e652987f4803f3014003401180b200443f684071131004602c801f00220cfc03c83670906064406980c71955034e008848301a6064419f8059003e01e41b3859b018e3272069c011067e016403c84d3003e120c0c88367195a031e1aa889880f3229400fc01f08b61dc200fc01f006f03fc3b8401f80b204b4008833f015e007c2c0803705de0bac2ff80790d8a192409d8848806f01640968011067e120c0c884ef1ae214ac620401f80220164241803303220cfc00f812d006e029c27782e109ce0c542cd8c40806f004416b803680f32d84453403787e2250411c401f8126055c520401180221e340368523016213bc170836a802316040b180f70022146c11f81531479004600f839500b2058c2ee807906ce007c06981ff03ee112c04b8581090615b46d680c70f9600445e68037009a14ac091407982c603dc27785dd00b2223c09680590672102c03c412d89a6229203ccc7118b2166c636401f82c603dc0b284ef00b2120c096801f00f2083419c888e80f3007c03c893d0b62139c0f78208803f007c252412d826604b20b2c14b029a2e52099c16301ee160415e812909de17742b185810ace04cc28284f1099e2d142ce413380b234b450f8a1502660d541ff8a0904da0f4c63a41638906021c046807d182e2d5c3e885b109e20e6a07bc0b10b02249417680f682bf160428f84dd0501055e14382e105be0b640d980b081df104c07741518ede31920a1c507049a06da09ec5230279050660e86c90d7604f61208532805b146c016413b9426148209cca0b141104d658e8571026904be048819903ca3252035c12700d604ba09bc459048504be2a68d74822322a422788a0821334242538cfc80cf0a4c073815d00cd01a62b4806881f7197c67d409d8e2a0272078c8130b2903b6227842d075e15ec1aa83ff0d4103864688433139d036e2968314819311246a2408f86322482042c1cb0325019e25d8b7a802b00540138e4680ab0d140388928806700cc0288055080e016202ac0550c6a015402880331afa0324070808f107e036c033808510be0164097865c811f35f4699803300aa0324070805101e2023c5ec40e194363152064c051006603240708217105d03866be8d33006601446fe853d0dba03240788be517b20c346c68b1f03d62fca064cd331afa015429e86dd0bb2032461f808f8612187a02ac0331a660144201805501ce35f4070821710ae303c5108a030d3a214c1248b850c2e0aec18188f9011d0386028883f01e22d9c07d8b8480cf06445b38b9301e20322019cd33108e0144076888d01c235f442c87830c8e1a6c073856d081e019c1e38b85075215a4019406781c21e0c3238609081e2e1409b81110606019a076c8810272226c6be885917e222742be8051108e036c3c186450d8618fc125856b09a6112c39a810910d2227c0768547113104e626f8430810302043d5412f8cce34b41ec412d8726357a04fc2e706fa027a095c589057a234417388c5139e05342a085be817302e42f540f78b0204e2077c3390a6d037623482cc81ab002c22580b900960d1c2f5400989be1d1c004405581ba1612028c0510fea01543f280d50fde035c059c0c10b12018e409807080a303543f780510fc6169c031850502561fca031c0550fca03543f785670e160b0c5ca844d00b209843f5405180c601442d2812e80a301543f287df01aa1fbc2b383590d721ba438584cf0cda0b0c0e182f91ae2060405982350a1a03dc15e80510fe5018e06a87ef0a1214143ee80a30fe501563ef80d50fde1c5c09d87f50b02018c3ee82bf01de10dc30f87e10fda1fa409680550a0a1f8c0e087f2825b1694096406382761fd42c0813d0fc615b40ef82d91ae20aec48989250016018c05084a0827b1f7c06a87ef030614241fe413b81aa1fbc06b81750fe6141406087df0cc207c43ee86350a1504ce1fc8206825b09f43ef40d581aa017e090805e81ab168409684d503021fd409687df02661bc432080d48267164c2ca857901821f82097c00b0fd9035613280d5068e0b8a096c7df0fea282c3f4412b8a3628f42c0823f02a6040422d4121883e137c606831108f20164090834702470574055c36d0155048626f8305083e0b242658009030a383a08dc53f0f05042e2a882248213141423540a18142145a083c08b02f904161fd81bc80ab038c1d681190986015430d408f81b604ba03fc4030ad6113c27985c7090a19040f68d1880b31f9c01f807f00b2023c26f83f5093e1dd419b83e3059221fa02cc18110860414083805910a9041e03f82870fce21bc06d82650c8e190435b866d05ee0b0c5ca844d08be0fd4047410580fe00fc26f874a80ff210c445810d020e112c01f8c0d068e221c2ba85910de21bbc32086d3020a2194005888300fe2202083c88b141621fa082cd1909660604316402d805a0d4a081c3990795002663f8009048a1e3415f856f076e187c22b835b051e039c48a86d709320e5c2ad855d0aaa0814118822b023e0d7a07ac1810dbd03be143819e80370e2c00d40d9909e)))) (q (q (ReplayFast.packedGroup 6 0x23dc09f88fa808f043440982010aed010e1da84f68073141c44a401d834a159442781230a0e11b445a88b7117a196445d400f8b4e168c30a8b310ba50016007858d0842003c00281810ade16342248d451aea26643b98179021a184c00e8039022e22ec08288bc8073043401c84eb109d00e60868116803b04342f484eb100d0016007856f0b1a04342248d451332039c212800516b20d4c5e18177100e17a42ba8507082100162b78d75089235140028557003e02d400e82ff00d2170200ec00f089215bc6ba858d1332109400285570abe0ef400e804905f6317a00ec30705fa09fc2e080b5026d00160218491001e1634212834b01ce11244cc856f1aea384402385870b1200e400e8307061601dc315800500ae33ea00ec58d0ade003c6ba84491332010c2128491008e00742c4834b0ee6039c6a280490612367c2b48053166617a4002405383ae076c01383aa80931634326401d88920072023c00f0b1a010c212856f1aea039c4cc8561008e0bfc15580f3072203a2023c043089215bc3b985c108b2121c04a40438ade1124007858d133212742aa8421003a170402180ff08b9010e02180ff1c3d010e24e855508de11d4073858d130206bc06f8081000900766a283f0801f111c05d8028801b218400688a9003a00a401d800f014600b200ec851112e265425d811a801b21443b2800d112e1e1c450400d805200ec0078c2b0019006601d8c1d00de05840f4807d0026053c642400f80aa01bc1488851001e060409d400f80de01541458291001200ec60e89df093622c40d5855b0aaa11cc00785c102d6199c0a58ca1009100261d9800908b6010c2b78d74801300ec02a8c1d091a0504021877b003a01bc0538459011e0a4402380c9040a00242aa852f0179002601d8c1d091a01bc2b784991a5a00642b082af0011011e60e849f07323062021c055007616c40a080470936127c2ad8555072a080c2978043014e02f2021c78f0085011e023803b027a014c24786ce80a7014c24a847e80a700ec0fc8533003a15bc24c86a9007607e4708804700de14cc0c6801d183a15bc2ab82af07760c9c07e845b0a3e06a407c8291001300240614047807607e429985bb00de382c00e8c1d014e02a403e845b0a3e16d439681a918c2011c145809f02423212023c0a700421e5200ec55f003a16c402380a70f1d011e01d855d09361264023806f00aa30741a080cb0105007608885a90076156405e85bb183a157409e81a900aa014c24d806f0ade03946e0808309f209ec615801c81070a44144825b00121fd40628423010504462b780a71aea116a072c55d0ab20cea061c28b083a266465288b080ab0af401d813d00aa030c2ae855517de03942e080ed85d602c2072c2bd0259030e01d84990ade0e4c2e240bd8a6616fc0c385bc80ab15bc072403b807602f415e80550a3a192a05ec03b0ade14ac05e4055802e00ec2498c070a5613f201dc0c300de005c24b849309b215bc01d80ed00aa1124627804c81db030c3a4804c80ab204c2c480c70de219040c084cf01da092412f884f00aa07cc038848a81db16242b082b50099023e2c48110809b14ac026403b818604ac0a984df002e24ec3c584d91162030c249818b031a16241b388a106aa023c12a8545007625541bd80ec811f053c3c5856f0bea1584094808f055e1074619415389be005c26c88b10186125c249818b031a133c2b7856b02a61e9c4d089bf08da1624450814f06aa055c12485f513720fa422780ed07da1ac427281a082af26842e681571371054e26f80c300de005c24b8493031606340c08d190c7e1a940a9856f1142327c0ab89d882a7137c00b81811a32191c35b824d0186062c0c685d10586054a0abc4490902313c27c85890be9054e0a7845f089a27320a7c3f505522662061c4df00de005c0c080c30522214409dc861049621f4611886c81870af426f806f0ade0a44061412d8e66116a061cd5b00cd005e09684df018617644cc806f051613641b38cfb0522005a099c459139904b6298852b03720132064c56f184d01be2b780c901a615bc6a28245057e1e34037839301620e5c22a815103b9048e42788c30a0e213c2d1810d102625a2084c589018201c2083c41f006503fe0e4801e814b15ac11e400989be1d2c04680090511027e1fa8ba11331023607b801f00520c445148999083a0a3c6828cfb021a005a021c0b1097e14cc11185be803f007c0148a92803f03fc00f804305da00a44cc83230162008c0108c3903520f6c60281068087157c00f809f005226640218089011a30e40798107014a301200fc01f05de14ac59d401f8b1204241d8801f02230bbc1fb89cc803f010c08480211872007c24d409f8b12006c04f410982da03dc24640ff8052107200fc55d07b6007a07dc8670286225207bc4150b51033629785bf0b7a054c11185f304b100662c385811162162414587530032003c2da804982220422014c3470051000e001882f1062085c41b402980521b5402480c389be108a024c56f005218c41da814f093e155402788dc8053006c2e7804b0092129200dc01b068e006c29a84710f661274713804f0476030c06681d30aae073a00dcc810036086407b851b0a6a11c401481cd01f612745a58385083503ee1c58c8081ef1ecc28d854f083900a61f287b30a36) (q (ReplayFast.packedGroup 6 0x14cc26e803701260f0c01a82df05da0a2c00a8dc1000a080c04140158a3e14cc26e82ed01260b7c145822d015200dc1e184d9006a161c06480690406042c0158015026a01e2064c191000a020a01ac0930586161c01b80870b521774000882101620e3c16f8925006a032402d85050e1601ca03cce1d00f103163dc804b00cd01a60a28159009718d402c806f00020afc02884251332012c06280e7010201a407783390302040c5db40d787fa0252000c00111590136000804c8083000402040678002019a006c001001901e6000807881ab000429d40d3800222c2067c0010c9d032e00088c68193000430540c78002177a062c0010975030e000878a818300043ce40bb80021f3a05cc0010f5902d600089b2816700043b240a180021dda04fc00111b5027600087a6812b0004436409180022282041c00110790206000885080e7000443e407180022182034c001112d0186269805880b70004459402f8b120b9c4e681bb0126094415e8bc500aa007401780e100e6049a02bc001003e177a023c51b182e02f2016c29f003304cc05840018002006400f802c8033006402a800080330064000c057000221dc023885d123e042200cc05b1026006401680c70de2190403080010212218a030cd190302018202dc059005a043420b80010b1201c4420405780b60162029c58109ba29040af80930a3e08b4138805300d2015c1e4407785b2206a03aca530b3602aa021c0431ae901ce02184c680d7010c3074069808611da032c04305f5018e021812480af010c039405380861d02022c0430089013e0218172809b248464f894e8097010c2d94049808617f200ec0430b89004600e805f0022228a00ec04d10ea22a4031804b003a012402b80c70df619cc37c86b7080226aa00ec01d00972124031806500d2015404e804f009604e2027c05501a9012e0268291018e1bc41b48a0b07de23b41a3804b049e013c0294069809a0a4406386f106d226dc50583ef134a235c1a3804b007601d424c4065809a0a4406386f100c60da40248563136e268c4da4049809a0122031c06312aa0134059829080c7093403181811a32191c35b80650ba2016416182c513122734226854b08bd019668c86490df60134063829080c7018c45440178052005c164406380c6018400c40638166015a030c10d0bb21d64229405b81ae1194063404d809a0004454404d83fa013202bc0d71145013600088a911320044026805f10510136008804d00be261a026c011042e017c4a840498b1a012423e80648093011c06b885c808f099c148404380f61e9402186711461010e02380430ce23844532404380b20ddc3388a690a5619c42b8856f0b5a140402140478ada15c437a85710ade16b4280805906e618e4534852b00871534023804d0a2501060988860807322544278787113d006601c802d021a031c37886410d2a00640208043109e038c24481f08087006401680c709ea1bc200cc039008600b42c6801f05da002400c83dd1399010e007804100921034021404994160106000810d001e018c43840398b1a007401c800f007f146c60b84e1017900e61d9800f007e105c08680390086000420b800f14160102021c001021a01c44934039807200b406386f10aca0364086803f082e00040078043008301c443840398072003c29281550081010e01f8417140900e601c852502aa003c28c81d3039d00e606b803f082e000401c890f097a249a01cc00101ae00fc20b8169099e165437886550c82003c4a680390a3206c41378d9c807312d4260400f801e1624016c0010521009e2aa8559004d003e007858110a1009e16785b706c9007628d801b0bde006c01d802c801f003c2c08897114212ec594400f8b0216244304005812204bc0f08b42800300040378043102600140248563000204340138053001e127419b801f01ee06942c789690de2007434a8263007203c2007c001003e000400780050086009c029804908de069408684671026158c2b2858f12d21bc400e8a0b01f603c2029c44b08a60d1c05c4027808600040c280271c1e012a013c0490002003c2b7800500a6009c249808c80a703fc000404980860004007856f000a0aec16c8913074a02842df404380360002013c1850a220efc370400f8002006c00280d30ab2000400782bb074a187404681d9004e01ac3b7873300b5003e2b9810d1026163c37886a7000200a42c48587000a158c0ea801d141603c444685071412327c4d44001801e035c48f800f01ae000422187be801f003c2c680c10e32010c0348bed0b423212021c005014e0b5a000c00f0002147c63f400185b6024c16c800f000211ea007c1490b0e003c28f809305b206cc023400f85b60522002c04308b2003c39684bf1026010c007872d026e362c02180051502035c262858f0a061be2007c04308b2002c002844902020434409800f00a6015c54080d7098a012416a40578086112400284590a0212fa029c2bf16ae07d425f80478a4e16fa021c0430b56010c2ab86108087010c2248d450c4a15342ea40438892010c023850d07e2170a021c00b0e32035c0028201021a018421f88130086012608682790506033c13b40478ee21c6400580d7000a044c4098443021a163c3788655008e09e4141879904962214024850703ce0a744dd404991fa) (ReplayFast.packedGroup 5 0x4c00e800f0006015c06780d70101004e11a801d001e000c01e802109ce001c011800f0006162401e859f02b6029c6f68a370586004a011c00f0006162406640218002208402d850500e602fc04a401d801e000c60b810e80331d1c1234007801e000c003872d05da00b200ac05b0002028404e80170185001e00780030b12011c003801f001227342248625053d001e00780030b12001c01e801502c2006429785bf058602cc6f6859f0027004c01080eb00fa02b40284019810e022c6168202800f00540078191000e14bc0184015801e000c1768019001e0a7c001400f80460af430f801505d6008c051801d071a047c15e80af014e001400785bf0b8214bc0a382b30e66157c12b83970726087c02c8367066a011458e85d6804700541758025172a008c04d85810376167c0a88288804b023400a80230a660bac04d80290b6a06ec02d85a3004900a604d805b0b46273c2e0800f0052009606380cf00820202011c01505d614bc2e180a7017a156405782b305722b6c02e4015802a148c17485c30016116a00ac0b1002a006e02a82bd16ad0056045808900ee0df41238c170026008c0038181032a017c02d80a1018603042d185070261000e0018015003614ac2944003802a16042cf82890036005401286370056000c2c0859f00a200d403d80330b0200141b3859f007e016403a83d100c900fe1e78064800700542c0801b004a00ac2cf803508c635c41b58d25019a00cc31b800506ce01ec02f836b00b202ac0c88051072a066c001403586060d22015c0150b02006c01582e108b61e4a015c0330b3616046b8834901b5009608380148037005402f8449004a005400d8581013201b200dc01b0582010a00dc0150892245400d82410a5e172a00dc015089224542c080050036040402f84d7005614ac51e85cb08b202a401a8203012e0e3c19280630a8500d62c08035076a00de0278084806b0a2420f8d328057112448a8a268037040400a858100d60ed40cb8329038a10dc2e5852b151d005e0c18d190c8a18fc3668dbf049a02da00ac005002a101418787530efa16fc007801702390056002801500960a2c069836700b201c40488355012a01cc0068c5b058a0974270806919e5005600280d3002a006c28d8191019e00ac2aa84fb065609742708cad191612ac657402b8036001401f401581020014069805b08da00ac014825d000203540638b23002900ae2b5800501a611b400780950286020a00acd190129001600280370ee2014c00a804b0056187c033402b8b6207e44ef8363004a116a00ac09307e2024c57980058a3e14cc26e8037000a02cc05840058a3e))) (q (ReplayFast.packedGroup 4 0x74000805f0e8e002400b8013002a167403d815d06ce01640558395079e0f3401b8202802f005c10a887b109e15ac2ce83f50b4a0d6427985090c82045200bc84f0b4a26ec47e882b13ba01fc50c40098012003c000805f000e004442587ef0a8e21aa00ac00f00060074176808b173e05ec04780b08013159c2828007002201442d2891100b1000600380110b4a003c00280d30012000400c8015002e027c03080dc802f003c0018589003a016c00480010032005400b8082802b0064007801d0196000c2c48009002a016c000850510420014069846d01a2111200cc01d00b6002400085051042003c00380110b4a006438186ab00990066007800300320b0c4e680130a66143401e801d00b600240008505104200140698007002216240948e0b00b2134c00f81a30169007e60d829706f100660048001000a034c0038011001e000c00c89cd003e053402c836709a634446178355023202d200fc00708b500660078003000e00440098019053d0026009801d000e00440078003003e00244e682c3004200640614021801e000c00e801f00120a7c4e64019837203d404e4013803a001c008800f0006001411a801300be007c004806f01a6016c4e6846d05860a7c05c809d018602ec17a83af0af612cc3354013801e000c17680130032) (q (ReplayFast.packedGroup 3 0x2459d85bd05de010c22d4007800e0044176800f182e073a008c0070146000a007c589004e000a003c0070b1216040628002800f001c00189250036002407685be801314ac0004007800200ec003800509c1001e017800900a200140008367007a057402c85a300761064007800700260d5400889488027168c4ab80118ace2d52007c00100b2001401d803d06ce10640ae85a3000e003c1aa887311361414052400f883222ac2d18505014a21e2004c02f007a0004002805906ce0574004805b083222bc0038355113d002602d882d104a0d541ff800798b6166c63a4001803a002401c8005001e000c2c480070022) (ReplayFast.packedGroup 1 0xe000c00580090a52000400284e1001a001e000852b001e001c59d8a8105ce0122007c5b10b12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22263 : (runProg 6 (evenMask 217) (s22263,get4 s22263 0) p22263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22263 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1124 u118 118),(R Z5755 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u48 Z2248 48),Z7272,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1391,Z6732,Z1391,Z1391⟩,⟨Z2556,(R Z7478 u16 16),Z2556,Z2556⟩,Z3644⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5303,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1637,Z6890,Z1637,Z1637⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7753 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3873⟩,⟨⟨Z864,Z5471,Z864,Z864⟩,⟨Z1897,(R Z7075 u16 16),Z1897,Z1897⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4864 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),Z5833,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7326,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3501⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1475,Z6758,Z1475,Z1475⟩,⟨Z2613,(R Z7527 u28 28),Z2613,Z2613⟩,Z3719⟩,⟨⟨Z641,(R Z5338 u90 90),Z641,Z641⟩,⟨(R u1 Z1675 1),Z6926,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u120 Z2858 120),(R Z3992 u76 76)⟩,⟨⟨Z943,(R Z5530 u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),Z7106,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3120 u128 128),Z4384⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1212 120),Z6142,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2345 u125 125),(R Z7409 u16 16),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3564⟩,⟨⟨(R u65 Z415 65),(R Z5202 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6796 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2658,(R Z7593 u28 28),Z2658,Z2658⟩,Z3778⟩,⟨⟨(R u71 Z733 71),(R Z5376 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1743 102),Z6980,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z2943 57),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z1047,(R (R Z5589 u100 100) u107 107),Z1047,Z1047⟩,⟨Z2136,Z7160,Z2136,Z2136⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5100 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6470,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64),(R (R Z7451 u16 16) u28 28),(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2478 u16 16) u40 40) u46 46) 48) u64 64)⟩,Z3608⟩,⟨⟨Z456,(R (R Z5249 u100 100) u107 107),Z456,Z456⟩,⟨(R u127 Z1589 127),(R Z6840 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7674,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R Z5413 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z7045,Z1791,Z1791⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z1077,(R (R Z5663 u100 100) u107 107),Z1077,Z1077⟩,⟨Z2196,Z7204,Z2196,Z2196⟩,Z3359,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4797 u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1128 u118 118),Z5764,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2252,Z7282,Z2252,Z2252⟩,Z3437⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6738 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2579,Z7495,Z2579,Z2579⟩,Z3651⟩,⟨⟨Z555,(R (R Z5315 u90 90) u100 100),Z555,Z555⟩,⟨Z1644,Z6894,Z1644,Z1644⟩,⟨(R u62 Z2790 62),(R Z7766 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩,⟨⟨(R Z888 u20 20),Z5486,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1923 u103 103),(R Z7080 u16 16),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4877 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z5958,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z7356 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u71 Z325 71),(R (R Z5170 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1484,Z6772,Z1484,Z1484⟩,⟨Z2630,Z7546,Z2630,Z2630⟩,Z3737⟩,⟨⟨(R Z649 u78 78),(R Z5347 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1695 65),(R Z6939 u16 16),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2869 127),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z966 u84 84),Z5547,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z7120,Z2083,Z2083⟩,(R u62 Z3181 62),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z6175 u16 16),Z1235,Z1235⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7420 u16 16),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3570⟩,⟨⟨(R u65 Z424 65),(R Z5210 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1559,Z6809,Z1559,Z1559⟩,⟨Z2663,Z7599,Z2663,Z2663⟩,Z3787⟩,⟨⟨(R u71 Z742 71),(R (R Z5384 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1756 102),Z6990,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u57 Z2947 57),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z1053,Z5609,Z1053,Z1053⟩,⟨(R Z2161 u46 46),(R Z7188 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3319,(R Z4600 u107 107)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5106 u20 20) u84 84) u107 107),Z152,Z152⟩,⟨Z1353,Z6694,Z1353,Z1353⟩,⟨(R u57 Z2509 57),(R Z7461 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5256 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 Z1594 127),(R Z6846 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2735,(R Z7693 u28 28),Z2735,Z2735⟩,Z3840⟩,⟨⟨(R u1 Z825 1),Z5425,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7051,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4192 u90 90)⟩,⟨⟨Z1086,(R (R Z5672 u100 100) u107 107),Z1086,Z1086⟩,⟨Z2206,Z7221,Z2206,Z2206⟩,Z3378,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4839 u76 76) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1137 7),Z5779,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R (R Z7297 u16 16) u28 28),Z2256,Z2256⟩,Z3446⟩,⟨⟨(R u14 Z261 14),(R (R Z5151 u20 20) u84 84),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6744,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2589,Z7508,Z2589,Z2589⟩,Z3670⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5322 u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1655 u128 128),Z6899,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2848 u56 56),Z7780,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3942⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5501,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),Z7087,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3093 u28 28) u64 64),Z4332⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5058 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z6014,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2319 u46 46),Z7371,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3524⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5185 u20 20) u84 84),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1495 u125 125),(R Z6786 u16 16),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2642,(R Z7568 u28 28),Z2642,Z2642⟩,Z3758⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6953,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u104 Z2923 104) 120),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z1023,(R Z5555 u107 107),Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z7141,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3209 126),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),Z6270,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2403 48),(R (R Z7434 u16 16) u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3579⟩,⟨⟨(R u65 Z431 65),Z5220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1577 u63 63),Z6818,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2668,Z7622,Z2668,Z2668⟩,Z3806⟩,⟨⟨(R u71 Z749 71),(R Z5391 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z7010,Z1768,Z1768⟩,(R u121 Z2952 121),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨Z1060,Z5615,Z1060,Z1060⟩,⟨Z2175,(R (R Z7192 u16 16) u28 28),Z2175,Z2175⟩,Z3333,Z4636⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5117 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1372,Z6717,Z1372,Z1372⟩,⟨(R u121 Z2538 121),(R Z7466 u16 16),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3618⟩,⟨⟨Z503,Z5272,Z503,Z503⟩,⟨Z1600,Z6871,Z1600,Z1600⟩,⟨Z2745,(R Z7737 u28 28),Z2745,Z2745⟩,Z3859⟩,⟨⟨(R u65 Z845 65),(R Z5446 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z7062,Z1827,Z1827⟩,(R u126 (R u121 Z2997 121) 126),(R Z4220 u107 107)⟩,⟨⟨Z1103,(R Z5682 u100 100),Z1103,Z1103⟩,⟨Z2212,Z7242,Z2212,Z2212⟩,Z3385,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4847 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R Z5803 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2260 48),(R Z7303 u16 16),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3489⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1469 u30 30),Z6751,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2607 u118 118),Z7520,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3712⟩,⟨⟨(R u14 Z609 14),(R Z5332 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1659,Z6905,Z1659,Z1659⟩,(R u120 Z2852 120),(R Z3984 u76 76)⟩,⟨⟨(R Z938 u20 20),Z5517,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1968 102),(R Z7097 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3106,Z4356⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5065 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6114,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2334,Z7387,Z2334,Z2334⟩,Z3546⟩,⟨⟨Z387,(R (R Z5196 u90 90) u100 100),Z387,Z387⟩,⟨(R Z1499 u125 125),(R Z6791 u16 16),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2647,(R Z7588 u28 28),Z2647,Z2647⟩,Z3763⟩,⟨⟨(R u7 Z720 7),(R (R Z5359 u90 90) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6965,Z1726,Z1726⟩,(R u57 Z2939 57),(R Z4028 u76 76)⟩,⟨⟨Z1038,Z5564,Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z7151,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 Z3256 127),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6335 u16 16),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2443 127),(R (R Z7445 u16 16) u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3594⟩,⟨⟨(R u14 Z451 14),Z5231,(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u127 Z1583 127),Z6823,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u120 Z2693 120),Z7641,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3823⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R Z5404 u90 90),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨Z1779,Z7040,Z1779,Z1779⟩,(R u121 Z2957 121),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z1072,Z5630,Z1072,Z1072⟩,⟨Z2186,(R Z7198 u16 16),Z2186,Z2186⟩,Z3351,Z4704⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5122 u20 20) u84 84),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1377,(R Z6721 u28 28),Z1377,Z1377⟩,⟨(R u121 Z2547 121),(R Z7472 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨Z531,(R Z5283 u107 107),Z531,Z531⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6886 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2764,(R Z7748 u28 28),Z2764,Z2764⟩,Z3863⟩,⟨⟨(R u65 Z853 65),Z5465,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R Z7071 u16 16),Z1838,Z1838⟩,(R u57 Z3022 57),(R Z4256 u90 90)⟩,⟨⟨Z1113,(R Z5696 u100 100),Z1113,Z1113⟩,⟨Z2244,(R Z7254 u28 28),Z2244,Z2244⟩,Z3422,(R (R Z4772 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4793 u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1125 u118 118),(R Z5756 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u48 Z2249 48),Z7276,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1392,(R Z6733 u16 16),Z1392,Z1392⟩,⟨Z2560,(R Z7483 u16 16),Z2560,Z2560⟩,Z3645⟩,⟨⟨(R Z545 u107 107),Z5308,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1638,(R Z6891 u28 28),Z1638,Z1638⟩,⟨(R Z2771 u125 125),(R Z7763 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3874⟩,⟨⟨Z882,(R Z5475 u107 107),Z882,Z882⟩,⟨(R u102 Z1902 102),(R Z7076 u16 16),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z3046 121),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4866 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),Z5855,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z7333 u28 28),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3503⟩,⟨⟨(R u7 Z315 7),(R (R Z5166 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1476,(R Z6764 u16 16),Z1476,Z1476⟩,⟨Z2619,(R Z7529 u28 28),Z2619,Z2619⟩,Z3722⟩,⟨⟨Z644,(R (R Z5340 u90 90) u100 100),Z644,Z644⟩,⟨(R u65 Z1689 65),(R Z6934 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 (R u120 Z2860 120) 127),(R Z3994 u76 76)⟩,⟨⟨Z956,(R Z5542 u107 107),Z956,Z956⟩,⟨(R u7 Z1995 7),Z7107,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1217 120),Z6155,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2346 u125 125),(R (R Z7413 u16 16) u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3566⟩,⟨⟨(R u65 Z418 65),(R Z5203 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z6806,Z1553,Z1553⟩,⟨Z2660,(R Z7594 u28 28),Z2660,Z2660⟩,Z3780⟩,⟨⟨(R u71 Z736 71),(R Z5377 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1744 102),(R Z6982 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z2944 57),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z1049,(R Z5592 u100 100),Z1049,Z1049⟩,⟨Z2145,Z7168,Z2145,Z2145⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5102 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1312 u28 28),(R Z6554 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64),(R Z7454 u16 16),(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u40 40) 48) u64 64)⟩,Z3609⟩,⟨⟨(R u14 Z459 14),(R Z5250 u100 100),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1590,(R Z6841 u28 28),Z1590,Z1590⟩,⟨Z2719,Z7675,Z2719,Z2719⟩,Z3835⟩,⟨⟨(R u1 Z817 1),(R Z5419 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7046,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,Z2965,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z5666 u100 100),Z1079,Z1079⟩,⟨Z2198,Z7209,Z2198,Z2198⟩,Z3372,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4803 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,Z5774,Z1129,Z1129⟩,⟨(R u48 Z2253 48),Z7287,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3439⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6739,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2581,Z7499,Z2581,Z2581⟩,Z3663⟩,⟨⟨Z561,(R Z5317 u90 90),Z561,Z561⟩,⟨Z1646,Z6895,Z1646,Z1646⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7768 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3878⟩,⟨⟨Z897,Z5494,Z897,Z897⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7081 u16 16),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u121 Z3059 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4890 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),Z5977,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,(R Z7359 u28 28),Z2313,Z2313⟩,Z3519⟩,⟨⟨(R u71 Z327 71),(R (R Z5178 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1485,Z6773,Z1485,Z1485⟩,⟨Z2632,Z7548,Z2632,Z2632⟩,Z3739⟩,⟨⟨Z651,(R Z5348 u90 90),Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z6940 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 (R u104 Z2910 104) 120),(R Z4010 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5551 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),(R Z7131 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4462⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),Z6219,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z7424 u16 16) u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3572⟩,⟨⟨(R u65 Z427 65),Z5212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,Z6812,Z1564,Z1564⟩,⟨Z2664,Z7606,Z2664,Z2664⟩,Z3789⟩,⟨⟨(R u71 Z745 71),(R (R Z5385 u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1757 102),(R Z6995 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z2948 57),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨Z1054,Z5611,Z1054,Z1054⟩,⟨(R Z2162 u46 46),(R Z7189 u16 16),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3321,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5109 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1358,Z6695,Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R Z7462 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3614⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5268 u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u127 Z1595 127),(R Z6847 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2740,Z7699,Z2740,Z2740⟩,Z3841⟩,⟨⟨(R u1 Z827 1),(R Z5431 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,(R Z7053 u16 16),Z1820,Z1820⟩,(R u62 (R u57 Z2972 57) 62),Z4196⟩,⟨⟨Z1088,(R (R Z5674 u100 100) u107 107),Z1088,Z1088⟩,⟨Z2207,Z7227,Z2207,Z2207⟩,Z3380,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),Z5784,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R Z7299 u16 16),Z2257,Z2257⟩,Z3447⟩,⟨⟨(R u14 Z264 14),(R (R Z5152 u20 20) u84 84),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6746,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2590,Z7510,Z2590,Z2590⟩,Z3707⟩,⟨⟨Z599,(R Z5323 u90 90),Z599,Z599⟩,⟨(R Z1656 u128 128),Z6900,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7785,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z3967⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5504,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7091,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R (R Z3094 u28 28) u64 64),(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5059 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1177,Z6030,Z1177,Z1177⟩,⟨Z2325,Z7379,Z2325,Z2325⟩,Z3525⟩,⟨⟨(R u7 Z335 7),(R (R Z5188 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1496 u125 125),(R Z6787 u16 16),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2643,Z7572,Z2643,Z2643⟩,Z3759⟩,⟨⟨Z705,(R (R Z5355 u90 90) u100 100),Z705,Z705⟩,⟨(R u65 Z1704 65),Z6955,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4018 u76 76)⟩,⟨⟨Z1025,(R Z5557 u107 107),Z1025,Z1025⟩,⟨(R u57 Z2102 57),Z7145,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5088 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),Z6281,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2406 48),(R Z7437 u16 16),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨Z436,(R Z5223 u100 100),Z436,Z436⟩,⟨(R Z1578 u63 63),(R Z6819 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2669,(R Z7633 u28 28),Z2669,Z2669⟩,Z3808⟩,⟨⟨(R u71 Z751 71),(R Z5393 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,Z7016,Z1771,Z1771⟩,(R u121 Z2953 121),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z1064,(R Z5617 u107 107),Z1064,Z1064⟩,⟨Z2177,(R Z7194 u16 16),Z2177,Z2177⟩,Z3337,Z4678⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1373,Z6718,Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R Z7468 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨Z514,Z5273,Z514,Z514⟩,⟨Z1606,Z6873,Z1606,Z1606⟩,⟨Z2757,(R Z7739 u28 28),Z2757,Z2757⟩,Z3860⟩,⟨⟨(R u65 Z847 65),(R Z5448 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R Z7068 u16 16),Z1828,Z1828⟩,Z3018,Z4224⟩,⟨⟨Z1105,(R Z5683 u100 100),Z1105,Z1105⟩,⟨Z2213,Z7244,Z2213,Z2213⟩,Z3386,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4859 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R Z5807 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2261 48),(R Z7305 u16 16),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3491⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1470 u30 30),(R Z6754 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2608 u118 118),(R Z7523 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3713⟩,⟨⟨Z611,(R Z5334 u90 90),Z611,Z611⟩,⟨(R u1 Z1663 1),Z6906,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 (R u120 Z2853 120) 127),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R Z940 u20 20),(R (R Z5523 u100 100) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7099,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3117,Z4362⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5069 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1206 u56 56),Z6118,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2336,(R (R Z7401 u16 16) u28 28),Z2336,Z2336⟩,Z3547⟩,⟨⟨(R u1 Z389 1),(R Z5198 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),Z6793,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2649,(R Z7589 u28 28),Z2649,Z2649⟩,Z3764⟩,⟨⟨(R u7 Z722 7),(R (R Z5361 u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u38 38),(R Z6972 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2940 57),(R Z4032 u76 76)⟩,⟨⟨Z1041,Z5573,Z1041,Z1041⟩,⟨(R u121 Z2126 121),Z7152,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 Z3257 127),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5094 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1282 u90 90),(R Z6409 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R Z7446 u16 16) u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3595⟩,⟨⟨(R u14 Z452 14),Z5233,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1584,(R Z6829 u28 28),Z1584,Z1584⟩,⟨Z2694,(R Z7646 u28 28),Z2694,Z2694⟩,Z3824⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5406 u90 90),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1787,Z7041,Z1787,Z1787⟩,(R u121 Z2961 121),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z1073,Z5638,Z1073,Z1073⟩,⟨Z2187,(R Z7199 u16 16),Z2187,Z2187⟩,Z3352,Z4716⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z5123 u20 20) u84 84),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1388,Z6722,Z1388,Z1388⟩,⟨(R u121 Z2548 121),(R Z7475 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R Z540 u76 76),Z5298,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1633,Z6887,Z1633,Z1633⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7750 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3864⟩,⟨⟨(R u65 Z854 65),Z5467,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z7072 u16 16) u28 28),Z1871,Z1871⟩,(R u57 Z3032 57),(R Z4260 u90 90)⟩,⟨⟨Z1114,(R Z5698 u100 100),Z1114,Z1114⟩,⟨Z2245,Z7259,Z2245,Z2245⟩,Z3424,(R Z4774 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4794 u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u118 118),(R Z5757 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2250,Z7280,Z2250,Z2250⟩,Z3433⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1393,Z6735,Z1393,Z1393⟩,⟨Z2573,(R Z7484 u16 16),Z2573,Z2573⟩,Z3647⟩,⟨⟨Z548,(R Z5313 u90 90),Z548,Z548⟩,⟨Z1640,Z6892,Z1640,Z1640⟩,⟨(R u62 Z2777 62),(R Z7764 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩,⟨⟨(R Z885 u20 20),(R Z5476 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1903 102),(R Z7078 u16 16),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z3048 121),(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4872 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),Z5858,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7337,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3505⟩,⟨⟨(R u7 Z317 7),(R (R Z5167 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1478,Z6766,Z1478,Z1478⟩,⟨Z2620,Z7533,Z2620,Z2620⟩,Z3733⟩,⟨⟨(R Z646 u78 78),(R (R Z5343 u90 90) u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z6936 u16 16) u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z2862 127),(R Z3996 u76 76)⟩,⟨⟨Z958,Z5543,Z958,Z958⟩,⟨(R u7 Z1996 7),Z7110,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4414⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1223 120),Z6158,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2347 u125 125),(R Z7416 u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3568⟩,⟨⟨(R u65 Z421 65),(R Z5204 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1554,Z6807,Z1554,Z1554⟩,⟨Z2661,(R Z7595 u28 28),Z2661,Z2661⟩,Z3783⟩,⟨⟨(R u71 Z739 71),(R Z5378 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z6986,Z1746,Z1746⟩,(R u57 Z2945 57),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z1050,(R Z5594 u100 100),Z1050,Z1050⟩,⟨(R Z2157 u46 46),(R Z7178 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3317,Z4576⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6614,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64),(R Z7455 u16 16),(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2480 u16 16) u40 40) u46 46) 48) u64 64)⟩,Z3610⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5253 u100 100),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1591,(R Z6842 u28 28),Z1591,Z1591⟩,⟨Z2722,Z7676,Z2722,Z2722⟩,Z3837⟩,⟨⟨(R u1 Z819 1),Z5421,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7047,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z5668 u100 100),Z1082,Z1082⟩,⟨Z2200,Z7211,Z2200,Z2200⟩,Z3373,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4822 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),Z5775,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2254 48),(R Z7294 u16 16),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6741,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2582,(R Z7502 u28 28),Z2582,Z2582⟩,Z3665⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5318 u90 90) u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1649,Z6897,Z1649,Z1649⟩,⟨Z2825,Z7770,Z2825,Z2825⟩,Z3879⟩,⟨⟨Z909,Z5495,Z909,Z909⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7083,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3071,Z4316⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4894 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),(R Z5990 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2316 u46 46),Z7364,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3521⟩,⟨⟨(R u71 Z328 71),(R (R Z5181 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1487,(R (R Z6783 u16 16) u28 28),Z1487,Z1487⟩,⟨Z2634,Z7550,Z2634,Z2634⟩,Z3752⟩,⟨⟨(R u14 Z657 14),(R Z5350 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),(R Z6942 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2911 120),(R Z4012 u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5553 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),(R Z7133 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3205 126),Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),Z6227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,(R Z7427 u16 16),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u65 Z428 65),Z5216,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,Z6815,Z1565,Z1565⟩,⟨Z2665,Z7620,Z2665,Z2665⟩,Z3801⟩,⟨⟨(R u71 Z746 71),(R (R Z5386 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z6997 u28 28),Z1758,Z1758⟩,(R u121 Z2949 121),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z1056,Z5612,Z1056,Z1056⟩,⟨Z2164,(R Z7190 u16 16),Z2164,Z2164⟩,Z3322,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z5113 u20 20) u84 84),Z163,Z163⟩,⟨(R Z1364 u28 28),Z6713,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2518 57),(R Z7464 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3615⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z5269,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u127 Z1597 127),Z6849,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2741,Z7712,Z2741,Z2741⟩,Z3854⟩,⟨⟨(R u65 Z840 65),Z5437,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z7055,Z1821,Z1821⟩,(R u126 (R u121 Z2992 121) 126),(R Z4205 u100 100)⟩,⟨⟨Z1089,(R (R Z5676 u100 100) u107 107),Z1089,Z1089⟩,⟨Z2209,(R Z7228 u28 28),Z2209,Z2209⟩,Z3382,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4843 u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R Z5792 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z7300 u16 16),Z2258,Z2258⟩,Z3454⟩,⟨⟨(R Z270 u38 38),(R (R Z5153 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1447,Z6747,Z1447,Z1447⟩,⟨Z2596,(R Z7512 u28 28),Z2596,Z2596⟩,Z3708⟩,⟨⟨(R u14 Z602 14),(R Z5327 u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1657 u128 128),(R Z6902 u16 16),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7813,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z915 u90 90),Z5511,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7095,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R (R Z3097 u28 28) u64 64),Z4340⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,Z6102,Z1182,Z1182⟩,⟨Z2330,Z7385,Z2330,Z2330⟩,Z3534⟩,⟨⟨(R u7 Z337 7),(R Z5193 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1497 u125 125),(R Z6789 u16 16),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2645,(R Z7578 u28 28),Z2645,Z2645⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R Z5357 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z6957,Z1706,Z1706⟩,(R u57 Z2934 57),(R Z4020 u76 76)⟩,⟨⟨Z1028,Z5560,Z1028,Z1028⟩,⟨(R u121 Z2115 121),Z7146,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 Z3254 127),(R Z4494 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5090 u20 20) u84 84) u100 100),Z88,Z88⟩,⟨(R u121 Z1277 121),(R Z6322 u16 16),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2412,(R Z7438 u16 16),Z2412,Z2412⟩,Z3591⟩,⟨⟨Z440,Z5225,Z440,Z440⟩,⟨(R Z1579 u63 63),Z6820,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2674,Z7637,Z2674,Z2674⟩,Z3817⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R Z5395 u90 90),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨Z1773,Z7037,Z1773,Z1773⟩,(R u121 Z2955 121),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z1067,(R Z5619 u107 107),Z1067,Z1067⟩,⟨Z2183,(R Z7195 u16 16),Z2183,Z2183⟩,Z3339,Z4680⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5119 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1375,Z6719,Z1375,Z1375⟩,⟨(R u121 Z2542 121),(R Z7470 u16 16),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨Z515,Z5275,Z515,Z515⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2758,(R Z7741 u28 28),Z2758,Z2758⟩,Z3861⟩,⟨⟨(R u65 Z849 65),(R Z5450 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z7069 u16 16),Z1833,Z1833⟩,(R u57 Z3020 57),Z4238⟩,⟨⟨Z1107,(R Z5685 u100 100),Z1107,Z1107⟩,⟨Z2242,(R Z7251 u28 28),Z2242,Z2242⟩,Z3388,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4862 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),(R Z5812 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7314,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3498⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1472 u30 30),Z6755,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2611 u118 118),(R Z7524 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3715⟩,⟨⟨Z625,(R Z5335 u90 90),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6911,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2855 120),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z941 u20 20),(R Z5524 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1990 7),Z7101,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3118 u128 128),Z4364⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5071 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6134,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2342 u125 125),(R Z7405 u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550⟩,⟨⟨(R u1 Z392 1),(R (R Z5199 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),Z6794,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2651,(R Z7590 u28 28),Z2651,Z2651⟩,Z3775⟩,⟨⟨(R u7 Z723 7),(R (R Z5373 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u38 38),Z6976,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2941 57),(R Z4036 u76 76)⟩,⟨⟨Z1044,Z5579,Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z7154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5096 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1296,(R Z6410 u28 28),Z1296,Z1296⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R Z7447 u16 16) u28 28),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,Z3596⟩,⟨⟨(R u14 Z453 14),Z5241,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u127 Z1586 127),Z6830,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u120 Z2697 120),Z7654,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3825⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z5408 u90 90),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1788,(R Z7043 u28 28),Z1788,Z1788⟩,(R u121 Z2962 121),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1075,Z5639,Z1075,Z1075⟩,⟨Z2188,(R Z7200 u16 16),Z2188,Z2188⟩,Z3353,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5125 u20 20) u84 84),Z194,Z194⟩,⟨Z1389,Z6725,Z1389,Z1389⟩,⟨(R u121 Z2550 121),(R Z7476 u16 16),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5299,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1634,Z6888,Z1634,Z1634⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7751 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3866⟩,⟨⟨(R u65 Z856 65),Z5468,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u38 38),(R Z7073 u16 16),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3033 57),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z1116,(R Z5700 u100 100),Z1116,Z1116⟩,⟨Z2246,Z7265,Z2246,Z2246⟩,Z3425,(R (R Z4784 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4795 u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1127 u118 118),(R Z5759 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2251,Z7281,Z2251,Z2251⟩,Z3434⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1427,Z6737,Z1427,Z1427⟩,⟨Z2576,(R Z7491 u28 28),Z2576,Z2576⟩,Z3649⟩,⟨⟨Z550,(R Z5314 u90 90),Z550,Z550⟩,⟨Z1643,Z6893,Z1643,Z1643⟩,⟨(R u62 Z2781 62),(R Z7765 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨(R Z887 u20 20),Z5482,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1905 102),(R Z7079 u16 16),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4874 u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),Z5864,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7347,Z2295,Z2295⟩,Z3506⟩,⟨⟨(R u71 Z324 71),(R (R Z5168 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1481,Z6770,Z1481,Z1481⟩,⟨Z2623,Z7540,Z2623,Z2623⟩,Z3735⟩,⟨⟨(R Z647 u78 78),(R Z5346 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),(R Z6938 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 Z2866 127),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z964 u84 84),Z5545,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z7112,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3131 57) 62),Z4416⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6162,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u126 Z2380 126),(R Z7417 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3569⟩,⟨⟨(R u65 Z422 65),(R Z5206 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,(R Z6808 u28 28),Z1558,Z1558⟩,⟨Z2662,(R Z7596 u28 28),Z2662,Z2662⟩,Z3784⟩,⟨⟨(R u71 Z740 71),(R Z5380 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1755 102),Z6988,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u57 Z2946 57),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z5608 u107 107),Z1051,Z1051⟩,⟨(R Z2159 u46 46),Z7182,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3318,(R Z4592 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5105 u20 20) u84 84),Z141,Z141⟩,⟨Z1341,Z6638,Z1341,Z1341⟩,⟨Z2507,(R Z7459 u16 16),Z2507,Z2507⟩,Z3611⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5254 u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u127 Z1592 127),(R Z6844 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2729,(R Z7691 u28 28),Z2729,Z2729⟩,Z3839⟩,⟨⟨(R u1 Z823 1),Z5423,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7049,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4190 u90 90)⟩,⟨⟨Z1083,(R Z5670 u100 100),Z1083,Z1083⟩,⟨Z2204,(R Z7217 u28 28),Z2204,Z2204⟩,Z3375,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4826 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),Z5777,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2255 48),(R Z7295 u16 16),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3445⟩,⟨⟨Z247,(R (R Z5149 u20 20) u84 84),Z247,Z247⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6742,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2585,Z7506,Z2585,Z2585⟩,Z3668⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5321 u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1654 u128 128),Z6898,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2838,Z7776,Z2838,Z2838⟩,Z3881⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5497,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7084,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R Z3092 u64 64),(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5057 u20 20) u84 84) u90 90),Z35,Z35⟩,⟨(R u71 Z1174 71),Z6001,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2318 u46 46),Z7368,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3522⟩,⟨⟨(R u71 Z330 71),(R (R Z5183 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1490,(R Z6785 u16 16),Z1490,Z1490⟩,⟨Z2635,Z7566,Z2635,Z2635⟩,Z3756⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R Z5353 u90 90) u100 100),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z6949 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z969,(R Z5554 u107 107),Z969,Z969⟩,⟨(R u57 Z2095 57),Z7139,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3206 126),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),Z6245,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2402 48),(R Z7428 u16 16),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3575⟩,⟨⟨(R u65 Z430 65),Z5218,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1574,Z6817,Z1574,Z1574⟩,⟨Z2666,Z7621,Z2666,Z2666⟩,Z3805⟩,⟨⟨(R u71 Z748 71),(R (R Z5388 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z7003,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2951 121),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z1058,Z5613,Z1058,Z1058⟩,⟨Z2173,(R Z7191 u16 16),Z2173,Z2173⟩,Z3326,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1370,(R Z6716 u16 16),Z1370,Z1370⟩,⟨(R u121 Z2535 121),(R Z7465 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩,⟨⟨Z497,Z5271,Z497,Z497⟩,⟨(R u127 Z1598 127),Z6850,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2744,(R Z7735 u28 28),Z2744,Z2744⟩,Z3858⟩,⟨⟨(R u65 Z843 65),(R Z5444 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z7060,Z1822,Z1822⟩,(R u126 (R u121 Z2996 121) 126),Z4216⟩,⟨⟨(R Z1101 u30 30),(R (R Z5678 u100 100) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2210,Z7232,Z2210,Z2210⟩,Z3384,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4845 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z5802 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2259 48),(R Z7301 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3458⟩,⟨⟨(R u102 Z292 102),(R (R Z5155 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1461,(R Z6749 u16 16),Z1461,Z1461⟩,⟨Z2602,Z7518,Z2602,Z2602⟩,Z3710⟩,⟨⟨(R u14 Z605 14),(R (R Z5328 u90 90) u100 100),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1658 u128 128),Z6903,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2851 u63 63),Z7828,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5515,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7096,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3105,Z4348⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R Z6110 u16 16),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2332,Z7386,Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R Z5194 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1498 u125 125),(R Z6790 u16 16),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2646,Z7582,Z2646,Z2646⟩,Z3762⟩,⟨⟨(R u7 Z719 7),(R (R Z5358 u90 90) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z6961 u28 28),Z1712,Z1712⟩,(R u57 Z2938 57),(R Z4026 u76 76)⟩,⟨⟨Z1032,Z5562,Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z7148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 Z3255 127),(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5092 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6326 u16 16),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2427 u63 63),(R (R Z7444 u16 16) u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3593⟩,⟨⟨Z443,Z5227,Z443,Z443⟩,⟨Z1582,Z6822,Z1582,Z1582⟩,⟨Z2680,Z7639,Z2680,Z2680⟩,Z3818⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R Z5403 u90 90),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1777,(R Z7038 u16 16),Z1777,Z1777⟩,(R u121 Z2956 121),(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨Z1070,(R Z5621 u107 107),Z1070,Z1070⟩,⟨Z2185,(R Z7196 u16 16),Z2185,Z2185⟩,Z3341,Z4696⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5121 u20 20) u84 84),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1376,Z6720,Z1376,Z1376⟩,⟨(R u121 Z2544 121),(R Z7471 u16 16),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨Z519,(R Z5279 u107 107),Z519,Z519⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6885,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z7747 u28 28),Z2761,Z2761⟩,Z3862⟩,⟨⟨(R u65 Z851 65),(R Z5452 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R Z7070 u16 16),Z1834,Z1834⟩,(R u57 Z3021 57),Z4248⟩,⟨⟨Z1110,(R Z5694 u100 100),Z1110,Z1110⟩,⟨(R u48 Z2243 48),(R Z7253 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3390,(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4863 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),Z5828,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z7322 u28 28),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3500⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1474,Z6757,Z1474,Z1474⟩,⟨(R Z2612 u118 118),(R Z7525 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3716⟩,⟨⟨Z637,(R Z5336 u90 90),Z637,Z637⟩,⟨(R u1 Z1672 1),Z6913,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 (R u120 Z2856 120) 127),(R Z3990 u76 76)⟩,⟨⟨(R Z942 u20 20),(R Z5526 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),Z7103,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3119 u128 128),(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,Z6138,Z1210,Z1210⟩,⟨(R Z2344 u125 125),(R Z7407 u16 16),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3563⟩,⟨⟨(R u1 Z398 1),(R Z5200 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),Z6795,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2656,(R Z7591 u28 28),Z2656,Z2656⟩,Z3776⟩,⟨⟨(R u7 Z725 7),(R Z5374 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1738 u38 38),Z6978,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u57 Z2942 57),(R Z4042 u76 76)⟩,⟨⟨Z1046,Z5582,Z1046,Z1046⟩,⟨(R Z2131 u107 107),Z7156,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5097 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6411 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R Z7449 u16 16) u28 28),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,Z3606⟩,⟨⟨Z454,(R Z5248 u100 100),Z454,Z454⟩,⟨(R u127 Z1588 127),Z6833,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u120 Z2703 120),Z7667,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3830⟩,⟨⟨Z811,(R Z5410 u90 90),Z811,Z811⟩,⟨Z1790,Z7044,Z1790,Z1790⟩,(R u121 Z2963 121),(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z1076,Z5643,Z1076,Z1076⟩,⟨Z2194,Z7203,Z2194,Z2194⟩,Z3357,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1390,Z6731,Z1390,Z1390⟩,⟨(R u121 Z2551 121),(R Z7477 u16 16),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5301,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1635,Z6889,Z1635,Z1635⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7752 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3868⟩,⟨⟨Z859,Z5469,Z859,Z859⟩,⟨(R Z1894 u38 38),(R Z7074 u16 16),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3034 57),(R Z4276 u90 90)⟩,⟨⟨Z1119,(R Z5703 u100 100),Z1119,Z1119⟩,⟨(R u48 Z2247 48),Z7266,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3427,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22263 ok22263)
