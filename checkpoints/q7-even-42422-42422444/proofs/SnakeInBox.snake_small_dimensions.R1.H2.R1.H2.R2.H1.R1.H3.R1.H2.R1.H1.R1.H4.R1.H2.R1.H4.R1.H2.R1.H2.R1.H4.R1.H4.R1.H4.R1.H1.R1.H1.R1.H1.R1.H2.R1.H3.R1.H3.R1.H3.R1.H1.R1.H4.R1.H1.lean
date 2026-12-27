import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 909820590197129258) (lf 90117)) (node (lf 1026915284114751620) (lf 1035911484024356888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 954865382698156090) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 1130511271360757822) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 102266124582952) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 9371927886321861476428) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1008906381418037302) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 136347495776296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830006422) (lf 1130494775062216712) (lf 135254830006422) (lf 135254830006422)) (node (lf 2007261) (lf 828755799320117260) (lf 2007261) (lf 2007261))) (node (node (lf 120409073868947) (lf 1008922873824018516) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1144040760733057126) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 137999044706330) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 7453340372176197894166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3342687) (lf 108864000032838) (lf 1204359)) (node (lf 22542605918217) (lf 8264961083723387158552) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 9371981919621785370682) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930565173323) (lf 138001997496390) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 9887797105876965343236) (lf 83572212711448) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369121227842846736) (lf 1026920777309929512) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16040845519) (lf 9150566961834990714964) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 101164197281800) (lf 1859795) (lf 1859795))) (node (node (lf 5704458261) (lf 981886982677020730) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559963) (lf 954865387127341114) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909905947) (lf 1103463281961631756) (lf 52232909905947) (lf 52232909905947)) (node (lf 1148555360443678910) (lf 7453376395475658784780) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 8412616117599299239990) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401323098192) (lf 1130496976098770982) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244337) (lf 7453340374375221149722) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 891820485338775620) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 900803495471939608) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941709) (lf 16442523736) (lf 1941709) (lf 1941709))) (node (node (lf 81605370723245044590002182) (lf 100067101990966) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 1035937872303685672) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 8412724223781565628506) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 74773770665992) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856606773254) (lf 954873077803057159) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148527) (lf 954875282731991116) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1130496974890811412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 792714904183635988) (lf 3383707) (lf 3383707))) (node (node (lf 1843359) (lf 1117015862219309152) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 8412697182392592056374) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930162274341) (lf 1130500274902138922) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522875) (lf 7453340379872779288612) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3424633) (lf 122052770775128) (lf 319495)) (node (lf 130303739076749) (lf 8265123213309972791320) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9371972920119112007752) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 828744803935240200) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 125355869429860) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1035947767908483112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 9371972933313251541088) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712106168) (lf 7453151215494289850380) (lf 16712106168) (lf 16712106168))) (node (node (lf 101715094462613) (lf 954875280517398604) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325151) (lf 1026940573351444570) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 1130512368188047382) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 909808493958610964) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 136347495776267) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012419) (lf 9372062982216054931510) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 138000521101360) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 909828290939273254) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 101166881767472) (lf 155659)) (node (lf 88858040197222780681601030) (lf 837764098891923480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 8486484160886587736122) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 138001460625470) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 900803498022609030) (lf 126452897726475) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 119858310889512) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 828755799051681800) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 100064618692662) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 900819992575541302) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 138001058430984) (lf 53332287332377) (lf 53332287332377)) (node (lf 1810621) (lf 828759097855049740) (lf 1810621) (lf 1810621))) (node (node (lf 981886983751221386) (lf 1026937272601968724) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5570617411) (lf 7379535399074901999670) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 134702523777060) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 7453223280784909303834) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3375461) (lf 12348751952) (lf 1335435)) (node (lf 57727112241161) (lf 8043618169236979400728) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490503876) (lf 8043699260418551283784) (lf 13490503876) (lf 13490503876)) (node (lf 61030076604459) (lf 1130534361642156102) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 102258474024971) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 900822184887795752) (lf 1450159) (lf 1450159)) (node (lf 101553310987325458780586000) (lf 1008922871877861460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 855758701897170952) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 1026922978950807610) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276699) (lf 102266124976186) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 1130493675819008012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 828744804740546580) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 119856096428122) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 9371846809433940754486) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 138001058676774) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 6494001601647080685604) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3539307) (lf 107759119564868) (lf 10000343173)) (node (lf 783720904639398026) (lf 8043699234030272217112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113813212455107) (lf 8486484168583169130568) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 1130534363252768862) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 109962706608200) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 954875276826345512) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 9371954915616207143002) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 1071931485487562760) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282175639) (lf 981894678989979720) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705567) (lf 1035940076024807500) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321755) (lf 1130514567077117972) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 101165002588180) (lf 3260681) (lf 3260681))) (node (node (lf 1843345) (lf 1035953265466703883) (lf 1843345) (lf 1843345)) (node (lf 125908377247941) (lf 9371927874227233570870) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134568224772871192612) (lf 1130512369530224682) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309887) (lf 999889283538681892) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 8412724187497681911832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 1117002666804592712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1949932) (lf 7305604282303086018568) (lf 1949932) (lf 1949932))) (node (node (lf 3288473609) (lf 11543592971) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957911) (lf 1026943867054456872) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1144037459111002208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 666609717644263436) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 1026932874287022156) (lf 10268876937) (lf 10268876937)) (node (lf 140200551833775) (lf 1144034163663290458) (lf 140200551833775) (lf 140200551833775)) (node (lf 1008927827197329612) (lf 134700241584150) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277079) (lf 6051225692985136201750) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 1144050653854679160) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 8265042167208377647162) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798886) (lf 1130534360165761072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 101166210678822) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 96764003287088) (lf 548883)) (node (lf 127005875298467) (lf 981879286968041496) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 8412724206189379584058) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 138001460822078) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 352267) (lf 900803497418096664) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 11543593000) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 1035940071595622476) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 7305703361494888349704) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 900822189115768890) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475160) (lf 1008906383632629814) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769417) (lf 1130512367248523272) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 891813890684928012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279072873453092876) (lf 116555346771979) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 1130514568150859812) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 7453250302382673575962) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 130854232637544) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 837753100688637976) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490503816) (lf 918844282260521032) (lf 13490503816) (lf 13490503816)) (node (lf 109412288176133265261412394) (lf 138002266128458) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828891648401546) (lf 116557561364520) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450129) (lf 1035930175722176552) (lf 1450129) (lf 1450129)) (node (lf 12396644407632368042000) (lf 1026937270387376212) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 882780300735184904) (lf 8523817079) (lf 8523817079))) (node (node (lf 954846693886673028) (lf 102263910383674) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150620029082) (lf 954873083708735560) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1130512367516958732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 738671708655091732) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 1144034161448697946) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 918834386655871030) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 747687705076613156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 108858631127110) (lf 11074117765)) (node (lf 97318390292645) (lf 9150503878454858579992) (lf 97318390292645) (lf 97318390292645)) (node (lf 927853687049044106) (lf 8412724213885960978504) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324271) (lf 7305541231908302716936) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695883) (lf 116559775956999) (lf 1695883) (lf 1695883)) (node (lf 20669939748) (lf 1117004865827602472) (lf 20669939748) (lf 20669939748)) (node (lf 1744981) (lf 1035947768177016922) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1026930675263766600) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 981901278542774356) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 1130488178931875862) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 855765298966937620) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 9150593966940080570422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 138000118513706) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 7453250308979743342630) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 9371954879332323426328) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 1933488) (lf 6493992579054663139336) (lf 1933488) (lf 1933488))) (node (node (lf 1187981) (lf 139649520590974) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 1144037459110920232) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161600663) (lf 1117018059967381604) (lf 14161600663) (lf 14161600663)) (node (lf 2056379) (lf 828747003226963980) (lf 2056379) (lf 2056379))) (node (node (lf 828746454143238280) (lf 1035940073810214988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819308721) (lf 1117015864433901664) (lf 12819308721) (lf 12819308721)) (node (lf 12913153249393756454942) (lf 1130494776270176282) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 7453223278585886048278) (lf 3195163) (lf 3195163))) (node (node (lf 6778331173) (lf 819738698689347608) (lf 6778331173) (lf 6778331173)) (node (lf 127007486189767) (lf 9150485882748046737466) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 138002266783818) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 909818390100131878) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 909834889216999492) (lf 1138821)) (node (lf 1035927981061849222) (lf 94568201404440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 9371954898024021098554) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 138001863344196) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1400971) (lf 1008889888743620632) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 900819985864507432) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 9372062994310682837068) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 954865381221548043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 1116992774689718326) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210304249880) (lf 137997836812296) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310388959) (lf 101164465848332) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 156136825323532) (lf 1144030862645379156) (lf 156136825323532) (lf 156136825323532)) (node (lf 14161633475) (lf 9371783759039157452854) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1130525563267301412) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 909828290133966874) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 104460584615998) (lf 2483101701)) (node (lf 58827831861283) (lf 7822320290746845429784) (lf 58827831861283) (lf 58827831861283)) (node (lf 50032947060803) (lf 8265096218100487585864) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 16442523728) (lf 7315742821) (lf 7315742821))) (node (node (lf 647185) (lf 9060565032) (lf 647185) (lf 647185)) (node (lf 417827) (lf 954873077803057192) (lf 417827) (lf 417827)) (node (lf 5704933395) (lf 9371981933915436531796) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 891787499989942280) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 918844280247222279) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548475) (lf 1035937877001551944) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 1130534357749841932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 7453250299084138692628) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 1035951068926492768) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 8486457137089800208438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 1130525563401519142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 792723700276658212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 111057654382666) (lf 13221798021)) (node (lf 97318390243469) (lf 8486457120597125791768) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 7305577260705321746440) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433759) (lf 123156846141536) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 116555346772008) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731860) (lf 1144034160576118874) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 206716307161176) (lf 828743704692031500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 1117002667811340360) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 116559776137300) (lf 12819292335) (lf 12819292335)) (node (lf 761941) (lf 1130500273559961622) (lf 761941) (lf 761941)) (node (lf 3211535) (lf 882786897804951572) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9371972910223507357750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 1130507971886301232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 792724800862027814) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1035911484293300248) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 9150539935839179931724) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 738665112659066888) (lf 974899) (lf 974899))) (node (node (lf 1450129) (lf 918834388870463542) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 1144039658134208552) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830104774) (lf 134700107522068) (lf 135254830104774) (lf 135254830104774)) (node (lf 2056429) (lf 738667310071709708) (lf 2056429) (lf 2056429))) (node (node (lf 6107127827) (lf 1117004867103031372) (lf 6107127827) (lf 6107127827)) (node (lf 1548473) (lf 1117018063457157220) (lf 1548473) (lf 1548473)) (node (lf 15101321435) (lf 1130507970409906202) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 7453277321781414592534) (lf 3375389) (lf 3375389))) (node (node (lf 94569074278532) (lf 954846689523728408) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 9150503897146556252218) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 138003608961118) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424597) (lf 101166479114282) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 93465468403754) (lf 155653)) (node (lf 125355869642884) (lf 83569997578264) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 9150539925943575281722) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 1130512370872401982) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 109962706092072) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 747672310840082440) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 1026920779659116598) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 139646433312808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 1130496974085505032) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007229) (lf 7453250294686092181516) (lf 2007229) (lf 2007229))) (node (node (lf 837756402512576650) (lf 1008922874092453972) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 136350985551978) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 1130525562596212762) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 82470352125974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3440993) (lf 1071965575314260038) (lf 1335431)) (node (lf 57727112241189) (lf 8412535036313332006936) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1144016568390074426) (lf 57729796874249) (lf 57729796874249)) (node (lf 59930565173291) (lf 138001997561926) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 95117487743109) (lf 11543052299) (lf 95117487743109) (lf 95117487743109)) (node (lf 167129056083984) (lf 1035927976698888232) (lf 167129056083984) (lf 167129056083984)) (node (lf 1071978770998051014) (lf 9371927890719907987540) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859763) (lf 101164197412872) (lf 1859763) (lf 1859763))) (node (node (lf 172037) (lf 1008908580172857402) (lf 172037) (lf 172037)) (node (lf 103916399648923) (lf 981886984891613242) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 1130484879725854732) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148555360443547838) (lf 891789699013197836) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4228112407) (lf 1035947767908483083) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 8486403093894271664182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321437) (lf 1130500274633703462) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 855768597501820954) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 107758045757508) (lf 4630683653)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 9371900862525073948744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941677) (lf 8255242328) (lf 1941677) (lf 1941677))) (node (node (lf 1187979) (lf 102266124582923) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 109958276907048) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 8486511200076538052698) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 1071931485487497224) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615582834835) (lf 954873081225707592) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576148511) (lf 981896880496263244) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 134702523645972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 792714905257377812) (lf 3178761) (lf 3178761))) (node (node (lf 1253521) (lf 1144037459715145824) (lf 1253521) (lf 1253521)) (node (lf 125908377215173) (lf 8486484158687564480566) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568226422340206660) (lf 138001058709546) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211583) (lf 855774095059959844) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 8412697165899917639704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 1035937872572366920) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452495) (lf 7305586267904576503816) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1140957193) (lf 126455380754439) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 119853881704488) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098999269653364932) (lf 1035951066711900256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056315) (lf 666609716033650700) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 981896878281670732) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309471) (lf 1035947772606201946) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 909808495569223700) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 136348770959466) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 7527172404258653405242) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 138000521166896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 101166210482214) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 7453340386469849055280) (lf 286731)) (node (lf 88859811084653856798556166) (lf 900814493675225112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 981886980462428218) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498665) (lf 138001460691006) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1138699) (lf 83572212170776) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 123156845821992) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 8486529206778466173004) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 7305676339897124077576) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 100064887128118) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 918834391085056054) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 1126034063100707004) (lf 7453277316283856453644) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 8043618172539877081226) (lf 1035944471588290644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 7527109351664846848054) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 138001058660388) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3391845) (lf 12348883024) (lf 1335443)) (node (lf 26940786647049) (lf 8264979098121896673304) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514207752328) (lf 8265060189303468556360) (lf 110514207752328) (lf 110514207752328)) (node (lf 58830516477995) (lf 138002265931850) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774698310208405636) (lf 102263909990440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 954865381221548072) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 9150593983432754987092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 83572884127876) (lf 1035930175722176523) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 1116994973712973882) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 1130494775330652172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 675621314945531924) (lf 3195139) (lf 3195139))) (node (node (lf 1302679) (lf 1117012562409111563) (lf 1302679) (lf 1302679)) (node (lf 55530505150469) (lf 7822338321638029361206) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181475939) (lf 1130507971215212582) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3260783) (lf 1071964470836396100) (lf 11074084997)) (node (lf 837765199746654346) (lf 8265060162915189489688) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416455883) (lf 981894677043822664) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 134706147213416) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 109962706640968) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1008918473160097832) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1026940568922259546) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 999873891047030792) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 981894679258415176) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672815) (lf 112161729626188) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869909) (lf 137998642053140) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 101165002719252) (lf 3293449) (lf 3293449))) (node (node (lf 123155906756752) (lf 125351439925259) (lf 123155906756752) (lf 123155906756752)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134568226422339960868) (lf 1103492970789290026) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3350935) (lf 90166933520420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 8486511163792654336024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 1144024264971468872) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973843120) (lf 7453178234893030866952) (lf 15973843120) (lf 15973843120))) (node (node (lf 5435957257) (lf 11543863402) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 1035951066443415592) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 9372063005305799114848) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007675) (lf 8781316788803793485836) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1026932871938015243) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833759) (lf 1026943871886327904) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 137998776467478) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 828747003898052630) (lf 3293463) (lf 3293463))) (node (node (lf 2751766563) (lf 1144050653250650123) (lf 2751766563) (lf 2751766563)) (node (lf 12027736546106338197510) (lf 8412616119798322495546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118569510) (lf 138001461477438) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3539277) (lf 1071957877524906022) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 909831590682116158) (lf 548899)) (node (lf 127005875364007) (lf 1008900884732313624) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 8486511182484352008250) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 1130534361105285182) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 900803497686532120) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 136350985551912) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 7453277314084833198088) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 900822189384204346) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1026920782142144566) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 1103492968507588616) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529118) (lf 909828289194442764) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 156136825372692) (lf 1117009264881107028) (lf 156136825372692) (lf 156136825372692)) (node (lf 13624729795) (lf 8412553067204515938358) (lf 13624729795) (lf 13624729795)) (node (lf 17114587343) (lf 134701180911652) (lf 17114587343) (lf 17114587343)) (node (lf 3522857) (lf 7453277323980437848090) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1089541) (lf 3539301) (lf 882809986475393086) (lf 1089541)) (node (lf 10920940892388331929636) (lf 9150422813661565763608) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13490487432) (lf 9150503904843137646664) (lf 13490487432) (lf 13490487432)) (node (lf 109412288167125515646877738) (lf 1130534361910591562) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918828891447050372) (lf 123154362794024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 102261695397928) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 1116994971229945914) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150619963546) (lf 981894681473007688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 137998105182220) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 828753600833699860) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 9150503894947532996662) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7453250307880231714852) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 108858631192646) (lf 13221601413)) (node (lf 97318390292621) (lf 8043735262827291246616) (lf 97318390292621) (lf 97318390292621)) (node (lf 981897982156300426) (lf 8486511190180933402696) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503516619794991923246) (lf 7453115184498247565320) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 116559776374868) (lf 1302663) (lf 1302663)) (node (lf 20669939732) (lf 1008922871206674472) (lf 20669939732) (lf 20669939732)) (node (lf 48933972254741) (lf 9150621008329054142554) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440295513) (lf 6124985642184786214924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 1008922876307046484) (lf 12819325103) (lf 12819325103)) (node (lf 6510321741) (lf 1130493676490096662) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 855765300040679444) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1144039658738401380) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 9371954895824997842998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260036) (lf 1130525563669954602) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719399) (lf 8486529178191163850776) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 8412670172889455689804) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 828752500516749320) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 1035953265466703912) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716423) (lf 1144039658134257764) (lf 16577716423) (lf 16577716423)) (node (lf 1007725) (lf 7453178237092054122508) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 112159515033676) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1144037462198173792) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 1130496975293464602) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 10773348921001831055364) (lf 837753097467265048) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503794375) (lf 8043699252721969889338) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941383) (lf 16845832272) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 91266445148198) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 107764488208452) (lf 1204357)) (node (lf 1035927981531652230) (lf 1116987275789402136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 1026922976736215098) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 1130525565414785092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1663115) (lf 1035911484024225803) (lf 1663115) (lf 1663115)) (node (lf 1369121227842846736) (lf 918834384642424872) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16040714443) (lf 8265123246295321624660) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 891813890416492552) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 954865384912748602) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 1144014372453990454) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691900403601361141784) (lf 1130525561388253192) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140204310257855) (lf 7453340366678639755276) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302559) (lf 1144030862913814612) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 7822320307239519846454) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 134701181108260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 101165405241370) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3539303) (lf 104460584681534) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 8265042148516679974936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742797) (lf 16845176912) (lf 7315742797) (lf 7315742797))) (node (node (lf 385055) (lf 9329000488) (lf 385055) (lf 385055)) (node (lf 417811) (lf 981894675969933352) (lf 417811) (lf 417811)) (node (lf 6107586627) (lf 1117009263874359380) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256524826167014998022) (lf 918844284206678088) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 109962706370632) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 1130485979774369812) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 765693306419363860) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 123154362876000) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 954863183674900534) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 134701315325990) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 792723701350400036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 111057654448202) (lf 7231862348606289805445)) (node (lf 130304007577765) (lf 954846691000483864) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 123156846174304) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 1117009263874179112) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544200348022960848916) (lf 8486529217773582450784) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307046488) (lf 7010429357724455305228) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1261056275853246472) (lf 1117002668079775816) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819292319) (lf 1117009267364134996) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 138001058545686) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 7453376399873705295892) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 9371981917422762115126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820014244) (lf 1130512369932877872) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 855785095410728998) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243499) (lf 1116976278525526040) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464460) (lf 8265123241897275113548) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007715) (lf 6494001586253917896712) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 954863185889493046) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 126450951569448) (lf 135801968320663) (lf 135801968320663)) (node (lf 122059885166742) (lf 1130485978969063432) (lf 122059885166742) (lf 122059885166742)) (node (lf 2056413) (lf 828753600296828940) (lf 2056413) (lf 2056413))) (node (node (lf 6107389979) (lf 1144026464867303500) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 1144039661221429348) (lf 1548465) (lf 1548465)) (node (lf 123710025195727) (lf 1130511268944838682) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 909828289865531414) (lf 3391773) (lf 3391773))) (node (node (lf 125355869642914) (lf 981868287690604568) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 8043735281518988918842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 16443179112) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473749) (lf 7453340383171314171946) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 909828291610361904) (lf 286725)) (node (lf 1368103) (lf 1116976278524985368) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8265123232001670463546) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1103492972131467326) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 112161729380392) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 747672311913824264) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 1026920777309929483) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 1144050653250650152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1130500272620437512) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 765688907835981836) (lf 1941725) (lf 1941725))) (node (node (lf 981871590588432522) (lf 1026937272333533268) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 139649520484458) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862863) (lf 137999044902938) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 999881587628425238) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3490145) (lf 111063023091786) (lf 1597575)) (node (lf 26940786663433) (lf 7527109335172172431384) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 9372062984415078187066) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930564976683) (lf 1130525565549002822) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112709673787525) (lf 11543863336) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 100062672109608) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 8412724220483030745172) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7305766411889671651336) (lf 1728691) (lf 1728691))) (node (node (lf 696341) (lf 1008908580441292858) (lf 696341) (lf 696341)) (node (lf 103916399583387) (lf 1008908582655885370) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 1130485979237498892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555359906676926) (lf 909804097522712588) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375596055) (lf 1035947770391609434) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 900819988146356278) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313244) (lf 134702523793446) (lf 15101313244) (lf 15101313244)) (node (lf 3375413) (lf 891797395594592282) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 107759119499332) (lf 4630814725)) (node (lf 102815948431523) (lf 9371846792941266337816) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 8265123239698251857992) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 138004682096728) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 102266125246522) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1117002666804314152) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1008926170412744794) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 999873890375893000) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 954873077803057163) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 1008918478260535372) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 1130512368053829652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 855785094202769428) (lf 3211529) (lf 3211529))) (node (node (lf 15100747921) (lf 1144037459110920203) (lf 15100747921) (lf 15100747921)) (node (lf 117111478853765) (lf 981884781439172662) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134568226422340206628) (lf 1130507971483648042) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3244351) (lf 882795693897973796) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 9150566928849641881624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9150620998433449492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712428351662) (lf 7453160220494521352200) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 126455380754443) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1117012562409111592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364884) (lf 9371981940512506298464) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040507) (lf 666609716570521612) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1008918475777507404) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866551) (lf 119858311020634) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 137998776270870) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 81370840432660) (lf 3211543) (lf 3211543))) (node (node (lf 15235113123) (lf 139647037456490) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 7822320309438543102010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 1130525564072607792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 101166210547750) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 891809490222497840) (lf 548875)) (node (lf 88859811120685952419553286) (lf 918828892184739864) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745223) (lf 9150566947541339553850) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 1130525565012131902) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 106507) (lf 94568201674776) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 125355869110312) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 7453250292487068925960) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1116992772206690358) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 954863188104085558) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 1130511267736879112) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089087) (lf 855785093665898508) (lf 2089087) (lf 2089087))) (node (node (lf 1812111373) (lf 1035944469373550603) (lf 1812111373) (lf 1812111373)) (node (lf 13624713411) (lf 7822257256844736544822) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 1130507971080994852) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 7453232287984164061210) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3424613) (lf 12348883032) (lf 1597587)) (node (lf 57727649128485) (lf 8412553050711841521688) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514207752328) (lf 8412634141893413404744) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261609034) (lf 138002265997386) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918813498284261508) (lf 109960223064104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450157) (lf 1008908577555300392) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502292496) (lf 9371954912317672259668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 882780299124572168) (lf 2007253) (lf 2007253))) (node (node (lf 954846693886673028) (lf 1035930178205564986) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 1144016571477246010) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 1130496974353940492) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907))) (node (node (lf 1564831) (lf 1117012563684425818) (lf 1564831) (lf 1564831)) (node (lf 97926090784102505085681668) (lf 8043699250522946633782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1130511269750145062) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 7453232293481722200100) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 909835983359918150) (lf 13221568645)) (node (lf 837764100167843978) (lf 8412634115505134338072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 5460866824533992112136) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 112161729380363) (lf 1302667) (lf 1302667)) (node (lf 837769598262853778) (lf 1026932871938015272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 5534689831825006821388) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 1008916276754251848) (lf 12282224791) (lf 12282224791)) (node (lf 11732412989545260630046) (lf 1117004869317623884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869901) (lf 134700107366420) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 7305766418486741418004) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 1117018060974129252) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 8486511180285328752694) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681061) (lf 1130514568553513002) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 1071946878650351652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1008889886529028120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9372062992111659581512) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843120) (lf 693629116385280008) (lf 15973843120) (lf 15973843120))) (node (node (lf 5436219409) (lf 136350985551883) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 123152416636968) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 9150621013826612281444) (lf 14967005383) (lf 14967005383)) (node (lf 2089211) (lf 7453160222693544607756) (lf 2089211) (lf 2089211))) (node (node (lf 101715094446217) (lf 1035940073541779532) (lf 101715094446217) (lf 101715094446217)) (node (lf 9371806279240076607646) (lf 1035951071141085280) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825498701915) (lf 1130534358420930582) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 7453178242589612261398) (lf 3326231) (lf 3326231))) (node (node (lf 6778298403) (lf 1144050654123114616) (lf 6778298403) (lf 6778298403)) (node (lf 13490512067) (lf 8486403096093294919738) (lf 13490512067) (lf 13490512067)) (node (lf 131407143526599) (lf 134703329247300) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 7453340380972290916390) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 104465953521726) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1026915283241828376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 1008908578226700346) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 1130512371275055172) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 918817896196046872) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 139649520484392) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1117004865827848268) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 792708307113869320) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 918836587893719098) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1035927981396901942) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1130514566271811592) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 101164465651724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 156136825372684) (lf 1117009263874179083) (lf 156136825372684) (lf 156136825372684)) (node (lf 14161600707) (lf 837769593363054646) (lf 14161600707) (lf 14161600707)) (node (lf 17114587295) (lf 137999715794980) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 855785094605422618) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3359079) (lf 891817186803892286) (lf 872488965)) (node (lf 10920940892388331929608) (lf 9371783742546483036184) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1663051) (lf 9371864833728054919240) (lf 1663051) (lf 1663051)) (node (lf 109412288176132714901618730) (lf 16845045840) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 253969) (lf 123154631229480) (lf 253969) (lf 253969)) (node (lf 450611) (lf 1116994970222805032) (lf 450611) (lf 450611)) (node (lf 6107603027) (lf 9371972926716181774420) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 891787498379329544) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558434312324) (lf 1116994970222805003) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224218816401005428890) (lf 1008916279237279816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 1130525561656688652) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7010510426915794632724) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 8265096208204882935862) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 137999850012710) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 999907975907491910) (lf 11074183301)) (node (lf 95119232770189) (lf 8265096191712208519192) (lf 95119232770189) (lf 95119232770189)) (node (lf 981896882577490058) (lf 1008916274808094792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503584176538449985582) (lf 630578719991365640) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433735) (lf 116559776407636) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 1026937269984591912) (lf 169328146415636) (lf 169328146415636)) (node (lf 51132995510293) (lf 9371981937213971415130) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264484952) (lf 6272559594774731063308) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48929945346069) (lf 1035937872303685643) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325087) (lf 1026937274816561236) (lf 12819325087) (lf 12819325087)) (node (lf 794717) (lf 1130494776001740822) (lf 794717) (lf 794717)) (node (lf 3326221) (lf 7453367392674450538516) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1144039658134208523) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8486529194683838267446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260004) (lf 138000118644778) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260741) (lf 7453277330577507614758) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 1026904285038542872) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464516) (lf 8486457149184428113996) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974947) (lf 7453223270889304653832) (lf 974947) (lf 974947))) (node (node (lf 1187977) (lf 900819990092513334) (lf 1187977) (lf 1187977)) (node (lf 105015642841239) (lf 125351439925288) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 1144040757645885542) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 6272631652368769122316) (lf 893021) (lf 893021))) (node (node (lf 3959676955) (lf 1117004866834595916) (lf 3959676955) (lf 3959676955)) (node (lf 1564849) (lf 1035953270164340836) (lf 1564849) (lf 1564849)) (node (lf 12913288357932668928030) (lf 1130500273828397082) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 7453232285785140805654) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 900803493189976088) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 8265060181606887161914) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 16443179096) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 7453277332776530870314) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3293535) (lf 107764488405060) (lf 1335429)) (node (lf 8486322024707295297670) (lf 6863008534118911098904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9371972912422530613306) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 1130534361507938372) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155085) (lf 83569997447175) (lf 1155085) (lf 1155085)) (node (lf 1369121227842846736) (lf 954863182198259752) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14966972615) (lf 8412697198885266473044) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 909828288926007304) (lf 2056403) (lf 2056403))) (node (node (lf 172051) (lf 981886982408585274) (lf 172051) (lf 172051)) (node (lf 11585104751532957843482) (lf 900822191598796858) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900407449987383320) (lf 134699302060040) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140203773386943) (lf 855760900383555596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8043681236124437119030) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 137999715991588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 101165405372442) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 891820483728162884) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 8412616101106624823320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 58829979639883) (lf 8486457146985404858440) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 138004682096720) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 136348770959400) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1008916274136809512) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 1144030862041235540) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 909801898499457032) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256632912558071889926) (lf 918844280247222283) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548461) (lf 1117002670294368328) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675210) (lf 1130488178797658132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 765693307493105684) (lf 3514795) (lf 3514795))) (node (node (lf 1302681) (lf 1117015861950873696) (lf 1302681) (lf 1302681)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930430971941) (lf 137999850209318) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440955) (lf 909828290805055524) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3375481) (lf 6980042832) (lf 73735)) (node (lf 103915728511117) (lf 9150539907251877609496) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 1026930673317609544) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 666607517010395144) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 125355869397092) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1144030862041055272) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429617172) (lf 1026943867457142880) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712122612) (lf 7231790286609372577804) (lf 16712122612) (lf 16712122612))) (node (node (lf 10268893333) (lf 1144024265575612488) (lf 10268893333) (lf 10268893333)) (node (lf 17114325175) (lf 1144030865128407124) (lf 17114325175) (lf 17114325175)) (node (lf 15101305051) (lf 1130507970141470742) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 891794095985967124) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 1144040758250029158) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1116992771199942710) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103492971191943216) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 882806693175001126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014209030) (lf 3359103) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468971) (lf 1143997876692402200) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 8412697194487219961932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 828753600028393480) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1117019159478976552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830104726) (lf 1130488177992351752) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056381) (lf 7453232280287582666764) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 981901276059746388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515697) (lf 126455380787302) (lf 1515697) (lf 1515697)) (node (lf 140202833862875) (lf 1130512368456482842) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440925) (lf 101165136805910) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284114751620) (lf 1008889885857480728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 8265096210403906191418) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 16845832296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 891806191687614506) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 101166881570864) (lf 548869)) (node (lf 56628540153895) (lf 1143997876691861528) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852103) (lf 8412697184591615311930) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 1130514569895690302) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900803497552822404) (lf 116557561364487) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 116559775957032) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 1008918473831350348) (lf 6376005711) (lf 6376005711)) (node (lf 13651140118577370775602) (lf 6494019600652427411464) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 837769597792239670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 134702523547656) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941693) (lf 765688908372852748) (lf 1941693) (lf 1941693))) (node (node (lf 981886983952621706) (lf 1026937269984591883) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5033746499) (lf 1144050656337707128) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862815) (lf 1130534358689366042) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 6125057707475405668378) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3514795) (lf 111063023288394) (lf 1204363)) (node (lf 57727649128487) (lf 7822257240352062128152) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 7822338331533634011208) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076801067) (lf 138001997692998) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552868493) (lf 100059182333963) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 1116992771199516712) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 8486511196778003169364) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056518695862450) (lf 7453340364479616499720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235091) (lf 1026922976333217803) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 1026922981165400122) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 1130488178260787212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 76972793987084) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 119853881704459) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 9150485880549023481910) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 101166210834470) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 84669375381530) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 999906875724726340) (lf 9463472261)) (node (lf 102816082649251) (lf 7822338305145354944536) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 8412697192288196706376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 138003608305758) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 109962706092039) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1144024264971190312) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 9150593986731289870426) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 74773770731528) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 954873081494143048) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705583) (lf 1026932876770050124) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 1103492969312894996) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 909828289731313684) (lf 3227913) (lf 3227913))) (node (node (lf 1843353) (lf 1035953267681312868) (lf 1843353) (lf 1843353)) (node (lf 125907571875973) (lf 9150566945342316298294) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134550210374361710628) (lf 1130511270018580522) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277119) (lf 909817291662245924) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 9371927857734559154200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 9371981927318366765128) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960177) (lf 828747002958528520) (lf 16040960177) (lf 16040960177))) (node (node (lf 5435957261) (lf 126455381057638) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 1144034160575987752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 1117015860944126048) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007723) (lf 8191020978444014092300) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462601) (lf 1008918476045942860) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866543) (lf 1117012565899018330) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 1130525562327777302) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 81370840498196) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 139646433312779) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736542807803314182) (lf 8043681238323460374586) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 134701986414640) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391821) (lf 999900283486847014) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 909823888732012592) (lf 286739)) (node (lf 88859811120685952352403462) (lf 954857689203769368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 9371927876426256826426) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 134702925938750) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221195) (lf 837753102903230488) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 126455380754472) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 9371972922318135263308) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 828759097586614280) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 981884785868357686) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 1103490769484300296) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826975096895) (lf 882806691430170636) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 156132396138508) (lf 116557293109332) (lf 156132396138508) (lf 156132396138508)) (node (lf 14161584323) (lf 8043618185729653817398) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 1130512369127571492) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 828755800259641370) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3457381) (lf 122058139566174) (lf 1597603)) (node (lf 57727112224777) (lf 8486340027006813945880) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514207752328) (lf 8486421118188385828936) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261609002) (lf 1130525565817438282) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 116557292929064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 1026922976333217832) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 8486529211176512684116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 882780299661443080) (lf 2023543) (lf 2023543))) (node (node (lf 116558434312338) (lf 102261695397899) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224227824150620029098) (lf 918844286689706056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 1130507969470382092) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 693635713455046676) (lf 3252619) (lf 3252619))) (node (node (lf 1826975) (lf 1144034161180262490) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 8412634131997808754742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1130512369261789222) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 747687704002871332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 108857557385286) (lf 10000375941)) (node (lf 837765199679471754) (lf 8486421091800106762264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 9371927884122838220872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 828739306377019400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 112161729896524) (lf 1433739) (lf 1433739)) (node (lf 3422855189) (lf 1035940071326973992) (lf 3422855189) (lf 3422855189)) (node (lf 14698569875) (lf 9371972930014716657754) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 5682263784414951669772) (lf 2023607) (lf 2023607))) (node (node (lf 6715326495144419672198) (lf 1008916277022687304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96114251522628260181950494) (lf 1144026467081896012) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761947) (lf 137998642249748) (lf 761947) (lf 761947)) (node (lf 3178765) (lf 7453340371076686266388) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1117018059967332363) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1008906379203444790) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 138000118448170) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 828755801064947750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 8043735291414593568844) (lf 121509793849485) (lf 121509793849485)) (node (lf 1949872) (lf 6125057697579801018376) (lf 1949872) (lf 1949872))) (node (node (lf 9731940489) (lf 136350985707640) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 1117015860944044072) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 9371981942711529554020) (lf 14967005335) (lf 14967005335)) (node (lf 2056411) (lf 675616916899020812) (lf 2056411) (lf 2056411))) (node (node (lf 12416393353) (lf 1035940071326973963) (lf 12416393353) (lf 12416393353)) (node (lf 12819341489) (lf 123156845903968) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701855) (lf 1130493676758532122) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 693636812966674454) (lf 3490073) (lf 3490073))) (node (node (lf 2751766533) (lf 94568200863768) (lf 2751766533) (lf 2751766533)) (node (lf 13893181639) (lf 900822187169611834) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526567) (lf 138001998348358) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 855775194571587622) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 891820490707484740) (lf 1106053)) (node (lf 1035923583015338118) (lf 1035922482496585752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 9150593969139103825978) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 138001863278660) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1269899) (lf 954846693215076376) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 837769590141796392) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1144026463994724428) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 792708308187611144) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 954865384644313146) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 100067101720630) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 137997836746760) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902398014) (lf 101164465717260) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279072873453092876) (lf 1117009265149542484) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235342531) (lf 9150422830154240180278) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 134701180977188) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 891813891624452122) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3424615) (lf 909831585313407038) (lf 1409359877)) (node (lf 1400875) (lf 7527172385566955733016) (lf 1400875) (lf 1400875)) (node (lf 58829174317131) (lf 8043735289215570313288) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 138003608223824) (lf 1941613) (lf 1941613))) (node (node (lf 385041) (lf 126450682626059) (lf 385041) (lf 385041)) (node (lf 483379) (lf 918844280247222312) (lf 483379) (lf 483379)) (node (lf 5704933443) (lf 9150621005030519259220) (lf 5704933443) (lf 5704933443)) (node (lf 8523800679) (lf 891787498916200456) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1116994971498381370) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1026930677746794568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 137998105378828) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 7453232284685629177876) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 1035951066443415563) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8412670160794827784246) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 137999850078246) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7453277329477995986980) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 1071965570348154950) (lf 13221666949)) (node (lf 103915460059277) (lf 8412670144302153367576) (lf 103915460059277) (lf 103915460059277)) (node (lf 981897982089117834) (lf 9150593976835685220424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13503584176538181550126) (lf 828743704423596040) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695879) (lf 119858311290970) (lf 1695879) (lf 1695879)) (node (lf 20669825044) (lf 1035944469373550632) (lf 20669825044) (lf 20669825044)) (node (lf 12544200349672429731908) (lf 1117012562409242714) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716307161192) (lf 6493920523659648335884) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945346057) (lf 1035937874786959432) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325179) (lf 1035944474071318612) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 882786896194338836) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 126450951569419) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1026920777712959542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099004218327990436) (lf 1130534359763107882) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 792724799788285990) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 9371972893730832941080) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 954875278302806092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 738665111585325064) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 918834388602028086) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 1117018059967332392) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716375) (lf 1144050653250650218) (lf 16577716375) (lf 16577716375)) (node (lf 208915397443676) (lf 7453223273088327909388) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6107160603) (lf 1117004865827602443) (lf 6107160603) (lf 6107160603)) (node (lf 12685090993) (lf 125355869159524) (lf 12685090993) (lf 12685090993)) (node (lf 12913288357382577569822) (lf 138001058578458) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565637) (lf 918817891967893528) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8412634134196832010298) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 16845832280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 909828291207708714) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 108863999836230) (lf 1597573)) (node (lf 26940786663461) (lf 7527091320773662916632) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 1035930175990972474) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030211084331) (lf 1130514570432561222) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5167489029) (lf 83569997447179) (lf 5167489029) (lf 5167489029)) (node (lf 167129056133136) (lf 1008906378532012072) (lf 167129056133136) (lf 167129056133136)) (node (lf 16040714439) (lf 8486484175180238897236) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 101164197216264) (lf 2056371) (lf 2056371))) (node (node (lf 204821) (lf 981886979388424203) (lf 204821) (lf 204821)) (node (lf 11585104749883086422042) (lf 918836590108311610) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 137997836943368) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678942) (lf 855760900920426508) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228112411) (lf 1026940568519524363) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 8265042165009354391606) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457348696) (lf 1130534359360454692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 1071957876719599642) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 891820484265033796) (lf 2483134469)) (node (lf 10994736881380318601226) (lf 8486403077401597247512) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 58829979607107) (lf 954873079279550536) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 138003608223832) (lf 1941733) (lf 1941733))) (node (node (lf 647215) (lf 139646432772107) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 1026930672914726952) (lf 3959840803) (lf 3959840803)) (node (lf 1745107) (lf 9372062998708729348180) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 74772696924168) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856673923078) (lf 918844284475113544) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 1144024268058640456) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130493676355878932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 7453277320681902964756) (lf 3547567) (lf 3547567))) (node (node (lf 15100797081) (lf 1117015860944044043) (lf 15100797081) (lf 15100797081)) (node (lf 125907840344261) (lf 8265123229802647207990) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 1130534359494672422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 101166076461092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3408249) (lf 130849266532432) (lf 188423)) (node (lf 103915460010125) (lf 9371900836136794882072) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 9150611991234194735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 666607518621007880) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574581133446) (lf 125355869110283) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161687) (lf 1008926169741606952) (lf 65425170161687) (lf 65425170161687)) (node (lf 117112149942421) (lf 9150612004428334268512) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437688) (lf 7305577262904345001996) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84122774184073) (lf 1144024264971190283) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 1008926174841929818) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1130511268676403222) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 891794097059708948) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 1144040757645852683) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 1144014369366818870) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616135) (lf 1130514568956166192) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 891813892429758502) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243495) (lf 100067101294632) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097415308) (lf 9150566957436944203852) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007667) (lf 7305658325498614562824) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1144040757645852712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254024700054) (lf 1130493675550572552) (lf 135254024700054) (lf 135254024700054)) (node (lf 2007277) (lf 747674509326467084) (lf 2007277) (lf 2007277))) (node (node (lf 120409073901723) (lf 981901276328181844) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466222612656) (lf 1117019162968784998) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321423) (lf 1130514567479771162) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 101165136936982) (lf 3490077) (lf 3490077))) (node (node (lf 125355399856260) (lf 1026904284635398168) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 8412670162993851039802) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 138004682702958) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 909820589123387434) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p37040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x483e1278dc4a38b074c8e2914ca36f0184378914d041246dc6b9520d86e235da905d1a70481482615b82d0a40f06cc1b65205835245428a5c1b12295480e0848188a4030af41a2831a90fb21fc43e9114a3ff35cc3148d7ea3fb03d40b18080a3f7346c67e51f98942165a8ebc491091a475a8fbc6ed0de206dc176836ca32703bc8c951678212459a8fac1d503f147ce1188d84a28b031c0669144a3e30a648f7c6f90ce147b603381b705da053a8f5c16f2265475615b91d4a3d304e408080fd1a7945be11e80c122de1e528f3c8690dad47960778080a3c71bbc6e690db1b9147863ce82a0a3bf216c3c451dd90b61d1a68ac6ef1a2a436c68851cb80c208948e551db80be04ea8ecc6ef091e124c8ebcdb321b636ba8cfc05f233d475616891110635474e43f87b8a3a31bbc86d8e20a39f0b448e6d11f0dad469e3ca91a70539431602490c4a39700dc03a51c98de21bb434f8693035a0dcc181836ca10f36cc2f28e1e8ea321b43a847418d0e1bdc84388548e2f1d0438b51c79c4213d471b51598d0e456441451c5847a1e1c8e1c86d0f29470603091b4a32f1d5c435874ea32702548c94739891e124c70f47358fc2030439c87608e531e143c687290e6a1d0c3ef9196a37f1d6c060472f81821d5c3ad87290e5e1d0c3ed9197a32e01e28dec0c107ca1d6c8ddc85b0fb546e603080631b5d46de0e6824ea36b074c10551b38bca46c61c383eaa35f00ac127514b812e452a8d6d0db1c4946ae03a8003027134fe0408049009634fa8d4c6f90cd9469e436879ea34b012404051a1a34203028d1c85b0ecd46863ae90c10271467e060875b233b1cbc3b38140a33703043af829f0f471cd43d15199833a06846b35197800e0f928cac08f012235ca3b1c86b0ec5464e02380aaa32318a42918ae2a2db017c8b6518f82a202028c6c075228f03048a38742a3170a4c03482eb04291dd64268774a3070b648c1518984e601848a4515ba2b61e128c3c19d027146161498302a3070a6c8688208a30321ac3c2517f80ca02028bec86d0ee145e637e86f90de209a41368099051e45e28bdc26d22f3075c127517790d61f5a8bac48500c606848b9c0c10eb61cbc3ed83e2a2e303043b8916f90da1d628b6c10122d703043ad91698e5e1d9c09d5167836644c28b2c0510155458e083814ea2c31da4426878aa2bf04e403a915d8ec6456e4358742a2b321fc42a42038132080a85ac09b2169455e39a878ca2ab2204420c8731081454e3c680c10e6a1d7a8a5c6f10dde452a101c28f049507ee0fd801d0405454637886ef229f025c0c3514d83a608228a5c10f0315452614d80c10f3a451e4358756a28b013c05551438dde124424691419c52436c719513f818e03241b6513d80d20a4c89dc1d50429021e0328086a2731be434d868b009601342ec5137803e44d601781f88e8321f43a0886f90de1bda899c0f5010144c637886ef225f025c0c5512d8df219a2839c6b120e544ae32c8720a2531b3c1848149058a0c023dbc6ad077a159c271473f8e7e1eda888d1110f71449e0ef81e10d4d449626c87fd0db21cf639e8866a24715542cf512182920c0a88ac6b12229447e42f911d90e61e9a88dc6cf0db9446685b8030a22f1ae438b47b190fe1ec288ac6e50e2d444e43e911190fe1e9285cc2d30f531bdc85c87a8a21f1584385485990b21a1a886c77d0ff3218c3fc476f8e7a1dba885c05503f920261b8866e8feb1fd43dac87f10111b7635486dc8e771cec3da82e2a2131bc4198833305920922883d0ff0d4d44163be910390c61ea2880c2b10552037a87fc02b005a16e287ec1e50522092287dc28d049143e62b38645079211d287bc4b5097a43d61d680150f9e21ac39350f38b3a208e4308863104543c635585d30e0a138a877c01b005a0f4a876c1d903ae433a875c331219e43a604c81d7051e0922873c3570661439627a84ed0231438e03290e181ee020286fc10b0255437619e8339163d42561c99094a1b7026c24b839308ad43660ae90d7820e04aa86acac918f2185463950d3a1a63afc2048eb6a1a73ae4760840d1d6943463c2886b0f390cd6378833b0669433e3788334a19b1bb4865c33d0e15432606580db03953ae620f84071d7142fe85f84fea18f01ac36583faa18b019407a81690105430e3ee90c1909a1da285fc1af0d8e165a85ec0d101ae00c285dc6f7105a42e64318874a16f07640ed86a689f71b2c27d806b092e0fea85ac49908ad42ce0b5812aa1631b0436e50af8cd219c414590ad8942037a855c56508f542a634a86a109f9429e24184aca14b03d40d581630395428e07a806502de020240ac86b102942860ae81070259427e2b2847e8dc31aa4370509d8dda1bc4611509b80ca03dc04250998952425e3eb886b0fd9425604d8497089d424e34984fc8a03140434b84fa9a3734542918d1aa12306bc0e585a30e15423e35a85150db142362a686e9087618ec845c52521131bdc404908790fe21ba842c2910495420e374863b087618c2840c6d70b8a41fe42f882b90e620aa83ec69d0d1e192483dc5650e1541e6374854d087614aa83bc5f720c541d62a48526a0e71b5c38a907190ba41be43f887ca0db045c0c2506b8d421a5c30085fb052a0852834c6190a221b6a833c6b50db1419626184c50061418e0ee828d0439) (ReplayFast.packedGroup 6 0x34ec6ad816b02592bb61148d6a9537036406686f1039a074c1278d56952f2a5c0d78aed1bf20df46f24a979b462a6c16e81370d3e1a4c19f8307244e466c13f805d01d246dc57681af1c92023c13f86f12476374c18a8a96a477066c06d80d9019a1bbc378824f005e115c8a4848f1c5d46de06d80d90dda19942ee90d10419466e13f81a901b203348cd91b70f1a207c3af874b0352066c02e8d811b0a03ac24384230182000403c5227835e2bb491d4d8b9b86462c6c54a9b9b46490c91381a9248635e46d181370d3e1a4c18380d9035e48fc54d8deb035235e4047920f033601741be922101d209cc9228e13092a4522922c27301b6036437686650bba082c868d0d10541490e06c81372391215e43988570d0d2a6e90781010336017454d8dd9a482082254dc0db01b2033437d86ef0df21bc413982791bb237141278253005e34bc22b8e0908f6381c22f8a9aa4831e3440f876b028148fe8e48e0ca47708a472351d783a634f28cdc1af1b052bb62b5813715d9368e0d78db923ae036409b91c91b5606a46b8808f0336033402e86f12476368412582ad1b4603a413a919aa477036409b91c91b5609ec0d78db923ae48ec6d1923d86fa36a291dc1a91ae2023c0cd805d01d2466a91cc05d044200e403a5237862a0d32907c0d9019a1bc40e681d3241d367e6eb918b1b3d48d606d80d90dda122c2478e251c9248ce2fb8664a3af1bbc8eb52318506375a917d1e90df219ac2fb8dc91bb6380c13d80e9054148b62ee8216a3571c4432b515f80ba46ac40f878d0412003c002915ea35701743a5876b2355450e24a9142a457462c6ea5229909a1f1a913c2291c2148961298d24a4471bbc24684911ac6436c6b052219bb20b746ac479b903e1e6a90ec28b0cc9462e0eb918a8fa7216c3e950b380aa42ca90dc10723d9485e3e587e084a7025437882530495465e8cb80c0a42b014412a920d83ae07e2901c759018147ce1458668a3d3026444f518b8de20264128824ca2cb0ab4134513983aa462a899d1dd0ea5438608081389a7b0c5411d4c0180d2300253ec091047529ee32d912c94f348143d3489f8de229e23ddc8730f751e9e8f787a71a7a227c032804901ee29d60b48080913f33f490681870d3e1a4c44f837d060122e615681f8913f1e9c69e815d020e22e453a8d710442227a53ac18705de35da4f2c7f30eab1f2c3aa489f9ade015409547a7830e1e9c1848d76913b0254079825922c91e9e08f87a719fa35dc44e8d71113e27946b7489f80ca22e40f8821f14ea35d489c90e0913b227c3788a31114222743768a7d0f4e33f46bb818702360b6445c82ef05d635446bc81a323d20d1c3b4884d0f3227946b781eb047a35cc53cc1dd051a093a4f2c9e521451e9e0c38d770616046c45c86ed0de244cc53e8a31113e29ec3d3887310be487c3078231045e08a453c8d751ade35c410882ad13ca07e23d3c2b700ba061c16c88b90dc61e9c3dd82d106360c7c0f58221068e0d2411e8d710f2e0bbc42d8d510ece47a2899c1531aa20bbc1be8d71044a35d24f2c11b0df61a2c34e805909d21ee608f812514b5061e37d89e5240a1bb43dc818723e60d1469e868b226547ce37d89e5240a34f4345869d024a13945dd47338f36005440f8732a3cf0a1c10a51a58dae459e37b885f10e621c23c8c8530f2144ce34e84e5024a32f25eec6930d3a13e24f2c6ef0de2279404b920293cb061c19f86fd226627940b5837e93cb061c899816919fa05746a8811b0f7227946bb830f17b9279637689e5068a24225eec7b911721bb48b38bdf17ba0adc16987af0f9a21a490f822f045235bc6008d70a2cf1ee40c388b90dda0af41a282df05ba33dc6b882d318021ebc6b787cd045e479a899c8b922ce33f403280492265459e6bb837d23e635d289dc0c701a64692892c11b05a5424e25a850f0a96449239ec73d0ff93006143913a954b208c2cf47b98f7235dc1be91ee8f731bc449886ef2435061e3dc8aa5242a35e437786f11262061c09b869d036a424a552c6f10f7224c455292170de21bec345869d1a7a04942728c00954b459c55247b9a43a22e4345869b0dc61be415b831b0f7221fc3d282d103d207c42ea8bd6a43f1ac436b5169a2d21e5a405c8731015487690f921d0dc648843d9521d857a1ae437182e3026e487488b8881244321cc3dd9200a42f1bbc3789216a43f0af445c86e306361ee443f87a50d161a6c37686f905a207a40f885d519e548762b58aed8d261a7427e48bb8c9619aa45cc8b9117635e4552c3731aed22ee37788bb0de2486a45ccaed026e1bc455986ef0dda2c0c45d869f0d260cfc1a28aa506020c24185837d1602486c45c486190c6218245cc6f115660adc3768b030d621bf437186f911721b6442f88730f4e1eec168831f03d208dc1328a909173280c57688b90df61a2c34e850f0a2e055c56c8ac319fa138c1e29132a4331d7c06052159af2452c6ae4aed8de22acc15b8aed242a0b4c90e81652431487637888bb0dde354490dc1a9030d2bb690a86ed16061bc455986e30f4a21fc3dc9201154a1ebc3e6886911761bec34586ef0d3a0c2c1848b0114061ac436c850f0a2a145c56c8aed1586139427181c1078a061c86c8d50a433047c50152178366061a90acd5b2427452c6bb47f790e61fda908c2b705a5)) (q (ReplayFast.packedGroup 6 0x1be491a8dc1013648b26e0cdc10a46381c1ba91eea46b370429186930d3a127c24d924d0a05370616d86fb0dde1be46e0809b093648b62298457004a49726e0cdc104f6495429181a102f6023c02e86ed249e38ac075848701821d643ad886d10b61e543ed8789245a19942ee92571c3e46dc6d982dd03a6083a916ce2b090e035c9164dc18a46068404786ef246a370404d849b004a115a92ac06702f60b6c37d86ef0df2370413d92550136126c229845724bb037c1c6847f24b703cc33852558a460684047805d0dda38ac075848701821d6c42d87db0f12495433285dd24ae387c8db8db31c62496611491b4a4af121c02e840b07d1495604785231c5603ac0d0805d090e03043ad885b0fb61d64436879500ce48b624f8e1f081648b411d525380220f8a916c05d039a004c0e983e5245a36ca6e0c5230342023c91a92451b82478a91ac6f11c5637342438099113e093c70981cd03ae48d28fbd1f71bf14936703829723ee37c2922c6f101320a44127802f0dde126c22b523580ba1bb470f8e2b1b66364424f80eb090e09fc11086650bba1e326e0c4910a46023c16d86fb0dde1be4709809b0936114c22b802f07020e3423f8dc101e245d406f92318522373a709c05d0de237347158099113e0a440758e12a33718043325175811e03ac20591749b831bc4137827501be093c0798dc09c27093c2058db303ae09fc6c8875f8182088401c872f8eb6477403c42db83520b6c0758d8105b603ac3af80db01b21bbc37881ad035e1cbc8e88e130696466c9188e0d1c5e392418a8a96a463466c70982db01d61cbc8e881ad0dde1bb437892311816303c91a8711248948d63af80d901b60b6c075872f069638f2918c1ad05b603ac8cd83151c11466e3af82db01d647a46e74e138e5e0b6c07591d11c56148c16d80eb035e38da1a5d1b71c410b6e3af81a901b60364377834b05b635f486d91b724610b6e1a581a90ebe47a48ca819b01b6036402e82db035606b40d79227246a03043ac875d10da21343b887950fca206c92691b70dde493486d92531c26189c080817d062a381c3148447002608f2709cd6d2336384a929cdc523c6374c54d8dd6a49b35846e48e032337040484ec31502f91d8624491d08c4f35746b191ad088d14863b080c085b70d2c0d4875f23d246540cd80db01b2034c066805d0dde06ac0d681af2492489c923923501821d643ae886d109a1e543e386272336436c926924f062a1b8c2a792531c5e1484388909d05b60d3a929c31524a318a411f524f9ace148c6b1524d9c92148c8a0519ba3d2491c18a86ef1c52389429187111c3e0d3c22b82d92335189e0d4875f23d2465406c80db069606b4913819b00ba06bc91a80c10eae21ac3f680cd0dde46dc7138e251c42108c29184ab0c4e387a925cd6d091e358a913d22704f609f470191b71c25489e8f48dc51b9246dc9135243a44e490a91ac0db01b21bbc92591431c4a48d48a9524ba36e38942438e20a2831bbc8a052498dde380c70690db0a46381a923d1e30a46374a922c6291c0d0d2e1a5912ca487371413e8e12a47f1c442bb523b81b6031c06686fb0dde1be405580b1003e014c22b84748c4f116422942db8c3e189c16d523382a604ea918c75f23d206a48ffca7923fe361a223c629088d489e13d9230a44b124c2428e3c86970f748f7875f23d206a406d80cd00da1bec34586ef0d361be4378834b0922122c2428e371b9e360471d8e2b0376104422984571c120e3418a842d0ba6385c23f8beb0b7e22746ca434b81b61bb406c86650bba1d7c0d491e9232a066c066805d0dde48941a58dd51c7609ec20580c1244e1d6c255885b08b21f6c22983e5070e38c21a5d22501b61bb406c86650bba06a43af91e9232a066c066805d0822489c91983e9232a066c06d80cd0dde1bb437887db0fba216c426875b0ed2030413d8d731b9e06ac2558d5708b2040422981411b9a0d2c1a08523181d48ce02e80db03361d7c8f481a9232a036437686650bba489420881af1ba609ec0608761242e01741f452278dde1fc43f9885b0f961f6c3b083e501820e041c3827b08ae3732912d1ef035a0df46f55223a3ba1fc28dbc6ed246546b613d83150022004c0be843f0481466e01782148e5f0f74349869d035606bc28142df80ba1cba16dc2df05b61d028a9d0db1c5d1ce639c8e29091638ca6d1c75701811d7e0d5875e9abf46546b981d30f19356e2468e2a9aa7102c2574d3b9a760a041418daa9a7736fc13f8e1295db46b47174a9b8e22148c2bb4a978c52302a3afc1af152e06a40cd80d9019a01743788d511aaa359c0478a9b24461d7c6ab824f03ae354c1108aed1ada0a0469d878d01d2038c9128d589a7717846b54aed952e06a46a881af1ace033406d86f101b21d7c6ab824f1aaa075c6a9822124462a6c047819b00ba1bb433285dd1abe1e3413f8d5a8f1b454c105475f952e06bc6b392231aaa2a6c0d48d51011e066c06d80d900ba1bb413c8d3b1ada19942ee8aed04161e3440f875f0182357e0758d649a772a5c6aa81af1ace488c0d48d5101b21bbc3768d3b1ac6148c3148cd90e22356e8e48d5c9a772a6c0d48d51011e036c066805d0dde436c22984571ac21164016801f07020e342f28d5f007610141f287d70fb221ac43687cf0e560eb400a84d101fe) (q (ReplayFast.packedGroup 6 0x9ec047819f00ba03043ad885b0fb61d644368795062a05dc2b586e3113e354c30f838907c5187e2058e2a87131e540478013071209042a7861f2115354e18a827b011e494244fc6f90ce205e413d808f033e0174060875710d61fb40bb82db0dde1bb444f82871b5a38cc25085971c5616646a94dad82f209ec047819f00ba03043ad885b0fb61d6443687950ee205dc8d684390ec1227e1ee81770d361a4c376889f1c6612846acc28b2335227e0bc827b011e067c02e80c10eb6216c3ed875910da1e543b88177235a10e43b0828b1c791d8602e86ed0e720fac2ee86651c791ce62508e3c8873017421c4179833e05dc0478179086a1ce444f9245244a1d848a0489f886a478c2428dce8e731bbc24c809b08ae0e341c0802f21b60cfc02e86f10e72227c922824f1a760a1406087570eb621ac42d87430fb637a46ac92591b5d356602e83e307d610142f28dac8e731bbc37682db0932165c2cc809b08ae0e341c0845308b210d48f18dc71ab210143eb886b0fda12a46e741798e7205e4244848f1c5505e639c8283033e05dc047805d01821d6c42d87db0ece05e48f48dcd1b6e378e6e484f51aae040409d81571ba136de8f483871ab301746e7843988160f8a0bcc7390506067c0bb91b302f210e40bb819f0506023c02e80c10eb6216c3b38d591aab01746d784f51aaa040409d81571b6d3566141805d01821d6c42d87670eae21ac3ce833f24b213d4916805d2442378c6ac8157027d497607880dea4b31d5c435879d0506376c916c225053910e6141808f033e0174060875b10b61e243ed83dd087236cc8438ddf044a082c00983ea8873023c02e80c10eb6216c3ed838708720f8c2058db488730e1c02e80c10eb6216c3ed922c82f30264047805d018205dc16d86f1050a462c129824f004607340bc92310872387a918c49d1a5303e406f44398eb221b4395875710d61d3c047805d1b1e34c401c843882f3023c02e80c10eb221b43958d29007248c46d9838702f148c602e85e504421e32694c75910da1cac047805d1b2234a41c3803502f146ce141808f033e0174060875b10b61f6c6e68da12366372427a9258a36701748d9473982ee48c419f869f0d261bc46eb8e330132227c6df925d0e7210f427a83071ada0b740bd8b94a4bb375c04c889f1b7e0cfc69d819f011e0174060875b10b61f6c92e8e2909ea46a46b6525d870e49742058e3ca4bb01741f14d9f8eb6216c3c4875710d61d0c6eb8099113e36fc19f8d3b05b601743788d9f050a08840e79239049e08240a8802300560b6416e814f1ad948c60cf808f05b61bbc37684a10b2e166492e91e9052a46dc6e49261246237543eb841110d61fb42578dcea4c70b748af5261a4be387c2418e20a4bf122c2428e2aa4bb0b6c92a91eea4b346a46ab52318dda128402e8e13070e0fac1f185dd081648c433252558dda12840cf808f0d361a4c14586650c0201ac27a80f901be02646e68da11b9e355c13f8483235304046f8c2dd233d1f1e92a808f033e0c548d486ef21b649647248e25092609f402e80c10eae21ac3ad885b0fb64974034875d109a1f1c3ac886d0f2a1fb41438e371be247dc2ee82170436073416c82410c9a0d3a6f8c09b0dde0e046f8525d9c923894249805d1b7217941f452598dde436c712840b1c6d49560758e36983f18142f28c1e84a70a14129522d8bca0faa21ccde5087205e28ccce0922eb0dc46f950978bca36d2723c0e901d638241ba8de09c370dc46f74de980ba36fc7148de91c3a089401d840500f137c622a84590955379601a80a09b830df46f84177a25a1bbc6e081770136436c24d845308ae389422c8381071a386c01d84051c6e023c02e80eb090a391c137828b052a0a5c6f28db91c1a08940cf872e9c8f121407586ed0cca1774255909723ed05de6e08e2f011e017471b80eb090605dc137828b052a0a5c6f28db91c1a08940cf914882ef37047178e37090603ac16d805d0dda1bc48ba81771ba6391c05d819f233238341b6837505b20be46f28db921a308948684e478dda19942ee8dc11c5e120c075808f00ba48b4706925d1b3238948db8db91c8e09e40e9924d84521e326ccc48300ba0e1c6cc522d8dda19942ee848301d6023c02e827b01821d643ad886d10b61dc43ca87db0f1246b48fb8e25236e36e492c8e46a3ef01746ccc40b07c905de6e08e3701d6023c16d805d0de2026444f824b049e36e401181d701be366415782211bca09cc0bb9148a2eb37047178e3701a2127c7128387081648b4706924d1ba645d48fb9198a1a343448a651758816370471780eb02f6023c02e9255090645d292ece2f090603ac047805d0fb6216c3ad80c124ab09c41ba8de4a49b1bc471b80eb011e017444f824f1b7207340eb8d99044200e403c874310d61c9c0bcc179002948b66e0849f1c4a102c068848301d605ec047805d033e1d7c6e9827b22eb03043ab875910d621b43f68795095610ec11f475f80ba1bc444f824f1b72075c13f875f1b3137066e08295051609bc06e80cf0a460684047805d0dde48b486d845308ae11641c0838d22ea36d46f08e211c2e0894074849100761014397c72f018145d60d0808f00ba03ac2439175018238543ab8417246b21ac3f684aaa45b01747158ddf1b6603ac24382252291370616d86fb0dde) (ReplayFast.packedGroup 6 0x387607c81ca9b3b004c0cf808f00ba09fc060878d0eb208a4110886d1c6236743b88795235a48aa3afc4a30ebe380c24f912c9b1f1c447174d398df61bbc37686f91a6a1c442b984a5088232048f1825308f534d67178dd30882094c22f8d348ebf128c02e80ff1c661204047819f1a76030469c8d8f0eba213440d8e1d0ebe10840cf84811c7f48fc71f4d398eb221b43ca8771033e023c8a08d9f235a34e270ec19f090236e491f8dbe8ebf362c3af4d398eb221b43f284810196034407f808f2282110422c845b08be387469c805301591d7e37790db0eba213440d875910da1f9407f86f10ebe367c18a83ef17cd1d7e0cf848101ba034407f808f247e1d7c71784471ba5362e3ac886d0ee21d5c4358743033e03fc047805d000e004403c817d04420c541be8d8a9b1f03fc37786ed0de238946d78e290e22303c18a8dc92316363c1108ae69c67067c240808f0936127c70f8daf04fe03043ab875910d621b43a787710f2a1f947098441000e46b470bcdc904a602846984e1384fe023c22f8d3104a6475c6e44d2b833e023c02e8007235a01e46e482212316363a251c08f00ba0f74242840b094610e469d8e131c1a06846954e1387ba128c21c8d3b08161214047805d033e34ae060875b10b61f6c3f0c3dd07c60fa41c08387212e421c71944a3894638346d581a1225a121407f808f00ba126c70383870fc236642f18e108fc31f643ed886d10b61f943ad84410182117c13c87559a5e094c6e244a3890a0f74047805d033e1d5469d84a301821d6c42d87db0eae21ac3f6874301960344205848505b6017437783e30702001c22a807708b20544254859903951d5624d819f08161214047805d0e4e030413d827f1c2636841c3825307c634ac3f0845f0eaa3792393c05d0eb21d6c436885b0ee21f6c1f18177833e03fc0478011070e05f418a8e1281ff03fc72391ef02ee03fc8cc417781fe1c9c70b81771c3744b437c8ddf1c06386c338417782ee44b28e3ce0309ea35747058101033a055c8b5417782ee03fc39391ef236f1bbc37682db0df61be421c828b00d6436c9188665012a0fcc1ba8d2f08f63844703845f084624fa70bce1723dd46a606087570eb621ac42d87430fb601dc00383e2a3370e041c390971c55386614a8e189c2f03fc70b9198a14f0be41b64e179c2e0a1c16d86ef02ee1bb439385970b320174205912d1c33121437686650bba386271ac49307ba017471a8381070e425c843861f07d1425e37784578136115a71ac49300ba425c1f54e198fae0fa270bc3dd0e4e385621c912c8faf1f5c4358df38fda12ba6edc40b00ba0e1c1f14d598de237346a9c2ad04951c9e0bb8179894244b207fc17705b603fc07080e901c603ac6f084b1062a34cc04a81790712307c8e88389067e15ac34f86930de2388471591c7211636d4035830705ba429c5ca86291c790e2624e8e2082f303fc07180eb1a6602540748de109620c5407082db00da1bbc34d86930de20f741c48c1f087205e471e860508a636d423685e50e4e10ac5f64c1f80d20a1c06f438982ee12641c4417987ba10e47158e3d0c5205e2258cd3304a6373a21cc69b0d261bb46ac438981fe03ac07180e9017205dc02e87391c563784699838704a6373c18a8629071221b43ec83e30de201c455943898f2a354a0bcc3dd0d361a4c3788c1f1b6903fe0bb82db0dde1bb41c484990b2e10e407f8179173247ba0bcc09b0dde05dc24c8457071a436c70a86ed05b6165c2cc802508a611646d78179214e376c8e882250076017420b80790e8e216c3f884b082f31bbc86d84352282122471040ff88721bbc0bb86ed05b60e2424c859702f21be424984851c7a03fc5cc867081ff026c377849908ae0e341c0802d004a0b6c85380fe8e4f103c2028e1881ff09ec04782db00ba36d46f08e1703a6089401d840500f21d0c43587270f0a00548a680ff02020b646a58d65029e05846f944398dde05dc37682db071212642cb85990136115c1c6838108a6116486d817904f6067c047805d01821d5c3ad886b10b61fb43ed84391c2a4744716c41709512e6604d86ef08ae0e3401284530df20a1c06f80f3213d10e602e843907c6101470b438982f20c540cf8177011e01741c4848124be38d470f806b09ea358c716810102ae04ec3b4884d0f322e646ef8e33091238aa6efc295236d2e666b1848104f60cfc16d869f0d261bb43788db3060e074c16e824111e62e648af864f044a38cc8538dde9c6b05dc0bc838924be0c54241843d0dde1bb416d84810b2e15ac37881c71462422c0ab8e34a14f1a6c34986ed051619949188600871305e413d819f02ee023c02e80c10eb21d6c436885b0f2a1d9c1c490a71aa6387c27a8d63020204ec0ab8e2ca14f0e240bc827b011e067c02e80c10eb6216c3b3875710d61fb43ce833f02ee227c6b6919b1aaa429c6f48e1f09ea358a8cdc6ef0dda0b6c2cb8599052a46dc332919b1bb6389c118922e9adb01746b681010276055c722519b850e0d2c8db84af0846389a853c6ef02ee1bb416d889f0b2e16640bc827b011e067c02e80c10eb6216c3b3875910da1e543ab886b0fda0c542b58d5503a6090421d8de9214e422e8e38d649adb38a427a8d6c9bd3067c04791a89b5b017437686650bba493471d489f893a1284714438982f2)))) (q (q (ReplayFast.packedGroup 6 0xc5460787111c79040e04786ef0dc61bb4378849b1c5638246e7838704f60c540608c0b181e1d64312862b0e1e21b43b887e5020605f20bac179050e01a407f82db0dde1bc4393817701f2037c0ba892082ef1c9c0bc8177067e386c0bb81790e4e34ec89683711a6a37e269dc17707ba05e416d86ed050e1bc41b682f90d261a742b585029a730a1c8f4806901fe0b6c37786ed0de22a5c2cb8d6d173234e418a8c0b124218a49188e1e9a7301746f14a978dde1bc47128dd31c92436c18a8a971c5d05de0bb912d0e4e05e414391e900d203fc16d86ef0de2377c7018dc9062a24846944d378eb6216c3ed875910da1f943b8817923d203fc04782db00ba1bbc37687c70b2e2e641f187e1002242723e3c0ff011e39246e987c7088e38ba69ac40b05b6017437786ed0b2e166470c4177a25a1c9c0bc828700d203fc16d86fb0dde1be40bb80f901be025404d8d2f08f6381c1a3c45f12c505de0bc82870e4e1bb433285dd00d203fc04782db00ba1bbc37880f901be026c49089b102ee0d1c06047278e4e0dc469a912d093e37ba69acd352259111e1c384469a6b1a74393817905b61bb414386f106da0be434983dd0942140a393c727225933468f48dd309321f863ad885b0fb647a46db8dcc8faf1d74426881b01fe48fc6cf472782f247a407f808f00ba1bbc37186ed0de2128424d849f0ebe1c9c7018dc91c4a387c18a827b1816303c06086250c561c3c3ac886d0ee21e543f2817d235a040e08184408ebf067c0d08e0c8e4f023c02e872701821d7c3eb827b1bd51f5e0bc91e90ebe370a393c75f0936102c3938dea8ebf127c2508179050e01a4349869d0cb6086c177850282ef1d6c42d87db0eb221b43b88d9923ee05dc703417986ea05e22b9c279229905e60bc8e0902f203fc16d86ef0d3e1a4c376857309021f5c3af87e11c42436c27a8307249638f48ec82dd1792193c5e247e1892638f23ebc4810dde1f5c8a18e490926123c8a98dbc8faf1204377843921b6356c71b4573833e05e407f808f05b601742b987d70ebe34ec060875b10b61f6c3b38e3d1c6a35542b981790fae067c047805d05b603fc3af8d3b01821d6c42d87db1c7a38d42b58de921151f5e07f86ef0d361a4c37880d101ba127425084990e720e246da8e2b0c0a179466886291aa646ca2b9c19f011e01740bc85730fae34ec060875d109a206c71e8e37033e03fc91f47d785b610e4145806b210e36d46e7827f03a636b22b9c19f02f203fc047805d0dde1bb437880d101ba15cc69d80c10eae21ac3a18e371b6a38f43888c0f062a373c8c5824f1b2a0074015923902a2047c0958d4a820b303c0be84410c4a18ac38781038ab6041408187408ae7067c0bc808f00ba126c24f8e2b1b6a38841c3827f01821d6c42d87db07d6128e2f18e3a82f3128c2b98179090212142448483236e45020bcc5730946023c16d805d0dde1bb40bc8597236e166469d91c708161f5c3f0489f8fb2189e43687e48ae7128c07f82db0ae61204242848909061d7c8a04573833e128c07f808f05b6017437785730ebe34ec06087590eb621b442d87710f2a1f943ed87670fc2227c6b68d5500d6436c27a8de90c4e46cc07c8d3181320a1406f489f8dde1bb416d80ff0ebe023c0cf805d01821d6c42d87db0fc21d6443687e50f2a1dc43ab886b0fda1d0c2cb85991b5e38a471184210952116444f8e1f1a57026c229489f81fe023c695845f088e34c41298dc88fc3017420587e08ebf1bbc3788439051601ac86d923124aa1d3e18a89208ae7067c251808f00ba127425084991a7603043ad885b0fb615cc6d78ddb1b6515ce047819f00ba03043ac886d0fca1e543ab886b0e9e126424e80ff0ae6102c44f8e1f1c2611142208629000e385a2b9c08f033e0174060875910da1f943ca87710eae21ac3a184a1093a126407f85731c3e384c69584408ae7023c0cf805d01821d6c42d87db0eb221b43b880ff0ae60c54929817c8ae7023c0cf805d01821d6c42d87db1b3e46cc2f2918b05be36641108d908947023c251875f15da15cc7068dab1c060684035912d05b61bb41458665210e17747088dc5084609e48e84aed8dde121c2418aec8ae71d7c25180ff05b61bbc37686f11a6e34ec6de806b0ae636e46df8711181e26c418a8da1050a34a22b9c6ef21b6023c0cf805d01821d6443687e501fe1bb43788573084234d469c8315181e363c7224d398eba213440d875910da1f940cf80ff011e34e46cf4d35811e067c02e80c10eba213440d875910da1dc407f801102fa0c5471f8d9e8ae71bbc86d875910da1f9407f808f0dda1bc46c58573062a303c69a8d8f888e363a69ac37d1bfd15ce37790db00d61d74426881b0eb221b43f2819f01fe023c16d8d9f1a6a1c442b9859b1b3a37426dec6ef0dda1bc47128e290e22303c4d783151b92367614290869a6f03fc16d86ef0dda1bc421c828b0cca01ac86d85dd210e367469b8dbd1b42108c18a83f317cd34de0cf80ff011e0b6c02e86ef0de209fc060875910da1f948e884231c623754220845f062a34dc49080f301bd4746719822906fa37f2719c05d01821d5c435874300f200143c64d9d833e023c02e80071b3a36f42118da11c6609ec06050878de202641258e47855e037a719c2db00ba1d5c43587430fda01dc25781510b32) (ReplayFast.packedGroup 6 0x40e27a8dc9070e040c1f54349953637120bbc0af1a0603dc03386ed0516058c0bb84390cca037c00c82db87e6020a0bbcdcd1b9e120c6d08061015e340c07f91950942127c0bb80c10477039c696818b808e47920bbcdcd1b920e1c6b98dd30a46120c0578d03232a1d6443687e50882116c22f8dc71a5a01348f240ff81fe09ec13c8daa81ff1d846e240bb8476003c0e9817d1b66148c6dc40af869202bc30f8349087e0d2422984a3016a02ec05780ff05b6017437686f11ae235d4112817701320a3c127836d039a460a0bbc0ff094602d405d80af05b61bb4378818b02ee35ca258c4a10871128e16d915105b602bc2588349094610fe22980ff1ae235d4139843f2259128e16d9151015e128c30fc2db09631bb4378829306da0bac07f8d7689471ce41a4845301fe35d46bf8d710946120c6c044a3844a03fc6bf80932311114e05780ff05b61a7c34986ed0de20a241b6837124260c0a21fc6ef21b603fc16d805d0936491484b802d071a44c46bd8d751afa35c46b9803b080a03a411280790e8621ac3c28453236902be05791ee87130e1c8b9434985b645420c5c0ff23fd02be057912c8207375c2f28da0815f03fc16d843f01fe0b6c25180af069203fc09c8103015e187a09cc6fb0dde1be404b80950136349c23d83471afd040e03482db220102be07f86930d3a128424f8139015e040c6c0413981fe1284223849f0902035c068873905160b6c02e86ef0de218ac6be809104f6452c0c580c11ac203ec084875b1a8a216c0a9876702721cac16e8dae815f03fc250849f09361a4c34e80af1afe040e8a58502815f12c48f480ff0942111c24080d701a21ce414582db00ba1bbc37880af2296062c01580fb0212085c2ee8d9902061f7413d884d1aae35043b49232815f12c48f480ff0942111c24080cb01a21ce46b9827b0712116422d845f1af6349c02982ad015d12c607f84a1088e126c24080d10e720a2c16d86ef0de212c46d9870f1afe09fc0488734896303fc25084470902034414582db0dde1bc4258818b0056093c3ab827b0ec309fc6d04757870e024c205873900ba45ca258c0ff0942111c24087391ae209fc08184538bc636121a4c0ff05b60d2421fd1511af10d2607f82db09461ce421f80ff05b6114c1a48ddf22a235f21a4c6ed05161ce421f86650bba12c413d823701fe29e402e86fb0dde1be4378843921b61d5c04b80951ae235fc6c2847b090610ec114891512f60d246af47578e7210fc30fc43900d60a2c16d8d2888a71bb41458739087e19942ee84b104f6024407f805d0dde0f74242840b087234d422380c10c3e1d5c3ad886b10b61fb43ed92570956360c7178459012e114a39cc0ff05b603ac251d1511b0110fe07f84a1088e127c24d848101ae0344258827b01220b6c02e86ef0de203043ad885b0ece10fc39584a31b02452c0c58d6501f604249198d4a8e5703fc16d805d0dde1bc46be914b0316358401580fb021235140a9813905b2479a251c0ff05b6017437786f10c3e35fc8a5818b1ac603ec08492331a9110fe258809104f603fc250844709020174060875910da1cac24f849b01a210fc39c8db5094638aa21fc09101fe29e416d805d0dde1bc46be8daf1c3e062c0e9843f01f6042400a80371a891ce607f84a1088e126c24080d105b61bbc378861f1afe36cc39ad14b0316358c07d8df0896303fc16d84b123d245446b94727a2ee1d0a258c4b1051603fc16d86ed0e4e10e4332806b07ba177484391e31b9e35cc6d08dd50126120c04b827f084648c422391d08e4f12c414580ff01a2126c250849f0e4e18ac387844704fe128a258c0e301d612c2251c09309020174060875b10b61f6c30f84a3236118ae07f82db0dde1bc46be862b1b911c9e07f82db0dde1bc46b8862b1b411c3e07f82db0dde1bc46bf8dcd0c5746bc0c5461f81fe29e421d8388888f068c0d38d672296360a1c4c093081601741a5c0c1246a1d5a081c05d01261cd46cc40ff820603a40758de106ea0b6c07f810301d2038c07583890dde1a6c34986ed0de237847048e3d09620c5430f8c0b181e38dc314864d1c56302486d8499069618121c4c10301d6038c07480e101fe0b6c37786f11bc2382469984b105160c5404a891d01be05e6250849f17b905de14b836d05b201748684175862a0b745c74103a3de0b6c0bc8287020612040ba817702ea1204245849106971bbc3768e371c562e642cb417589021bbc37684850912120c57691410b2e377c5cc8e1e820705d4081819f2331040e1ba810282ef0d2c8964103820605d40bc828723d203fc047805d02ee0d2c91380c10eb6216c3b38e091a72373c30f8e3c82ef0e240bb8dcf088e382454b861f8dde1bb437883150e22303a223ce3d02ef127c710410382ea45d40ba8179050e47a407f808f05b6017437786ed020618ac92180c10eb21d6c436885b0fca1f6c70481771a6e1f1c2cb8b990fc2187c1c384470ec105de047805d02f247a41438175020618ac9218177018118ae02e86ed0cca373c2ee8e09233638ec13d84112379040e0ba817923d2023c02e81030c56490c0608e090eb221b43f281750c5605e48f480ff011e33443e384990e72111c715462b894238da081c17502f247a407f805d0206490c704808f00ba03040ba817781fe1bbc37686f10fae)) (q (ReplayFast.packedGroup 6 0x4e609c8f931faa3fd47bc808f033e0c54080806104fe074c16e8754827309d409c870f0ec23e447bb819f02020b743b88fb300961d723b8c061039e087c6ec476184ea02440e987611eda3bb418a82410f2a21b43cf8f7b01ca03fc7b88769843e0a6a3b0c1d3012209d43ab8ef301ca08f43ca886d0f3e0a7a3a7c2dd03a6024403082750eae08f43cb885b0f12453410f874f00963e223abc2dd0346074c048806104ea0c543ab470f80ca3e3477e818d1e6e03d40248a7482731c3c09c87608ecf192423a4761808e1d768518ff6827304e43ae475f808e03bc032918e8ebb011c3a7c06523d63e6209cc1d3012209d418a82410f2e216c3b3804701de01948c7872b02723dea395c19f00c20b74870470f9f1a011c0778065231e3dd4080805f033e3f4418a827522d208fa09dc74f0e1e3f547e88e811f1a3dd418a819f0202017413a823f0f2e216c3b3872b027508fe048823e8e57055c7f8470f84fe1cac16e8f6d1ef239947bb808f0e1d1d6e027812a8e5709fc030872b1cd63e4c7c8822501224712395c19f011e018413f872b1fea3de418a81d30eaf04043aac241233a1e5a395c27f00c2067c047872b062a074c120879710b61d9c3c4914d044a399408081408e5709fc0cf8f771d1a0894074872a8e9f3fb48058fa11ff63a9c139808f0e73074c11280e90e6b469c11e472ba2be055c7ff470f844a03a418a81d324151b8e40f87c88c5709fc030819f246e18ac8a6468b8e120dfa315c78910b61f1230fd005044a3a72258cfe1094f0b747bd44a386ea0202229c04b21c510fe024843e888f0d241b88080887300b41ec4349815e3422040d20501010b6e0f89080817701a40d582ef029d02068f780bb05b603e414380690d3e1a4c040837d069102061be80f9050e01a434f869323fa020418081bd23ce086c0148a7b183d0d2600e801923ce085c1808a7b068f06ac06f42db815e0df4684425383aa07fa125c1d503f908ee1f984fe839b03043ae884d103615c20c5c099210905e6032804b010905de04c86fd0df21bc48bd824a8273011c85141038eba030205dc0bb23dd03fe02590a2817702ec0cd80ff1af235fc6b8809300c209fc08191ff1b0e462c129848f1ade349c01f813902ea039c6c0413988be3602081cd7104fe01846bf80930336036c06c80cd0dda1bc43328d851b02177424181032316094c1278d6f1a4e07341118138820735fc6c0848301b2036c37686650bba361421c80931ae202bc67e819b02ee039c0818d2682ef35cc0e9827f00c202bc67e8d5f0182088c3ad8d771ade216c02590e30f12059c10782dd1aa104e6073878c81ff44b409c8dab1c0e02bc68581790176031c06c80d3019a1bec345869b0df21bc47048e1101fe08dc8c58253049e1d546c685d508f6007422f8223010a2b3421385bf1c0103fe07f81390176036406d86ed0cca17747088e091b56381c0578d0b02f205dc6978103808e031c06980cd0df61be408141778906483c03080af1a16023c0cd80c701a6039c3c68223031a37ac0b78d3e827344b405d819b01b6036406686ed0cca17740bb8db30356358c6ac82dd020209fc03081d3027105de05d80d9019a1bc46a980bb035e05da081c103015905de34f869304760c1c0bc83dd017605dc156923a82ef1bec37c817708f60b6c18a818b05ba48f216dc6ef1b9e3684696924708be0b745d6423b835602ea0c5c6ef0de22e545c7843b171505e605d80db1c2902ee89680bb02f21bc404c8285049e008c84341778df21bec23d86ef0dda1bc49278d651a4a117c5f98c81068a2eb20bad197014102ee05d912d02ee35e40d1844702ea35420bbc19f033a1d7c6ae817589ea12c209cd241041d02ee05d912c820711d4213808481771a7c34980bb060e02bc37d86f9051605d43d38d791afe33f46b88d511b02019407b82dd0206127c06f809502ee04e20bac28b01761bec37686f90316040c03583dd093e19940ba9231012a0fcc23d823b1c0e38247088d2f1c16117c20f893e84771bbc3788315124224c448a843b1b8105d6145869f0d260c1c37d86ef0df205d407b80df012a11ec11d8e07249238241a38d2e84771bbc378831511e624844988915249e10ec16e8db282eb1a7c3498307015e1bbc3788d0119f6342c8fd817483170a2c34f8693060e02bc37d86ef0df2340c6e28dcd1b42355c03280f705ba040c24f80df012a242c47e817788f610ec47c41038d261a742588502817744b40818067015e1bb414580f9017610e433280df09ea00640c5817719f9062e07c806702c60b6a0bbc0af0dde1bc48fd874f1a1502ee03380af0d3e1a4c05d8cfd02c60df417f810582ee053a05dc4a11b8202ec1be8df88177127c8dc8481020603fc8ca8523017621b43ac87d9102e030408285710b3242920bbc01b23f90416291849f237212040578d171a220e1c0bb85708177148c24f848100ce1f9408281630176382470183870882117c0c58d2e817712843ca8771062a02ea082c7e50f2a1dc429180af0dde1b8c37686f11a02342c0e98315235a04141204177894e0f8a081c06701fe46540578d031b9a368403081771bae123c0b1810304760302081cdcd1bae123c6d080610eb61d7442d884d0fb6206c1a481031ba50d266e68dd7091e0d246b9423b8476373a21fc15f0101) (q (ReplayFast.packedGroup 6 0x33f4732461f81fe1d5c7b84305847e020406083050c3e3a4c16c8ff503a6402c13d8f93062a09043cb91df041208847db8051200a3774040875b035605943e387a68eb7067c7fa831504f6074c1208797234633f47bc461f860a08fc04080c10c3e3e4474680e9044a09cc3ad87e504e60894074875b0356372c16c80811a0a073c7d980510f0934166e581ab0f8e3ce411282730412455c3a58d0502b23ffa3e3c04f0f8d341607482251b9601d401987c68eb73fec0cf82d91eee457c0a881531e721d6c1638d018d9e0c1a30fc23f060a020430f80c08f872f7412091c30f8533fe36782fe8c3f074c13982d90c3e3a9c1128cfe8c3f0b640408d050356340410f82251cea187c689805102ca1f1a682c1d304e634041128e6b1cca0c540cf810104821e5c681d1a3028134060e9827319ff15cc3c391c304790c1602380810182428c5c582fd85fa1a641824cfd8202050211fcfed1fa2020406082d91f1a067c18a827b047e1e64914834c99f712548d5473584e21cd20bac08d02e91e36030878c8e2f1b9438b44bb897643da394c0630e5113ee27d84fc99a3024469e4c0981d638b243fc27f1bd121ee24691b090f31b9483948778de243aa439c08d1bc921c637591d490db1bac900486b80aa07e2431c6e5222d216e2108eb890b31bc48734853815e346a03cc05d00f101d602e807480f7017403d407780ba01da03ec05d00f918d637386348c631b9c31846338dce18ca317c6e70c5d18b6373862c8a531ba429445258dd21492104c0610411028604680a0847b024411e417d811e05f21f3c06307cd0f9603183e48887024c22143e380c60f8a1f5c06307d50fa603183e8841f0184107420b80c2082a106c0610419050602f8140827b017c09e413f80be04fa220c0930881111604984448483024412047138dca1c4a18cc6eb063114ae374852a8a4f1ba429348518dd241d218fc6eb063d0c76375831c86371bac18d47158dca1c52427c6a9216110fe033843e8177059405d484d90c6216241bc863106d20b6431882c904f21cc43847e790e61f9a3bdc8730ef5200e42d88028f07216c3c147e390d6368a3e6c86b0fc51f063e687c08f5f1f343d747938f9a1e4a3c0c7cd0f01209641388249023209c40847fd904e1ff23bfc8270efd211642988449073214c41c482f90a620ba343c87f0d0d20fe43f883e906b21fc41a47cb8f96214241ec7cb107920863e58820900f1f2c40347f38f961fca40fc81f109d206e426881a900b213440247d190da1f4237bc87b0ded21d643c86f690e321c437b485590ee1bda39bc8750ded1a1e42a8686802b1cdc00a47318e6200525eec315033e09ec1a6457380c215ca5d6c10100be461a5ccc0ef008e45fa5c7c06923cd2e2e03291fc95db1bb48954a9b813243f254bc09921f529e602a90de889f026c22740b3812a02ca2eac6ab0ba929d60349076842b01a410a44518136114222ac09b08a90876034821c843301a410c421780d2085a10dc0690435093e04c824e84930264124424d81320932392c6ed0e491c86376872086631bc4198471f8dda1c7a391c6ed0e45139635684e48a7f1bbc29f45418dde15022a1c6ef0a8514f6377853c87f701ac1fd414f80ce053a041c065010502260328088815b025405640ab812a02aa058c0950161174e35585d28bb71aac2ed45d78d56175a2ecc6ab0bb113ae35684ea89cf1ab427344e38d5a138a274c6ad09d1021603280848dbf1aa436f43378de20cda199c6f106650cbe378832e92f7025c8364185812e06120c1c0970305062604b81888a8b1bbc2a2491d886a128a47cc0af1a291f860b0921a8fb71afc36e47d78096426a3cac06920c51e260578d188ed302bc6884759815e34323aac0af1a091d1e0578d008e7302bc67f472d815e33f209cc0af1a3d030609c80c11f421f247a7872d031a3c6a396c72d02ca404a396c1ab1c0a1f5a09dc067008e47f2060c13902761da40608f931e161d5480283e180ce06ac0b2814e818303047c88f030f92063479c40c184ea02440608f8d0e7239aa060c0910f9206ac13a8067062a1f840e982410f2e216c060814f02a205943ed40c184ea024418a81d304821e5443687590f2e216c3c487470e5a01840cf802d01f6205c0748225018246d424085dd11f2063401b801500f20f841fe83fb1e4123e62ee84811dc200d400a807907c20ff41fd8f5a902f396c0c68e528fc33bf40c68f368f9306ac033815d22c51da609c8769200a019c0d581650f911da609c87690fc21f960b28ff68fc306ac6e587d780ce053c00d87c68ed3024413a813b02721da40e987d702a205940ae87db10b61e5c12083151f311f6e3a38e9d1e8e03a48e547d78356019c3e4c14f0036041c3d347c781e2025405680ab0f0a1f1632487b9867a09923d3c0f1012a02b405581cb0c92159419e870b0d5a1ee46a34769827604e47408f8d0ed205947f047698356019c0a7801b1b621da411587a68ed3006c0748db10ed207443d3cfad0f0b03c404a80ad0156072c324825f20f51da618a809104ea482a3b0c0670356058c0a74755820e063479f413b8272041603381ab02c6041209cc13b02723fb48058fa11ff61c3e3878f1b0eaa3f04025875da146404a3aac273011e074c11e879510da1e7c07287688e1f019402391eb2025) (ReplayFast.packedGroup 6 0x4940cb4dab864224aa6c6c08f0126151c2ae85631b1916466d986f50b221efc046877f011e06526c6c9a31afe26322c8cd8d1b661bd43638889011e024c04680911b561c8c390856b094236f43bc87b50a52268c297852d0b223e4477982911af136f637a8db9811e02340ca4d8d9b6636346da89c89b1b363435590cd11c936de19d88e49b6b18e44eb4db38aaa275c37386c70126024437b886f0f8220fc318864b1b561c826d8c86f056e474c18f4daf8d8e0d5c2c587229b5b459c36a4dab811e024419f831d06ae24aa6d1c2ad0cd936864958d9f856e0c7a6c6c6371b1a361441f89d70dce21ba6cec2911b2b075c1244d918c8a275c4e48d8f812602446c14d8d8aa625bc32488e49b17459c36c4d87901a218436c4d81812602443258d809b0b024c048863f1392275c6c1c5ab0c65360631889d69aff12d42954d7d851e0cac9034d7b80c21f7c8dd9157237e002c1054d79812a49726bbc01b03f135d62b085429ae7014c0564d719a56115c1c6909e9adf0f94393807890f7017c43d90c3028135b635581fe9acf00ec0748231083a01e26b2c72700ed358e2ae8565030a006c0564d61808e02b26abc10f0ec1354601081849a7316243d3c4c70a791e660d8810f03051d7629b897a8be71b1c39045ed82c2053a253c4c70aba15e429e439782120a960d481828183039c0208465014102be06080af054902de2f685f30d4d02be0608d5701820e5c6a880b7015e09e40e9837506fa1d7480940af86ea0df469c837d202602bc0a881d304f20c5412087992452067c1a682d9094e06ac0a7801b0f4d2f7616e8bdc872f03046a8827903a60e5c30f8e6b06ea1d74753475f8b0216921cbc0c106fa3a74060837d1f32030405b837d0ebe34e21cac397072a1a9a6afd21707c502de06080b705491e5e8ad820a854b0df47fb40b7854a02dc07587970181354e1bd870a8f2f0df481240b78182355c0608375016d1cae25f84e2816f354415280b701821cac1be87971e2604ec74e479783a608f43cb90131aa63dea6a5c65f0e3d0a961528d4b1fed0a9606083750549356e3d482d49ab3019c0db80de854b0a946ab80c09a6f0ddc385462b8d8e160439144b1884201dc3a687f3095d0a960608d591aa209e40e9831504821e6491480c1054a18ac11082291a6e12c41be8d389aab06e40a74d37913a3f1a315c0c11aa20a946aa837d1ab6404c31582d91e261f2469b4d5b86fa2274809827903a60c541208fbd0f2e477491c4d559aaa356c7c0862b06fa129a6adc27922be0b746acc37d20250a966a880c1054a35646ad4d5d81ee1f0a6adc3711f31356607c8d5906e23a726accd5906e6187c69b47c380921f0a6accd5902763c4c0b190a3003647b26acc1ad05120dcc7bd827903a601840ce8f1300ca024404a80df090245ba152c0c101f203041528d5786fa3e62152cd5101821cac152488f8a921cda40bc16708a51cae04e827903a606343958ea7102e1d7618a82410f3248a4258472b8e563d3c024875c8e5709e40e9831504821e64914837d09623d1a152c2a51aa209e40e9809100c2223c7538e53062a067c04a82410f2e470c8d192030e561204732834780ce0d1a447cd5104f2074c0488061018201946ab8f1b062a067c12087972386468c901872b09023bb40d5816301be223c1bd83329aaf09e40e9809100c208f48e18047012a01945cc8b8b037a037c24092031aab067c0ce8f809aa7468c39542a581820a941be8f1323263a72258c37d17ba0b643e484b09aa33f846a5c37d018135261aa80de9a8f06ec69e423f83a208f411f81f29a8b12fc3db479d87060f8a060c79d018240126a0c05907a503063ce80c11fed34fe13985e10ca534f614b90ac9a771d0c398c7631a290986860873084bf098412f870a9a6b0e2c1e94201840200bc1ea47e58e0e19c23e1c16d22fd03063e180c11a6a1f9269ccf131a6f06347a34d3586e6089c8134d338ace1c2a697d0b7040134b68ad85729a4f127c692c38b07f5347e025917e8e1f1c3c3cb47e58fca030407683732049346e363871e9a3306dc68bc107029d34560ce810123b5344e2d4908084cf0a5c24f80de84c7099c38382628fcb1f943e14d11a3be1fc23f2c1d304e21f92686d0bb0b91342e01582009a131ed42924d0587160f5a14dc74b0f460a6a39ac09103a21cd23f2d1a704791f1e1c8838f0d4d01d603a915d17591f0e7f0879d86e603023c2c6c70b021c7a3b8c7430ec6476a3abc2e1053b1ec43d2423f8f061e5a060c081018208fc14e8f931fea402c0e9827b062a0b643e1461f81ea0c160b4804922fd0a7611f861f053a087c1128fb31fee03fc746429d8102030411f861f1f220c1478187571fee1dc407291810f3a09cc14e477184e60b6410481cf1f6606343a78f388eaf3fec0cf82d905fa3ddc08087571d1a0894139819f0202039416c829b1a061e823adc78b218205023abc27301fe1dc47d9461f847e09cc04080c105b2074c30f8757047a1e5c8ef8209043e08947c48f9901fe39aa3abc1d304e608f43cb879923be48a4104821f044a2f747538fc100962e2a3a7c1072165187e11f81d304e6020406082d905fa187c7d08f6d0e9e08f47358797044a1c3e8ef85728c3f074c139823d0f2e468c8ef8209044a187c3878ea68c3f089410f819f0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec46b855f11a90d0e1ba83428e771c2438280950132459446043438f92009c1f08095012e396a1a0c0cd004e3994455814f026e1f2444d834311fa0af41a0833f038e24a435a87bc868303340138e6511fa226c0a7873b068a26c4315899d12520d0404a8099062a3c1c0c68f3a8e77025439d81c712523d440c68f1e8e77025c7d181c712510d0e0668027029e071c01387c9113622ac04a809707c20d0c47d8e528687009c44d83e11d021ad415e817b026e1cec1a0c097004e1d841f080cd1136053c0a8809b012a022c19f834506820d0c47985070a22221c4cd86c70e4613d47338f991de23cb47cb803701c601dc24591469d03025c4c1817b024a3cb23dec2e30db21cfe39f88688e770c6c39d87bc9ceb0adc85c4e6b8ada149a732c09b012e3716263854292ff00d403b913310e50a7635a82bd05a60a74171492992fe141c4ce48fb91f6141c480473d8e7a136248dc507096a244e6e28736916f22dc26b48f3812a025c72948ab92360334013814f0dc224dc47988ab0d6a025404b81c70f92249472985551225246e01380cd02ca053a489c5110a0e244c48d831d1b420ef449083c3122a1ba449486150c7a469272dcf951e1a06347a24e539e923e6c0c68f169c930a340ee82169c8f107411785bf157d39161438e3695932b5456483a5157138fe0f181e50d4d38f60488271243138de0ea82169c6b17941f44e3188a2115c2b085909c5f024c24687e29c5b08c47f44e2b84fe069c8df45758b3615d2714c1b30656060a712c6b70e29388e07c81ad01bd388607c8e1f835e037a68fc0f51a3d21f643e885c9c3741fc36b4e1180ce384270cc5ab0b91385e22f845b1db938568b390669acb35941f14e139dca055c7664e1180d61402706c49f0e3d382e0788ee28e6b18a439a4e098a461102703d2230955381641288748cab18a432a4e0381320a3c06f4e01852608526ffc0fd02023b3a6fcc05f22d537c602c80309bdf074453e4deb8b6a1b3435342ab85560cf432480a704d126de24b89b69bd318bc6f2c33f046e0cba6eac35105860cba6c7c0ad04d136362d485c493bf158c38549db8ac6138a09ac109030504be09a801b025d275e35085d29393130427149b787260fea0cbc781032d268e4168842931b0b5434185c892df18fc33843db8c7e1c2a1e8c3d1003e0f6a4aac05308da0e341e941918322213c4ed48e58dca22de3fe8874911315b42a4859e863b157c26084e48323222442f831d13be487c0c888b7139122260c889c91082275c3f3c6391b1d11a63fb882b0b861a0426b41918322222442f880b08d226dc6c6898d12de1f9c31f86ab11ca1c2a3f3c08f01261bbc4aa89a307921f9a472c88910be1eec4724dc9898213a24c6c55b1112218418e89df0dca375439b4955811e024c34e86ef09d2268c3f3cd7f131911a6444885f101606443f38469131a1dec2a8808f011a36ca234c31d13be023c049808d1bca37246e589a30abe13a41ce83c3079225544b784a508d137962a385490aa6268c4b784c11bb70f2427448899bb6255418e89df0d6222244db85110db118c6437883f0c61378e36785029bc31b3c1804ddb911226dc0c8831d13be1ac436c8507131a36e61e18da1897e139a444c191111225bc6d08ddb1bbe26342ab8db89bbf0f0c2754db9911236e26ebc0f90b4a06bc8574db992de0c744ef86e51bae36e26edc5471b1a204c3c08db89b430c744ef86b112aa368436c4dbd90aa2114319438f8d4217542e98059071e0f4a6d0c1910a1626346c8c563113712fc2724889832215946de888912aa142c4c683c909d522266de86450aca0644444808b077e11d4275898d0a1e226c21984290ba6176c02583ef07da16cc22b80310af205148544191832236442ac898c916f185445b4d919bb6268c26081910a8e0c744ef86b10ab625bc6c886d709c61edc1e489550c2627226c8c1910ab625bc6ed89a30d5a1bbc2a386f510be1eec4208d910e1623966d088e49bbb0f242ec4ddb8a9e064608d808f011a06440cb4dd98f7a373e88192109b6f1ab438541918322268c08d808f01261df46db87789b9b1b3c0a483009b6f1ed4881852b1b6b1a1416941918322046c18e89df0dca21d43bf8dcc8323131c31b8191136e157437785790a7e36d44e486ab0e1636dc1cb4dc18d9e052427e419182360c744ef86e5011e02346e0898d1b9e14444aa84bf0f6e25bc0c88dd78f021bdc6eac63b13ad374e1e190f09ba316cc0184dcf863a277c35886d910be1dec08d8dcd811e02340cb4dcb8ada14a26e4c08f012612cc260852b1345371e4068dc58ff213626e0c11b011e02346e0885f0ef6065a6e0c5071b7b0c744ef8dab8d621b626c2c86109b219dc36c492b8b6616c40184635898214f22c8c4c70a7d0c764eb8d850b2226dc49589a30aba15f46de88130f821bb404780911b8218d429f871f0e4a1a2419f870b063a36aa6c2cdbd101e21146c24da1811e024419d8da09b030a9c723492b9b7a204c3c0808f011a153c0ca46359b7a203c4228d8510261f04376808f012602443258d810c6a18e434188e513920c7c355892b1b870cec3854dc19b7a203c4228d8510261f04376808f01221a3c34b870b0e460cfc18e8db7125535fe2a58d7e9b7f198406f4dbd8b2226dc2c08d8d0b49361631b8d849b67) (ReplayFast.packedGroup 6 0x40a6205841120b9180e8a19151081e102c30190e32051456e0e9878ca2a73c1c2e55151a28645360358e58a29709e48e051438c06438c8a1514790fa487a871c16b21c5450e03580651d363a842038e9ea28312fc4ed46dd8d7a1b72898d1cd1de527462a589d09e373c6c90850f1804a005c1eb864507a5401633c82d29cbb217c88e8ef29cb33964210842320a53966827842520a1180e72e806b00ca180c72c4e5d9cba102c802508fa1e226ca72ec065211e3972897c5ab0c721712895c5af0ba93a5e350869509fd3a1674b8e84a22f16a42e14f5da23a0b5a301cf5f084a3d722ffc6030d2a17fa886c567113543f6202901aa1f7008400b813287b71aac1ed50f7897e376e2b38ddaa1e31b2c7fa50eb8d621c4a805c6c52015439e06b80252139438e0108017025543861c38440a1bf06748b64d5181a63542868c6c720c542c642f90ada23a0b42853c1f124111ef63de86daa13b1904228509ba02e3a6a847c06b00ca397c2048e589adf004c0028d6ea11718fc2e95087875e1f443a247178a921c5a80bc40b082e405a842c1ff20ef191c385507580d6019c27f4e95843e088474a50739e0e0b42809c0d701a601ac03390130b2d41b6360906380d6019c25f84fea027131c27f475b8eb6083a74bc21f1d2d402e03580690cb2180a802c4111ec939c61138e709fff3a4c9084ffb844a08847da4ff780260faa7fac06b00d23fc62d786009cb71c0c72d4fed803a08527eac7490fba102c1f1800700ed3f46139878c8e531ca41054fc7849e09241618fc186760cc27dec38308020f8a7dbc1cf1f670a041054fada17a0fea7d1c49f07f53e8614990a69f3f032c064871d0cc93e6e2368f99871a113a7cbc6c90e4114de29b912e9f2b449c10a4f938a4605f267ec19d19f93e4607880aa9f1f13241cd86a69f1b00740954f8980ae10c41ea4f878346050269cc561089634e27c0c0ef01093dee1e780550bb13de624d839b08a13dde42a88450c593dd6422880e9bab0ce46ea4f71886a18b27b6c11f024a295a7b5c069042e00a406f4f6990be20ac2e14f5b8de20ce43854f518cb21b1438f4f4f8d661b527a3c4bf1e8b1b3c3534f3f8092021a4c6c7fb0ffe20bc3d7898c9e7316ac2e14f378d9e13f274ec6770cf23a72796c6c906ba1c8a790c1ad1c053c0e35886d49d1b16bc2e94ddf8d9e13e26dbc5490ada14926c2c3b5078e00c26bac199221a136a21cc01b087102ce02980b295db3f3c7f086291fd5266e2d788db87e61802462ce5303f91e5e3cb807883fb07f446248d78cb219a2171c6c515d907f617181fd11dd23562d48740918300a410a41fd83fa1b82446ce050b3d188e2b28dde8c431ff426b42e383fa230444688d50ab20af435a86eb0c42236c0e382e28c43026c04c85070db2217c4138f17119e235c42b88eb0c42188c7fb48d78136025c25984b51aea235a446c1fd019e00a448788d7042a2294460829d019e033404d8099012e05ec7c78f991ed63e2c10382dd11ce3e541b686591f3e18a447547bd90be447490841fd9b0a213c3de81fd1e050b8e44682bd11aa143c09082d30f5a1ebc3fe886909b2423c25a82e283fb394c46080cf005208541be8f2d06f2229415e86eb013600640148097133636dc74688d50d5a243c38588d702f6377c31f88cf11d607f421d8f8d1f12087c7c94e8d91b61564171817b057a1bac37b87c110da0c6c478833f0c55377e3208e8c9b6f026c04a86371e2e11ec467499b8d6a15544cd86371b6e23542838f209337166435a88272172217c08d86d90dae141c4cd861511aa377c4704f2d914a0af435a86eb0e0a151c79688d5121e159c46b88cf02f63c5c41386f710be1f0436b886d0c1e23c4335865911cd3cb6790850f0a0e22340e388da9e43049478fc2d31e371ebc43486d89e2f18ec4754f0d812a006404c802903fe09aa785c5c51e0f20bc3d54f03918a394e19e809501320ab47294efd856a047c1694ef3856a0b4a778c4bf04771b2c11d4eed868a21e20cbc1970ded3ae60e383108f531ea49044ea790be44749044e8d8136025423d4e818b5617126c2c0cf019a026c376836d010127b62a8850710ea1cdc3fe8d8493a312d426c490f8136025c2af89d0912f047c09288968f7b0a7449b890f0f7a05ec4d68e8d0abe265c15e809b012e049416987a520de1cec26389ed0a8a0d147404e8d926e0a743de817b1d1918ce21d86329d3b13641698e938f5e1ffa4e8c4c10a8521c600c802903f11ef648780cf003200a4477833d10e20d144f68215117a27440ff86470f7a399a4e8c0950132025c135864713a207c47c382dd1ed121c619e8095013222f443881e903e209ac32389d09d1b39944d64e818ad6218a14ec0cd004e053c14e88ab11e5399e19e80950032026401490cd1cb735b413548f3812a026447988ef067a394e321826891e70ab447748ab861e1b821a0c855105e170a14ec34111560a743e488f311820d1447848f3804e1b1c19f872309ea18ac3b083e111e610c44cdc8db0a22232a494c8450c5d0d063de834091fb16bc35348fb803200a40ff48878e7e1b5a3dec7090e0a025404c91648e77026c04b84c70b1615121a1c6eb104d0b8e04d88d7094e236a14ec8ab06821c243828137012a026439d82bd0d6a0d0c134829d05c604943d987bb0636)) (q (ReplayFast.packedGroup 6 0x35c22b529b8736115a42bc6e70b5a1acc42b927aa5331b0427c4e758dd639d294bc7fd10614a56908911f243d48f624d829124794a4e1cd838d0ba54a460f281d70ba94a3e22b928d893619a291ec24f005e115a6c3c6b10a0e361c9374883a47a220a945c4cb00614a26283850b18a94a1e350869509f1444e77991130e294a161df8e8ca5070c04940c1b1021e061293fc6d923f7217c88e87f723f549f63729236a4f7217c36b527999ee335c37292789b8f49bc25a85071b8d46c68d88842a00b209c39b885f2206401436b5279a11249ba93bc2150bfd49d635f85faa4e71e941684f8f873200b435486f10d82140c7c782c3029d49c67ae885ea4df12d46db526d8d8e352a935c031059649a626586a69cb31af46a5485b9cb2216a909d21309b5499e265814b1bc54996350814b023149860a5925f8996046292ec56d228d49663258668869703b41a542db8c2a0b6a92bc7230d121c2a92ac2ad0ce1494e24d866ca4a3141c26e524f8d521c2a926c8230db544466cf91112411492e6c0826c90fb21f436c524983ae1762923c7af05a5397672e9066a48b0ad4092914320cd490e1e6924183ee176291fc3bf085948f6430921ea4771bdc6de87af0d060b4a91cc1a901bd48de413885f243d48d63068cda9b7b1b9c6de52338dca48c6413885f1e0548be282850718bd48b63589080a457217c36a5227824a0b5a912d10505ad4886092921b89ba484e74982d69287095c4a1520f83ba0a34127520b8192031c127802b0305481e35e8722a403042409951ff850a19c28fbc6e70c7247da8fec24f052219b28fdcdb509b136c63758db0a3ef16ac6de4197824a065a8f5c6e50d62362a8f4d1670db518c637386309aeb15646ba51998c7e4662718c49b1c6139fe3038e7e9cb71bfc72d4fd581d63f528f3c4c71b81479607682a09c5701847154575890e15d243dc1a510f545d631c917481df025407751d5807e02827c9c1a11f253d1e3568f469c6b124c71a4e238512388a6e5c5491b954746320867099a309ec6684fb389063eca48bc1b5122d0d3e6c8834e9c3318e470c4fa1836e3e82439c0e310e5216619c8858a35b035403380250dde035c22b80692392020229bc1b50a6d3e060238f808ebb06d43ae4ef79dea156c8d64ef5a3aa3bd404680930c8618fc8e881fb1ded474631f864323a146e61c684e89deb46e48ea808d0122190c31f81fb23a23bd28f1c01d003e476612491bd81ba11428dcc643152e46e48d6845923b203741488451072646f28ecca97235a1164124802f08a2126c24b91bd8dce18dc04980910bfe46f40c851d78bca1ca28eac0f1235a116432180b0a3a3228c0f888dea397023c0488d9ea38f1c142d251c58192032c124802f08a14706250829101bd46f62d68dbca373190c47451b78dd621528dac699065d46ce08d82d6a363218436b51af83aa08528d6c6410c8623328d5c2c305fd46a66ef87c8a34f0d747cb519d850e086a8cdc02b003607fa6b2d1a9000200346b251998e0a190444d83d0a32f075410c519581d21ca26b7c6a506051ca66b78728a31f12840dd871d0b2d462e36384c70b1613e28c3c58b0b21460e02a8132a2f7409c81886291ff145d61d48e18a1a7158c2724a538a9e294a814c6cd0b5e17ea72cce5921a5216e72c8ec110b63b1a72cd0291cb134f61d483a7156d14de08b853681df01940778d3ca2df073c13f82089ac303bc6b0412d8092041c0af812ca2db2dac1d48b52a29b130429f50f1836a04d2871c6a70f8e43462db80309f670e1422d84409ed30db419c90ce952f077454b4ebb803e04aa2f6c10705d217b2759c6cb0bf53a9614382169d23014c0554e8b8826119402080e7090a0e0c7de87d923761f443f883ad0a1212a2743c63d0b8539fe35985a91ed21b5a734c2b50e81398e31e90809ca316a430386d710be20ac42b86f30b851e0e2f28fb283e71d4c3c181f29c0b159c27444d78a9612d426b4d5186e219c2687c71320e21b624bec11b1b21255670285a0922f14e40c2476983f21762301c5610309095e8718256869f019c035850101ae034c18e90d10b2d0c9607e91da864306948ed4257a29a095a12ec56108f5095e032806b0c063a6c03580651d6e019403580671cc60ff406980c5004a005c0aa891709a21414269850b1d560f4c12b856503960c3c4de4257a1e201940358d0f0ed21c2c032806b00ce398c07e80691cfe035c06a80d3004245bc8ed87650ed6470c371915704ae39a40c1832106260c947528e8b04fe0b741a781d30482083c386864d0bba199475d425780ca01ac0338e63002e01a473f80c5011e0634728895501563acc75a825704ba120c7488e8701da45b248bc06500d6046c069802122ea245c0c28e68922f0194035811b22ea35447288d0f0ed2031400b80ad015645ec324910d12fa05ec6e18916a2f701ac03284731d6a104c7554d5180ca01ac6a8818d1cd145d60358067063a14042bc884f130214444c9432181a60084190516f80ca01ac0338e6301a600840d1819d1d4a39a4190c321030545ae35084e8a2d3159c2754e8784e609e474351658d96140a8b1c57110421db2256c5210fe612b28afc7af05ad457634c8502a2a31b5c8a1d11f05a5438e03580652052434c87184071d8140a62079028a1c701ac03290d31d8d) (q (ReplayFast.packedGroup 6 0x2d5c9668b0c861f027c26c864316b212e426c86430c82027c31f8637086a0c3c3738641258618fc32187070c6e10d45ae8b4116b6156c41391f71eee4b543d982370c9649d42ff8dd10d460814586832f056a1ae494e430f8dce32d46398cb30ab61cdc4379103107e33e465786bf0dbe4bcc1878bb71eda3bca25cc09f09b218dc321863f0c822d543738b5d1682156c413885f25d9027e26c86412586462c04f44b78c82439c321870701361c948da849b0cc2471406f446b8de21af49038e590e3e11447bc83990a7e0ca4353409f89b21904961809f0c8218fc32181ed8ab22d2a04fc1ed013e136431b81250752155c37392d8813f13643218641013e439c38286ff0c6e04942ac86e725a21cdc881853b1de62c2a0f6c4d90c86190404f86e70e0a18fc31b8b4703da1f6c5bc41ed824a155c39b910325f2495a04fcef7086a37ac90d83a90aae190c3828637062610d4092846b013e4bc41d485570dce3ddc42a91f710ea1944326882f0ffa238c8ba84db03da37bc25b84b90e654bc6321863725e14bce1618dd506a21b0c1858a9705fd4bc62ab86e710aa20bc8ba923b83e22a5290dc6410c862d245a7864d0ab23dda6f5c6e70c8218fc3218637168e2dec6f58b74a3c700745c74deb8aae45b229dc6cd0de2026c6de8dd50a76478c71f8deb0061374632092c30c8617fc54b8dd491a707a41ce921a89b348ec26c4531856a1aec34344d989b215848ec85308fd3176c2ea83cd1ba114c63f484d90ac2112c92a85310136234c979498183e22a1a298c4d90ac214c44c052d596aa4b545ab52eb823e29524c0d25509b215843f48b5d0896026c975855513024bda975c43516aa2d645ad92f10c724bac91953059e0e0b5a978cb5516b22d6c5a98f770a2219345988b57098e4bc28f9d1f30ce1487690e8670a6070b0c980c6cd06051fa626c856123b21fa297fc4c71bbd23f636788fc8fd742c483347e989b249543f5856125fe1bc43f48b82a5ff15842d2855925ca2dba97eca9723554bce19c8f5b03921a440e0910101be19b41a992f28fd7495426c8559086a4bf447285610fd54bf692a84d90ab210d447285610b4a4bea97cc5a525f14bee092855924fe141c5b552f9824a1564972927f0a1e479c53452f79eb61a3c29f817f2202474297ac50b0c2648ca979c291065d4bc636583f309f1136691d84d8a5df156c7bb864b0e3e1af45ad52cd8d76181c8d252579de62c4a91dc33924ad1fe635992cc89b3136492a8559190d136692a87f916b2495491d87f909b2495421a92ef25221b9c5ae8855108a33e447283390de232cc657924f0d7e14cc36f8d5106654bbe5ae92910dce209c42f8b5525db1ac436b92eb8c2a2a1a974c2990cdd4b2e15a82d08ff3495491d92550ff24b0c5a552a5a2be1bda5a5c631024a2d2c5bb8b8507521b9496588751de61ff458b84db0966377a3fcd25524761fe28b6c855108a33e23fcc4d924aa45b23f5c6f116f21fa619c924e88d7049423587e90fd61fe43c084db1b6612cc0b9853ea2db45b4373929110aa211421a88e516f62de467c87db16e945b637392910dee1ebc09284351de645b43848533219e0b0c95252d7a5ca3382952c8e5162545b62d2929122da4b945a2516d8dce21d43fe86f70f5e049497282d322da4b5a948c63925d148ee3b4928d08a11da6017801f0ed147663558f5a99f316b4326862c91cb49647bb44d9a4aa13644728c878ab62d02472c55909b114c63548f5a89b3136492a91d925222d6411b843523ee2d5226cd25523b24a448f1813309b2239419c92c30de22e0c92785312531239611b84350dce04948fb92e924751366961843509b218c40928b7719f215742998c8707524b2c7798dbd179e2f7c47292509b7b0ce416183510661321e3688c8724fd33e67ad868f19f214fc37b81730f02064a318cb770c7a2d2a26cc125046e1b9c8fb92e910ea36f431887fd0d0216b432584d90a0e4a942ae85a4a5d318ec5a352e7a3fe09228ecc02b005a4762948d1e3252200bc3b4c39b071a1da2948c451252242f2972c507258931c62ac85550ab631c2971c05101594b862ad8c7898ef156c63b52df906220cc3d787fd25ae0b5296ec50724fd3d3e3038f4e9bc7131c6f152db8d62141c3738d8aa5b321d496582d30ffa4b5e34284daa5ab19347bb511fa23e1b52969c1251d3a4aca968c4cf030214fa967c1f11b19495e378835724ae1c8c29988598d322162966c6070dad4b2e3d687af0ffa1bdc33e84daa59318f473f52c786ca1b243914db59b6a136a643cc950a0e321a962c12524ff3a7493f4deb8de20b0c6f552c38726125c22852c18852013421852bf893619928dad1b50e4545768ae90cea57b1b9c2d58639257742ec2e250b1856a42c27bbc6e70b5618e47bb52b98b5e4ade36586a69b871bc46e151a9a3521402957c6ed255d4ad690882d3056a2e4a579c6190c1a2bca959d2710db14ac688f86daa373026c018812b237128f651e8c510a2e29a251ec5110a2a28f2957c6c70d4d4ab619e924ea5570424095495984ae25626cfc17b1b3d4aa636088ab21b6446c27c85010992132c22b80db029d4a9e016801f02614a7619f82e0804b009494e52a599b61b2c27c86a11d65424e09090929b0718e46c152a382921402950c61516054a7e35a86d6a53b) (ReplayFast.packedGroup 6 0x449689284e8a43742dc0fc51f783e22a428e3c6e50dd233628dcc2c306ca0cba6c1c6e91b051df63be8198a1c71b1487151b18de200c416490e2a2eb37541a892fca2bb0e3422a51558d621ad45ef4ef7a102217c34190ac813f19e48394025804a3bdc695849b1696027a29dd2710db5027e77b802508aa00bc6958399005a036c86d8339030a0b6c34c84f8804b027c356855f0a76009225bcb171dfa2862012c09f004a157c3568f5b0c862dbc2af84c10a7e05fc3568f5b096e190c31b81730aaa0c7408d8b850dca21d43bf8192962b190c6e1477d8efa1e0488186f70cfe0b4a3dbc63f0bb51afe7838d8c86471bc458a4025804a027c19190db1b4611541cc92988647027c260802506464b0c94c4323813e0094260855f0a7e1ab437886410e160c8c3db92d113920f2c35f506d83e22a2a35fc4c10d5a026c83691550d7e438a8aac4c1136e4a624e4c55f1391439e143866aa177158c2d250898d9a16dc3534f8f83e22a4a663c5550a9e331a0adc07302b53bde6d1809e9c372a5c19746058d421a5c30242dba19e0cc41478248804b0b6c012809f1b461154017802d003e0e6470d8563038e46e270dcda311ca34ac24d8b4b08aa00bc06e8249071a0e6401680db0672061486782b3193e126c5a58e1b1cd31c143344e5983e22a3a70dcda325221b9c274811b2171368e35686410ace3d6a6c3c4a50b3918161088604993f153c2aa8b5e98eb107c20c840d20792a9655286d8962b0b0c7a3453ba38e3d6a16dc2db013e13042af86ad1eb6190c31b86e7086a14ec58a85ab0e6e47dc11b8dd516320ad454981f1220620b416a8c750b912c562af86ad1eb618fc3218b788a771ab42af8f5b0c82471c41842db993e027c6c386ad0abe3d6c320863f21ce190c31b84c125a21b9c21a86b109b22c5429d8b130b560b6c53f4b158dce1ab47ad863709b221544228cf90c7e190c5ba91f7046e375458a44d98e6e440c26c8ef29b0f13042af853f02fe1ab47ad84b70c8218fc87386430c6e4b445bd8d870a7616ac58d86b505b62a526c3c6ad1eb6190c31b86e70e6e21843fc8b80993f027c2af86ad1eb619043218c9f0abe169225bc357096d327e2aa855b1689326e31f8e8c991316cc0fa85d49907217c08f877b032531d61ce811b09d120c62ad855519111da62aa855b19051cce36690e289b3046c27241ed8abe130402c805509d1027e04f8d8703d90e6e31f876883db07b41cd8b59013e34ac24d8b4a873720c426c8641013e009486d809b0e6631d433491f30936115c017839b193531d632086690936199422b802d1b4520c640784d989b207b404f90db1a561154016849b073649d406e8b4b0672371c4188e5901b6026c21a8b5d1cd231d470d833f030a442263acc9f0a9a31d2734c6e716ba45b45ab4e1b8c9a33e48aa8e249b8f18fc33448318c7618e463944d9813e20c431f88e5101e1362662ccc50491239631f88e4906320c404f8d87901e1ccc01290db0136238c24d8457005e00b41cd8d871b470ce406c8353052206141994d878c82199464dc2491baa19c41588b8f19361a643004c9b8672037c1248355065d238e320866890631ccc0f6809f21b610d4695845501ba126c017839b169609246ea8831194232fc6598c790a9a3ddc3269277196d20c624d8dd501ba10d44188b4b16aa2d744718b569697190c6d1491b8a9e155464d48e5a5261152471c6b10c72181c8d88cf8916f0b0c19b48ab8c72386c79c48318d9623920f6c1ed0e67027c1ab87330e4a203c44246218c4220c2442c49b1a551cce19c83570e4a46d424d86610e66115a407c64124a912e685d8f3883db027c86d81ed0e0e190c3208d2b08aa0374017824909720e6401680db1baa071c0c2814f22b912e604f81ed0972190422a8d2b21b6036c45544b9813e07b432084b908aa0e3431f86430c6e436c21a880f116e2d9477b8ce719ba4bd42148c54901f10d404f90db03da18dc38386430c7e19046958455071a00bc06e8249123612e44718dd5101e22145a5480f89721ac46c384b5101e16ac3738e691621361e25c92db16bd239610a860491c72de425c88e51b0e238a48dc91b170d22ae4558f8e998b16cc9244c978f5e371a45bc631198a33646798cf719d2325c37484b50a0e22da77bcd8724f133162a58551198922de1d488b69bcb193435b87129b0712d445b48858c721b9c844480f896a16ac35886e724de15b4406880f1022213442288850566360c6f291149b8f19e416848e589724a445b391eb0852142c2838c4491c747ac214850b18a112e62a585570aa231ea0f6c09f24aa136492a84b9013e4aa40f64733805e09220f6c1250ab2436c21a8b8511c61ccc0f648e397062d946e38b6e8973027c25c925511c613642ac843511ca213c5bc48e38e66136447147338672026c2b287331eb6037406d92530d220dd4884832f030a37ae015824891c710d4471891a9ba3141c5e548e3824a156447288e2923704942ac86e716f62da45b9863912352d2e5b3926f16e1238e5b08dc716d520fe2ac92d68973027c25c473388ae007c6b881c9015519468f992be89b31da494744b9a51a34aa235c6990d4617ea187c5650b49027e21a84d90c6e1bfc38286430c7e190404f830f258e11ac5ac84b918f24bbc65944b98dce3d445aa8b410ab6)))) (q (q (ReplayFast.packedGroup 6 0x3a329f8c1bb1eb60db27e3c2911c7e3f1a9b5c5f727113f562428fd4a3cb09dc8f2534b8c724daa921c6392695246e2ac891aa3ab19249214f398c723ce26eec6451bb903be0dd80eea34303948ea45918aba1642644c6471911308e3728c2299f70a0c67d447980be468223bc4790e0a11da9f7c417007601da9f6c08f21bd4fae2a68736a7d3158c3af53e78c7e235a9f2c12524214f8e02b83d2a20b441490852a98e420a449548333022a0612484c58112114a260e4835ea43b0adc6dfc11f1e3d242e32f8dbe921349b448589091efb07241af862a9e93112c29e4361851638821afc36106be037a750d21d0cd132a62bc9289187e144465441539e923a840a98f7ca7c315b443153df809a021a23ec095013611f29eec14b09fe4e7427e53db82960c0a9ecd38b27254f5e0a48dc127ab1a946f053d387f2196c75953d18cba19ba9e7c2950cd54f3634b869902314f2e2d883bb0ba5360e2ed85d50b620f4a44cc54b1b05224e44c85110a2a224a44cc8990a2e253a9e4c6cf09fd4c363518695060117d62fa86a6a5e712d426d4fcda61a15442ab8c2a9f931b343004bd1a5e62f427e1cfc31f923f329e3c45501014f162d99314a6771b3c99d53c39f963b1c1108ff2854f09ac13682a7049d4f060fc81d5224125364a182570a0e25322c8c5790b21308e37586e7184549a63659268a08f025c04c90cea067411c81953bda70e19ba9d6c09b275947c60dd8330a0971bbc9de4fc98e223f223aad1f10ea9411e823871120954efe30c860d15fd4ef69c58f45898e3d129ddc39b08a14ee602c85d2a76f4c1c283850b276b314c9d9c60f15794d0635181d926814ec66de8310a75f06c4087814e9aef00ac6bb53ad871a00c29cbd39717d2142c5fe53978a0e4e5a9d5c2ad04d94ea69c3866ca74f0a3c1275399a12e0202979d2f30a224e629d2c149224237849d1c293042d4e864db932f09f14e7e14b8664a73b12741fd539ba65e150a9cccb9b173e141c5d34ffb8d9a4e2c3534c6798ce183c5634e8f9d1e39cc7fd8faaa72f14445f253958812108c74d423f8072088411f53938d9e49a29c8cb350a0e2cc29c7cbdb1b154e2e162938aa71b2cf45b8850516b54e1e06480cb0cc93a3e9c38e8ea7170b1c01848ad84ae22b29c4c295042d4cfe99f8a390a2a30e299fc50f0a0e28ea38ac6b10e294bf6801903b062a3e9a687c6b11a1d16862a985a09607183c58145a1894a1682978d2fd25e24cfc65553878456087c73e53859d4640241128fe8a6ff36149bec6cf09960b1c35352f9a6fe4df497c5383a31e165c0dc8d00a2431b3c890538182920bf25e8cbd117794dfe6368cbf0a0a33aa9bec50b0a0e3162747cfd31ff63a3a6b2c0631ac94dee02b8130a6f3042c08686a6a15742ac7e982291d1d4dde459860f13694dd6753921ea6e7160c0a68502a157089c1188e7c9107220c8754d4986a63522224d0ab1ae2112485a53718d9617f29b7c4ff1aaa13e29b6c431258245fa9b5c5ab0c594da636685fca6cf1b943738cbca6c30ea49b053658b023d429b1c3570c55342668484d6a66f4cdc43747ef8c4e1fba9b0c3a718654d7e2c28724a5530d9c954832e9eeb18b47ba8528813f027c2e2535d8d961a9c868c5b521a14d6e30a8af0a6b30edc274420180b20802293c6850a4d21f6358887c8e3f15ac38f53578c6e3d6a740c6391d014d5602c8d2e8d730ad435c884ca6a70fcc21453518c8211fa9a7c63917054526076827722914d36303861515d541fe31c8b589d031b5483f8e80a52f4cdc3d24d09a52e3862414cd091051386e1618e1b2355493e320924ea69716ac3174f0783e23c1a25cc6e709713c1e9658f071d014d2637486e716c941ce8398e80a68f1ba43738cca925321542d58928a68b081c2f452919eea18b2318d2910c614d0e27e84ff093a165a7cac2951f294d062e9929d80b207e2838c6f125391c5636c90710e294cfe2898c40a67b1264695533b89921a9a99cc435073a11d299bc7b50a4d4cd66c285d2861b0c3436f513580b244d41e95333952e4cc6175832ea57f0d5c95f4cf78dca1b9c67b532f89321142996c5af26391c7e325871ea657197c33448db8d96236a994c29504294c9e1f98430a64b0ad485c532383ae4b42990c5af0bad4c7e1848dcca63b0fcc759531b8ad61c8a98cc63f22554c5e0f493158c7e1752989c6c7253143ce87986d896832d0431d8b58a6230524680525786a2495a987c01d005e0f4a47ec6ab11f94c3661385531871471e37391c69cd712d4735530b96de18ec5a25307a60e18343078ab8a5fb4bf497853098a0e142c2878a3aa60f30f430c8ad6a5fb14242868c56a5f332b42888c42a5ef32b428a8a5e97a32f442828ba6a5eb0ad435a82e0a5e72ed42858b9ea5e329bc521850514b9224612b8890a4a3154492852efa5ae0cba5edc6b10d6a1acc5ed52ed86620ccc04c92d6a5b7025c04c8332a5b312fc95752d785920b2c01852bf86660cc404c8699257d216642c9298a5ab0cfc39152d1850a092295fc35722120ccc954c2910e414a761978a9b0d4d4a661ab8722a50b0f2493cc38d08a149de3588f1ea4eb1aac37882c90b661a9a938cb850c762d3a6f4c5ad0c9a37a4712526f970618ec5a652578d9e46aa892c4b30d0a44927d6c5b30b5e3eb2924c6452509) (q (ReplayFast.packedGroup 6 0x5096823829c9baf1bfc3348993893e10c24c2c7010dfe26124c4c3610cd126166eb867091631a2434683f30bf61a3c27c84a109fe06e430086ff0cba509c45848c18cba19aa457c125115d22c603386ad01be23040a48896915f1aac34686890d521ab437f868f115e22c44c48cb3130a183c30c8caf18765094a1448b18d1a1a2435486ad0dfe1a3c30586150c2e32dc4c9899728563102457c6ab0d1a1a2435486ad0dfe1a3c4578ad511622b6c309860715722b5ca15c3f3285313fc2fd84f90372128432e80df284f19c407b8430a84b1aac3568c3b07e632ba9a2c3f90a0148ae36683069eeb18ec21d854d1ee947c60f89374a33b1aec9a24ef79dee467433550719fd23dfc16e90149f7706bc0d4885894df0cb43ae90708a6b156485c4399873214d422b4a6da1e214f2530cfbb0a1647c2234c46924550cd6122833494434f9c5348a610d4228841ce88d70e0a190452583a923e128864fe86dd14de29b417193e714d2185479c882f10ca2882a04d4091135288636b86b506ba2882530ca610dba29ba530cf5127ce29a446b8641149629b4a128a3b0c262982a12c6590d8a508e1f985faa8430d74171508d83e2027a530ca3b074a15ac45586770b164234530541f8c8e1752a0ec0f503954f662b383c909c547c62718a549fb34f64018436189420d827ddc50b097e295239fc6c70b2a1c8a06bc3450d6a183c06b873f243d3ec60da91f09d0b158429e40d7840e035a73ccfb11d0a39e27d8cfb1044a08847dd4fb19f6208ac7ec4f85833a06847c2541b837a0d747cb81c31215506625f94178d9e052427f54158d5a1bbc2af870aa82715b487554118aba0612a07cb2703e22a02a06d399071a02026e0c4bf1b8120a62a584b50b560ea4743843b1051502e6c885632813015c2715407868a0af418c5405829205c2a01c6450bb55006084810d0a7d38060ea82f91c01475e24991d6a10f00ec1c28461210e4ffe0718078a7fb0a441274fb59f6a3efc804821f1fd13ed67da822d04463f4a7dacfb5044e3eaa9fdc35f0e454fe62ac8826a43707c458941f38096486a01fc03f03e64682460c8c101bd4fd6118807ca6ef00e403b531b8436085c1789126a59300ac095527fa6f204aa93bc4991f31490e28f8184a3eb48143965195870e122c1f2514d806a01da892c01b2249450e15e831aa24b00b41ea50fb84e20a8286bc04b03fe07e432385d2a11f07741468214a01746bc02580c922fd3fd602490d69f6f01240984f4d99b632bc2838cec8c3717847db878f107a186a79ac00d00261e323dcc38d265d167624a84890b390b8632187b884c30b94170805f04c13bde14a821a813f3bdc33a809e9def3bdc36b4d138d66344a6c7c125154b156493f4a1381d20a6c03c49d993b22a124f4c4830955277628a92b293b3213c5a6860f0c2a18645a48b47165e274e1f986cb0b5e326c98c83c723ea18024e6c5b507ee1802389c6b30c9a1c4a170c2e105ca068c8ed49c78932113a4e1c6a50d3213f24dec9bd1426141c507450996b62dc42848a1a937b14542878b52937730441a28bca936b132c27f49b38ab649f2317c5ab105e211431785c4933301649d6498f8bca1784810498b84e64652397c05d0e5d25d604c809504c622924b6c1a5064925a62488fbc92cb122c1c383e292a7043c48b4951835605940e5493b834a0502499c55f2299243632190cc920f0cfc98d490381d201e247bc7d3075d23762a892dc8f4b0adc93b46c1824a3bca1bcc2b706350d3e28a8dbe81af0af417040d58786422a069c0d506f21b04367890d056a17fc36389e90dca035c06989591a8a38441a789750b2e046c2a989c90786273431e90b886f3035436386cb0d9e1a5c2ff80d701a6095c1bc89dd120e254c3728d451c2225b42cb85531392157c1e189c70c7a13621bcc69701aa1e941bc88c98ace138a1bcc0d504ae0de449d88c911ba18dc92a48dd81aa1b3c363869706f2095c2ff895d11ea154c37284d901ae034c2af85971c211e9612b86c706f2257437286cf11ea17fc34486970f4a24ec2a988dd09b213841a748dd8c6e495446447a5873a095c8d683c90ace254473f8637219623221bcc5ff0d8e1b3c06b80d31a8a38441a78597023627241ce83c306f20ad43d2896922861fe23d2c55f0d121a5c8d685532592274c37284d90c6e432c46e437991ee4b2448140d59c2215ac36586af0bfe03543d2837913151e9670886c70ad61abc1bc8999115e183c441864d131d0de62a885071549035606b86c701a638442cb86c10bfe03144c9855121f6072c36086cf121a0ad436389e90dca1b2c4ec8e110d121a648d6806700ca05c41b98379024a42e406a8637066214bc38540d5921a27a406a80d300d601a4499836d24220d143d28f351e9a41bc2f28e249247156426e48d9a23a1bac15b8687104e151c89248b38abe14f22ffc8b30bfe213c4de473d8e7a1b52317d24303d208dc13245ff8bfe26d4359937724f617fc4da80c5002e210446c8643055a0cf45a591d10c9625944dd85ad0c7618bc11b8d8e91ff192c5a545ff8bfe185484745ff80d601a42ff900b0c96270c4dd921f10f2217c19f884127ea23fc776892306721b2c034806b0bfe192c3008ff50d4626cc19793f7846e490a9fac06b00d2019c3668fc90d460c1a9f9c63f0786) (ReplayFast.packedGroup 6 0x3b6a117c22f01ea3932117c5f71dbe3ba40708039082208bc03c874b01f21e8c87d8ed6a917517c76c4d57834a06847668ecf1aae522c7264795a2ee51ec53a87951dbe1774a4fd46507d1527671f824ea9373b6489c8ed0a9331784774549784463ba2a4ac06501ee037aa49c09104f646fa6f8c7c71be1524676c82ef1d99523e1f2948d8bc63ba2a45cb151dae03b4115803900f21d2c3d1874322ee522c775849b12ca3b82a45ced704564792a44c0f51c16393458a822b007252122ebc3711db1078601481d501ea077400e80851dd2078421385d71ce2521c60f801d01ea06f48bf54879da23b5c131822d151952160758078a9070df476c547f81ea0f74a3f8429011252060b78ed8a8ff01348518ed8962b101c77245338522126c2288d2b005e14cc1278b15049151f61778ed8a3c7478c042439989320e62a3dc2eb1db151e62138982a2b702448ad5477844e3ba2a3ac5e5092646ec8ef83e500261e0aa39c0ed0502089420591d69a7f06bc77347cb8a72436a2b7c0b50bc2089c8a5878f0f9634fc314856f1dc134fe69f8e3389123b8a3cbc5e10f2e38ca2b7c2271dc6177c76f90db28e615bc76d5473834e067c77385391d9d15be77185df1dbe09cc2b78ecf033a0684a38cecd1c5313d4773456f8bc202f429c8ee7034a3b340878e291daa452c3c787f30f9612bc2b786568f2f00040058796a4c73b347099262a8df0f8476c546d84563b422efc5df23ca08c41168e4d0f433b6407f8ed08bbf177c20484850f4246ec1f4546b9dca103477454699db2059ca33ce4d28cb103c77254638e3a4e7aa30c4851dc50f861f0810f1d9e067c1b98edaa8bf0dc476d48179dd2088c76888171db15176141848907f613d42ee8ee71dca1c440d386570aea206c425533f82ce3b62984c5e50706124c1f54dd99bb20de2202c4051d5e102c821440587fe101475f4f578dce3d5a978d2f1267e4c2428b851114a9516e31e8b4ea8b3143c28a8ca4a8af13b42799126a0cf419c5ec5455970e2dcc2838b5c937b121c2584509937a1422a29d38b1bc151460a38170a89f053479b544d823e04945074f578dd21bac6054e179c2e3d5a7b0d44d1ec21184771544d88ca116c7704df5805e078498a83d8859f0b3c6fa53858d56094a23cc09108f125fe071897ea157015c0994fa9809e04ca719c281045238ca6a1cab90a0e2af24f2c12513f112c607584b0859f0b3c6a1465593ca12aa13ec27d0ca9004600883e29ce739cc7df8fe904423a8a739cfa90452088c7394fa99f5608bc73e4e7ba1564e12297c1b50a5e453a73cd34103f539be08a81828d8739e43618fa91cdd1b0e73c822d045e088c73d430d8d860c3295bc0f7130701340424967882a413a4abc957289225c236fce53003200a40fc86de92c712fc95b49618136026404b8333066e1c2435285428a6b049429a447d8c8a11f2490c5590ab615544b086231305234e64d88d3263111f62b383c908f9238637486eb1241229645289670a92258a452c54d0aa6267236fc6df114a185430788e12632239aa25c3c30e554a4621d863b25221492a24c09b012a0efc23b447984f611e2a23c339208d51161ae862a9ed300d430e93ff107a1d3236fc8f32236231406680cf2236026404b92ed06ae3da434c86de9f5308a4118822f1f51510e3a99441a3762592a1fc2c3208d50f698c8019287700a472981f88dbf0dcc36f4e719da216fc76e48b78132025c1b288b69cdf39c47375439819e0344332543781ce117c2555429918a4bb604c809706720cca925c4c70a891fa632287e8a48f19142e9516b8ace0f248b58ddca4831b9c31d855b104d3c1e31c8f06a11b3ce445588330cf2491a836c6f51cd318548464e5b8dda1c2a602c54f0aaa3012728c555199138e6018818125d9383e32383cf24810b4e13580f301590aee2c58d1a823b0aec08e82d29bcf15544134d699cd2169252ec35706ba2312457c6910e0600a404c8019012a411c72d81fc859f22bc6fd837d059d296631e809e859f0b3c0b78a5914ba05444578d1d1ad2379c01b80e900ee1d0c3b1943306e6383a52cca5d059e22bc344868f07fa095ca1484ff09fa127452c816f1a3a108471c4ded81fa04f252cc11b0e061bfc0b880f51f0229640428d89003201346f684d3249622c2689c4f5085529ae24283e894c31ad48e692ca94bb0b3c0b288af1bf5296e8368b6a8d071a0c16848b18d561ab44588a8694b31aac02581ff03ae07ec38186ff1f021f5c13448b183e22d52167c11f059e1aa43568897824a2972167c8af14d6049444b86ad13f207c438082cf073a296c52c88b1147214444c28a6094b71ab4689863914b50b3e35689f903e2394452c86b3059e1a148e74e518d5a22c451c851114aa394452f86b11156296a535c6ab0d5a3db2510ca2114d51c9e3938964a2cf459c3fc4e518e021d7a167c5a90d661b5c728885f059e20ac2e35159a2b2170aa1ac485213342644b2543383460c929f7c0eb27dd12e631c84b8a45f242c3c24d4b8b26352a66fccb3245e337aa16c50b285950c6628922f187550be3178b30a0eb1bfc33491f320ea1a2434790af01be127c27c542d8a2232924c2d075130950ae32590eaa8531a2434781af035613f2653cca70a2a2962a13c5070a1e29aa44bc6ad112d41d6344868f20e9))) (q (ReplayFast.packedGroup 6 0x8bc016870d0e3a3b9c0d08e351dc212342918103103615da113c02707120a0476982271dd10e262ba8edb05023b4c1c494770bae3b5a1c4ccfb07c23b540878ecf02260e2476f849d092e127c77385451dc2464477543899dc60a047698cfb07c23b542408061021e3b3c047822f07ca3bac250849b1dce3b840d08b1507110f960e98481021e3b3c11787830bca1e3c8ad921703420f94773838709323b821f0c5751db6198c76c82ed07c1198e33184990056009412743e589022c541f24663821e3b3c047822f09020a04769806102061dd43318eeb237e46ec07d802b1dc2093c1898f931dce127476f85e5070e51ac1f2466381f600ac250849b1dce3b843318f929bff05f42458cd18a3e1e6e22b8ee0844f066c11382291dae52547264575805a15d467d810f1d9e023c117819f05023b4c03081111bfe48643cd833f005617e476a81d319a138d622b84510ac214fa6ffcdff1dce12347188ee09c57518476f4dff9dc6121427a8ede8aeb15d467dc1ad1dc515d6775810f1d9e067c1408ed300c2023c117887b020646fc40d91bb028a15d476f93091c6a3b741fe93df28cd15d60878ecf033e13d47738ee50e2215d243dc111021e12542498ee721ca3b7a2fcc24f1f820922140d47d050117c62f885f90d4d198e189824e85bf348469185f51dd6124c2ee808f1dd21044a3782de85f700ac10b428180560852117c28104de00ac10a8281045e3bac14187da828321ec0a0422f850209bc07d802b045e127c250849b1dc63b7c7738ee10cc6087416c8b1505f63b3449d887ba186259217dc02b050209bc331821d1a463484087811305f60be476d8fc719f5198e117849f1dbe126c770838709423b9c7718281017e03ec016801b0042009c6918d210bba3ba420483e50fb245f4331831325ae3e4c2fa81171d9d198e11786630bba126c77084a11dce127c76f828104de03ec015819b049e3b5413d8edb06da3e8416c887b1d9908be140826f0042009c015819b01be37fc1278ed504f63b6c10b822f293537fe013826f00420a04016801b0056348c69092d70996085c2fac5ef0be91dce7e08a97066d0a061378021004e00ac0cd8ed304e609e476b8ed50502360412442819da609e476a826f0056093c1408eeb09363b8424f8edf070e12847738ee304f23b5413f8edb017e03ec189832b1d9e3e4c3b991bb162a523a69fc1a707c20bb476d49bd8b3626f2302c2c50c0a422267dc27b1da9240e11289028caf3b8c0efc4231dd1066e771819b090e34fa0cdcee3035a066a0dbc2291dd106b60758ca8833732a40cd81df1da609fc0d68eda8337077c7698ee50cae3ba411481b70002066a3cec3ff0f3906de0ef8ed3045206bc773842500fa1d0c8ee87631c5606dc76d419b8cae077c7698061033646340478ecf036206cc67d479784520a043cb4cfba4c63b6a673c7050ce1212e0748ca8836f066c0db81b310963b32654c1051c99077e0d581de903f121c77141df820a077a3edd47b1db5077e7668e4d0cae077a3d0c4251dd1077e0d68edb035e3b9c0d48ecf01b2077c10b82150f42177416c8eeb175a1dac40f8cfa83bf06b476d81a91d9e1f6c0ef81dd1daa0cdc18a81bd13e5212e6ff91da903b4cfc8bf47db820a3ba4726823103c3078476c47a19dca34fc9b58edf01b2085424887a1029a3b323d0c19b01b2085c10a936b0bba0b6476f8ee9027e10343adc76d242e0fa232bc1ab1c2500360068ed507d617747244653a11e024476a456f85b20852133c06b0dbe037c701829305123b547698ed70122074c13380e91fa215bc2118ee28c9f03ac397461b81f23b5a256c1a329250d1e07c834684fb12143f891bb1f790416082947f1dbd041677481051db203fc768822d03c30df476b410583c212b4a3e810483c33ba4256806501ea078477381af0dbe127406f8295183e19ba0f0cecd03c2194c2ee84ad0c9e3b6c77587110ad6068c772861b04fa20742ba427d895a392476a81e11dd612543278edb0e22207c32b849704fa3b8232bc4ad1c923b5404881e11dd612543278edb0346017c77486df01ea307c76b91491dc50786256849f03c24daa329ceeb095a193c76d8ecd03463b9424a84ad0c9e3b6c38882830cae212c40d85758aea3b8a30dc4ad0c9e03d406c80db03c2085c10a83f3138602240b78de0895b3b4c77480f5095a3bac3298ed72902114c044917f1da20ff402682230c35194ea40947f1dbe3ba411380f50112347c1fe84271da2186e738861a895b3b4c77480f5290651fc76f84ad2902022468f84271ce21edca43464f9db20a4c1758fed214512b624f80f500ca026479082911db6037c1a3827f03523b3476782dd19fa1dac8ab87a1039e525c10442678dbe178c2f08edf04ce3baa1a5ceeb091203b42ee826f01ba0fcc2568ecd00be068c2828ed3051a3b5471e881f0ca6195c31487111dc23b9c1a590da8a0b068c02f82dd0a0a46fc8cf91df001e083a282c00900161d6a256c3f728b90d2e1fb850509ea3b3499785dd0a723b3c2568ed71dca0244137845906963b8a256c26f050e0a247698edb03a60b74327434b833a017c076834b095a144c9f6464f841e458467e45059dd6124c24a848f1dbe3b9c7708ee507e64b0c86d910d0af2162c3ed92f90c9e32a46348ce70a0a32eaa50cecd05f2) (q (ReplayFast.packedGroup 6 0x467ca49800c820702f476982d900de00142b580b51d9e045c0159165043102f667d80051dbe040c77585e5017a3b5c0378ecd045e0466282948a820702f476b806f1d9a069411780fb051633ec0818229233d040e05a8ecf005a00ac04880931daa040c77040bd9952212c0378ecd034a001476f822f044a523405e41038936093c0c08456817b35ec79a83ea816b001476f806f1d9a017c117808f033a02f476982891dae046442585dd016a3b9c24890df0a42054490b83e907d60ff400983830f1a3b7411293df1c9902d60028edf28c2089c77582411db61c7401382891dae02d4010819b00de05cc016801b02060b641b692d724bd040e047806f1d9a06741448ed71096040a120c28904823b5a144c2271dd60084013819b051633ec69482271dd601bc766819d011e001476f805f045e120424d85211dc23b8c90b82de8233089c775806f1d9a067404780051dbe017c1178ed710960a2429092170232126c7708ee305bf0e1c58a83e2823301bc766819b044e3bac76b80b5023202f476982dd1db6518c77380270042037c425819d045e023c02f82890a42208401693870e1a15dc28f85230f350a260378ecd017a3b4c08c82dd1db63b5c05a82271dd6001476f8021004e066c240849101be3e7c7734119800a3b7ca308ed710960462120c84b017a3b4c0378ecd10fe001471540b59096089c77580bd1da601bc766819d000a3b7c07d802d01ba0a5c1488edb1daa0b7418a80b51bfe0462113ccfb000a3b7c24980bd1da617940378ecd033a023c02f822f243214848ab9217044e3b5ca3b8346844f01bc76680bd1da6089c114ced905ba517a113c00504523b7a05ec02b017a089c4258ea51dad089e0b980bd044e00ac1208118844f001476f806f0056124c7758295044e0872114c493023301bc766808f033a040e07d822f233d02f60028edf28c201bc0028173017a0a5467d8ecd033a023c02f822f0206430416f8cfc817b4f3423585fb0d420462002c0bd1da601bc7668289000902f60828e4d017a001416c806f1d9a017c0158b8f211e08547748ed71daa0a4c42582311db6068c71e87a321f502f605e8ca8836f3b8c2438ee6817b01bc0db8e13017906de240800505b2009c015819b036e0324774823104523b5c60f8ed2836f08540db40bd817a02e432b807c817b02f40378ecd01f61dc20dbc1b71da50a2616e82859db6083e1b98ed8800b01bc766822f01f60014240849d092e3b9c7708ee3034a024c0d6919e800b3b8c01683e107f61774037822f035a3b940828e4d07ca0a2470984211dae1dac860828522ae1d247698077000a083a1f2cee500de0a248608e1308421d241c443e180de0ff41f090c10e92041472683e51da60a1476b8e13071105960b28edc8713212c9fa8ee8850b00ac142828707110f960828e4d07c243043a4876b22ae0ff4117849507ca3b5c05c828487cb0ff411781b707ca01e224ac22512060f96002820887c30414726828980de3b3407d8e1302790a160378ecd00be08bc07d83e105120a1476d8ed5034602446818cfb237d0f860108027033634a21c4ce331dd617dc10b42df805615ba140c22f01f600ac8cf824185b20862113c2c724bd083672681659ace3ba205ac7770dc62f72037c22f01f600b40878ecf011e083405a806f1dd60a2c14b8291052a3b5c76d8ed51da6212c18a806102ca3b7c27a8ee71c623b847c9848d22e10596106806f1dd60a54769816505223b540e9822f003603241458ed7044e52341054227844a20747264165841a01bc77582951da601840878ecf052e3b6c1488ed5062a0a2c76b884b016a0374047822f01f600b43c391df22fa37fc8df406f841a089c76b8285050e3b5476982410f0e01bc2ee914b102e06dc726406f84821e1c10682271dae0a1c7698061021e3b3c1448edb050a3b5418a81d302220cdc05a808f045e21ec90182811dbe17943c188171db239340378165145d0a0610682271dae0a1c769810f1d9e0a2476d82851daa0c5408883370c9643943928ee71dd21c442f08c208483043c767820d044e3b5c1448edb050a3b5418a82871da6074c05a80dd045e03ec01691c322fa09040be862919a1089e08981110056348c69082271da60a0476f85f102960862140c2271da6212c1408e4d07123b640878ecf0222044c117802b05de0b7c10c438984623ba2140c20d0192006c40e4227a8ee212c1138ee7092a0a0465443479fee1e0a140c0b50cae1e5c774422790f6212c65480b500c2043c767808f045e46fc27a8edf28ca51d205ac20d01ba03240878ecf045e008401380b50342067c7738edb1a8e041471182931dd6393476b8ed3044a13d476f946523ad08360878ecf07c23b7c10681a11c510836013802103360e2406f8e0b041a3bac1a38ed70912089c07082811da6043c767808f23110f861068eeb044e009c010819b0712037c1408ed3045e03840828e0b162a475c726420d87c2089c013802103360e2406f80e10aea3b6c1408ed302260444087822f005a348c690939f0bba02dc76f8ee907ca3b8471a845708a24274296845927e23b8c16c8485081212ac688820c87cb089c013802103360e2406f80e105023b4c117848b020a382c58a87291c990f86013802103360e2406f80e10aea3b6c1408ed300c2043c767808f0226) (ReplayFast.packedGroup 6 0xc07c8ed704ea3b6c1388ed504ee3bac1398ed3017e041472680050f2a1d0a002c00301f23b5c0028edf000209d476d82731da65224a4d4005800209d476d82711daa09dc77582731da651ec53a4001800e000c07081051c9a00040028e0b00123b4c0068284800b520c76b81051c9a089476994831dae00040828e4d000a51b2004d4611dbe0414726848709123b9c77585f7017900160ea80030192085c7198ee31dd612142fb8ede8003083c001861b0002041472680050456089405a8ed103aa3b4a002c00301c20414726805d000e3b3476d81a3000a46fc8ef91a300123b4c16e80bb001e3e1a004c001020a393400480391da2075400180c90429002600080071d9a3b6c0d181051c9a017400180e1000a1f8c3a180c91c1646bc03c8ed0800b000476d80071d9a000c06480c5000a0244049800b1daa3b840048ed103ae266476e80b500421d0c8c080bb235e3b4a05dc2dd041102d600180c9020a393411282151da5008600181051c9a08a470540098002001c7668edb020a393411580091da60b7445340098ca6000676d80211da602d405d8edd1dc600140488ed503ba024c7708003018a2664768800900020b640038ecd29063b5c03c87430ec63e1a03cc1051c9a08ac00180e103be01e205dc0030c36000c07081051c9a02ec3a587a31dd208c415040bb820a083205ac0071d9a068c00180e1020a393402e87e30e863b8ca4180b502ca3b5a05ac0071d9a068c0828e4d0006038406280c3000a348c69094831dae3b6417382f100de3b4401c822b03be1cba037c1d51be1008600180071d9a081476d80e1000a066c367887f060e3b3c1618182800f000c07c8ee5020a39343d080071dbe13d47738ee5020a393476b80211da6000c070806f0fe23b8c243859b095d001e76b80211da609cc0828e4d044a001c3a19177230251aca46820b00260f9a003c1051c9a3b5c0108ed3044a000c07080050336001c0a7815128d201f2003c1051c9a3b5c0108ed3044a000c07080c5018600146918d2105b21b3c0038ee709de3b9420780b500f201f4768803b036e42dc6f88edc800f09cc0828e4d044a000c2488e0b162a089c24a80071abe1e3a010c00501763b62001c1191dbe08b4001849d02063b9a001c21d1db608b409f81191dbe01ac0828e4d03c2000c769822503360084766819d034a3b3c77380971a8e050477540219dc604fc08c8edf00063b4c0f081051c9a13d47728ee70842166c03787f1004108761168119043a3b7a116cee3027e046476f806b03c2000c7698273020a3934112884b033608bc76a8099045a3b7401d841704521cbc3a580930f463b8424b80df05224794775422d845e3b5404c8ee3027e046476f806b03c2000c7698273020a3934425805d03360e2c11691bf01263b8424b8e0301be3b6c1488eeb0696000c7699499032108b61178ed501323b8c08c8edf00d607840cd822d04820fec70180df1db60a441a54241820a393402e81e11096000c769827302323b7c24b8ee1044a12747738e2f23c108be771813f02323b7c0f080031da609cc0828e4d044a212c02e809122b646fc2ee91dd04523b741c5822d1f464524775422d820a39340f080031da60ff403742298076105ca42421d8346069ca3841b7800a066c0a8814f05d23b620a0c2671dd104fe771881f1dce07840018ed304e6212c0828e4d044a04fc0068edb02323b7c035848909063bac770809b1a8d04fe08c8edf09ea06da08ccee303c2000c7698273020a3934112884b08161214a4687288007000c14a92e903c1000e0018ee2820708a476c400380d2078414c81051c9a066c77486df0462108c06f822d02323b7c2ef8eeb027e128424d821d1dce3b8416c8103292205044b28003242e1d34113422d9dd2078414c822d1dbe17dc337422d8bba041472681e10462212c2ef8eeb09363b846cc87df0f460a8a114cd3f034a3b32113c40b290908668938216835b01348bf413f85323bac24d8ee109423b9c58a83870126018c0d6848103aa07747688ed504e245cc0818d5682333b5c425849f092e3bac770821703aa07747688ed5045a1cd2081c1a5034e528205ec19b093a02f414380f91ed502f677284211a46348476b84f528ae3b3470983890e861d8c10c821705b20a4c09f81a31db502d601c80e100f208ac30d406f844a09cc4258005033647748ef807d092a054470982d9029d008642584ae801b3b340d19262800b00b40028edf016a3b3c00684810922122c7738ee10a72115a006cee3000a3b7c05e8ed3162a009c010806f1dd6003477383611dae040c0828e4d291a262a081c06f1dd602f4769800d1dce0084013810506c239341128ed680df040c76b806f1d9a02f47698cfb045e001476f85e50231040e0028edf017a3b4c0828e4d28e63b8a05ec1051c9a040c2ee806f1d9a017c05e82871dae212c117828d1daa02441498edb034646fc8dd8005293e3b7a081c0bd050e3b5c425806f1d9a0a4c76d81a3051a3b540488280817b3b8c0028edf00de3b3407d802b020a393420582fb0bba0fa43ee90c1042a0b647c387da801b00ac05e8ed3001a0a4c2b780bd1da600340378ecd034a02d4767822f01f633ec8cf80911daa0cac907400d9db6001476f80fb00de3b34081893b0eda485c8d180bd1da6069402f822f19f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e45594775a20a1dd266ac125023e289a668c579061d212e263858b230e1b1c4254bff8d822ffa664d12509d1329e13f827b1f9d034e069906298a31a6427f42d59d260b5241fc83f1969118e62f898b18a111760928ca6847f1a64348869f0d4a5272057c63d0c7602bc231845d1e0a3c7472a8eff1df209fc11f4ca98b263832653c3452225125624a85429947049c094803099034b6c88447338d6e1cca133c2c704cd0f8608383e092c71ab44b14c218c2a47c260fc0e927e91ae637286b897bb15646d94bc9844a38b25e1c48b21c11e76242879c84531664114420f8d96083a5dfc0f723c52d8e2b39358962b057c7fa4af381c64532170c2ad05c12b9e01a93fe939b1b2c4e6496d82aa25b24eec64313b918d62af863495bf1b1c6a54ac9897e502a53ac69b0d26508a1b3c367255129b631c907294cf12849c14a2f8ab24b4a0cbc559032d277e3778f4493bb0cf49d549b186724afa4d7c5b11f5926862a58e6a933b0b14844498b8ab24b924c4c61315e524ee8b18324925303c46b948b3897e22cc0c2492380aa4462489c12b025e015c4e4436f86de1c2a481c5392169101634b8d6e818b0314202840f080e100475640c5818a240c20d84131d69240e81e84211d550316062903e914f426c80f44698aa60ea4283846890ff1454926912290f7162c2af918b258618d2425c79909f9207e10b8e450b66175240ec2b112dd206e1588670846b183c1038234902f04a41e284e683cf08440f347e18a9e05ec99b47df8b5e37723edc3f30d9612fc27c47a38c92370a3d0c6ab20ed1e6e35986d68f2f1ab44ef47958792326a3c6c827110250ac33747878b0e072448540c5818a413a3c1c1ed1a5d041619e81048eef04944914775824a15640c947719cfe0e743fc885f11b221723b5c2c3022a0a923a5c6cb09fd1cd667f814e8e6716b432685e88e53044416645ed877e422a2c8c9890ce113ee260890f0dde1ab46c885790b22129ca0581091c220e3427d87c90f3246a41618733136d0a4e27f810726dd0866180830305260862118c5a9046114862908722872312fc44d84e300ae0f540168391071a0e2c27c84ff037205848f6814f0bda02047a3471186a20b0c6e646e38d6a4692357c3570a424a6233dc58b23cd19e61a28b2a8cc7052489b820d27164f0232bd38122524e22329c485095518a642a86f7105e1ebc34185c48c371ac44ee45e58a2a36aa2f0cea71b55177e7348aa88baf00242fe45c38aa6361a2dcc309224115de35182c7058a36148454575833616e487f8f8c8adf0d7c39f890a8a5b0efca0145278c0e1acc8e7452186fe0d843904505a22a22043dd880b0a4e0c6a0f0c49903c112560c18189036a14f222bc457159a2b2422b83a3157d115e69e8ac887d703c405843e78ab248821f2c47f0ac2115c23b43e182c21f8439f814e8713123470443838e6e19ec2e1436d867a190ca0a434b94da37121a3c10905f706a40c242f181e20ba602780ac85bf2b1c30a8c6085bb18f45b042a38a0e36b2150c32b0a6d0a360258086851306ec1714285a822396a140c64120f509de31c892884cf36f46ea8351021e392418342418c864952118c3a91d0d08be1e58e04841719ec84041dd8452082c3598cc303ba0b8a116c6ed097e226ca0c84e30252049c1fb938b21c507761148adf045a18dc35a8229177e082c1b5899d0bfe07743578b5f1a963604336422d8452082c3598cc31cd24f9c6604229841607743c2421d8cee19cc2ac89128417077435886790cea33241058ccf15ce18540f882d10f5620bc2e2863d11c63202107c5b507ee17ea106c055009605c2105c21d0d62083435a8bc90d6633542d78ae70d5626c44d786af0bf60fe41f98c4f0c32082c816820f1935082e35886b319aa0fcc62783f907ee26c435a8bc9135e1abc285820b1946016410784bf271637f42f8421d8d621acc98c8cd4841b1ac43598cd50b5e4dc2105c50b041612fc651420b8a16276c65141dd8d62077466486b10d66335432e865b19b2083498c8c9b00b216bc35589b10d6a2f244d786af0416083c4e6938b043a00c40fa8b68843b052c9c991c92455083e17382112272503410e420b8d622b9c3598cd519b2083498c8c9b00b216bc35589b10d6a2f244d786af04161b4c30c8c4f07e60ed47f88df71ff64e2c10884cb1be1082e35886b319aa33641069319193601642d786ab13621ad45e489af0d5e37f410582110bee083c10ed3931be1083e35282c3058e0bcc9b98c0f27fa060c80a8ff9062a3e72105c6b113621acc66a86b5179226bc3578ff1139a4e2c105420d8d62333c3588ae70c7219e430a81f120e5082e35886b319aa0fcc62786b51792448453385172059077632c81dc840b1924131826d0e120cec91e847a83c30e3422b41df952e48aa0eec6b319861acc35a8bc30c560dac4d089a5245e2d8c15781b78c8619c20cdc02d1d750596a138ca682a7026c24c8e1e82831c1c1bf413f8352507208cc15302323ca40ac8e608233055c0aa8e56820b0ab41bf41039d8a3b243888ea8818b101420b8eb6817b01a403740bb856a36fa05ac4bf27b101e61de91688043191c2ec400f8d2a1a5c6e9400da6b63382005c5590aaa32aa004c6a30d2a0bfa003c487034e1f8a002c1090309000e0ea8e4503f64a7464d40018002) (ReplayFast.packedGroup 6 0x347e2af8dc89a0712141f14ced8c7646925dfc6e927d52eb615a8dfe97170ad437490b888d318f42344afd80d601942184af78a9e0d0a115c22b1d0529ae260897a8d5f0ce41ab92db0d5d259e4b38a6b19da185c6324a6b8c22182c62f4967958a2bdc3048afc92771acc35a8aa28eef1a8c34c869f0d4a18047ca846a8ecf0a3c11f475b8d561bc493a926a8d3b1b1c65484fe8b6b16cc0ea85d486d70dac39f456f8ade0d7c2f944cd88be21ca23ccf3913464d2a131d20f04c505be0b78478895b01240424141828219aa249cd8f196111e61fc85f700ca19bc07b8287010a006471085f70cde2efc1ba93d6889f1bfc33443e99ac2464c2b2876685ab025c91c40ed85aa3c540768f0885ab03940739006852b0f5c1e986452255000e025800304b703d404242598806259a125d04920a60ffc82e42138eee049416a415586760cba077c6cf09fe3a5c34e86a500df4cec7ec40038006075403781d501dd04f665184e681ff1bbc35384cf01fd044e11d84c9251503fe266803080df012c0ff85af21ad017e28084c70b2d000e02f804b22fe032471b81d50226012c02f917f019238dc001806503aa1b7c80580ff08a61b348f7938526fa01ba089c5af03fd03fe1638e7e80bf075402f80ef9d4a4e24337405f8096075403280030dbe03bc02f842701fe39c46c285ef270a4df434e874a81ff075481481fe80bf109c07781d500ca017a077c0030dbe109c0ea804b00ca03bc10a9197052a03fc12940ef83fe050c6c2405fa0d61d2a001c04b03aa07fc09e861f00be000c04b809501de3cac7b7818d1ddd03be02580c322fe0a540a491ae80070ed409e8295235e07549c485ef000603bc02f804b270a01946c281551c02044c0408ffa82ab36149c485ef1ad64df209ec04b270a0754032813d0496085c9d180cf01ba50340ff85cf26fd04f60ea9197084e012c0ff80ff8b9e3aca077c1d5009603bc09e821501ba07fc1c680fe827b0e340ea804b0496085c06e81ff01ff0efc22840ef871a012c03281d5275a026c9c28295235e47bc9c58e55077e39c2001c1d5009601947228c01050e000c0ff824b04b60ed41df80ef089e126c84b40ef8096017c600861f03aa07fc0018e45049617bc12c938500ca2e2c2518f2b1dde3a440c68f6e80bf187c21383fd03aa03bc8478c01042a402c89e9197052a054402f80ff2041017e2ee805f027a12142da83e92376055479e8f4304263d4a0aad43301fe405209ecf652072417ca1984930eb503be30f842707fa012c9c281d500ca0b640778f6520ba414471d81551bda07fc3b683b50ba20efc90b896520b2026c9d68d031caa40a48de821681df0b6421383fd03aa012c03280ef1d4a392410b93a32712033c06480dd22fe05440ff83b5077e361422880fb027a415c8068ffd206a122407681a308f104f609e848500be1db48d1921712ca40048079037042703b425640ef87fa177407782130b6b1db490b8a6a8427092c2f782d90c3e012c9c281d500ca33f468f815103fe37b46a78e911e5d03be12585ef0426177416c861f084e0ff4025938503aa019471390531ebe03d407f815503fe0ed42e883bf1cde3a447d2844f033a2eb43b687f3242e413424180ee889f026c24d844f1a06395a077c0fd20a60554032904d1276415425080ef035e35e42da80e71e4503be07794371e4524ee0aa893a9d230ed404b8d85022e3fea737c3bf076a055471386cd026e02647268d031b0a3fec8268301022e120c6a38fa51f0a415449dc5230b3624ea2daca6b1ffa40d4826848308f1092e366861f084e012c8148e6f0bf6092c38286490d4216d427283d89cff36140ff4e6f9cde39c602582529cdf40a42138e8c821b04348c14e6b835e1692730d18321561762612c05103fd08f637286eb1849074e0e982790479396e2ac81252549395e0348031042e085426788fc9cab126c9c48f99099e17d2726c49b08a138f604c91c0865306cc1948e6e8b8f16a40f885c69c6b3a9c36a4d338d5a34ca719c3571c630ce41974635804a18d26afcd5f215138be28585071669013602683d89c5b131c27e4bc38ab24b82553d0c31a292a7e54f8aa70a0e2a7244fcbc3113e2592715d2890281355e2b2847b8ce211ec0798e288a6f191c6ab8c891b0914be29b90f10a5e1392714c47b1d2211d270fcb790c7a2d32709d34f16f1383631e89d88d7f07c4853860b0d7d382e0f4920890a3126c7cc45c78c16171a281d3d90d4237720c4c189229e4a0408b802d01b60fec281431b8f76202c18d868510a138260da914e82b7144c0ad4e058236226a6fbc4bf1bed37fe35a91509bfb447c9084ca98d8e0e2c65483fa9bef138ca0c8dc107164e726e9c4bf11365064651838b09c5370e28389d09b6703d40bc4d998d66183c36b4d2981ce34a26c3c11f145514162b685049af7160ca274d579aae174a6b7c6a324c9359e0ee91509abf4e7474b477582f604943ba4d57925607dc2ed4d4b99124cd269fc17b252e4842282c17b0a9e1412697c0cf271634ba5c6c1251719348e0928d22839b023c291848d039934f687790aa9a5f1b3c8c29452891f123c8cf4d2988be120c0ba4d239ffe274244bc11f112d34862aa8c169a2339bc883818294db0adc0f88a6c9a071a8c1639334997b33a44c58cbc99f7262c56a4cd9955e)) (q (ReplayFast.packedGroup 6 0xab44868c471a66151c0bd8ba59b6208dc1708269174303c49714ab998be00543768941174218dc31e8b3d157230ca5d0cbf10a66315c2aa86f70f5e429c5624b9b8c6e00543768d3308d2005431b86ed171334cc616863b18b92c762aa91a48ee316a4359877095fb0e7408d8da095730cf469949998c1e316a4aec39d023613aa4acc6c9061214824a7c1f115892536a0089129297156c2aa8c2a9293164c06f4945928a252422f845b1e1d252680c84651e25251678a902508c2406a4a1c35d03fa0d7a4a0d3e9002924f60e487e8802b005449cc3570d8e4c4c2f9873f0b160d5c97683390b22090437f89b114de06141658e328afb0ac42be492b856215be56f856e8afb133c3f4935e850b15f4142492381e602c200bc0171c790b5600b82d481df005c07740ff802e03fa357c0170d5d01be00b806e827b005c09e4113802e044a3adc0170eb5244600b8dd29217005c49148f5802e328a29bc0170a6d235600b8e2a915b005c6974899802e352a331c0170cc51e1e00b87868a43005c2904591802e1642116c017045915de00b857682a7005c0a94891802e434243ac01726b915be00b856e90b3005c6f8484d802e2662425c01728a520de00b8ffa906b005c71c482d802e24aa408c0172835203600b92ee86bf005c1af47e9802e242a1b0c01706c11dd600b93ac8ebf005c8254741802e352239ec01727151c7e00b92d68d8b005c8d846bd802e1fa233dc0171b0918b600b8d308c43005c71045e9802e380a2abc0171c4514c600b8d808a57005c6bc4525802e351a267c017220112f600b90ae81bf005c06f4031802e00c2231c01720c90b0632188d6802b005416086bd0d521bb425e8561098e162c9038f5108c61514961918a897b212c00a44638366060c2678d108583005416083ab8ac2212a160c017002a14cc16089471876309c620863d0ab6215461f86c70b162b7c15d93fb1ea2192c1588c3d1096181c3828709285d0b0600a8559097a118c2c58f510a6611a439b886105821a5c634896709710b0629982c107564edc37142c19e9e30bc6298ac10c2a0b0225ec0150aba212a234c63d0c7230c2224c64921990f8e325934a87574bc433d8bd08743162c796439f8aba1d7a18bc64925590b062ab83a908d219d433b86211d0d005600a86410582446c46b831718762ae45cd8c3d0c163c1c61f4317862e0054160911b07420e7a18bc31717c90e8632088d70eea2e7455d8c490c163c1c625439f8eea311a18bc2c1002a19042998beb17ce2aa446b84b517da0c5c88d8b88862f07c42d482b50a6249ca160c2411662005c00a864105822b7c1cf850712b60c5a1cfc01704ee2b7c320894f062f206c2b742c184822ccc1208d2316390a3e12793fd051e1c8215fc8d718910af62b28641061e11240788f911c52007c85a42a38c722cea13bc5650ebd073e36392d4802b1b740e78c27185212d46168be30a6600547a8856b186218e43f04015986612d42a58c2d127a24e42998c2f0b52181c3598c310c724af425c887510de23541518277008a0e84408883505820afc32580150a56179c90b8964839f1cf431681cf0cb20af45a58b32857b196418b8659113212d42a68f510ad619648d38533073e18545a58ac3087616ac292880d16120af435a884c873f19648d386c50e3e2e9435a84690e81073e00b862d039e252c61b8c4d1892181c3598469188a2b7c7be41cf8c5a21646208c3d0c0e1acc0e7831796962cc20e7cc3f0b5610ec4a089450c7a192c23c934b073e0eac421882d106e36342f385e9039e0c5c25e8015242e0f8c248817b1ee90c5e2a68533062e4a4242cc4b510b231a463288910c9622665a58b3c912316ac21d854d0a664a449a5856b10863cb45d382bd0d76213242cc829096a2164363871e90b30ea431e853318c616a4359915908d20af462a9445174920a630a8607158118b66238c3b18ba18b462d8659105118b625a8c5f0b5a1acc316864b10532d2c59b462d887618ec2a68533252218b42b588431e5a213415e8ba08e834d9462a4479887611e239ecbeb17e22f9c5f283a90aae18f45f7843b11321cf47bb4317909a15ac15e8f2d173509de2d5853305461d04325831704ed1c7e21d83a910521c7c23c473d8c961e149cb42a38a660a8c3c28c2a8e4b1acc8d245338dca14cc3738c6a8d2f31049b08c5e8a671ba429986e7189514ce2c585328cfb04946134533a62619f2142d2990d121a5c1ab8725067246d442c818102fe157429e82850c8214ca33ec6eb0dce2fba315c58b09f917fe2af8e048aa30edc464425784224da200bc84f002d034e08d9150817719cc33e873c80d720b45df401795fa005a034c6411a65008e3528c50802f22b457e895901a62bf400b89430a1e363a00bc0d304ae2bf401188f5002e17fc033c51500cb1ad405d40178ac6008c069815100d2019418880171ce5008e57e80d3004601ac03384bf2791008e12b89430a1e1b3c6b589110aa2008c315895d0d6221f60908f1a8047143c12b833f06ba2574358887d0ad6008c84989488aa31b3c035806900ce384427f90130d4a353a069cafd1122071c0698afd0bfe250c2a8894d2589034e06981c715fa22426b5c06900ce0b0c1a88306804701ac0338de2802f005c01181f9067a46b400b80231ada42126a7c35d060d) (q (ReplayFast.packedGroup 6 0x12740b7810282874c340a1816319450e4636683f10bf64c340b1843084af01340de86ad009a1b3436f83d506b20fd432d8a7b0cd20e440948127112217f412b85fb05e60e5447a43f58dbe070c06f43d5809a0c2436686df057e133c32d85d704220f540ae88f506020fd423543d5809a1b7c18482bf099e196c33483918e0a226a15fc7e506fd013615f812f00990afe15f85631cd60afc1c883b78dbe33cc85d439187221b7c47191d10cb6133a1c8c04d03360afc1ea819b0ac61ab436f90bb1a62072486c932f02561cf49b6922b010213142f842bf857e01346de81090482244c1d942bf857e013409786410cd2196c33882b103c20d6c12086df0ace0e448a2847e8723159c35686cd00ae137c1db940d0e7a34dc2fa82fe857f0134a108c2302360904318843905be1ac415f8c550db2217c43087f7162a1864309845715d2494456a42bf88721b3415f835b029a12fc3569421048218c406d8c23009a046c36f819b27321d2c1c887050a8e19a485c82b3016d0e4625f94090722212a1a5c4c10abe0d2a21cc04d057e44ec1f985f7085a10e43c642bf809a0afc09748c18cb60fe42fd42bf897e01344609421026a066c615932f19ce0afc2cb4ce7833612fc79f86df01960fe425e8f890e0a138a615c04d026a12fca1086cd0dbe24cc9a184f902960fe409584cf19ce502258acfcd0e6d230602685f7025d1e369bd8fb7085917de1f984bf264e2c543a541e18dbe133c46080de809b013432086df23e619c433482b10cb6037c0e0804d0c8247cc33882b10dbe19a432d80df06b6192c0f094210d9a1e3416f8c551a1e15ac0a689c30a0217dc183478d809a190433882b1077b0fcc9b641df8c722a42026c241077a013416183510f1a15e40ef478d804a129c1d9404d877a090431881e128421b4436f8c23185615ac23d804d0afe160c16f84cf0f1930ae36f8d690392070432d8c2a974b1b7c3378a758382133a1dec3bd048218c40f0942118e24d4c16f8c5523d527b63cc924a801b3444006812513d911ee2ac855b21a90f1606380cb0b2d0ef60f083d107e64c9c07a936c83c307846d043b385860d440ef41e184820c741de81e1076619042b3847a87670ef41d982410c6215aca1082df0dca226c8cc8547174a19a21dec3b30d9a1b7c25f84f9289e46641fc8d4a8767368436f83b3078a1cf43ed831d077a29d4679c1c906ea14943374a75a31e29d467943bd877a0c7493b86df07660f1439e808119e70fcc4b18cf31d2d077e6de8dd52502077a6a7ca070c2a29da6a5c4cf0ce1352635686a70df613926a3c6ad0dde13043534d43888e1d52697c3c51a5e10ca69fc6ad08c620da698c3c5086601242754d2f8092139a2ebc6cd0bad348e29e87010d4d344656e8615196933ce1f986df02964b044484cc98c6247aa62ec33d04d5261637f867085ef07249b6404d8dbe0fcc2188429130a4b04628804d087245fc01789cd099203dc07791ef05ee21d2616c6df01be03e433743cb8ace0f2c27284e3076e23d21e5c5670986118c47a83cb09d511a6616846918b930961328c2504d1328e02d889098b71a8427685fa85bf0b7c30c861315f1040e81981031c8e3f0a616c4690c7630b21eacac907a917be2fb85ef0e96053417b89df23f131563688c55286218546a14c5799ce169262ac6190c26142c56a4c518dbe1904625c591061d311e35885490ada43ca1eac3d5228130ee35084f11f9130e648584e89857197406f478389821e0a5f8c3b300612fae79684a1234d2f9e1618351250636f25f2c14b01dd2f8e2bc92fe974f153c69f4ba5904e192c44090ea973708447e4495986ba25623c1c6ad0dde1e0a5c4c50715a92cce37286e719e52ae63738c1a929f15642ad8c268e831d04406431b868a4f842b6817b0636220238bc33d00d116f62b682b50d6a4f8438b9147110216f48564941a23a4f92486c5590aaa30e2463c5791c5919ae382866a8c5f18e4317487d8a1e21f2431c34520de474c431856b118e450a38bc56d0e2d231e0b989328ee705ec2a787728fc304948a8477390de474c43647718ab2153c61b45df9c7e093225dc2c3037206d41f1c773060d01169408306802b1b7400a86ad008a317c25d835705c60f8c4d88c6904722e9c56289671e0d08e61ab83390d923cb411c91a687c7011400a84bb1b4630cc62f836d174a31345d38c69056a10ec4a782d10f5621141f18b4a8977011455c431f856219b215fc55f0a8508e65378dd4808b011400a8da306722e6c1ab82e3048208e4142894b0a661cdc43087f916710a161208b368473368c2b1828513623eec4bd8185000a3322022cb89008a0a8c5c480450dda005419e806908d101160228239174a3cb42c58b32847301144a08b89002a0afc59a855516122ccc2af8238857f00541b6864317ce1dc415f42398a662ccc26084d8808b2e2429985df121a0d7479691a705c615ac3258ba502f6153c43788550fc21ed48e9882f0d0a14a418f80930d02231c59d8b3904723dd43039117097601142e24ba59e5a190c7298590921b177c5c48533121a05ec2a78b0910de474c8a1833f05c64b3459c490d8bbe005435686ed0c860cf44868d330a8e05ec156833d0c862e922efc5df17132cdc376801517c618dc19e8b8897c72fac59b80150d5a1bb41b68643067a) (ReplayFast.packedGroup 6 0x1b7c2ed93c50cf52166006885914e718fc75049f583764d0a328c00d10b202f4184863f0dbe15dc32849cd9972183c56e4859801a02f412088298c7e3a341e393190d9a07e42da899a8fcb111c4b74799884e000c7f84789a616141c5a046bd815622749de41f38bda1a5434d86a10a5a492431f86ab048219a475081f3093e48fa282c6cf27b913e662992e51879139631f908b1a8217521b7c5110bdd0c069978024841f4b8c13440bd801a1af405e41418e7a3d1a05ec00d041e02f44e682ff06de0c04120863f133213e43c486a10d461a542d98141067e0be41a885051aee041c739831d09ca27d42a38a728a0b00342d986950d461a6c350863f0d561b7c4eb88590a091e2631f908b0baa0f3c9a08d770256151636784bf1a910c0631f93cb13321aac36f811910523dec845873d09c20c044b786931aa50dbe00686bd017a09041b7930f253a02f41b7930f001a083c4e682ff153618fc1c78c71133213e42ea86a30d2a16c40a0833f05f20d447398799274215144fa8a7286df003410780bd139a0bfc54d863f071e266435585d30f6e1a8c34a85b10b6605043f283510f320cfc34a86d125e21e2463884f9274215142b489f506de39ec53945458a8a16247504a9b8c7e266409781188a0b003431f93cb0dbe275c12093410d56174c34d85b3105a242c0a081ed09d20cfc1a8854713ea29cc3078c53189214145f649cd841e003431f8241139929ee9e586df0ba61a842d9813c90531a8c4144a738dca2adc5608ac30bca2aea4fac6190c1a17bc558850515c1275e36f85db0baa0f3c41649cd861219441fac6a307e9266614693df0bb50bfe17f860f0c3228fa17fc9f50c1a28020a0c2ff042e4e241548140911b0f244eb93d890531a5418041db8772422a05ec1db001a083c05e86bd86fa25ba05ec00d016a18fc36892f10d9e1aac36f82411052052c35e828d226e4d043c4888d017a33fc489c37512dd223631f86bd0dbe174c4168051106f0f9494684768d7b1b7c2ed83b90d7920a6367865706020fd69a085d486030c0c1fa83008fcb4e8c9c48e4502811e3636f93cb079243dc2e9874b8b6623d20edc00d041e076a32bc5b11abd19469d285b5224117ee143931a8bdf18643068aea89f34efc63341db83b60f341dc8309029218fc36f873d109644841fac5b52745076e184863f2806174c0ed86a32749083e368800d19364c6402c85af0d9a18fc35586df11820fd410793cb097e20dca06835b1a95083e36686ab07a60e3c4e6820f07ee17bc27c43f58d9a16bc4608c9b263201641e483b907ea4bc42fd828d0f1117ee36f8c9b263201641dc873d0d5616bc366863f11fa4df405e8c3b0606354491543f58dbe1cf418481491b9a22b41ad83f48beb161c39143f191c619041f88d568bcb18ec21d916c8baf238c32086511aad119e3099234885f000c2174439936e377a1f8c64b1ee10f9e87f937c87ab29a42838a5685ef157438542578c76362a0d8c50708723d32077c6070c2a4d342838ad6809b392471b8264801b03bc6ea804d020639241f3800d04ae06c424f82f68363013400680ef04ae07041ea400d836200340778dd51b7a01341208a9b05861bc41ea84a10936127c93386cf030a131c69143d5848237541488dbd0dbe133c4c282390cc9003602680ef1baa39241f38b4b0cde19a415482b10e0a1904124801d005602c4095889b001906c602680ef06a2375472482c31b7a06c4680400d809a469c1ca86e5169603bc6ea8e4907ce04bc2eb82bf05be0f547b6800d0bca000442f846716aa1fdc92843e785860d4498843918ab631ca077c0ef009a1b7c08181c707221ab42b190bb0b221be41f8439181de01340e386df07220f9c3c38f2c87cf09041ca84c5057e0f9c2878caf0873183c56a43e79b56217c88e8b5527ca2c9a1cac39508710e4607782578cde0aa433487050b4a39ac2bf8c2c82871bac55c40ef84ae0134081814301de0f9c120839087cf1ab436f86ed0cbe0dac26786710e0a0fc21c8c04d020635140a184c508720f5415f82df0a2a154c66442df87222ba215fc9ff0c1e29ca12bc04d0286095c07786df04820afc32f836b1e5a133c2b5858b23a23d5c48d8d2b07d618c409785d71eda0f547b0888d14b60f9c65242bf809a09040a1825701de192c36f85d7057e3db421c91d11b560aa4158885f10ba447483782df282615542fa80df1a724b7464e45f58c82036c75045d78c0e18549a6898b15ad0afe15f8e0d0aeb4bec5aa414381de050c1ac835b07ea127c25092a2828703bc0268142898b181c30a8a8e82870c2432b40ef828603ba235c93309320d2a22bc3ef26d910e657c860f19dd0f56645860f159903be077804d234e19a4320810318461c1437c8637089e0f541f8c6cf113634c42ba927e87ab013400640ef809a19bc08182a9089e06f41fa86df07de052489492c101dd0e56303861515fd0e463078cda85bf296c9a6920918210afe6388257001a47ac339867f1b7e353a006cc7104ae47ac006425782ca183c303945913fd040e4c488291312266455f404d809a040c1ac835b07ea196c0a1c3750cdd040e02681c7009a0c2412b82bf05620aa436f8103037a037a081c2410d9a07ec026830928421b7c32d86690bae19041f5839105be31541e881030bf64c340ae81428207)))) (q (q (ReplayFast.packedGroup 6 0x183c3038a8c85b72a3c30a8b7483e71b9c9b3850719d106c665c850719c906060ef849b09f2126c0d883390de2077c03380ef07b6151c0f98569030207a4372800d0da20b6c30784e5153d0b6e27286bc83034c549e28a9b0d46060416d46bd979a141c5dc449b83be1af424d8c7124e200345ed938f15722c0c42c449b80ce19048e88ea10cd20e5424d87768d7b00340ef8bdb0d7a31c48f587b30c1e2ae454846bd83620ce40ef864123a247cc75086690562128424d849f0c9638a42b08715067e320494085008ca3014435e43d5a8b20f5227cc6510a0e27320d8c06709f2077c077863f1d4219a41f784a10862429428040ef81de1b440d882de89f3077c27c878c8f67095c55c8c908f1b31c4611800d17b61b6442f882718e22d04972930a85bf4d3416f44f983be019c32091d10cd23a84158864b093638a42a3856109f21dde29683bf113a11da27cc395077a13e48f5475f969e154c5b94741828e08ea343c5590aaa2ed2306c55b0aaa2b2a2f7cb130c722c5a27cc6b5001a1b6438a885d068a41bc66c86151376504c60344e5a5961ebc3f587890ded136619c8740892741fc5aa41df80ce274c0ef436f8ab2156c5d542ff8d96266a0efc1df05fe18542aa855b16d631445a342ff8aaa156c5458c511509088e2aa8559194907862ac855515a5077e0f0863103be18540338c511a8a2dac9728b5483bf077c54641e183c227641de86b500ce0dbc30a82ff16ee490415a87370f6614d48818b552596088c17281371de10dbe1de86b500ce0034546836f15221cdc43782b50b56440c29a86871dfa2a1c25989ef09b21bec24943bd801a2c4c30a8a7e85ff1bac37383bd05fd124e35686df097e0fcc40b823b0eee051443a436f8dd61b9c17f836f15650ef660d836f86ae0b8a1a7c6b50c2a362c373849283c3019c8e882b103c20ef217fc6e50dce4a8459941e18c82238c32d91d1056206f40f042578c762df2109c5792175019e12b853309f2084c1b7864317c6019c2728ae10ab6183431d82ff0ac61d7a17fc55b09ca0ad435a93b50bde0d3c17f460d84262b0c3078c628bdf13949e58c890a661b7c39b910314f64b2c1e781e900622434a0f40678c861e3458a82ff09ca019c9da436f8bde0dbc2ad825704262b821b7c5ef166e13e4306856306de095c43b85330ebf1cdc26c91030d424c5c965460d84ae17bc4a5836f056a21dc27c8b370c7e14cc10987372172440c96581e9262a275c08f890d14150dbe12b836f0c1e30b22f7caff166d0dbe12b82131671095e306861909f2084c00686df0ebe190c12b856317c632249e58b1515ae118c57d8aa3159e266437386b50c76156c17f85171b15095e1098103111a0dbc3068619001a17bc57d8aa3159e155437386b504ad2236321888c962b18fc1e491d1213e22743db475f84261d7a55cc6d91572217a57fc0b509f124360a2865689f3084c983890d0a66084c27c8aff0c1e139456182b518a214d431d8ab695ff243427c8533042600345d18c63056a314429a863b185d13e6486821309f1243610993070426003430c860d0a16491455144f9a60e243497293b309f113960068a990c1e2e8a109c24104261392460c34b063921de597863b167513962728b148fcb192469946d392fa3972208d3951d3e104480f460391ea226a272c24115fe084e1098c9b079e4c6436f863f0b5e1ab436584bf12de23043eb9285268235dc3f2887488bb153c63e4355898e21d2109c60304822cc45f19319193601642d783550c062f8c98c8c9b00b24f9c2d7800d226e07e427281d526e2192c10986d30a0e314462c8b9f08ba2fa2109cbe32632326c0f4839d001a1fac10946038482180c30c8a868c0718642858c3886ab18fc3558f5b067235dc9069341226e21dc71884e506aa180a61cc2411871084e58382b7042530e60068a7f17c64c640f487ea841f083c1324c2d801a2a62615c6b5056a04842878f1e97db0ad429a4be384822cda52bce5d17b1224628b850b14ad17f644885fc966f2bfc58aca830c2a2cda57fc6190c262a32578c37f0aff06f4267442f9c9215fa05ec42f1fe1003605e800d0dbe2bae1b58adf06d2207406f4abf899614121b4c3690cc23e5a1c7c3bb071d29ce1e492468f4f162c3d34899894e4b0c5f148598dca1b9c67a4799805e1e62414c647113101be2e7806e8f3300b400f91370c8e21622bfc217050e099229bc6b317010e3e2d783cf1a7d02f600680bd071e1b7c41485370afe003431f838f1d1a1b3498c8799264d15fe31f84cb02963cdc2bf8ea09053003405e838f1052115e53981c708ad266647a90d2871f02f4006838f0c7e19a433885630d56071c1588999157e29cc24d84471aa52b5e00d83cf15ae275a55fc63f0cb62afc0f043e3820e04241f14ae1956e183c6174ad7a7961aac36f85d30d421a6c34a8c38958314140954abf897e35ea55cd24113b10e3e120838e8ebf18643068a8e871f003405e863f0ebe175c1c7802f15710e3e006863f017a1d7c2eb838f0cd23e8c750857f1bbd2ae600f81f91b051d7e98c9137263218fc338889d1936016436785af11821aac36f84e50ebe35c46ab49f58e56157c4fa84fc837706ec2cb48598dbe19ec41685d28ca333943078af0817b194405e885908af032c22b4ab1842e4e248734a9b8c7e) (q (ReplayFast.packedGroup 6 0x25bc67a856301ee02244c184eb010933fe416931499eb25bc0e3863f0d56158c368831119e70d246a944eb825213aa49ec1c1127933be323826c86e7191c3558f5b067a24a40e081c906e600846b186a3066133a695886c099cf14cc4a591e899cb03d44c14cdf8d822c22538c50714e1337636786a709fe0bb40404cd985a60ba4064824e89b301147e04247848e1362491ce49266102c605893871245089e1138b4109ae2d0c31d8b6499a349c48f447b38f66310c2878a44974721dc2858b409433283450c445d8c7a2c2a0efd21f10ba1ac437281df0c6246920efc45d1746077c431847a951b2a3431e8a8494f729ec5944cc981ae2c2a0b2c16523d125d606680c3019e03447b5917f12e91c965b7863916d503fe41680fe82cb1c940b24cc38c3e10c24bac6c312e930ee1128c3a996332c48f44cb98dda38fc1474cb18d7a4692657c55b0a9e31fa652c11b21ed087e7f98fcb2786087c6ae90109247248c3364181905a060215fc63f26560afa335c7e9099e19aa651c0db03051a5e26392ae8107030c04144f9843a1a5a272c18b04061c820d9d14f036606d4391447f88fe013c055847501964a6a113cdad0daa13942ac84f910bd00e601c8226992309ec13c8fee9917516c5bd4c898cea4aea63dc5590a9e2d4235ec6b30d6a1af263bc63d0ded31d6332866c874f1b8c5974259a86250b466f424b849631d41d39045080e4102125c24b04b2410c204903e874f104c200905085a70b4c132421d843a0e9c6594c738ab2153c65048cf9e2e233a1d3c3a3074e323210ec3a5074e31e205dc0bb04390bde37782f698df153c2aa8c7a98cf4ebc68c833083e71b940f94a718a1e29c260ec6eb183931565ed86d6928b13c4181493f813602544a2893e87af0f5c1154c539a4e216a5f1c6fb0dde1be4040940d17c52f3662984fc87af2f341eb47718a161dc462a4c638b623e8a630c38b218d31662918ebc884b216c69a822b98b208ac2128419083e3ab262dcf611c2e3d5262cc22b18b2106c2098ec098b33ac4210904498ab49f43d94c5381b6345a625c02d07ad30f627187050bb1105620a8a050a2227f261dca8b12ce2a4a61cc4bb0041105628b851315dd08ae1158c39082a105c7634c399d7e107482e4c2f8c7e16cc2ec440b881639f2616c5632195055e7f281571ee5306e327872f01c63c52205cfdf08163f8a607d3fd169508ae824904308463aba112c22b1d2a39dc1128fb884573f5c1158fae97ef015c1eb4be388fe34aa5e6c38b10b52eae06480d9039509461289322882310445e648a7914e2eac87e8e9e97ab19146994bcd9d4640ac2059020977319248654baba02e0ffc74c4a53a0463fac2f19030830f05ec0c348c78d9e0524463477194a6145c3b84141905a050227cd24109f12e962ad854f16852e8e2ad8bf6973f20ac4208f3926724d2a5bbc5590a9e32722a1c4c114de0e342a14a218a9e330a10ec21d1b59208e5108a708b4314442d0882320d12d8e3758736824f11f48b58ddd024e04a44164a9f9cd22a7a59bc11b1b712cbe6e88bb6963f18e431d8bae962b04945ac4b03824a2b6257fc6c115b10e0e36b885f10c220ac1c1462b898e1b1c3154afb8dd61b8a570c5d90d42139a56bc025098e3a123f0c6b50fc12b3e04c809504d513ee6a284fb22812b2e66882bc957316b4326919c9547190c7864a9b8d324ff4193872094f718ec58f48a5921e229253ac55b0dc529be260939b1265297e18e89c902360e748464a0d8c7628323f0c2b50fc1275e31d927c93a707c496549cd8b5e258a4cdd0b50049266631d8a8492cf15548f449498b2a252232bc015188517e62a986e2866f17e419b44bb8b5e195a18fc641063d0d8e1b184ba92c31b2c62d494386ae250a081c10312cd082e339820a91c707544714767802a31820edc5b103b50c9e19387669257130c5b1481f865629ba116c6ad04590d9e06c83668de70a1c40f420b8de6082a471c01d1be923562a69290906b258441a47a98dd61ea23cbc7972719203696d880c90eb047c5114797a72238bc2888b5288d7190c3cb41358696114406d813508d50f663e3805707b1216635387c709be4f8a40bc6410c46312a3d9c50b0a2e297a1aac6ef1cca0d523c6c54f181d1dde2a78e508e7f308c8f446678a9e2f022f6c5551621175e17f9329265911762ad845c89f3153c63744e58ab231da262c55f2895126e2aa8bca88f7156c5d744579962262c66e43e58ab62932033c24100cd0ef61e187b6872b1ad43598bd482ff05fc1ca85410d4a3ec21cac17f0a850b6e36380df1ab2165427e406785b6019a1c8c1c30add03be39f87e90be5019e03380ef0dbe0d3e40e856e85bf1bac3738ab2857f18fc29683bf0bda474444e85b107c9077e2ac839081df03bc03382bf001a1b440e3831103bd0afe2c2926c83bf1b7c0ef88d50cce2e920efc6df14ea19c2077c1df057e18c416f855501de0ef435a834f1b161b9c57d860715e90afe03391d10dbe24aa0c0c67b2115019e03381df0302115c0ef82bf07290ede65a850f14ed0afe03381df0302071c2eb86310dca1b441db84c5077a11ec15f86f70f5e3bf21dbd0bb0dbe164438381c90ac639ac0e383b7001a1b449b68311093a133c1bf418183020b6e0ef806705b603541e18db90b6621ac3db42db85b6) (ReplayFast.packedGroup 6 0x1b441bb92f106e64f1460743738c8e0cf4136835106e60dfa1bbc647067a09b46b081c70b86052461c418b8da202bc3cb8071015e2e8c03381c711321ecc93e8771129d02be98c80af055a062a0f3c6f105860ce41a88e1b0d2a3d1a0c5c0af00e218fc0c5835d262a1bcc1be80088317079c05782b1011218fc0c5807100ce1aac1bb837b07d6151c67943eb8e7e49c435885f486ef18fc355837106ee505447291c701021c2c2a383eb0f221ac466843eb86ee1b3c02241e780e20c241f593c503cd14de184871087d701c40c58661037a1e7a1bdc33906a237546de9415152e0bf694082fc831702bc156818a840704bca268f66831701c4057818b040618fc9e282a90bb2085c1ba80088317062c03880af261e080c1bd82b10552085c1ba81cb03560bf20f3c35d234e4e240f3437b84064c3c05780710552085c148c3752701080e1be80ae8317071c0c580af01f20dec03880670d5618fc17b898322ba111c8488f2d0a6d079e0049314831702bc0388dd525a24c3c61740afa63202ba058d3df0b5e1aac3aa838f01620b140f340b18d9a080c54b824d0316177c0f1860509e248aa057c0b100e202bc323833d04ca09b407f91a71e5a2fac14881af0a5503fe07f83eb0d16191c19e8265020a167461793a68d170c2432387bc87d7071c1ef40ff8c8e1aac3788c2d0c8e0cf413680ff0d2a00849d48d72815f02c403880af07d61ec41ae868b053d1ec61f587b10c7e1ef23d8c07101620f7c1f5c0af016201c41f58071037a02c4330879f9bee157c0d946618ac637da1f5c35d0d1637da0d9c4bf0d9e05249a1404586120b0c1a88dbd124601142af829e815f01c418480b100ce1b4433087b1119a1e7c79686c906ba0da4376863f0d560c243f08901282a3d5c0d983eb212212fc07a931b187608940578a849203062c336479f8e120a7c03845378f3e1ac429b429f897e226ca04829e919b01c4184863f0f621ef23f0cdbd04721ef65d590c918e91ec6038830907be02c23cfcc23174a1e462fa91a48cc318fc92993ba8beb29ec90e8a1887bf364456484bf053f066c560424986a24e9a072c29f01fe1a54494802081670ce41a8837e816302c403882490166191c19e8265053e0744072429f861203969e28bab049d02ce03880b1049202cc9e2824d03a20fac07241d1a78a4e943519314816718fc0388309278a093407280b30bb503960978067289a00047988f3b1e82074413880e5053e1e7c8e187bd14f9092636783390492191c13680ff9baa09143238267067250fc1a882c30d5610bc8d584d9060e03fc051895084931b3c6de8dd506720d441618e1b152e0c241839281098e49d4113cbab049102c631f822700e21aac2ec86a30b660f7c058833d23fa0992058c6ab00e2089c2ec86a30d2a1a6c35085f50432052c11385d90d361a5435586a100e21a8c2fa8219029202c22fac5f5044e1aac03885d90d460f7c184812f01621a546b7914f0b060622058c22700e2511409785d90b6216cc03380b12752022402d80311242233c91988f08beb226403843df86720d4417b837f0672248c1ef42278c7e4c3c1ce807100ce511444c91c72752260c6b989dd15621b0c1138a948bd74e2433642278d623c0c42f87f7044d170e9788d3d061250122cec33d125209b2290c35d0d9214821efc2c306a236f49408d0085cb18ec658407187be01c41728c8700e20b945a0806724fa2d7431f881d26561672172c2e507bf27741b7c81d1ae61eda172c5c30a0e142c038826106de4f1403386d10bd649f41ef881d05ca24042b7857c87bf2f441ef8ba88bd72c24172930a8b8701c4130836f258916860928e9d23f61b52172d3190c7e19c498a881d23e619a4120869509d619944a1942905c916764a1942901dd15f693e8b7289d7127c0e3936c87bf4d8c3c286610686093c17043438f0a4d8c0fe893c85cb17d42be426180ce1f8211ac125200907be092898b200a1b9c5e74071877a01c20f5c0f704d901c6038864713ba24a41788ae082472adc9208ac280e313ac03880670246144443b894a824701c427580672616252a038c06700e22c2c36d885f24822c5a038c0670d6a1b5442f84eb00e2339c31f83df0686019c35a86d510ce20942a985c30ad6019c2f586e280e324ec09184eb261621dc98c80670d6a1b5442f911d259607ac0f786f5056a21743d88867104a21943c882990b4223345a48207046a3bf408e92f505ca01c41308283034616746fc493b80ce4c6449d86d510be2a149208a90824713ac0338123129613ac31f812300ce1b6c42f83df19ce26641a1c5550686259c86e86e9282a2d0a4ccc3df0aa6019c36d8867104a170c2b58067024647a42f5c6e70dd62ca431a934887bf019c36d885f09d62d149208b6e8247048c43b84eb0a224c2a0e7c51110ed048e4cc887700ce1b6c42f911d263218fc275930b039e23345a48b0b0d660ad489892cb00ca047409181eb11760986103885d0f62219441c85eb07be09820e7c0670db6219c41293190c7612942e1856b16fa2c5c36d885d0f621ad4898811b063a2d941038c4725ea073c938494b95c61444299894b0dc62c22571cb11168a156c35a91310dc6046c374831d16bd266603384eb263224ec3068999234a1ba433f86e722a2046c18e8ae29333266454844eb877a))) (q (ReplayFast.packedGroup 6 0x156411a44b78d6a18e437386e32262135445541f3830e18e437381f3096e1ad415a8b1d0a6a2d4a25bcb1113162c320f9cacb0c19061e0a9860d096e19240c385670d5a43345ef91551c0a44c20c3c4b702a607cc65e85bd030e217a2dec6db0dae0b0435e41878c1a44740c389d315fd07ce0a985bd03e518be32485651cce24f45a545bd8d6a298489881f1160512de58b91f714c10c7e0a98b1b247629820f9c90917bd054e90f831f02a60cf4306864903e621921a2c33d0c9207ca18fc31f0c1a054c90f885f0f7644740c386c114c2274c0f482e1046e501c56c8da31565061e19e8bcf13162eec6d1836d0fca2e540c38bc4863f054c3688b4b0c9621e419f8eb90209054e90f885f223a18340a984b70c5e16ec18f8c9f24fa18e42f7872516ca0d142de44b782a6183490f885f223a12dc317cda30cae487c42f86e527f218bc41346578b7617bc360907e896f487c42f911d10ba1b9418f84b727f2209c2f688630c5f15545a944b78b7617bc360886320fd0c7e90f885f0dca2ca459286391bcd054e30686410aca12dc325831f0cda188c7148153243e217c3dd85bb0c5e195c57b817b10da17ba32bcc211511054e15481528c5f2c8c2a7927d0c722ca20a9c153004912de30685650c82487c42f911d173e071c25b46238382188c2b28641063e19b4714844b099d18a601681848c1b019c30681df03d2027c31c8a611761183603385fa8c0b13a402a8d0b025517ee0ef81e914b117e63728c1c874f231c2bc83a68beb2eb45e540e581ca0a9a1d4c3a909b50e0e1c1895d0b85170609282d70b8236d21c1c3830cea19cc1a045e594d23bf45e541bb893a06ea2efc1bd036502ee09280ba8b874014339867f22a10bf62dd82fc8b3b078c54d45438abe150a2a8c55f14dd15060168abe8987130c2a845058dde436c25144eb8dce179222ec4bf13e90fae3758772839b06840e643e385960f8a1efc5af121908e611c8dbc874f157c4a6831c871f17ec18341df80ce077a1b9c3a723d10dbe1d084d8868707c453042df8a161682121c6ad25b1077e12081de83cf090c7dd852b0cbe2d2a0efc1df00120e3c0f38343284218c41b783730c1a0b7c8b38a8e86df508479691a70d920ce4a1f8dd51b7a0d8c13387e9103e47140c287010f4d0d0e0ef944503cf0d0c1c781df00120fac0f38a8d0c1a0dba0f3c1e71cd10dbe5408afb14fd079e0f3836f08b90e3e0ef800907be0e3c27594210ed218c40a191a50d662dd2275cf2d234e1b2419c943f1baa36f44ac881f0d5a04bc7b68d4c871f0f7c0ef83eb00120e3c35a8b12871f00243188769071e46921f5c6d107cb0d5c97686c70ade1abc0e1831087bf077ca2283438686077a1c7c6eb164d0dee455885f10ba0e7446c41df8482077a105c30906a204120f9c2ad117618ba0efc00903e6077c6458e691529080e1058c892349077e0f981df001200341018a8506e718c473442038c7a26ca0f9c00916f6077c004800d168e18c44d941df80ce077c00481f3151a2a543728a8b150a17e453f41f38012077c10181f3191607c4105875f0c5107ce00481df03e6080e5bd8b4716d6154c58986e50c621b8a0efc1df038e080c54a41df83be0dcc00481f10416322c58d8a75169d0dce0ef800916f50dbe35a91cc85fb0ea41d2865683bf077c004921f10be447417e81e720da49f217ecb550d822c4a101d21f10be44744f78efd14fd077e0ef81f3a43e217c88e81e71cd1077e2b186ad0012071c0ef9357243e217c88e927d08f63bf41f241e793a611720e8cd9b1b76088468e418b812e026c2a04165914e24fa09ec6ab0dde243c26089c9133a0e3a07fc14b043103960278cd8815f12fc09e40458d361762004c913008a0ef400440719baa36f472482fc80134c64057804500e203fc07283a10ad21bb4355863f103a1edc2b78009078e34dc4ba40ff815e062c07f81f318e2019c1b789dd0f1205920c5c18b00ce0dbc4ee8202831702bc638806701fe44ac721863723d103fe03880e58612002631f9315278a2ac400440af808a01c4a2280ae81630ab44b740af8c7e4c6440e866909d63a82022c0b100e201145f58f2d0d920d7437686ab0c7e4c6407280af05621edc98a86f3130632a4351800910b60c1c69b88cb037219aa072d31905c2041407289dc815f4c6431f80b100e2011437680af00ce1aac36881cf031603fc44987e110f60a7c09a8f570a8e0dea0c5d31925e20c240e840b180e25114022c0b1055a011209ac4bf077614141bb4045816218fc98c82a9008a036c3328668808b01c40c580af06e6079c98c829f0a8e1bec022813518461b3c25f8893039e019c9a1814b06ee0dee6d0811b20090dde1e783bb028104d6460831d13920e3409a437383ce01c40c59319061218fc1bd83091b8250646fb8377093a1c241adc0cd06b62bc20f3c18b00e2079c2b19319053d079e98c866081ff01c40a480b389764c52058c37300e202c498c80fe81630dcc057807101660f7c4498045097e02c414f87050f7902c62d780b11879011636786f105860ce40f389cd00890f7e059807106e60fac6c88ac922820f7c095802701610fae2b18dbd038229ac8699409255502ce0388373037a071c0598377a83206cc96188c0839f073c98540b3861202ca1b9c18b0c8e0cf413280af00e2) (q (ReplayFast.packedGroup 6 0xbf62d28705039247cc299830f03be07a4368855d0a8e42ec00a88fb08d2037c0df87f505f900f618790bb0b4a1574145806b03be36cc5d0822b038a0e8c2cc803d038e04ba01ec0011eb2316c7b18f651cbe00f47af8c29186210f474584b0874708ac0e2830f0b4a01ac0ef8ba1051636cc2ae90bb0b3234f402c885107a600041c5826b00ce3d7c7b18f651cbe00f4242845f0962143c613426b80ce3d9a115c28b061e01ac0ef8db3217608ac02c842484570c3c145806b03be36cc11541c5851642ec0e28125128d071618790bb0b4a0a2c33e806b038a18ec033893d0a8e049493e8c4283ef049461b406b909e01aa0e2c125187d0666629822a80d709ac0f4828b0b4a15742a390bb061e06642dd84f900d631fc1e88c7880d742ec187828b033216ec27c826b03d216942ae854703ee049431e8ca100d607120fbc63d131a07dc1d4868125be17220fbd305038b386465d4199a17609ac0f4828b0b4a15742a3830f08a613741ce8c9b0eb2066444b86bd037e04940e2899718f21fa437584eb197d0666135828b21760c3c0fb830f217616942ae828b09ba1d641ce8c9b04d607a42a383a31866319426d88490a1a04bc16b87ad0efe066404e88931ec114361878c3312b606fc0e287e918d231b421d88ac87470c3c85d85a50aba0a2c26e8759073a326c135864b074625e464984db0ffe20ec4e8850d0802106452881bf038a1fa464a8c990b5a1adc2f34759994231fc1d18c4c89bb09ac14585a50aba151c85d87591942313409284db0ffe137428681c714c91d6685d826b051616941878759038e225a3acc54709b61ffc97981f798822d6c0fb8db30849136e0f4915e88a713e46668cb307a312d4092921284d70a2c2d2855d0a8e1c2438290bb061e192c229884f09f20f446468ccd196612d40928d7509b602743fd8b7904d6211411b908319e10f4618790bb0b4a0a2c229884f0eb213e42ae85470e121c1432587750c2e07c41e8477595a22b6c5728125096a35d41d4809d15261fec135884527ee2c023accc5f158a14cc6198c410c7a07c472d44538516169438293190f6e175469392868517071c14580cb093e4db2145c5a50e0a19c4187845303be0a2c07c884f038223cc06f445398ae03e43ac8059038e114c218828b093e0704a1d80de807b00d401e8e5e8eb3315c21981c708a51d1e29c89c68d270074964460183f6366c201cf8f16f100be00f88cd0c02350c00f802d005e10d43ba88f90eb2100c09c4601803e233401788d911ca1d1c377869b0d2647bc223891d21b623e430085e3055a2ce2472c6f9171e4f3c10a48d9803e04e4466c6ed0de23e0404280cb227e2f8a465c6f7192e4692463c7f7223a4fe42e0c5590b812306033927c9177019c91640838032020a456c63b19f1229e8a087b2913307dc0fa8030871f1a54351838f2619224e31f92931c9a371a33cc679163121ee5028e3513e51ca60ec872890f31a9c85b8115109910b6961842c80a7016402982a6909707c45414203801a080a40fccd3178e081c57247f580ce48da17ecc6d0f660bf23f7cfa30cd11f862a684ea8f7b07a43d447b1a6ea1e360f4878c8f4f07a43cfc6b525961ebc434879180ce1b5a3c6c52d03bd1d9e27784f7216d13ce27984ed216d194e24887ef1f651246241845b18110ffe1ff865280231d8c8bb849100220c8217ec76718d6310c17e8d09189d07ae32181ea85fb00543b382fd18691e2600d8c4a8eef15644fc41eb973207ac044406380ba018c74d45038a0600223b9d16b00111dc68e682d68ebf1b7c04d809922f6278a1dac3c7076a1d7c33d405b80b6176207fc6cf0e7a03fc018475f8296195c45682168e97191c2d981f50bb1118e3508e0f08c50c5e3778561062d195e36786568e7f35dc4164725858e4982390c3c313b51c462b189108e0318fc06a8db927961d2a0f7c12503de1fd44e8413d8dde272409e8134824f049c00443cd8dca1ba4667405b80b620b21dcc3b9079a1cf2379c12519690f4627c83d11f891bae0928cba8d7b049465b468b8aaa2bba038c35100e21b345f34687824a2d6a33fc1f12579148619e85208cd715542ac8b528cc312fc4ce89108cbf07c44f74657858e4f6a317c19b12550926134826d03ae0922306c14d109517b6295826888eb159c23a45bd8ab631ba2c7c54f13f513560a491a706ba44a49c093d526d6505a264c4c9006112de6728170870735142b38df686f7466c8c1431f81b2036c332428194e24bda11ac58f1e9108a60fd81de83df05ec4d041879c0a2eb20a9c06702a618340c3863903de1ab42b38229046a192486682810d6a2f4c2aa8382850308a430682350c9207bc2b386ad219a054c0c3863911560e743068567070627243bb423583de18346d182290c1a07bc2b381870c7208d435a85ed070508d60c3822903de18e43738281163a2c92114c60d03de159c356818702a608d4324833d219a1e8c17b860d0ace18e41c1878d0502153c11442818b5618e41bd86d6846b07bc9f4831e83cf0b840f389dc83e70ce41ab92db0de20a0434492990f0e1c820f7c1870c721b9c0f981ef0d6a2c7478384b715a507be0f981870c721b9c368868703de2ed454f896683df18e40f741f38c1a07cc3178187046a3c1c0a98add030e12dc11ac6390dce08d47348a9c846b) (ReplayFast.packedGroup 6 0x36a42cd8fe7093a06bc9ce90c7035a3e2c68a90c10e922bcc9bb8efb1f5602542798603039506b602b809702121b14878411582ea39f47f181111ee6001c7ee89c927de1d0c3b1811482eb03e40acc039095904fe01c841308423f7473e8057010904467f28fe307523f947f1803f1fbe03e400384f51fce166c0ae8a3a807f3f947f18039007e04442cd8fe7035e05740e5403f807e3f8c07c8f73027e055e8628e7c827f001c7ea90c1022b34541a38f8a807f3f947f18407090a0f7407c80070072243c01f8f730a0216342c480df04de431473e80eb1aca4fb40d18f8b1fb60d4c878403f807e2722088cfe51fc6101c07c84d1000e28ec28c815f100a3f5473e40f987fa3f947f184d1000e00e47f486df01f235141748efb02220fb447a8115100a1d24579813382d239f208ac0071b4a36a428c851b0b36077c2798fe6822305a421840f99a8a03e41e18fe91fc600e4370936d007235cc77d800707e611a45268a510c0e293a07ccfe51fc6001c7ee8433139210a484a8fe108b6292c2cd8fe7035e5072070cd151f15031e2068fe8800f001c7f140419ac22ee48c94007800e05445cc80071cfa01047998157009e4362020c0f91cf9001e003804102ae39f2003c0071fba054401c81ac8143117c84c40419df606ac0a880411a2e3ccc9d7806c80833bec0208f330cae495c152806c8083001c7ee803f80ae4362003c1510072001c1fe8417011239f2003cefb08ca0e7401f8041000e0dd4050400786ea3f6c0608e7d00ba119407384ab0fda031c0e080c101ce023426780e11fd60a0c3f180070346067c7f38f731f1615ec94040e186c200f2063c1511cfa38740d5815681433f6c04b809901364bb47c58fcf08ee0c5448a4041807e39f477d804108ca1d4c43940419fa6107473e403f9df6119402080a10032012c0248fab1e663fa42df80c71fa63ed48d0803f0ea6004c47b40c788ca010406080c70fa60ec42698fe4818f119407381510fe212a40c68599027e3e2a050c1510141030624484871fd60d847f340a1807245fa036c18d1f1500e601c8753018e0324065852b1df603d473e803500da3f8c07080c1099a02847ee8fe108b23e6201cc0391e66031c06480cb0a563bec07a8e7d07a2477457980f982b23f9201cc0f501f201b401c8fe7068e3e2c0d08e7b051e031c06480cb0a563bec04680f51cfa00d407c8fd31fc600e47f3848707a2306c13a82711fb60c9c7e7406d80720a3c3528fe300da3e2c29f87050e1215840788efb031a3ccc07a80f90222015402b8e8f04da3f742328a8482230a3c0368f8b01e23bec0c68f33021600e4499813280db102421e828f022a031c0c1832d1f9e02441948fdb194e00e47f381a7053210947f180391fce121c14786a30d321a941e880e11b4a36a4036805d006a193c69481751d1e3f8423288791fb900e67f180391fba0bd407a8e7d27de1d0c8bb87630f9a1e747ef84f51ee6044468a8fdb1f1650cc7998381868e147c29c8fb31fc10bd607a80391fba3f8c73e82f51fbe032c06380c90a563bec23283fe85eb13d40ab4039807202fc07a83d10196031c06480c31cfa14ac3108efb1fa639ec01a8a1280733f9401c828f01ea39f41c0815702b20bd43e48f32870300e473e8111851e0f4406580c7019214ac77d8af30e861d8c0888f731a2a0ca47c54111851e0bd408881c31aa900e614786a30d321a941e88fe3019603240618da51b523f6c0788efb01ea188473e8fd304ea3f94229819f03463e2c7b984f51fbe127c579874322ee340c4b283811fc21d1c43c84590071127e0a88159275e3ccc161839688a739f401a8fd3011a0f440708bc90e5d0a3e20480f51cfa3f942298fe309b63f7424f81571d160a3a24fc49f01ea39f41e8897e89b7127c07a8e7d07a2136c4bf44dd89063f8226dc49f0186032c22980c90c4203d473e8fe51fc636946d4815702b23ccc08384f709ea13bc3e3890b00723f7a24fc4531fc6116424f43ff9fc603841ff87f123761e7201ccfd31f5600e489991a0883b477420e449f88be3f8423287b91fb9114e7f180cb018e03247f3848701ea14ac07c8e7d1df63f4c22983d11fc60384703841c88a7114c7ef80c70192032c7f1852b1df61164234c45f25863f82229c0c70192032c7f3852b1df611a47f08453018e03240658fe30a563bec07a8e7d090e0f44070865510e511a67f180c70192032c2958efb01ea39f41e894430999114e7f180cb08b2119493c8fdc807339f474780391f5510f607c8fd2884b03d473e441d97922b9a204c0f11df50f467f18fe50753107c7f443a388123fa217ec41d1fd10a3e27a8fde84d716d4994424984920dfa111ce69155907861b480de801731c448d828f04461bbc2a3826b249e0784005428f92361bbc2a3826b07b5078683681e084d70cf4335422b819a18320bbc69b23aa191c0ed941f0ba60efc0bb889d12dd05de37e822b010a4adc064817704d108ae377928f1a8507261208b7e838b047c3be410da41e0da42ce8beb1e5a0a3c27283070372075c29589dc80d73db40a98896807b08ac0e2830f0b4a01ac0ef8705217647cc0e4803d03820bf406f849f04d604348d442fd804e1b7c8c18f66807b16942ae830f110a01ac17e806700790bf62d28705074608ac035828b093e0bf464d8c630ba5))))) (q (q (q (ReplayFast.packedGroup 6 0x189c86084431bda0c8468a943305b23f9c7c58fdb012e149457682a11afa0cac38d8cb880bb3f8c22c80111fc2117c22d8efb12523f72023c0d91fc639f4075805d0072011c7ed81a327a2030431694931f9d011e14b85570cdd00460088efb0172011c0368fe71fca00147998007007202b42368fe31fba104c2cd84d30a32001479988010ec625b403a40b980da02e47f3407582763dca036c06d00223bec236847100ea00147998fab1fca3f7426991691fd2176c37085bf00ce32ca03ac06d00223bec03a846f1b4a36a412f4075800a004477d806d08da3f747f1916908b200e405580051e663f9426980430826001c02380511cfa3eac9f787450fa226041d8406d80da007c997406d80223bec01c80ac80230014799806d002202e47f385391cfa3f9403a8fdf081e06bc24c80e31fc625ec4a990bf018e3dca03ac01101723f9c03a87cb1f1501d6002818d1e6500460088497000a3ccc7f1818d1f1602fc7b980750f963f9a03ac0e7090e01d2074c393092e431c07489171c5a0612074c393092e431c08b87cb09f9038601c947880233f947ef8fe3080e004206ec96d218625a2008cfdf1fca001479980071fc6039c0c68f8b017e3dcc06380dd1fce166c00840dd8a7212643ae90be818f001c2cc80111fce14e448b802d2169004624280111be502fe0d48953214a043ca0885a481733f940028f331cfa00dc00389bd1fc501f6393807680eb02340028f33000e00e407e81a51bf209bc16a403f92de1f5c98a403ba7de488c248400580fa00fc01d9141000a3dcc083807d1fba3f940968e7d083602fa01dc0051ee601f47ee8fe5007e16640038749100a45040968e7d0836147403e80051ee600fc05c8fdf228213d40839183061e077a002c07d1fba001c00281091f16031c07c8e7d007634ec03a40c780fa3f747f284191fd1001603e8fdd1fca00e400283fd0836042a002c0051f163f9401f8599000e00e468a876d2182201c3a4851909a2044405fc00701f5001603e8fdd000a3f9c1a389c9025e05a473e8fe3090e0372002c07d007e06d448b875d000a3f844ed851f025e01f47ee803f0b3205a47f186531cf902e601f80b900fa450205cc0bf1df6031c05c8f72818f04dc1ee807d1fba00fc00385010af2160c0028f8b01da3f8a05fcfe31fca01f47ee8401007e166424280e901ce09f425440a1818e3f9203ecfe300fa3f7c7f280070072101c05087f123ba03847f080bf1df62bcc088c3051cf902fe23682e8814301f47ef80a1017e3f942038485007e166407c8e7d01d612a422c843127c503e601c8304817f3f942038485071a4a9c7f080e10fe204cc01f859901d602fc08a84a881c33f94203944081433f7c7f28407090a00fc2cc803901c20e342618fe11ae63bec07380a081c3137c2688fdf1fca101c242803f0b32001c28c8801100645dc3f889651fc246a42bc8499138e3e6c22c8efb01ce12a203ec07d1cfa109c862407d9fc601f477d80351fca00fc2cc800701c2116422f8fe1212a12c424385791fcd03860038fe5084225fa03ecfe5000e3f8c0708e7d01d6108405f87f123ba4ddc03e8fab113a39ea070c0570072109c04240bf9fc600e41748fe5007e16640758421017d037601f8599000e03e205fc45908da137425440b9820e3ea203ace7d000e01ec57980dc807f00fc0708fdd00ae428403a86df1fd101d67b980b9198601d205cc0751fc603847ee811107fa001c05f80b9090a03047ef8fd3084e3fa473d8e7d0536307a08ac45f1df504460888fe7035e03847ee80571fc601d400380390716109c24e8fe91cfa1b7c07580df04de4fb47c58109072e091c01841119fc6121c7f2859b0ad603847ee805700ea00fc8508f73027e04540888e7c822b0ff408a413f834a001c3b188151a2a15c47c5851f068d045607584870b3637ca088c4270a0103e69f7874d0fe603a460440e19fc603847f384871fca166c003803901f23dcc08881a51f160d1c0d4851f039615c40b488191cfa47749f7411181c23f9c7f28fe301f23dcc243859b000e068468a80ed0eda3f7c41085710a3e148c86d8fe081f300e40ae81ab0395038630f803900ea0e7407c8f731fc6001c73e93ef0e861d8c3e6838101c103e621f8d1281db2a9c3ce40e98072116423282e91df5037677d8e7b113a39ca03ac0dd1fba3f940ac8e7d083603a401f86e104b200ec978800701f20b6432b814922424e043b58fa923060dd47b98f8b01da3a3c03a40f982a62b140f8837b1f5503a608d803f0dc23f946d381110f2e18dc06e8fdd1fca056473e841b007600fc37092f1000e0ab47e9815d01d23dcc25d807701f21d0c3988f8a82234bc400590b9264a0acc8908bd0821712b473e40dd81ba00fc85540fb95e63ea477d40dd81ba3f7c003810702123dcc7c58d152182055c0038fd51fc5037602b803f1b4a36a4682838b07a611640888f8b215600ac07d810b020e3dcc06e85af24d103760ce838b000e26dc1fd939d1a4e3f8406e84811fce3454291876522fa189c0be84450626093c5764111807e015c90040f98212398201fc11b000e13447f18fe501f204447b9813f02ea39f4075803f0a32200440287630e9234545799377244a063a01fc03f1fbe04541c584e109be3f8c0ba8e7d01d63f9407c81111ee604fc00380391b4a) (ReplayFast.packedGroup 6 0x2c9460b8b91040e1ad4307888725ea0cfc4928035019d03b60a980eb909e305a073c1f1155903861188c10819f305c0a98c111832487c42f911d172244c496586c1023607a43b98032818f377400440c1802e266a05fc5650f4502e69dc85d4814f0b0c26c403d8c7e1aac01e85a30b2219c404d84a31aa502964d28971125a15343d4403d8c7e00f433440a18b621762012c0a526a1005e2b08025002e19048ec81fa80fb1aac95c406d83ae4b9a01bc0370009018e90d8a7e80c348ec5bd40258c8215840318061004a1134481806d1eb501ee2018d8880ef197c50a406d8e061a44867406380c201b403140758ab21682036c5390049018e320801700c24b9c0f281e3004a0e6403186410dde19a438e871906621c0c3534063802e0184320844d004a4b9c0f28a97089619c475088db03ca078c00e85610dde163431680f312c60a549a840618c82097400b85610c82496c71440178c82158419d8ad700c205fc156806304da099405380170cd9018e03086410ac20cec377870b07b62b5c031825504b9018e156869106762a8c320826902aa029c292866c80c32b5c19d86410ac21bbc29c844b00c61c2c19d8691055a3ec47e090cf0bd2029c030406395ae1134225853901360cec320802b00360b2c41a8fb1219e17a429880a704da158437783db2335018619d864104d209b49a88245109901760f4820280a3019c455404b8d42173c274404782f621b201ac10507220c42001ccab00062ff46de8173058637541a88b530416295401a8cad28421b24724836e806b00340058c83243d000e655800d16a60c4c0098cad0006487a019c24116a5004e1568643067a0d745f58f2d0d920da40d7810d0bd9000e42f87bb223a2d4c15b9209242207a4170823706320cfc082830925d5000602382ff0076000c42786ab07fa0b6432b8349000a012c01a8013001a1e640e485e300c601740308f011c9e3c442b98051230200c43a1803300aa01ec6dc800102422b6a031c0470cae00ec02580130f32226436781d7049a43a48d54061808e000c009800d000a0b642dd83fd00c23a242b9878f107a1872030c013001a16ec1fe8f6880a31b3c0ec8945216d004e01a8047000a0b6400183fd1d4601740098f1900c23fe201ac0030692011c01d804b0cae1b3c3558051105a20a489b81f90e7a42dc18184f10861004e02e80031d46011c17f803b0096001416c85bb07fa075c90a83b51e32407401a8ae704a2421c3a187452012409c8c087d104e6082400983af08b210b202ec05d029a052402380031cf6012c32b857706ea1cd202ec04700961b3c2bb83028097011c00282d90006025c04c808b012a026c36f8f191d463fe48138f9d01c609e4025805d1efe40c40ce8101091d01866968ae6809705241fe8003008e0bfc025800501321b7c7fc82791d46025478c80e3012e3e7404d902700c2213c02e80370ebe45ec27a88a1205a40bc28a81cc80bb026c36f902701323fe404a8f1901a2033c00c802900060d2402382ff007607a43329449116e40ac0fc845f067a1e844b989150a8e18943d4404b81361b7c81380951e32255c22f902a808f00ec00183fd03aa011c2ee83f30bae0b64031804b012e026404a809b0dbe3c647518ff9204e40847ce80e3232a122c3ee91bb218233f47bf82f9202a067ca49404b8d56011c2d7803b03aa175c001834926fa19ec64d40478076465c71b80cf03aa0ed4845803b03aa39142e685ea80774c6401d80030c7e011a01dc04b262a16cc31f93190a5a0024001884f15be2ac4361803b06d60044267403ba62a1a8c40e803b0add012e98a86a10c7e14b4004884f117a2a4c0258b0515be47cc33882af05b603ba025c003263218fc38680478cd2264c7504041867a33ba001c0030f6e4c5421383c71d2e0104416814522fe03dc4b74041800618fc2968009109e004604c809518ba23ba001c04b2876371c31f801100060bfc025882d1052422c213881d22fe01042b7831f097a1d8428040418612198a01dd447118900e6013802b17c900de4c78a52802309046bb400799aa0b5a002c05d000e010473e803907fa001479980371fc603ac03b874d0fe600444f48fe08073010473e80391fba0bf401c8fdd00223f8401d845b1fc500ee0038005007236847998fdd1fca134c51c804102e20514a2880111fc200ec7f3848d070a39f401b83ad0f9e1f3422083890a3e06147c5403b80723f740208e7d00760014799800709ea13b40b88fe509ce134c20d8a3880733f8c7f480051e66010473e8037007600447f08007090603ac21180770e9a1fcc01c8f7309ea12bc7f3859b1fc900e600380411cfa3fa421180051e6600dc07580770e861d8c8ee86df00760e2c01c83251a2a06947c58fe7093a4e7402382d4808300ec0708fe51fc600447f080051e66001c7ee8043070a104c22d84d3075a1f544028fe900ce146a01dc06d1fbe00447f080051e66001c7f1803b214a39f4205803701d601f201dcfe31fbe00447f08da51b52166401d80411df6039c22f83a3286901066b0804108e60fa201dcfe300223f847ef848b1cfa102c0088fe1000a3ccc003803701d600ec03b8fdd0e9a1fcc254845908be24a477d406d80ba3dcc0088fe11fbe01b4050896480db001479980fd00223f841c3848b000e00e46d287d90fba)) (q (ReplayFast.packedGroup 6 0x55631c8a3081e7003436b40d394660554079803d006a287415a86b501a6262c51340d381a643da079c155143a03cc51941558026282209fc5a913a607c43058f0a800f019c0aa863b02b2001c0ef81571449001e0ac81550c7204fc3dd911d00ce05740038a2d24124a540f48f6d05c20db411b8d9f14c5001e0aa863900ce04fc88e815902ba166402e817700ce1b4419e8bd502d207a49ba800682d30cf40bb8bd5055a14b417081eb25e2483c112415d942a2824904929503d2046c3b9944c82b3056400b81550c7218dc09f87f70da216641208a15142205745078509289a27420aec62f0792030423a41598de2055431d8639027e44740338a0d03be293444a81e903ea487c4c58a6105a221745238a1f056641bc23188fd149e19346f294130ad618d4524415783d24dd20aac0670dce1ac458e413f8d62019c93d40e79482213c073410d83e20172077c6390fe9039e52180670a6601740738a450dda00549f3803d147e28ec359898b163a28e431d8a0b0e2e28da073c067243e1ac442f80e7147600f414286390b5607c445d40e7a48228dc033853313162c7451c863914162234142405d909e0096502805d004a27fc501806701ce281c35888ab073a1ddc02e89c90b1d039e01289ff140a019c50180e714be163c02e40e780ba27e4005854b027d01764278a05004a27fc07389f70c7a054c02e81de81cf00944ff888b01de28140aa8a070dda27bc19e80e7062e1f944f889fb13f204343748bec82ab27bc37280ef140a00944ff833d062e27ec50186390b561cdc0aa911b13e105561f586b913e612d437887e513f103be01289ff02a600340778a0724fa043631c8a0281df00944ff8153140618e4376800d0b8627bc38b89e4804b00f442789fd140a055c0128415016a04344fb80671b72154c08d8a05140618ec2e1402582ae28140ae8a0702ea217c88e8155004a27c418887eb03d2019c063817f0d2a1aba012ca0502ae0574503817510be44740aa888b001a05fc01281e902b228140ab817510be44740b4402586ca1b2400480c722d60f242b3862f0b660f8c018802501dd05fe50289f310f63c6c0bec1e902361dca0aac6b50d6627c450085af018e0c8c0aa41758db21b6c35a800d13e1057650286b102ae27f46d5885d20de057400480670fbe45ac500811b14061c4c6fe856d13e6005c4fd4169a36643da0aeca051b56217c0f4911d02ae0b5c08d90f702b327dc9208a0282af28144fc898b13f9055670589f2827f0e7c4fd40c181820c0201cc01b007104f63568c2c827716dc5cd41358ac208d2099c8a5001504b61e181348247450422e41179c12062205ec0bd2641045609284b502f62e9c4838dd882230c24816410f823e15540c9402f8dde00bc9e3410d909e0426562810903be07a40868aa92412440c55b8ac300ce18ec9ba87a9177e2b1c2a98abb073e2af2086cac5021a0a14355810903be07a455b8533021e2b1c56180670c76044432390cd0a8e232a088c067067207a45308a99234e36748dc410f958a019c562921f10be0424091410d958a04240ef81e9156e16ec0a98015001a2b1c3588e630b562b0a085c03d0509034e03380d28213203c541410584822c2207ec00d243d03ee8cd818481f3019c90f40ed80160b7c01940eb851a07aa073c30b0a41038631d8632819f015c3db407986a2029a01ac0cf155a00d44278c1701c2304403c93f3006501e601a8aad109e305c0708c11193616bc067924900f213442eb88e311b5038603c8b910c2a0d0a01acaad00f2304c427803480f303ac03c803301c2039c60880f9164a217c1608c190dca231a073c0e1001a01e400580cf24924f9c07e40e1801a304c35986d710be20ac03c8033019e03b40f480e10a5a039c60840e197ea002407040ed801a1b5c42f911d00f2489c0194079a236305c03c80ed182203ec07cc00d164a1fe490f8c1305823062076c0cf2236305c00693f3077a304c0f486b30ee101e6067892500f230443808d8680f3446c60b800d0236033c03c85fb17e9033e07580cf001600cc9cb92c4819f033c4278c1701da07a400480c7164a1a6c38b40ed909e305c5f48aad0c3203b407c8c130d661b5442f911d05ae046c067884f182e2fa4556861901da03e460986b30daa217c60a90f724822fd207cc84f182e2fa4556861901da1b6c42f911d109e305c06785af018e07a407c86cd17d22ab430c82d10566351c60293e70f2a03f660c8bf513ae305207cc84f01f2305a076c0eb17d2145c51580ed01f32e4406780b501e71e9c00440ed819e02d400481e9097e1aac492800d0d9e0524a0c84bb01da1bec7a390b726fa0acc1bb82d1015e1ebc1fb88690f36304a076c13d1b821b3c25f8911281237dc01582c503aa08b453385fc819f249460880cf01da305c0a980f3145603e49cb83cb0d5a159c00e802b058a37dc0a494191b8208b41aa8211037648aa07ccc1101da305c5f486130db6217c07e80f9182103f6067811b024a443401940fb90be03e60738f5c81e703b460b8be90a2e30440a98613155a07c4592801318321ac47408c1481db304488d80ec819f2fa46088bf5019e2e4455683a50c7a185c0f8915313a5033e0678c1717d230445fa83a50c7a2ab430b81f10b9620cc3d782d7023e0c3451540cf97ea304431e8222806b) (q (ReplayFast.packedGroup 6 0x1eec405884101020384051815281c3023c048899f01ca272c6d1896b20f21a0407040a380d221043dd87e7014603ae6de919b05f501a6420880b0f7601a407287e7014503968e58926814b202c3dd808f012603948e580a481cb1eec8e5891880d3020404780930de20ce407287e7134e077c6bf80691321039619c86f10102023c049899f1afe261c03481de816f02dc12080810c7e030407280eb00da0022075c6ab0c7e3d6c04080c101ca019c049808d1e4a18fc23991ff1989039604080670126024480040c187360302067c3511baa0ce41288d9506fe0c245d540b790be09043dd91cb118502966bf891e8147472c497409fa25e268c3f340839afe261a040c84f0102020c05189e101021f9c42488470f8223b48e5809f126a2654378813c81471be43838ef50ab2156c4ca89770fca23b204fc08f011a1dfc5ee4083807a273a040c093011e020c42789ab010226546bf88130f0202345ee40818106020442789ab0a92023c049808d013e27ac0ca87790f6a474c29491cb0d8e15ac94c8934813f020c040884f13561524374808f0126372c40987b50f82472c49a886f13c218ec6d189768107213c476808313d61b9404f836d1329027e047808d17ba065c3bc91d3239624d400b89770c762782041c08f011a02044278daf126a472c3df877f0aaa2f7477a89950d5a157c86688ec8103213c4df407986121352037c2e319c5016e908809e80af140463084fc809f1b1c19e931306ae162c96d836703862522025c80d0c520cca020c4a70af24b0c8d4403180621c7c19a402d80ae009a000c02d0d9e0cf4356864700de3d1c2d985b10002012c03c805b159e02040a582ef23da0504041804f054e0104053855f1a6d020e016806f1e8e012c03c805b0c8e0cf4567808102960ddc2d88141159200048f682ef029a16cc3678d1f014e020c1534081805a01bc7a3804b097501e60a484ba80b700b40378f470b9e012c2d884bf00fa016c68f80791ca6226203cc6cf04ce045c392405b8002012c016806f1e8e1d3c25d404b800212fc3678db90786276c0c784c500961d3c9a181af1e6d012e2628db91a8a00b40378f470b6612fc03e86470d9e0cf4217807901c90006000833d02aa0cf4016806f1e8e16cc25f807d274a16c435686cf0432052c02585630ace020407f80eb11320ddc0a6864700b6020e05181ca8103191c00c8083159e26bc2e7816480971ab4367802d097e01bc03e821902963d1c323833d010213a40258acf06ed020603786ad0d9e00b425f807d0432052c7a385b3274a04ac02a80ce80df1beca25869b1c1e05dc377802d097e1ab42a284e322ba02040298cdd0a0a0bc48bc405384b60d22013c027025500b616182c5005a014c19e84bf0c9202a41178055054d014e00f8019067a12fca04870500a602bc6d08a7901c900b616382c51ca600c40168d910e22066a016ce530d3e0cf43f282c5058600b403785210c8650542ef8bab047e07fc169406f805a0c241be8643058a0b0c34f86cf067a12fc3568c2517565272016ce530d3e0cf43f282c705861a8c32383770bb22e84016830906fa2eac052402d8d46191c72982c70d3e0ddc2ec833d0fca2e841568248804f02dc0a584cb047601bc09786ad0786052c36789b5004e47bc1f340278996052c016801b004e00ac282937d01fe0dc41c740b780de052c016801b0d9e021c0b58bf7224a26d4099814b0d9e0b1c35689b50996159c14f85f1060e02dc00d80871012132c1638657069217c20b5c6ab00de006c043814b058e1b3c09783c9136a12ec42c81338a0a1d52037c02d004e00ac47a816b21de1e24099801b004e00ac03781771aed05ae0c9816b0cad064e0a580270056006c08982c727464c7a099c02d00360a542a0406f8d560ee403740a5847e09a2045caeb0023394c88d835d002211f436f863f031e21c42ea86a3263e4bc40454011814a18fc334865922360042052ce53119d004639d88b711c2064c09980a50f7a0042052c13311c21b7c00481e9234a1acc0524193826622dc36f892d126e24c448a86b319d9063e57581899ca621c401d417fa1720adc5954175801a1b6a05ec6cf0d560fcc05e82ff0b5e4cb401c813b000219ec17382eb05de03344ef850105c647e20b4c15307a904061f789b5099213fa056c169020102ae05587c5015905a60cd812f07f64e7425f8bcc8203040409741618a8e138c005415d88a212520acc6e71195055632182ad0492187c17883491a6504369088034820312fc14940e38dee3434069c7af0d05030e904803481373e0c81681611ecd025615a87571de5022e04b80951f4e3c9c045818d1ecd022e816808b1f06026480182ef05da324404b92fd05b21d3c7f98fcb043e1c3c6f7408b8132400c04b8fa7004e40b416c8cfd0eca470c0698f6701160bac81d92fd04f637bc8598fca8117025c7d38cfd0eca1d448e1819d0202026c82d80951e4e026480180c301163fcc13c87c31d8e074c0718873086e467a069c0971f4e02540c68f26813f213c003c0d3145a027c51a8a331462001c01e803481a7027c51a8a3300ce487c42f86e502a6231c51380d302aa28cc04f8a350d621b940ac8b1d074e00d2069c5fb1449027e51980d3145a043404f41599452153c2e1811b221a33520abcadf06d6078204fc067013e) (ReplayFast.packedGroup 6 0x142c03a40138022004a00ad24d0b3d004e025801f01761c3400a83fd009a1ba4027801b0026217c88e80870a92209c4c580890925013e027804b026a019c00f8153072a026c0a986d102d201ac36a885f223a4ad2027c04f01370904044c06f0029013e0258067003e02ec386801507fa0134374800b009e006c009885f223a021c41384930a0e01d2043ca5b0185013e00f88c50721012e0518014803f012c989859306ae4bb42ca8531067202ec3638367129203c42f98089009e1abc36880fb276100561208015003e07cc114401f802a007c0fe80870b0a161c3c3813a810f007c0fe8015127a346a00ac135003e054c0438395002a026c36c8861131203a405d8153178217bc07f40e9803e054c04d8a6103d2077c5d6811b131644345aa409b82a62daa043c0150da21bb451e82590a221b1c25f846701d2077c464910d19521a7408d813707c2057c04d401f97d6003409a82290282007c04383931a4a3e4423b4087803e005409e83090c5e021c1eb4141802a04d45f5800d07f604f4184814127be092a0a0c01517d604d41fd885a827b0064208413b899e19ba09ac8d70c8219645a5822881f33bf45c940bd9122364451e40bb8b1636bc07c81351e5a054c05e839f027605cc499800b00ce077c0f48a6117ae2cbc5db8b1f017504ee3638daf01f204d47968153017a0e7c391833f00ce077c3b4813b03d2298458f8bd6826b1584224818b0d1e1a2409a853f0e460d7c90582aa8277050c37b87c100ce1b8c1bc8b9281f302f407c82288267019c2f78ce9092503e63208f2d1b5e03e205ec6ab074236bc15d862b0b1627b405e80091ef21ca434b408f8abe130489b8d77011e328c2a8402f86920dc4017412f803e44dc9e581db1b05048600d8c54822f3e044ee4113855a0cf432386ab05c2077c4ee81770e1611cc3a591fc81ff1ba444740fd905a175207cc1fd103615ba07ace3514f647a2079c01703bd03ae03a8b588117006c42f800d104e49f4374808480df351411440398a2200ca00dc24101d6003436d80f30d6619dc339867500720d7479691a72842022c1d0856b0c9603d400d806f0a2a01e407986b30482285a037c06f19b618e446a8c8516da28841a2885481eb00e4a1080f30d66003436d921f0a22145c4dc8811104500e607a8241001a1b6c07986b3243e2dcc2888b3f170212fc35687db07e608ec09d8039029a03e4068890f0b2d03e625f8d2f17e24d4a07ac00d0db603cc359921f0da24be414081b102920fcc11d813b2546131c4b091f9019a4b0408940eb959600f411440e98d5a42dc9aa910b09cd03960f6814080971b1c19c931313620d5c6d783670b2a06146f5804a817b36bc1d5406980d243d2058c0b1017a212c070c80f03bd03761f881de817b07a4058c1510b76005400680b110be03f40ba87b3114e009e6c88ac9004d02c6415911d225e48247ae8bef16760484378833b08d630fa04dd0211d46103c04d40a7867239e4197408385123d42026c085009a020c427864316cd020e042804d01224cac4278ccd11ae19c414c80a70392335c31c8ae503e2182c04188330f261ebc1199209103e30343648363258d029e4d6853116cd02461208011807a02441a7801103f9024631f932b103a250c976856e809b006c02680b1003602f462280a70a060242053c01b27ce312435986ab03d21e7c5ce800d04720122026c01b00ce02f415f81df0b7a07a4120804d1352233c0ac404d869e006e05e801500ce006c0a986c906ba0da4a1080dd067a0ab400980a70c86013206ecc9f151219fc5b2401b9982262c64e8d4500ce077c0f485bd18fa332c9a3801a817b00f400a80a38f0a1604145409f96a2024e4c581251acd012636b885f223a012416b8ca50125012636b885f223a48240248bfa8127019c36b885f223a4824605924117e5024661b81f711b9022610281de810b09045b44049824a262c16b81dd2399006e31d88ca803303d404480851306012480e8f4b003240bc00d9021205a03740b18f7e8037006481780850092006c4c180891f0240747a5902d1e32058c7bf896d0eca189c0c68f9d03520614074851f204e11841c2848d0881006604280491306007c00d801901123e047a5901d1e3206340d78f9d205a060c0c289170a3e347c813846101224084200889e812306bc3708163093a4e7406f84a702de4c0c1a9907117a1023e89b8d7702b9012e8a781850036012a046c2411435020e30592ce810300f40454069810201a40418067011a023c94f8904811b0204033808d00d2054c04f80fd0122279a046c083010202340a989050d6a01a43c8408d811a023a048d4210125023e040806901fa003404189d52842028a046c1e903e2020403480fd117e228c0f38012810701a4040808300ce4c64051408383d201a4040808f010607a40478069010200f46cc81910b5e02344e2906912be4c7446d865d017a46ba047c0690102023c07c88be811f00f404086d1011e024404583e5222222a2046c0810d62023205bc2e7266502960f4812681471b5c359819081271fe40c8408d8f220202041d3e71b320642034c85f016e01a4041836d11be21043f388e8810721043bd80830fce023c0468bdd1321020e047808d17ba261a034c85f10160204047809300d2028c05280eb02a6020c4cf40a390be)))) (q (q (ReplayFast.packedGroup 6 0x11e1ce809b000e00f400c803900ce004c5ed86d510ba41bc42f87f7048218fc05c812f07a6015c92c804680af004c31f8d391d41013e009888916b9011e009804909ae00cca098b5c8033001c120863f07ea00642d78067007e04e44e64019800e18fc9e582410022026c28187ef008e00640bc85cf01890066003863f04820044281806d27961fbc03381e917b600f404d8a730ce20064053808f184616f407a8511039e15f200cc371003240b2023c2b127510066003809b00321042003c09b009e001c0a98891002601dc42f911d1eda2a9402b4007809e054c04d80070a2e02f4511811b00ce2eb2003c04702a6004c003897d14ad001e0238007009e36ac42f86d3223a054c00983cd00ca199c4134065800a158c31b8f5b10ea4ad2023c153009e001c0248a3d002601dc42f911d0bca004c0a9807710ce20944448064800f054c0278013042628f403b885f223a001c9088a571cba288c5e58b930c3607a40794007809e011c035804f0426004c0a98a3d00ee217c00b800680ef36ac833400782a6013c1098a3d00264474032800710ba36aa003c6d1000e21d44318064800f03e4003406b8982157c0ef82010c09013e0e3801302a601ac04f804f01261584023889b023639745ec85ef0936019c599923080d7027c02781530126026c288831d0236019c27d85f4809f026c02781c70071013e03b809f008e024c03381330026054c00b85f90d6a1b5442f911d256a01ac3798eed0c96188c027407782a62edc03b8aa4813f054c04d80b1038e00e404f80bf01872edc03b88dc817f026c00981530162071c41f8039013e2ddc024856d079a3854687863724b102c60e380930ace026c44d811b0092054c0098da30162144401a8ce1137605ec6ec40b19b46046c0a980131cba2f643d28b92812708a4023c1530136011c04981df03d202c4288879f179502c60ef81e90026054c05887eb17b102c60ef81e902a636ac42f911d145e4b2c5e58baf176e12941b68c47009101965ec806514ed027e0a98bcb248a00ca049c01302a6011c04d80930ace02c45ec809f15f102c604d80b1008e024c05f836d009102fe2888dab10ba41bc47f94128163026c02380930ace054c5748bcb013f18640c3409382a6024c574861901d9024e00280390026054c41f8649067a027c0498048813f36ac43388251111024e377910e808f0cf40a9801300ce011c5ec82b50d6a29848a881e902361bcc04f81de808f0014033833d02a6024c32480bf20fa0bdc02480b1243e2eb442f911d0f76011c08d90d300d502c6002833d0126192417b80490aca432c05f815300ce2e4c0bd91f526ea07a408b409382a6004c599806703be07a45308bd708f62c7c46540579de62eda00cc09b00ce00f401c850302f20a340658013097e00640b3816d063a36841e2805681170eec1e7873c810b144c04d40518c7a1b9468680d318ed012e12080c121f10126024804b04822d7a025c03d018e090405880c30026021435880930096022c63d9141073a01445b040c784822d9205fc005017d01262cc80b10186004c04980490116090464f40498162030c0098085018e036c120804916ca012e37a86e501de2d82024c0b10186004c04286b10126003402481e90096077a06dc0b1018609044c58b50818f024c36782c306a236f419c8be725020c1c12093328163446c049409fa0fa434a049c0c701b6027c0098153079a2f0464e82b5131614d40498cc118a2090405840db813e031c0a98bc100ce004c0428a61243e2d840f4885f03be0b843dd8da3046e501c60340c78482213c5b3409f909e027c061c24116cd027e1208067161e0ad4063809e817718fc2969249077e076c328883681630b745a1407b99364c641209134800b00144c24077824a2eda015c37d06ea3782002c37d000a37ec00682ad0d561aa40fd807a800b1aac15681fb0d5200146fd8d8900ce100a002c2b1115e0aa4346800527a6037c35486ad0d1e0c440df8741013600ac03380391c8100ae35582ad03f61aa4201802b1b26026c20f8d9680571aac3548600800b0ab400286df0176004ca1c88eb11e2239c3268e4a800b00ac00280f720e900ae00280f70ade036c37f8ea0800b0ab435482b1000a004c477856e800b1aa435582ad03f60014201837d1b110016156802b0162001435581fb001a366c156802b016200143558061116202c40068d1d001a0b640158dbb055a1aac03b850f0d62088406188830e2a069c13f916f0f1648a443e834c8187192c22740058d521aac0fd86ad0622341c6c480050806018c03b822102a630ac56a40b180560ab435586a90d5a02c40fd80c30136040c0e88d9b0806054c00f8ad4818702c44578dd70afd02ee15686a911dd02c634885b900570a1c10d8217003a00ac1be86910d5a0b3c09883751b99026e427809b0176042c0a980b1038e039a05dc2410176030a063ca6102fa2eb2061c09b0482030c1428533018e006c42f882710ee2cd44c580b51661031e04d828500ce041435a86d710be447466f92cb1de605f459840c3813614cc0a9801b10c2030c39b82410545030e04d906d021102ee2aa8b348137090459e408980664f9401a406b97fe2e32027c15300160dca01cc50b0071013682d90610a463e9a009c2410025012e32280c70ace1dcc1e4847e803f) (q (ReplayFast.packedGroup 6 0x6c42f911d000e002c00980670da2009405d809b0f2e03ac015801f24120adc0f4931927ca006c42e906f10ca20e45ae8b570d6216b46f2864d10ae179c2b584b307ba377a015c0030026090405d809b0036217c3bd800700ce36f400b817300e20c24076898b021e283a012c2410036217c88e800903d2033c9048c2314f6209a00fc067003e2c82003c03d0007000c12080130065000e01280030482004c033927d0c62159c01a80071c0a09043188067243e217c88e82d7057a296a003c0490c623514003809b0ace019c90f8867104a00ac2cc925d017a0cfc50a941911360e0c0d983f702520c2411540358482019c012927d000618c40158017164e17fc94a4025800612fc009802b0a8e15542ad854f009200d401287690082226a012c067243e217c88e8003048213ec0124035991e13ec670403380562dea012c017010d000e033802b00660904012855924fa000c03a4033848200cc015857480672b2c318402580562d52006c01304822a5412086b100720094006800903d200cc04d80190a22006c433882513164acc54385ff006900ce01c803300761314543403b93160092019c067004a01242b6805f001a233c31b80390066166443f805d0e0215a403b400d8e1a00e400680bb0135003601c870d001a487c4338825004a00cc288803a801b0034021405f804a1554460403980ce00ac02f8aa100262be401c81df03d242c490f405f8056017c01cc02b0072004c57c4039807201846d54039804a00ac28885070072026a030c033004a00ac6d18b8910ce209401980250077005c01ac889009100ce012802b006633ec0198035003601ba01ac02b00662abc42f911d241248440f4811b221a077a019c033006a006400d885f223a00ec1208a80807748240f48502806700cc01d80610bc207a4012898b02262a1a030c013004a262c56e4035806600d401d80670db6217c88e878d241100ee012898b155500d60198d4500ce00240f48b370a7500ce01285110a2a026c02e803303121c02019c0250a0e2aac0338013004a141c56e85110f62026a012c03300c2009400d885f223a00ec034810d006a047c90480a500b901a601e8060807700cc03080250036217c88e803d011100ce03080250036217c88e800d007a01a407680330136049416b81e9007501a601282c30de201844e68061007a009400d885f223a01a40ef81e905ae046c45a86f1025a3682034c04b00c300940158ae900c215940348aaf0de20ce406340698036217c88e802b27ca48444be8ad480c300ac012805f8036217c566924115e90096120802b0da22a2c01e8007154208a40e38d450049010e05d8018804b2b5461580248073351456a402b848200ac0a9801b10be44742dd822923ee48247ae8b291b462c52015c1530036217c415800d002616ec89780610d6200ac0a9800d0036217c415912f0c722174837884100720ce41618de90766396201cc6b1005601240a9800d0036217c415912f0c7216ec57b940e8057054c006801b10be20ac89781e903be16ac31c86e7108244742dd8017163a037404340238a7a012200ac9330091000e00983b7038e00ac00180c9018605240de802300724c0420289c3047615ac00a809a807306f400180c901860034088821105e60524367803900be026c068934507f21284080807f085644b40b883c1013d008e0a4800d263e4f5c011902d093a017a015c3090185000e00180c302920c2429b81c30086007416291210056392412980ab04c5010e061830900060524021820d06120cf40ef8649015210bc148826c8087030c29b830900060cf49d281ff03be1924217938106b20dd411f8c248007032400980c30452010c2b591e7009215d400d885f0fee000c2b68b5d024a370a001c00b0036217c3fb911d001a1b4400140438192002c00980c30036219c412885f10161fdc88e882b001a1b4400a80df0086000e0018b730b8249f2021c45900161b442cf80db16ae51544688981150e149c2e38c21023a0b5c34282b9008601a41c28b21002e36dc02440df8016006c433882510ba41bc42f911d0da2037c2cf80db1e9a32d4389845681bf000c52d922681b7141c2cf40158016003401c801501d9032600980c302921b3c1208dc1097e06bc9a1890f01921e0c1c181de8187071c061806f800e090403740c381b6054c06180db1316019c0a98a6103d203845aa40db82a62f2c130803280bf004c01c809b04760fcc02f40d38a86347a065c6ef267a111a064c6ef0abe02c2063c64100c503162b28076817f09045bc40bd8a26222203dc6490aca01ea05cc16d1e7d0016002876681630014330409f800a0f62049c00526f1023e0028d3680f700148654077800a3d6a035c0051c7d019600290b680c700143854059800a1a9a02bd2a5264a018a023cc010b6a423c10a81f901920cf41074019800e026c01e80190482011c2d7806700721b6c03a8057150d013e2b08048808f001c12080670032026c01e80390c7e011c98c8c9b00f635dc02c8e79073a019402786da80cb00142b08354808f001c1208019013600f431f80470bb207a401c806700262f6c36a885f223a01949658a7e80cb00e4033801317b61b5402bcd8f16ae2c34432883900ce004c1038b5d1cba1ccc58a404f90ce209442f87f70072012426b804f0065) (ReplayFast.packedGroup 6 0x345c06c869302560f3c19b86a30bb200843838c80804b012c00ec01d0e0e000c14e810701fa007438383cf0bb5007600e8003053a041c1e78cfe803b18fc008804500c500460078003097e1c1438484e10022007461e80a10d461a542d985af004a0a7447a80ac804b000c6339047015d0076008810709c21c24382800300aa174c35194251059004600784bb0021006e00184bf0d962734049801a8023138438285d2801f213c00184bf1a8a0904006801d0e420f0c6dc944b01aa0ef431f816102361c2400786a30b6216cc0f4805500da022404f8025024620340084025820e50940c0401d801a12fc00e823b0fb606e40138d9111361c1405180250161009e2fb801d909e003407280031a8a0904053800101c2005c01986e501c62bf402b4003909e00746e09419093a0c240e3807900061cac38480a306b602c2001c01d00f2000c0e38dc12832127429b852f0612052405a83c3079e0eec25b932f09c20104066807a803b000c120808d003a0f0c1e483bb27be009c01580510106481439680a910a6032c3aa402b801a50f4038807500ba50e4072802b00e60122028c003097e022c47e812c804f009c00ec0030c7e12fc12086cf0006007402885d90b5e368400e800302560ef42a040458df20112028cd7703f204ac03286fb09d10076001805100060f3c120801d10d63682028c3cf0f6d01260038ec30c9a010a001c84f000500b629b82271ba9000e12080e10006159c12080a70002028c3748547254a2bf407140039136000c395830d0059010602980408007226c0018241002e046c00f80c31ce9000e000889b048212fc00185a7002e01448a0839d005a370402486e9102e029c04a40518482005c000800d00be3514395839d008601a406d805080bf00341208017097e000c2d386f10002226c01d805900860104372808d005a021404e80c912aa0d0402f802b13b1032631b8076813b090400080671b4601a202fc1c5013a4d42019c033027e017a008c0111ab50246003809100ee1b9c00b8637014a00f407092a4814b25f442781c7014903067658c591cd902fe00b92a480071b3c001409b881e026a039c073013502f6308809a8177185c04d40b18a3e165a054c51f08a901262bc80488147157c02440918aba0122043c4c70091020e37780488103003405d407f8482030203dcdc50b2d01be0068ea0808302c46fb40358482022200bc035002e01bc06b84c100823642037c035002e13ec2a78048806b02a406480170ab21bbc03d805a802f01bc043807f0016001c2608ddb023600d437a80170f2a033c1a580e5086a33e46e7884280df01fc0438017000201fc00580cf01be351404d861714da001a01ac00d0aaa00d2033c3a50135003649c800d223624e4033801f000e024400080670c72020c07286bf0011019e0db8939001a020449c800d2236019c49c800d055e0cf4551815680cf0004037808300ce001c0708087257a0004072860b001102560708d0c80df162c49c8f2d001901860cc809a80370194166400d909e0032008c2b7056a006a006c2410106039400385ad001a01846a280110206000407080c31e1602f2030c0090d8e020c072801f0026081c35d80dd00c24b5404a406180b61b1c08a858b009100360378091001a0904070400d800218f404180e500ce028c3d59103105e36343058061001a154c5b140a3800202fc4e980a2817f000431e808301ca16a405f85c5105e019c030800d0aa646da05fc08301ca182c05f40bd817a02fe904800c817b3c1c051d2090035020e32c866f05c629740418adf099d01be120806880cf1b7401e80010146001c04d85bb073e1e149b293e90092192c0728609048209dc05e847900d100e622c8435087601241a580d28057129404d40258cb619a200cc0250ace019c015831b0031009601c806f06360092000c001017d0236000808c81d300040bf40e7800219e2072c00103910386000840281bf000434540dd80021a1a06dc0011f1d035e0008cae819f000469040c9800231ca061c0011c2502f6000821c8157000411e40a980022f0a053c0011c3d02960008896813f000467b4089800249ba043c001198d01fe000883080eb00044bc407180022702037c001176501a60008b4c80cf00045de406180022bba02fc0011609017600088bc80b700045ad405980022dc2021c001170d00ee00088ee8073000464c4035800233aa019c00117c100ae0008cbe804b00045fc401f80022caa00dc001172d00660008c028027000458c400d80022ad2004c0011525001e12080011705000e37882c300b1000600c801f0006004c0008dd5000e012c004400783da090490640018032007c0018001003e004c00c801b10ce1dbc42f911d000e000c0068025001214b43b981270136046c02d815b0219009600f890f0dde00640018d77226e0392009c0490032153c00f80070006004c05a802480330904001801f0032351400483c3005623146d083c32116015439f401f800600cc2d7801f0c7e006498e826b05fd00ce0198013003e000c12080428067004c019801f000e003412080351846019c01c8b85162e035c59440398242219441c800b00720b946648b4e80732cb455c8b06806b019c5a48b8104ae26ca019c241003e00ae00180130c7e010c004806d1226029a00fc0030482))) (q (ReplayFast.packedGroup 4 0x90400181fb109e000c12080e1001e3efc00285670c82443405c8739011e19c2002c84f00060904000800f000a019c0344005802e000425c8006800700446d083cf0022003c427800300360014365800f0022364431f93cb1136028c00e86fb097e019400a40058022226c0078d910c7e4f2c1e780a30006213c00d801d0b9e00fc002817106fa19c2002c00f0022364431f93cb079e226c0518003109e43dc00d801d0df600340a28147000a01bc05192430c7e4f2c3f780e50b9e00fc38483cf001a134406890bd113243b400480bd00b2224c0038019009a030401c809b2099001600290bd0161007631f800d26324c543f785b307be12ec94390bd028e02c200dc63f0482006c98c93df06223bdc73980088037173c01f808d04820c4408c8d770356053a00ac8b90ce100464b7884f001e02d4008872b002a174403b85cf007e01540018047077600bc00d808f01ca1fbc0308036802b005400780b2802b000c00e80210252009400880150b66009a00ac01100060074010872b0776051c0948107097e005404b875b09ee01fc4594015909e001c0088003003a008439583bb025200943788107097e009c01482c924ea00c4121807d09ee039400a884f00861f8403440278e560eec4278603013200ec323833d05a5008608393af1a32) (q (ReplayFast.packedGroup 3 0x9040024001806a00240008639000d0026120803d0dea020400280090022013c003805b003e03743cb89411102004c46980e4802719342ee8087000a3794712856b01ce10e40114011800a007c0048081007a016c02c879703dd00260068042800b00240028641018900260048005806a000c00680050026016c5f6800f8dca010a004c003000a004c00483390de2031c02780dd002e2e2a004c00301ba000c02d86f10672031c027800500263bcc00187ad0ffa27443cb80810185001637886cf05860ce46de8dd522ea0d4405b8307029605349218087012201ac0164003909e000c000800f000a02ec1208008800b) (ReplayFast.packedGroup 1 0x109e000c004800d0482003c002800700160004074400984820372003c007001a029401e824101c202ac00080be800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37040 : (runProg 6 (evenMask 217) (s37040,get4 s37040 0) p37040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h22 h26 h28 h30 h64 h78 h80 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7676 u116 116),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R Z4763 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,(R Z5547 u117 117),Z1820,Z1820⟩,⟨(R Z2663 u116 116),Z6572,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z188 u84 84),Z3882,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5059 u22 22) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R (R Z5188 u84 84) u117 117),Z1390,Z1390⟩,⟨(R (R u107 Z2240 107) u108 108),Z5980,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3205 126),(R Z6972 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z644,Z4562,Z644,Z644⟩,⟨Z1659,(R Z5306 u22 22),Z1659,Z1659⟩,⟨(R u107 Z2433 107),(R Z6276 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R (R Z7752 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z973,Z4806,Z973,Z973⟩,⟨Z1836,Z5580,Z1836,Z1836⟩,⟨Z2725,(R Z6636 u104 104),Z2725,Z2725⟩⟩,⟨⟨(R Z270 u22 22),(R Z4036 u117 117),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5096 u84 84),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u71 Z2023 71),Z5766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4392,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1476,(R Z5225 u22 22),Z1476,Z1476⟩,⟨Z2308,Z6030,Z2308,Z2308⟩,⟨(R Z3259 u128 128),Z7016,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5448,Z1720,Z1720⟩,⟨(R (R Z2480 u16 16) u64 64),Z6404,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R Z7801 u116 116),(R u1 Z42 1)⟩,⟨Z1049,(R Z4845 u117 117),Z1049,Z1049⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6694 u108 108) u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4196 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R Z5133 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z5817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6876 u104 104) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4473,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1564,(R Z5258 u22 22),Z1564,Z1564⟩,⟨Z2345,Z6124,Z2345,Z2345⟩,⟨Z3341,(R Z7124 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4668,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1751,Z5482,Z1751,Z1751⟩,⟨Z2579,Z6452,Z2579,Z2579⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R (R Z7849 u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z4876,Z1121,Z1121⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨(R u120 Z2860 120),(R Z6754 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z334,(R Z4232 u22 22),Z334,Z334⟩,⟨(R Z1363 u28 28),(R Z5167 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,Z5842,Z2180,Z2180⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6895,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z575,Z4516,Z575,Z575⟩,⟨(R u96 Z1589 96),(R Z5286 u22 22),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2382 126),Z6208,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,(R Z7158 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),(R Z4715 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1777,Z5508,Z1777,Z1777⟩,⟨Z2620,(R Z6516 u104 104),Z2620,Z2620⟩,⟨Z3651,(R Z7591 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R (R Z7695 u28 28) u116 116),(R u1 Z12 1)⟩,⟨Z938,(R Z4770 u22 22),Z938,Z938⟩,⟨Z1824,Z5561,Z1824,Z1824⟩,⟨Z2669,(R Z6584 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R Z192 u84 84),Z3955,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5065 u22 22) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z6819 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4354 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1426 96),(R Z5210 u22 22),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2255,(R Z5992 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3209 126),(R Z6982 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4568,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1674 1),Z5419,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2438 107),(R Z6362 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,Z7314,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u65 Z29 65)⟩,⟨Z980,Z4818,Z980,Z980⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5655,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2735,Z6652,Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4135 u84 84),Z292,Z292⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5103 u84 84),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2052,(R Z5770 u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,Z4400,Z481,Z481⟩,⟨Z1485,(R (R Z5231 u22 22) u117 117),Z1485,Z1485⟩,⟨Z2319,Z6048,Z2319,Z2319⟩,⟨Z3318,(R Z7043 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4636 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1729,Z5453,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z6412 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z7490,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R (R Z7813 u108 108) u116 116),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z4851,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1898,Z5682,Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6708,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4206 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5138 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5822,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),(R Z6880 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4482,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1569,(R Z5263 u22 22),Z1569,Z1569⟩,⟨(R u62 Z2351 62),Z6148,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,(R (R Z7133 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4675,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1755,Z5487,Z1755,Z1755⟩,⟨(R Z2585 u58 58),Z6468,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3611,(R Z7561 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z4883,Z1126,Z1126⟩,⟨Z1946,(R Z5703 u117 117),Z1946,Z1946⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6772,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4239 u22 22) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1370,(R Z5172 u84 84),Z1370,Z1370⟩,⟨Z2187,(R Z5849 u117 117),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z583 80),Z4530,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1597,(R Z5291 u22 22),Z1597,Z1597⟩,⟨(R Z2396 u78 78),(R Z6226 u116 116),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3427,Z7174,Z3427,Z3427⟩⟩,⟨⟨Z864,Z4730,Z864,Z864⟩,⟨(R Z1790 u43 43),Z5525,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2635,Z6532,Z2635,Z2635⟩,⟨Z3674,(R (R Z7595 u28 28) u116 116),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R (R Z7728 u108 108) u116 116),(R u1 Z16 1)⟩,⟨Z958,(R Z4776 u22 22),Z958,Z958⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨Z2676,(R Z6596 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4002,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5743 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6832,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5215 u22 22),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2259,Z6004,Z2259,Z2259⟩,⟨Z3231,(R Z6994 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R Z4575 u117 117),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z6380,Z2443,Z2443⟩,⟨Z3512,Z7337,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R Z7768 u28 28) u116 116),(R u65 Z34 65)⟩,⟨Z989,(R Z4822 u117 117),Z989,Z989⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5659 u117 117),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2743,(R Z6668 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R Z297 u78 78),(R Z4152 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5110 u84 84),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2056 u56 56),(R Z5775 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6861 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4408 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1496,(R Z5248 u22 22),Z1496,Z1496⟩,⟨Z2326,Z6076,Z2326,Z2326⟩,⟨Z3323,(R Z7091 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),Z4648,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,(R Z5460 u117 117),Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R Z7499 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R (R Z7825 u104 104) u116 116),(R u65 Z67 65)⟩,⟨Z1103,Z4857,Z1103,Z1103⟩,⟨(R Z1920 u117 117),Z5687,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2840,Z6724,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z326 71),(R Z4213 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5146 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z5828 u117 117),Z2136,Z2136⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨Z546,Z4490,Z546,Z546⟩,⟨(R u96 Z1580 96),(R Z5269 u22 22),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2360 62),Z6172,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,(R Z7141 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5492,Z1759,Z1759⟩,⟨Z2605,(R Z6480 u108 108),Z2605,Z2605⟩,⟨Z3633,Z7572,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨(R u7 Z1132 7),Z4888,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,Z5710,Z1960,Z1960⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6795,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4252 u22 22),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1376,(R Z5177 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2230 107),(R Z5858 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4536,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1637 96),(R Z5296 u22 22),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2423 u43 43),Z6244,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z879 26),(R Z4753 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1797,Z5530,Z1797,Z1797⟩,⟨Z2655,(R Z6548 u28 28),Z2655,Z2655⟩,⟨Z3691,(R Z7619 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,(R Z7742 u28 28),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4780 u22 22) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1832,Z5571,Z1832,Z1832⟩,⟨Z2686,(R Z6616 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4024,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5090 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4383,Z436,Z436⟩,⟨(R Z1469 u30 30),(R Z5220 u22 22),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2264 u43 43),(R Z6016 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3254,(R (R Z6999 u28 28) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4586,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1703 65),Z5430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6392,Z2454,Z2454⟩,⟨Z3522,(R Z7356 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R (R Z7789 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z1041,Z4839,Z1041,Z1041⟩,⟨Z1876,Z5665,Z1876,Z1876⟩,⟨(R u62 Z2777 62),(R (R Z6682 u104 104) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4174 u84 84) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5128 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u57 Z2093 57),Z5782,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),(R Z6867 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4469,Z514,Z514⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5253 u22 22),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2336,Z6100,Z2336,Z2336⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),Z4656,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5468,Z1744,Z1744⟩,⟨(R Z2556 u117 117),Z6440,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z7518 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R (R Z7835 u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z1114,Z4863,Z1114,Z1114⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨(R u120 Z2856 120),Z6741,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4226 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,(R (R Z5153 u84 84) u117 117),Z1341,Z1341⟩,⟨(R Z2159 u58 58),(R Z5834 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4506,Z561,Z561⟩,⟨(R u96 Z1584 96),(R (R Z5273 u22 22) u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6192,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3384,(R Z7150 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5498,Z1763,Z1763⟩,⟨Z2611,Z6500,Z2611,Z2611⟩,⟨Z3644,(R Z7586 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,⟨(R u7 Z1141 7),(R Z4894 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u104 104),Z5715,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6804 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4328,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1384,(R Z5182 u84 84),Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u108 108),Z5883,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3197 126),(R Z6954 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4548,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5301 u22 22),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u107 Z2428 107),Z6260,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,Z7242,Z3451,Z3451⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4758 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5540,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,(R Z6560 u28 28),Z2659,Z2659⟩,⟨Z3710,(R (R Z7650 u28 28) u116 116),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R (R Z7683 u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4764 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z5549,Z1821,Z1821⟩,⟨(R Z2664 u116 116),Z6576,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z189,Z3883,Z189,Z189⟩,⟨(R u7 Z1149 7),(R (R Z5061 u22 22) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6814 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4346,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,(R (R Z5189 u84 84) u117 117),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z5984,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3206 126),Z6976,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4564,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z5308 u22 22) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),Z6284,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3491,(R (R Z7288 u108 108) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨Z974,Z4807,Z974,Z974⟩,⟨Z1837,(R Z5583 u117 117),Z1837,Z1837⟩,⟨Z2726,(R Z6640 u108 108),Z2726,Z2726⟩⟩,⟨⟨Z285,(R (R Z4123 u22 22) u84 84),Z285,Z285⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R Z5097 u84 84),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨(R Z2024 u104 104),Z5767,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2962 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4394,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1479,(R Z5227 u22 22),Z1479,Z1479⟩,⟨Z2310,Z6032,Z2310,Z2310⟩,⟨(R Z3260 u128 128),(R Z7020 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4631,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u80 Z2484 80),Z6408,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3550,(R Z7366 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R (R Z7808 u104 104) u108 108),(R u1 Z44 1)⟩,⟨Z1051,Z4847,Z1051,Z1051⟩,⟨Z1894,Z5671,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6695 u108 108) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R (R Z5134 u84 84) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z6877 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z522,Z4474,Z522,Z522⟩,⟨Z1565,(R Z5260 u22 22),Z1565,Z1565⟩,⟨Z2346,(R Z6130 u28 28),Z2346,Z2346⟩,⟨Z3351,(R Z7126 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4670,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1752,Z5483,Z1752,Z1752⟩,⟨(R Z2581 u58 58),(R Z6456 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3608,(R Z7535 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z4877,Z1123,Z1123⟩,⟨Z1934,(R Z5698 u117 117),Z1934,Z1934⟩,⟨Z2868,Z6757,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z335 7),(R Z4233 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R (R Z5168 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u108 108),(R Z5843 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3124,(R Z6896 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u80 Z577 80),Z4524,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1591,(R Z5287 u22 22),Z1591,Z1591⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7161 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R Z4716 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5521,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,(R Z6520 u108 108),Z2623,Z2623⟩,⟨Z3661,(R (R Z7592 u28 28) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7699,(R u1 Z13 1)⟩,⟨Z940,(R Z4772 u22 22),Z940,Z940⟩,⟨Z1825,(R Z5562 u117 117),Z1825,Z1825⟩,⟨Z2670,(R Z6588 u108 108),Z2670,Z2670⟩⟩,⟨⟨Z194,(R Z3980 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5066 u22 22) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5738,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z6822,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4356 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),(R Z5211 u22 22),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨(R (R u126 Z3210 126) u128 128),Z6986,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z651,Z4570,Z651,Z651⟩,⟨(R u65 Z1689 65),Z5420,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2439 107),(R Z6364 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z31 65)⟩,⟨Z982,Z4819,Z982,Z982⟩,⟨(R (R Z1866 u104 104) u108 108),Z5656,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2738,(R Z6656 u104 104),Z2738,Z2738⟩⟩,⟨⟨(R Z294 u78 78),(R Z4136 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5105 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2053 u56 56),Z5772,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4403,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1487,(R Z5233 u22 22),Z1487,Z1487⟩,⟨Z2320,Z6052,Z2320,Z2320⟩,⟨Z3319,(R Z7051 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4643,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1731,Z5454,Z1731,Z1731⟩,⟨(R u57 Z2512 57),Z6416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R Z7814 u108 108),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),Z4852,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1899,(R Z5683 u117 117),Z1899,Z1899⟩,⟨Z2825,(R Z6710 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4208 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5141 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5824 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6881 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4484,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1571,(R (R Z5264 u22 22) u117 117),Z1571,Z1571⟩,⟨(R u62 Z2354 62),(R Z6152 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,(R (R Z7135 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4679 u117 117),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R Z2586 u58 58),Z6470,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3613,(R (R Z7562 u108 108) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,Z4884,Z1127,Z1127⟩,⟨Z1949,(R Z5704 u117 117),Z1949,Z1949⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6773,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4240 u22 22) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R Z5173 u84 84),Z1372,Z1372⟩,⟨(R Z2188 u108 108),Z5852,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6900,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 Z584 80),Z4531,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1598,(R Z5292 u22 22),Z1598,Z1598⟩,⟨Z2401,(R Z6228 u116 116),Z2401,Z2401⟩,⟨Z3428,(R Z7178 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u26 Z866 26),Z4731,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1791 u43 43),Z5526,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2638,(R Z6536 u28 28),Z2638,Z2638⟩,⟨Z3679,(R Z7596 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R Z7735 u28 28),(R u1 Z17 1)⟩,⟨Z961,(R Z4777 u22 22),Z961,Z961⟩,⟨Z1829,Z5567,Z1829,Z1829⟩,⟨Z2680,Z6600,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4004,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5071 u22 22) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6833,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4376,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5216 u22 22),Z1447,Z1447⟩,⟨Z2260,Z6006,Z2260,Z2260⟩,⟨(R Z3232 u64 64),(R Z6995 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4582,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z5425,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2444 107),(R Z6382 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3515,Z7347,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R Z7772 u108 108),Z35⟩,⟨(R Z992 u28 28),Z4824,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5661,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2744,Z6672,Z2744,Z2744⟩⟩,⟨⟨(R Z298 u78 78),(R Z4162 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1235,(R (R Z5111 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4414,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1497,(R Z5250 u22 22),Z1497,Z1497⟩,⟨Z2330,(R Z6084 u104 104),Z2330,Z2330⟩,⟨Z3325,(R Z7097 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4650,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5462,Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7506,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7828 u108 108) u116 116),(R u65 Z68 65)⟩,⟨Z1105,Z4860,Z1105,Z1105⟩,⟨(R Z1921 u117 117),Z5688,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2848 u56 56),Z6725,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4214 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5150 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2151,Z5830,Z2151,Z2151⟩,⟨Z3079,Z6888,Z3079,Z3079⟩⟩,⟨⟨Z548,Z4494,Z548,Z548⟩,⟨(R u96 Z1581 96),(R Z5270 u22 22),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2362 62),Z6180,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,(R Z7143 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),Z4690,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5493,Z1760,Z1760⟩,⟨(R Z2607 u116 116),Z6484,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u7 Z1135 7),Z4889,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨(R u57 Z2938 57),(R Z6796 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4316,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R Z5178 u84 84),Z1378,Z1378⟩,⟨(R u107 Z2232 107),(R Z5859 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3181 62),Z6926,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z599,(R Z4540 u117 117),Z599,Z599⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5297 u22 22),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2425,Z6248,Z2425,Z2425⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z887 u22 22),(R Z4754 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u107 Z1799 107),Z5534,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2656,(R (R Z6552 u28 28) u104 104),Z2656,Z2656⟩,⟨Z3696,(R (R Z7628 u108 108) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R (R Z7743 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z4782 u22 22),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,(R Z5573 u117 117),Z1833,Z1833⟩,⟨(R Z2689 u56 56),Z6620,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4031,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5091 u84 84),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u71 Z2019 71),Z5761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6841 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z4384,Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5221 u22 22),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2266 u43 43),Z6020,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3256,Z7003,Z3256,Z3256⟩⟩,⟨⟨Z705,Z4588,Z705,Z705⟩,⟨(R u65 Z1704 65),Z5444,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,(R Z6394 u116 116),Z2459,Z2459⟩,⟨Z3524,(R (R Z7358 u28 28) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3792,(R (R Z7792 u108 108) u116 116),(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),Z4842,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u62 Z2780 62),(R (R Z6684 u104 104) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4176 u84 84) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5130 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2100 57),(R Z5784 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4470,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),(R (R Z5254 u22 22) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2339,Z6104,Z2339,Z2339⟩,⟨Z3333,(R Z7114 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R Z4658 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5469 u117 117),Z1746,Z1746⟩,⟨Z2560,(R Z6442 u116 116),Z2560,Z2560⟩,⟨Z3591,(R Z7520 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R (R Z7838 u108 108) u116 116),Z87⟩,⟨Z1115,(R Z4864 u117 117),Z1115,Z1115⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨(R u120 Z2857 120),Z6742,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4228 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1353,(R Z5155 u84 84),Z1353,Z1353⟩,⟨(R Z2161 u58 58),Z5838,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4508,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u96 Z1585 96),(R Z5275 u22 22),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6196 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3385,Z7152,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z5502,Z1764,Z1764⟩,⟨(R Z2612 u116 116),Z6508,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3645,(R Z7588 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z165,Z3879,Z165,Z165⟩,⟨(R u7 Z1143 7),(R Z4899 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u104 104),Z5725,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2942 57),Z6807,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨Z1387,(R (R Z5183 u84 84) u117 117),Z1387,Z1387⟩,⟨(R (R u107 Z2237 107) u108 108),Z5964,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3198 126),(R Z6961 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4552,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5302 u22 22),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2429,Z6264,Z2429,Z2429⟩,⟨Z3452,(R Z7251 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4760 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,⟨(R Z2660 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3712,Z7654,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z7691 u28 28),(R u1 Z6 1)⟩,⟨Z917,(R Z4766 u84 84),Z917,Z917⟩,⟨Z1822,Z5559,Z1822,Z1822⟩,⟨Z2665,Z6578,Z2665,Z2665⟩⟩,⟨⟨(R Z190 u84 84),Z3885,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5062 u22 22) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6816 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4347,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1392,(R Z5192 u84 84),Z1392,Z1392⟩,⟨Z2253,Z5988,Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R Z6977 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4566,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5309 u22 22) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2435,(R Z6288 u116 116),Z2435,Z2435⟩,⟨Z3498,(R Z7290 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7754 u28 28) u104 104),(R u65 Z27 65)⟩,⟨Z976,Z4815,Z976,Z976⟩,⟨Z1838,Z5586,Z1838,Z1838⟩,⟨Z2729,Z6644,Z2729,Z2729⟩⟩,⟨⟨Z286,(R (R Z4124 u22 22) u84 84),Z286,Z286⟩,⟨(R u96 Z1210 96),(R (R Z5098 u84 84) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6849,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4396,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1481,(R Z5228 u22 22),Z1481,Z1481⟩,⟨Z2316,Z6036,Z2316,Z2316⟩,⟨(R Z3261 u128 128),(R Z7025 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4632,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5450 u117 117),Z1724,Z1724⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6410 u28 28),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3563,(R Z7381 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R (R Z7810 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z1054,Z4848,Z1054,Z1054⟩,⟨Z1895,Z5680,Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R Z6700 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4200 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5136 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z5819 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R Z6878 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4475,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1566,(R Z5261 u22 22),Z1566,Z1566⟩,⟨Z2347,Z6144,Z2347,Z2347⟩,⟨Z3352,(R Z7128 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z802 80),Z4671,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1753,(R Z5484 u117 117),Z1753,Z1753⟩,⟨(R Z2582 u58 58),Z6460,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3609,(R Z7544 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,Z4881,Z1124,Z1124⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R Z2877 u117 117),Z6758,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4235 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z5170 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2185 u108 108),Z5846,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 Z578 80),Z4526,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1592,(R (R Z5288 u22 22) u117 117),Z1592,Z1592⟩,⟨(R u126 Z2388 126),(R Z6216 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R (R Z7165 u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z856 65),(R Z4718 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,⟨Z3663,(R (R Z7593 u28 28) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R Z7716 u116 116),(R u1 Z14 1)⟩,⟨Z942,(R Z4773 u22 22),Z942,Z942⟩,⟨Z1826,Z5564,Z1826,Z1826⟩,⟨Z2674,Z6592,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3984 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5067 u22 22) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6823,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4362,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1430,(R Z5212 u22 22),Z1430,Z1430⟩,⟨Z2257,Z6000,Z2257,Z2257⟩,⟨Z3211,(R Z6992 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z657 14),Z4571,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1692 65),Z5421,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6368,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,Z7326,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z32 65)⟩,⟨Z983,Z4820,Z983,Z983⟩,⟨(R (R Z1867 u104 104) u116 116),Z5657,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2740,(R Z6660 u108 108),Z2740,Z2740⟩⟩,⟨⟨(R Z295 u78 78),(R Z4142 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5108 u84 84),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2054 u56 56),Z5773,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4404,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1490,(R Z5234 u22 22),Z1490,Z1490⟩,⟨Z2323,Z6056,Z2323,Z2323⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4644,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1734,Z5456,Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z6420,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,Z7495,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R Z7821 u116 116),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),Z4853,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨Z2836,Z6713,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R Z4211 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),(R Z5142 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6884,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4486,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1574 u32 32),(R Z5266 u22 22),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2356 62),(R Z6162 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,Z7138,Z3359,Z3359⟩⟩,⟨⟨Z811,Z4686,Z811,Z811⟩,⟨Z1757,Z5489,Z1757,Z1757⟩,⟨Z2593,Z6472,Z2593,Z2593⟩,⟨Z3620,(R Z7563 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1128,(R Z4885 u117 117),Z1128,Z1128⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6777 u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4247 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R Z5174 u84 84) u117 117),Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6911,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z586,Z4534,Z586,Z586⟩,⟨Z1605,(R Z5293 u22 22),Z1605,Z1605⟩,⟨Z2404,Z6232,Z2404,Z2404⟩,⟨Z3430,Z7182,Z3430,Z3430⟩⟩,⟨⟨(R u26 Z873 26),Z4732,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1793 107),Z5527,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2651,(R Z6538 u28 28),Z2651,Z2651⟩,⟨Z3689,Z7599,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R (R Z7739 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z4778 u22 22),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1830,(R Z5568 u117 117),Z1830,Z1830⟩,⟨Z2681,Z6604,Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4008,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5072 u22 22) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z5748 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6835 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4380,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5217 u22 22),Z1461,Z1461⟩,⟨Z2261,Z6008,Z2261,Z2261⟩,⟨(R Z3233 u64 64),(R (R Z6996 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4583,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5427 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2446 107),(R Z6384 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3519,(R Z7353 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z7780 u116 116),(R u1 Z36 1)⟩,⟨(R Z995 u28 28),Z4825,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨Z2745,(R (R Z6676 u104 104) u108 108),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z304 7),(R Z4164 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5113 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2089 57),Z5778,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6864 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4415,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1498,(R Z5251 u22 22),Z1498,Z1498⟩,⟨Z2332,Z6092,Z2332,Z2332⟩,⟨Z3326,Z7098,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5466,Z1741,Z1741⟩,⟨(R u121 Z2547 121),(R Z6432 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R Z7830 u116 116),(R u65 Z69 65)⟩,⟨Z1108,Z4861,Z1108,Z1108⟩,⟨(R Z1922 u117 117),(R Z5689 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2849 u56 56),(R Z6726 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4216 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5151 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2154,Z5831,Z2154,Z2154⟩,⟨(R (R Z3092 u58 58) u64 64),Z6889,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4495,Z550,Z550⟩,⟨(R u96 Z1582 96),(R Z5271 u22 22),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6184,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3380,Z7146,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),Z4691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5494,Z1761,Z1761⟩,⟨(R Z2608 u116 116),(R Z6488 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3637,Z7582,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,⟨(R u7 Z1137 7),(R Z4890 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u104 104),Z5712,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2939 57),Z6800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4322,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1379,(R (R Z5179 u84 84) u117 117),Z1379,Z1379⟩,⟨(R u107 Z2233 107),(R Z5865 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),Z6947,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z602 14),Z4546,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5298 u22 22),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2426 u43 43),Z6252,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z7221,Z3446,Z3446⟩⟩,⟨⟨Z897,(R Z4756 u84 84),Z897,Z897⟩,⟨Z1803,Z5535,Z1803,Z1803⟩,⟨Z2657,(R (R Z6554 u28 28) u108 108),Z2657,Z2657⟩,⟨Z3707,Z7637,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3755,(R (R Z7746 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z969,Z4799,Z969,Z969⟩,⟨Z1834,Z5576,Z1834,Z1834⟩,⟨(R Z2692 u56 56),Z6628,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z247,(R Z4033 u117 117),Z247,Z247⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5092 u84 84),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R u71 Z2021 71),Z5762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),(R Z6842 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4390,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1471 u30 30),(R Z5223 u22 22),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2267 u43 43),(R Z6022 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3257,(R Z7004 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨(R Z2475 u64 64),(R Z6396 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R (R Z7360 u28 28) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7798 u104 104),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z4843,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1885,Z5667,Z1885,Z1885⟩,⟨(R u62 Z2789 62),(R Z6688 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4184 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5131 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R Z5785 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3045 121),(R Z6872 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4471,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5256 u22 22),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2342,Z6108,Z2342,Z2342⟩,⟨Z3337,(R Z7116 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z4666,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1749,Z5471,Z1749,Z1749⟩,⟨Z2573,(R Z6444 u116 116),Z2573,Z2573⟩,⟨Z3593,(R Z7525 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,Z4866,Z1116,Z1116⟩,⟨Z1927,(R Z5694 u117 117),Z1927,Z1927⟩,⟨(R u120 Z2858 120),(R Z6743 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4230 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z5156 u84 84),Z1358,Z1358⟩,⟨(R Z2162 u58 58),(R Z5839 u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6893,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z573 80),Z4510,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u96 Z1586 96),(R Z5276 u22 22),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2377 126),Z6200,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R Z7154 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5504 u117 117),Z1765,Z1765⟩,⟨Z2613,Z6510,Z2613,Z2613⟩,⟨Z3647,(R Z7589 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z166,Z3880,Z166,Z166⟩,⟨(R u7 Z1145 7),(R Z4900 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,Z5726,Z1975,Z1975⟩,⟨(R u57 Z2943 57),(R Z6808 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z5185 u84 84),Z1388,Z1388⟩,⟨(R (R u107 Z2238 107) u108 108),Z5968,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3199 126),Z6965,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,Z4558,Z625,Z625⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z5303 u22 22) u117 117),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2430,Z6268,Z2430,Z2430⟩,⟨Z3454,(R (R Z7253 u28 28) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z913 u84 84),(R Z4761 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨(R Z2661 u116 116),(R (R Z6564 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,(R Z7671 u116 116),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R (R Z7692 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z926,(R Z4767 u84 84),Z926,Z926⟩,⟨Z1823,Z5560,Z1823,Z1823⟩,⟨Z2668,Z6580,Z2668,Z2668⟩⟩,⟨⟨(R Z191 u84 84),Z3934,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5063 u22 22) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5734 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6818,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5208 u22 22),Z1393,Z1393⟩,⟨Z2254,(R Z5990 u28 28),Z2254,Z2254⟩,⟨(R u126 Z3208 126),(R Z6978 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4567,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5312 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2437,Z6292,Z2437,Z2437⟩,⟨Z3500,Z7307,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7757 u28 28) u116 116),(R u65 Z28 65)⟩,⟨Z977,Z4816,Z977,Z977⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨Z2732,(R Z6648 u116 116),Z2732,Z2732⟩⟩,⟨⟨Z289,(R Z4131 u84 84),Z289,Z289⟩,⟨(R u120 Z1212 120),(R Z5100 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2048,Z5769,Z2048,Z2048⟩,⟨(R u121 Z2964 121),Z6850,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z470,Z4399,Z470,Z470⟩,⟨Z1484,(R Z5229 u22 22),Z1484,Z1484⟩,⟨Z2318,Z6040,Z2318,Z2318⟩,⟨Z3317,(R (R Z7032 u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R Z4635 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,Z5452,Z1726,Z1726⟩,⟨Z2507,(R Z6411 u28 28),Z2507,Z2507⟩,⟨Z3564,(R (R Z7393 u108 108) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R Z7812 u108 108),(R u65 Z62 65)⟩,⟨Z1060,Z4849,Z1060,Z1060⟩,⟨Z1897,Z5681,Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6704 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4205 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5137 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5821,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6879 u108 108) u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4476,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1568,(R Z5262 u22 22),Z1568,Z1568⟩,⟨Z2348,Z6146,Z2348,Z2348⟩,⟨Z3353,(R Z7131 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4674,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1754,Z5486,Z1754,Z1754⟩,⟨(R Z2584 u58 58),Z6464,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3610,(R Z7555 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z4882,Z1125,Z1125⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R u120 Z2908 120),(R Z6769 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4236 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R Z5171 u84 84),Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R Z5848 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6898,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z580,Z4528,Z580,Z580⟩,⟨Z1594,(R Z5290 u22 22),Z1594,Z1594⟩,⟨(R u126 Z2391 126),Z6224,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,(R (R Z7168 u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z859,(R Z4719 u117 117),Z859,Z859⟩,⟨(R Z1789 u43 43),Z5524,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2634,(R Z6526 u116 116),Z2634,Z2634⟩,⟨Z3672,(R Z7594 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7721 u116 116),(R u1 Z15 1)⟩,⟨Z943,(R Z4774 u22 22),Z943,Z943⟩,⟨Z1827,Z5565,Z1827,Z1827⟩,⟨Z2675,(R Z6594 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3996,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5068 u22 22) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5742,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z6829 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1439 96),(R Z5214 u22 22),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2258,Z6002,Z2258,Z2258⟩,⟨Z3230,(R Z6993 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4574 u117 117),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u65 Z1694 65),Z5423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z6376,Z2441,Z2441⟩,⟨Z3506,(R Z7333 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R (R Z7766 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z986,Z4821,Z986,Z986⟩,⟨(R (R Z1868 u108 108) u116 116),Z5658,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2741,Z6664,Z2741,Z2741⟩⟩,⟨⟨Z296,(R Z4150 u84 84),Z296,Z296⟩,⟨(R u120 Z1224 120),(R Z5109 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),Z5774,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,(R Z6859 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4407 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1495,(R Z5247 u22 22),Z1495,Z1495⟩,⟨Z2325,Z6068,Z2325,Z2325⟩,⟨Z3322,(R Z7066 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4646,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6424,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7497 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R (R Z7823 u104 104) u108 108),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z4854,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1919,Z5686,Z1919,Z1919⟩,⟨Z2839,(R Z6721 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R Z4212 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u26 Z1296 26),(R Z5143 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2128 121),Z5827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6885,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z540,Z4488,Z540,Z540⟩,⟨Z1579,(R Z5267 u22 22),Z1579,Z1579⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6164 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3372,Z7139,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),Z4687,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5490 u117 117),Z1758,Z1758⟩,⟨Z2596,(R Z6476 u104 104),Z2596,Z2596⟩,⟨Z3632,(R Z7568 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨Z1959,Z5709,Z1959,Z1959⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6793,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4248 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R Z5176 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2228 107),Z5856,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6915 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4535,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u96 Z1634 96),(R (R Z5294 u22 22) u117 117),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2411,Z6240,Z2411,Z2411⟩,⟨Z3437,(R Z7186 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4751 u22 22) u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u107 Z1796 107),(R Z5528 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2652,(R Z6544 u28 28),Z2652,Z2652⟩,⟨Z3690,(R Z7601 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z4779 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,Z5570,Z1831,Z1831⟩,⟨Z2682,(R Z6612 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4012,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5088 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5749 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6837 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4382,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R (R Z5218 u22 22) u117 117),Z1464,Z1464⟩,⟨Z2262,(R Z6012 u104 104),Z2262,Z2262⟩,⟨(R Z3234 u64 64),(R (R Z6997 u28 28) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4584,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1701 65),Z5429,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R Z6386 u108 108),Z2451,Z2451⟩,⟨Z3521,(R Z7355 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R Z7785 u116 116),(R u1 Z37 1)⟩,⟨Z1023,Z4838,Z1023,Z1023⟩,⟨Z1874,Z5664,Z1874,Z1874⟩,⟨Z2772,(R Z6680 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z305 7),(R Z4171 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5127 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u57 Z2091 57),Z5781,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3029 57),(R Z6865 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,Z4416,Z493,Z493⟩,⟨Z1499,(R Z5252 u22 22),Z1499,Z1499⟩,⟨Z2334,(R Z6096 u116 116),Z2334,Z2334⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z748 71),Z4655,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5467,Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z6436 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7516,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R Z7832 u116 116),(R u65 Z70 65)⟩,⟨Z1110,Z4862,Z1110,Z1110⟩,⟨(R Z1923 u117 117),Z5691,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2850 u56 56),(R Z6738 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4224 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5152 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2157 u58 58),(R Z5833 u117 117),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4496,Z555,Z555⟩,⟨(R u96 Z1583 96),(R Z5272 u22 22),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R Z7147 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4695 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,(R Z5495 u117 117),Z1762,Z1762⟩,⟨(R Z2610 u116 116),Z6492,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3642,(R Z7584 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,⟨(R u7 Z1139 7),Z4893,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),(R Z5713 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6802 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4326,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z5181 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2234 107),(R Z5871 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6953,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4547,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u96 Z1643 96),(R (R Z5299 u22 22) u117 117),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2427 u43 43),(R Z6256 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩,⟨⟨Z909,(R Z4757 u84 84),Z909,Z909⟩,⟨(R u107 Z1805 107),Z5536,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,(R (R Z6556 u28 28) u108 108),Z2658,Z2658⟩,⟨Z3708,(R Z7646 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7749 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z971,Z4802,Z971,Z971⟩,⟨Z1835,(R Z5577 u117 117),Z1835,Z1835⟩,⟨Z2723,Z6632,Z2723,Z2723⟩⟩,⟨⟨(R u14 Z265 14),(R Z4035 u117 117),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R (R Z1206 u22 22) u32 32) u56 56),(R Z5095 u84 84),(R (R (R Z1206 u22 22) u32 32) u56 56),(R (R (R Z1206 u22 22) u32 32) u56 56)⟩,⟨(R u71 Z2022 71),Z5763,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4391,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1472 u30 30),(R Z5224 u22 22),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z6024 u116 116),Z2295,Z2295⟩,⟨(R Z3258 u128 128),(R Z7005 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4627,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5447,Z1718,Z1718⟩,⟨(R (R Z2477 u16 16) u64 64),Z6400,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3546,(R Z7361 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R Z7799 u108 108),(R u1 Z41 1)⟩,⟨(R Z1047 u22 22),Z4844,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1888,(R Z5668 u117 117),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6692 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4187 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R Z5132 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5788,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),(R (R Z6874 u104 104) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4472,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1553,(R Z5257 u22 22),Z1553,Z1553⟩,⟨Z2344,Z6116,Z2344,Z2344⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z791 80),Z4667,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1750,Z5481,Z1750,Z1750⟩,⟨Z2576,Z6448,Z2576,Z2576⟩,⟨Z3595,(R (R Z7529 u28 28) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R (R Z7848 u104 104) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z4867,Z1119,Z1119⟩,⟨Z1928,Z5696,Z1928,Z1928⟩,⟨(R u120 Z2859 120),(R Z6746 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4231 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1360,(R Z5165 u84 84),Z1360,Z1360⟩,⟨Z2171,Z5841,Z2171,Z2171⟩,⟨(R (R Z3120 u108 108) u128 128),Z6894,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z574,Z4511,Z574,Z574⟩,⟨(R u96 Z1588 96),(R Z5285 u22 22),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2380 126),Z6204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R Z7156 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),Z4707,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R Z5505 u117 117),Z1768,Z1768⟩,⟨Z2619,Z6512,Z2619,Z2619⟩,⟨Z3649,(R Z7590 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z182,Z3881,Z182,Z182⟩,⟨(R u7 Z1146 7),(R (R Z5058 u22 22) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u104 104),Z5730,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2944 57),Z6811,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5186 u84 84),Z1389,Z1389⟩,⟨(R (R u107 Z2239 107) u108 108),Z5976,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3204 126),(R Z6966 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z641,Z4560,Z641,Z641⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5305 u22 22),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u107 Z2432 107),Z6272,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,(R (R Z7255 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4762 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5545,Z1819,Z1819⟩,⟨(R Z2662 u116 116),(R Z6568 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3715,(R Z7674 u108 108),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37040 ok37040)
