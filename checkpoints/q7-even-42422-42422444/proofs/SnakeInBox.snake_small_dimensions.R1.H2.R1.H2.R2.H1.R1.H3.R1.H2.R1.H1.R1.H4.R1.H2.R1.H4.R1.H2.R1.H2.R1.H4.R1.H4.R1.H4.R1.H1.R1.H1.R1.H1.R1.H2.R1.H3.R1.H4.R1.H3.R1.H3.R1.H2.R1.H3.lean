import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s40538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1116976278524985368) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 9150611991234194735176) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 134703463465030) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79790579942186610048679940) (lf 3359083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786243596) (lf 981890277923356712) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 6493947543058389352456) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 123151745089547) (lf 14026940557) (lf 14026940557)) (node (lf 20669825044) (lf 981879282807242796) (lf 20669825044) (lf 20669825044)) (node (lf 14698569875) (lf 1130525561656688652) (lf 14698569875) (lf 14698569875)) (node (lf 3080313) (lf 6125057704176870785044) (lf 3080313) (lf 3080313))) (node (node (lf 1253525) (lf 1008918476045942860) (lf 1253525) (lf 1253525)) (node (lf 1144019871287591070) (lf 9371972910223507357750) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701903) (lf 1103486373316771876) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 909828290133966874) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 900803493995544600) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399367) (lf 981896876067078220) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 1130517868430622782) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 112157300195368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 1941681) (lf 891813890416492552) (lf 1941681) (lf 1941681))) (node (node (lf 14161191059) (lf 1026915282369413164) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 9150611975841031946284) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 1130517865612050452) (lf 14966907031) (lf 14966907031)) (node (lf 2007261) (lf 855785094202769428) (lf 2007261) (lf 2007261))) (node (node (lf 119857371897994) (lf 136347495596043) (lf 119857371897994) (lf 119857371897994)) (node (lf 12953559225) (lf 981890277923520576) (lf 12953559225) (lf 12953559225)) (node (lf 17114587355) (lf 1130500274633703462) (lf 17114587355) (lf 17114587355)) (node (lf 3227927) (lf 882806693040783396) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 981868288764755992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 1026940568519524436) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930565173291) (lf 1130534361642156102) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1117015860944044072) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 1103490769484300296) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 10201768082) (lf 100062672109575) (lf 10201768082) (lf 10201768082)) (node (lf 136352328261814) (lf 8412616117599299239990) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 1130512368188047382) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 8191291198819703324692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302683) (lf 123154362876000) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 1843423) (lf 1103478677137915946) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 7453376409769309945894) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95669055742090) (lf 1026915279751708712) (lf 95669055742090) (lf 95669055742090)) (node (lf 51132727140427) (lf 136347495776340) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315497005) (lf 6493884492663606050824) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433735) (lf 1026904286984699928) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681310224) (lf 9371765739143089799212) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101206733) (lf 1103473177566429196) (lf 15101206733) (lf 15101206733)) (node (lf 8523800679) (lf 6272640659568023879692) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159251) (lf 1116998270033264704) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 1035927976699134006) (lf 8523358271) (lf 8523358271)) (node (lf 6510321755) (lf 1103489671180615706) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 936849887629803542) (lf 3187075) (lf 3187075))) (node (node (lf 123155906756752) (lf 1117019160754192486) (lf 123155906756752) (lf 123155906756752)) (node (lf 125907571876035) (lf 1026930672914825288) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1103486374122078256) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 891817192172601406) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3309887) (lf 286727) (lf 286727)) (node (lf 3020234789) (lf 8412490000317058220056) (lf 3020234789) (lf 3020234789)) (node (lf 15503843527) (lf 9371981927318366765128) (lf 15503843527) (lf 15503843527)) (node (lf 13208400238163494748198) (lf 134704134553680) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 684626317392527492) (lf 3539307) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 918844280247222312) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 9372063005305799114848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 6493992579054663139336) (lf 17114718383) (lf 17114718383))) (node (node (lf 1450129) (lf 7113867275) (lf 1450129) (lf 1450129)) (node (lf 65425170161687) (lf 94565114216492) (lf 65425170161687) (lf 65425170161687)) (node (lf 1531274456545771540) (lf 1130488178797658132) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2056411) (lf 7305649324896429572116) (lf 2056411) (lf 2056411))) (node (node (lf 12416393353) (lf 1117004867103031372) (lf 12416393353) (lf 12416393353)) (node (lf 175926223028272) (lf 1116992771199942710) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756454942) (lf 1130512369127571492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178765) (lf 7305658340891777351716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 9371846792941266337816) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512009) (lf 9150593979034708475980) (lf 13490512009) (lf 13490512009)) (node (lf 16711999717) (lf 1103490773510832196) (lf 16711999717) (lf 16711999717))) (node (node (lf 5167751181) (lf 3506553) (lf 5167751181) (lf 5167751181)) (node (lf 3288719403) (lf 125351037141032) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1103473177297993736) (lf 14027448523) (lf 14027448523)) (node (lf 17248690353) (lf 1071957875511640072) (lf 17248690353) (lf 17248690353))) (node (node (lf 12013756563) (lf 1144008872412823596) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 1116987273641803820) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040033) (lf 1130493676490096662) (lf 2040033) (lf 2040033)) (node (lf 1810621) (lf 936849887495585812) (lf 1810621) (lf 1810621))) (node (node (lf 6241345549) (lf 1008926169741606923) (lf 6241345549) (lf 6241345549)) (node (lf 17248559289) (lf 105560230494272) (lf 17248559289) (lf 17248559289)) (node (lf 17114587343) (lf 1130507971215212582) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 6494019617145101828134) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 9150611964845915668504) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1144034160575987796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 1130525565817438282) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 83571943604235) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1144039658134208552) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 1103496267042521096) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 1237015) (lf 1237015)) (node (lf 136352328261784) (lf 9371846809433940754486) (lf 136352328261784) (lf 136352328261784)) (node (lf 12765561280206010400794) (lf 1130517865746268182) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445881521099197104318) (lf 6272631657866327261206) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671579287) (lf 1117015860944044043) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1116998268758081600) (lf 15235342531) (lf 15235342531)) (node (lf 1843409) (lf 1130507971483648042) (lf 1843409) (lf 1843409)) (node (lf 3457321) (lf 882806693443436586) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1144008871808172072) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 6124985639985762959368) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 94560953106443) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 7527172396562072010796) (lf 12953460911) (lf 12953460911)) (node (lf 14027399313) (lf 1130500272888872972) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 7010528436916257636364) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 981894678989979720) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 8265123229802647207990) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 1130514567479771162) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 7674737329858134196246) (lf 3252619) (lf 3252619))) (node (node (lf 123158188458128) (lf 136348770959466) (lf 123158188458128) (lf 123158188458128)) (node (lf 125907840311429) (lf 1144024264971288648) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603340847750594596) (lf 1130512369932877872) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3424565) (lf 909834889216999492) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8043600154838469885976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 981896874993287244) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 134706147819630) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609030) (lf 3309935) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 1026930672914726952) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 9372063007504822370404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 7010510420318724866056) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 139646432772107) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759362191382) (lf 8412697176895033917484) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1728711) (lf 1130496974890811412) (lf 1728711) (lf 1728711)) (node (lf 2056429) (lf 7305658332095684329492) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 123154631229524) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 8043681241621995257920) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321435) (lf 1130517866685792292) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 7231889378995314442276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1008889885857841176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 9371972922318135263308) (lf 114912455598217) (lf 114912455598217)) (node (lf 16711999689) (lf 1103512763743715396) (lf 16711999689) (lf 16711999689))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 139646433132584) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103478674856214536) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 172051) (lf 918834388870463542) (lf 172051) (lf 172051)) (node (lf 9076626847213796245654) (lf 8043645207327418089526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101141145) (lf 1103478675795738646) (lf 15101141145) (lf 15101141145)) (node (lf 69826975227967) (lf 7305793440084505690132) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 156136825323532) (lf 119856096428122) (lf 156136825323532) (lf 156136825323532)) (node (lf 4765294659) (lf 8412697187890150195264) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457348688) (lf 1103492970520854566) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 855785095410728998) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9372062965723380514840) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 1117015860944044116) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355929156955920744490) (lf 1130525566220091472) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187975) (lf 83571943735320) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 139646433312808) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502292496) (lf 1103512759717183496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 981890277923356683) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 172627486654490) (lf 8412634131997808754742) (lf 172627486654490) (lf 172627486654490)) (node (lf 122610245066907) (lf 1103472078994309146) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067233) (lf 6494019608349008805910) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966579351) (lf 1144037459983581280) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8043699260418551283784) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1130514568553513002) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 891813893100847152) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 59926403964941) (lf 981884780365135912) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 9371972930014716657754) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 7305577260705321746440) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 105562176487464) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 900814490588217388) (lf 12953460881) (lf 12953460881)) (node (lf 6107603027) (lf 1103489670241091596) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 891813890684928012) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893333) (lf 109960223342664) (lf 10268893333) (lf 10268893333)) (node (lf 140200686117047) (lf 9371927874227233570870) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 1103473179177041956) (lf 761941) (lf 761941)) (node (lf 3416479) (lf 6272640667264605274138) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 774702701744554008) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 9150566955237920948296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789637) (lf 1130517867491098672) (lf 15369789637) (lf 15369789637)) (node (lf 3359031) (lf 936857586492899398) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 8412580072309605793816) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 1117004865827668044) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1103490773108179006) (lf 16577781927) (lf 16577781927))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1144024264971190312) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1103458883646619656) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 828759097586614280) (lf 1958065) (lf 1958065))) (node (node (lf 5570224147) (lf 94567328809004) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 8412724198492798189612) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 1130507970007253012) (lf 2023623) (lf 2023623)) (node (lf 2105581) (lf 7305676346494193844244) (lf 2105581) (lf 2105581))) (node (node (lf 50029859659795) (lf 7114227723) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953575601) (lf 9150485886046581620800) (lf 12953575601) (lf 12953575601)) (node (lf 15101321375) (lf 1130534359360454692) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 1116976278525345816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712329) (lf 1117004865827848268) (lf 1712329) (lf 1712329)) (node (lf 136354878750920) (lf 1130517868967493702) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 119853881704488) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1103486371437723656) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267))) (node (node (lf 172037) (lf 981884783653765174) (lf 172037) (lf 172037)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278171) (lf 1130507970141470742) (lf 51133398278171) (lf 51133398278171)) (node (lf 1720444884563509310) (lf 7674737328758622568468) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596059) (lf 1144034161180262490) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 9371927879724791709760) (lf 5570650179) (lf 5570650179)) (node (lf 193520556802128) (lf 1103503965637296166) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 918828887084204072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981896882577490058) (lf 1117018059967332436) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742797) (lf 1130534363252768862) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302667) (lf 83571944095768) (lf 1302667) (lf 1302667)) (node (lf 26941055115281) (lf 8043600165833586163756) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027448521) (lf 1130485979237498892) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 6493947545257412608012) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 1035933476472012864) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 9371864823832450269238) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130500273828397082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105569) (lf 855785094336987158) (lf 2105569) (lf 2105569))) (node (node (lf 12953264273) (lf 1117018061242564708) (lf 12953264273) (lf 12953264273)) (node (lf 55531042054213) (lf 9150503904843137646664) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1103512761998884906) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 7305766433879904206896) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3359079) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 1116992771199516712) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 1117012562409242714) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291535) (lf 8781316786604770230280) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 5637472267) (lf 5436219409) (lf 5436219409)) (node (lf 100067571941522) (lf 8043699245025388494892) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794259) (lf 1130514566540247052) (lf 1794259) (lf 1794259)) (node (lf 2039929) (lf 828744804740546580) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 1144024265575612488) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551833759) (lf 9371954895824997842998) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 1103478676735262756) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 83568521183256) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 1008916274808094792) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 1130534360165761072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 1071971072872398928) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1143997876691861528) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 9371972920119112007752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 138001998348358) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1035951066711900256) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 828747002958528520) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187977) (lf 125353654517800) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 1008900880974118956) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 1103512759985618956) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 6272631656766815633428) (lf 2040055) (lf 2040055))) (node (node (lf 101715094446217) (lf 1026932874287022156) (lf 101715094446217) (lf 101715094446217)) (node (lf 9371810785588483047582) (lf 1035927976967716918) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701855) (lf 1130507971080994852) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 936849887898239002) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8412616101106624823320) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9150566957436944203852) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 1130525565012131902) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 1117004865827602472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1130488177992351752) (lf 6375989319) (lf 6375989319)) (node (lf 2105553) (lf 909828288926007304) (lf 2105553) (lf 2105553))) (node (node (lf 10403111059) (lf 94567328989228) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 9371972904725949218860) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 1130534358286712852) (lf 16577716375) (lf 16577716375)) (node (lf 2007229) (lf 882806691967041556) (lf 2007229) (lf 2007229))) (node (node (lf 119857170497674) (lf 136348770959444) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559217) (lf 1008911876090396736) (lf 12953559217) (lf 12953559217)) (node (lf 14967070879) (lf 134702523793446) (lf 14967070879) (lf 14967070879)) (node (lf 3277079) (lf 891813892295540772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9150566928849641881624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1035947767908483156) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 1103496271471706186) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647185) (lf 3408255) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1144037459110920232) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412365) (lf 1130512367248523272) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 100064618692662) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116998273120780440) (lf 8486403093894271664182) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12765570287955625001034) (lf 1103492969447112726) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 9445881521099734106334) (lf 8781587009179482718228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302679) (lf 123152416636939) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 9371972915721065496640) (lf 15235326147) (lf 15235326147)) (node (lf 15101321425) (lf 1130500274902138922) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 7674737338654227218470) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 94569476931722) (lf 1035922479140667432) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928820162635) (lf 139646433312852) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941733) (lf 828739306377019400) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 1116976279532273688) (lf 1695879) (lf 1695879)) (node (lf 11215908654132547092496) (lf 864785692092792876) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085556881) (lf 1130494775330652172) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 828753600296828940) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 918844284206678088) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 100062672355382) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869909) (lf 1130511268944838682) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507288) (lf 1144040757645852683) (lf 123158188507288) (lf 123158188507288)) (node (lf 125907840311491) (lf 1035937872303784008) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309873) (lf 909831590682116158) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 774702705905336344) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 1117002666804592712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911075) (lf 138002669437008) (lf 16040911075) (lf 16040911075))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460059277) (lf 109956800512040) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 9150621013826612281444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452495) (lf 828752500516749320) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712273) (lf 9329000488) (lf 1712273) (lf 1712273)) (node (lf 65424633159703) (lf 1116987273641623596) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 1103472078591655956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 893021) (lf 7674584206371291693076) (lf 893021) (lf 893021))) (node (node (lf 1253513) (lf 1144026464867303500) (lf 1253513) (lf 1253513)) (node (lf 21475369022) (lf 1144014369366818870) (lf 21475369022) (lf 21475369022)) (node (lf 105785658228184424664121374) (lf 1103492970386636836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 6494019616045590200356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 918817892505059352) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 9371954907919625748556) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 1103492972534120516) (lf 15504023753) (lf 15504023753))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 126450682986536) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1130494775062216712) (lf 14027448519) (lf 14027448519)) (node (lf 1153052362329948336) (lf 7305766411889671651336) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14161240211) (lf 1144008872681259052) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1144008871808679980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843353) (lf 1103473178237517846) (lf 1843353) (lf 1843353)) (node (lf 9445858999802391134396) (lf 999900282278887444) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 156136825372692) (lf 1008926172627337306) (lf 156136825372692) (lf 156136825372692)) (node (lf 17248559281) (lf 1116998268757901376) (lf 17248559281) (lf 17248559281)) (node (lf 17114587295) (lf 1103489671985922086) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 828755801064947750) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 9150620972045170425880) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 1026943867054456916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475786) (lf 1103512764146368586) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647215) (lf 9060024331) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 1117019159478976552) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1130517864806744072) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056371) (lf 8781316788803793485836) (lf 2056371) (lf 2056371))) (node (node (lf 30238247673875) (lf 1144014369366392843) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228210715) (lf 918834385179476022) (lf 4228210715) (lf 4228210715)) (node (lf 122610379350219) (lf 1130525562327777302) (lf 122610379350219) (lf 122610379350219)) (node (lf 9408965512754617893054) (lf 6493992586751244533782) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12819095707) (lf 1117015862219309152) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1144019866924957760) (lf 14161633475) (lf 14161633475)) (node (lf 2105569) (lf 1103489672254357546) (lf 2105569) (lf 2105569)) (node (lf 3162411) (lf 891813892698193962) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 900819985864507432) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 9150593986731289870426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 6493920521460625080328) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 94567328481320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 900814489111822380) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 134702523580428) (lf 15101206673) (lf 15101206673)) (node (lf 16712130743) (lf 828759097855049740) (lf 16712130743) (lf 16712130743))) (node (node (lf 153933305790484) (lf 1008916276754251848) (lf 153933305790484) (lf 153933305790484)) (node (lf 96114251527134608588390430) (lf 8486484158687564480566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321741) (lf 1130517866014703642) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 6125057707475405668378) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 139647037456490) (lf 1335331) (lf 1335331)) (node (lf 1026932878649893058) (lf 8412697192288196706376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1603336999258325028) (lf 1103492971191943216) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 936856486981271620) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 819738702179123224) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1008918473160163404) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 138004682702958) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 1035937872303685672) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1117019159479009382) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 7305658325498614562824) (lf 16040960177) (lf 16040960177))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 8486484153190006341676) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 134702523645972) (lf 1728663) (lf 1728663)) (node (lf 2056413) (lf 7674593213570546450452) (lf 2056413) (lf 2056413))) (node (node (lf 253979) (lf 126452897726548) (lf 253979) (lf 253979)) (node (lf 12953575613) (lf 8412616123096857378880) (lf 12953575613) (lf 12953575613)) (node (lf 123710025195727) (lf 1103503965503078436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1026904284635758616) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646789) (lf 1035940071595622476) (lf 1646789) (lf 1646789)) (node (lf 2040037) (lf 1130534361507938372) (lf 2040037) (lf 2040037))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 1008926169741606952) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1130500272620437512) (lf 14966972619) (lf 14966972619)) (node (lf 203417570787410) (lf 5682263784414951669772) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 204821) (lf 100061195714567) (lf 204821) (lf 204821)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950489) (lf 1130500273559961622) (lf 16711950489) (lf 16711950489)) (node (lf 69826438225983) (lf 7453367392674450538516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 1117012562409111563) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818524) (lf 1130514568285077542) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440925) (lf 882806693175001126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 819749693805658152) (lf 7181017131) (lf 7181017131)) (node (lf 8043708269824413548682) (lf 1144037459110920276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164155175485482) (lf 1103512764549021776) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302673) (lf 83565568262155) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1144050653250650152) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 1130534357481406472) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056518695862450) (lf 828744804203675660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632912558071889926) (lf 981890281211904064) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 21072527386) (lf 8486421108292781178934) (lf 21072527386) (lf 21072527386)) (node (lf 122610245001371) (lf 1130493676758532122) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067201) (lf 828755799991205910) (lf 17249067201) (lf 17249067201))) (node (node (lf 14966841503) (lf 1035953267949748324) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150531) (lf 8412634141893413404744) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 1103496269324222506) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 909828291610361904) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1026920777309929512) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 1035947768177016922) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833871) (lf 7453151213295266594824) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 109960223064104) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 9150485875051465343020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 1103490769752735756) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 909828289194442764) (lf 2023655) (lf 2023655))) (node (node (lf 10268893321) (lf 109960491778120) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117039) (lf 8412724203990356328502) (lf 140200686117039) (lf 140200686117039)) (node (lf 761933) (lf 1130494776941264932) (lf 761933) (lf 761933)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 819738698689347608) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 9371927884122838220872) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369789605) (lf 1103503966308384816) (lf 15369789605) (lf 15369789605)) (node (lf 3408183) (lf 999907981276201030) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 864774698452910104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1144026463994544204) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1130512370872401982) (lf 15503777959) (lf 15503777959))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 112155823800360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1130480481410842632) (lf 7449747535) (lf 7449747535)) (node (lf 17248936113) (lf 7305703361494888349704) (lf 17248936113) (lf 17248936113))) (node (node (lf 10134659219) (lf 981879286095626284) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 1103489670777962516) (lf 1630359) (lf 1630359)) (node (lf 2105565) (lf 828759098391920660) (lf 2105565) (lf 2105565))) (node (node (lf 6107160603) (lf 9329000532) (lf 6107160603) (lf 6107160603)) (node (lf 141300197744817) (lf 918839882737614912) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202833862863) (lf 1103475378334548006) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1143997876692221976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399305) (lf 1144026463994724428) (lf 14027399305) (lf 14027399305)) (node (lf 61030211084363) (lf 1103503967784779846) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 918828891648401546) (lf 3506557) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600047) (lf 1117012562409111592) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1130507969201946632) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251))) (node (node (lf 696341) (lf 1008906381149601846) (lf 696341) (lf 696341)) (node (lf 136901614297241) (lf 9150449851752004452406) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398212635) (lf 1103489670912180246) (lf 51133398212635) (lf 51133398212635)) (node (lf 1720444884026638398) (lf 8191246162823429537812) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228112407) (lf 1144034161448697946) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 8412724209487914467392) (lf 6644392003) (lf 6644392003)) (node (lf 15101321437) (lf 1130525563401519142) (lf 15101321437) (lf 15101321437)) (node (lf 3309861) (lf 999900283486847014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 94563637493800) (lf 96218878664867) (lf 96218878664867)) (node (lf 981897982089117834) (lf 1144039658134208596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 5460866824533992112136) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 83568521052171) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 8412535047308448284716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206735) (lf 1130488178260787212) (lf 15101206735) (lf 15101206735)) (node (lf 8523817079) (lf 828747003226963980) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615582834835) (lf 1035933476740448320) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592311) (lf 981884780365381686) (lf 4362592311) (lf 4362592311)) (node (lf 9224362949183415074970) (lf 134702523695130) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105537) (lf 882806692101259286) (lf 2105537) (lf 2105537))) (node (node (lf 15101075609) (lf 1144039659006836836) (lf 15101075609) (lf 15101075609)) (node (lf 55531042086981) (lf 9371864833728054919240) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1130534359763107882) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7674737344151785357360) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133852274697) (lf 3408231) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532859376786292772) (lf 1144014369366392872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301381) (lf 1144034160576118874) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731940489) (lf 9328820264) (lf 9731940489) (lf 9731940489)) (node (lf 2523172) (lf 8412634126500250615852) (lf 2523172) (lf 2523172)) (node (lf 1728707) (lf 1103496267310956556) (lf 1728707) (lf 1728707)) (node (lf 25233924214) (lf 7231799298206673846292) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893321) (lf 112159514853452) (lf 10268893321) (lf 10268893321)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160135155916) (lf 1130500274499485732) (lf 123160135155916) (lf 123160135155916)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 981868287690604568) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 9150593976835685220424) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 134702926594110) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7674755369545411149892) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 774702704428941336) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 1035937872572366920) (lf 13893181639) (lf 13893181639)) (node (lf 13208400242012121219142) (lf 134703731900490) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511147) (lf 105560230330408) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 9150621011627589025888) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7305604282303086018568) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 126450682626059) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1026915279752036396) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 1130534357749841932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039993) (lf 6493992585651732906004) (lf 2039993) (lf 2039993))) (node (node (lf 10268876937) (lf 1035940073810214988) (lf 10268876937) (lf 10268876937)) (node (lf 1144019320927797406) (lf 9150620988537844842550) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364451407) (lf 1103489671851704356) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 6272640672762163413028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 900803495471939608) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455614601) (lf 9371927886321861476428) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 1103512763341062206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 119852807913512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1103472077786349576) (lf 7449731143) (lf 7449731143)) (node (lf 2105521) (lf 936849886690279432) (lf 2105521) (lf 2105521))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150620983040286703660) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 1130488178931875862) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1941725) (lf 891813891221798932) (lf 1941725) (lf 1941725))) (node (node (lf 981871590588432522) (lf 139646433132555) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526449) (lf 1026926274868314176) (lf 12953526449) (lf 12953526449)) (node (lf 140202699612367) (lf 138001058676774) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293463) (lf 936849888569327652) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 9371927857734559154200) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 119853881704532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 1130517869235929162) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253963) (lf 3441023) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 125351439925288) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 1103492968507588616) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 10000416900) (lf 100062672109579) (lf 10000416900) (lf 10000416900)) (node (lf 136351858475160) (lf 900819988146356278) (lf 136351858475160) (lf 136351858475160)) (node (lf 12765570287955625000986) (lf 1130514567211335702) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445881521099734106302) (lf 6051225692985136201750) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1564831) (lf 123154631311456) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 1843421) (lf 134702523826218) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 8191246172719034187814) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 95668988559498) (lf 94565113888808) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921869) (lf 1144050653250650196) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941709) (lf 5534689829625983565832) (lf 1941709) (lf 1941709))) (node (node (lf 1433759) (lf 94560953106439) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 8412580083304722071596) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 1130496974353940492) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 7305658327697637818380) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 918844284475113544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341879) (lf 1116992771199762486) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1130512368456482842) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 1071957876451164182) (lf 3219847) (lf 3219847))) (node (node (lf 123158188507280) (lf 136348502524010) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907840344261) (lf 109958277005384) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1103489672657010736) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 936853188446388286) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 6778331173) (lf 9150359763266782461976) (lf 6778331173) (lf 6778331173)) (node (lf 1646665) (lf 1144024264971468872) (lf 1646665) (lf 1646665)) (node (lf 15504007367) (lf 134705074077790) (lf 15504007367) (lf 15504007367))) (node (node (lf 900799099506311300) (lf 3244399) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 981894675969933352) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 1117018059967381604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 6272640657369000624136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 136348502523944) (lf 14027202705) (lf 14027202705)) (node (lf 1396180759832092710) (lf 1144008871808499756) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1531274456545656852) (lf 1130493676355878932) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 25502253148) (lf 6494001592850987663380) (lf 25502253148) (lf 25502253148))) (node (node (lf 1515673) (lf 119852807913483) (lf 1515673) (lf 1515673)) (node (lf 175926223028272) (lf 9372062982216054931510) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 1130514568150859812) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244301) (lf 828755800930730020) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 9150503878454858579992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1026932872340865100) (lf 14027399365) (lf 14027399365)) (node (lf 2040039) (lf 1103496271069052996) (lf 2040039) (lf 2040039))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 7114227752) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1103475376321282056) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9372062976718496792620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1646745) (lf 1130494776001740822) (lf 1646745) (lf 1646745)) (node (lf 2089087) (lf 1071957876316946452) (lf 2089087) (lf 2089087))) (node (node (lf 156136825372684) (lf 1035947770123173978) (lf 156136825372684) (lf 156136825372684)) (node (lf 9445602264933595545776) (lf 1144019866924777536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9371954918371161129118) (lf 1103490771497566246) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 828759099599880230) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 1333088032240467976) (lf 1116976278525526040) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 113813212455107) (lf 1035951066443415636) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535475754) (lf 1130534361910591562) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 81605370723245044590002182) (lf 100064618266635) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1144040757645852712) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 1103503963624030216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 6051207673089068548108) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 900825487650652224) (lf 30238650343447) (lf 30238650343447)) (node (lf 21072691242) (lf 8043699250522946633782) (lf 21072691242) (lf 21072691242)) (node (lf 121510733373595) (lf 1103512760656707606) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067257) (lf 828753600967917590) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966579355) (lf 1144037459715145824) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 9372062987713613070400) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 1130511270018580522) (lf 17248821457) (lf 17248821457)) (node (lf 3195179) (lf 909828291207708714) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 59926672416811) (lf 918834384642424872) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082885) (lf 1026940568922259546) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 828743704423596040) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 100059182333963) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 8265082710607389065360) (lf 138001058463756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783975) (lf 7010555458514021908492) (lf 17114783975) (lf 17114783975))) (node (node (lf 153933305774088) (lf 1026930675263766600) (lf 153933305774088) (lf 153933305774088)) (node (lf 106115691372719) (lf 981884781439172662) (lf 106115691372719) (lf 106115691372719)) (node (lf 794717) (lf 1130525562596212762) (lf 794717) (lf 794717)) (node (lf 3318163) (lf 6272631660065350516762) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 139647305891946) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 8486484168583169130568) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134568224772871192612) (lf 1130514568956166192) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3506485) (lf 1071964475802632260) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 864774696976515096) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1026932871938080844) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1103489673596534846) (lf 16040911015) (lf 16040911015))) (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 109958276907048) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 9372063008604333998182) (lf 5436465227) (lf 5436465227)) (node (lf 2105583) (lf 6494019600652427411464) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 918828891312324652) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 981879283881033772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 138001058529300) (lf 1827015) (lf 1827015)) (node (lf 2056381) (lf 6494019607249497178132) (lf 2056381) (lf 2056381))) (node (node (lf 221203) (lf 126450682986507) (lf 221203) (lf 221203)) (node (lf 106115691389105) (lf 8486403099391829803072) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 1130525563267301412) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 8781415881189735350308) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1035911484024717336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 9150621000632472748108) (lf 13490495625) (lf 13490495625)) (node (lf 1876169) (lf 1130514570432561222) (lf 1876169) (lf 1876169))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 1026940568519524392) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 134702523547656) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 100061195714571) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 8412580088802280210486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475868312) (lf 134702523662358) (lf 136354475868312) (lf 136354475868312)) (node (lf 1720444884563640414) (lf 7674728321559367811092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 981890278997311552) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457348688) (lf 1103496269055787046) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 7181033515) (lf 864785690750451752) (lf 7181033515) (lf 7181033515)) (node (lf 927853687049044106) (lf 1035953265466703956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 1130534362313244752) (lf 1941613) (lf 1941613))) (node (node (lf 1433745) (lf 900803497418096664) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 7527091331768779194412) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573325) (lf 1103463281961631756) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040053) (lf 6051225687487578062860) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856673923078) (lf 1008911878707740736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953559213) (lf 918834386655871030) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 1130494776270176282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 828759098526138390) (lf 2105593) (lf 2105593))) (node (node (lf 12953313433) (lf 125351439925259) (lf 12953313433) (lf 12953313433)) (node (lf 46734412161093) (lf 8486421118188385828936) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1130517867088445482) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 936849889374634032) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 1035927976698888232) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 9150621008329054142554) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076833839) (lf 7674512142180183867400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 112159514787880) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 9371846803936382615596) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 1130512367516958732) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 936849886958714892) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 1117002667811340360) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117023) (lf 1008906379203444790) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305051) (lf 1103475378200330276) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 6494019610548032061466) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 864774695634141208) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 8412724213885960978504) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676933) (lf 1130525564072607792) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 9150449835259330035736) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 8265123241897275113548) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 1130514569895690302) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 1008918473160097832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 16040730801) (lf 855785093397463048) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403094675) (lf 1008900880973791243) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 8486529189186280128556) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1130512368053829652) (lf 2023575) (lf 2023575)) (node (lf 2105533) (lf 7305703368091958116372) (lf 2105533) (lf 2105533))) (node (node (lf 86871821664394) (lf 136347495596039) (lf 86871821664394) (lf 86871821664394)) (node (lf 17248559295) (lf 8265060184905422045248) (lf 17248559295) (lf 17248559295)) (node (lf 140202833862815) (lf 1130496976098770982) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162391) (lf 7674638258362913259556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 8412697165899917639704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646729) (lf 9372062994310682837068) (lf 1646729) (lf 1646729)) (node (lf 61030211084331) (lf 1130525565549002822) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702699) (lf 1144034160575987752) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 1103489669972656136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219))) (node (node (lf 83572884127876) (lf 1008906381418037302) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184537) (lf 900819986669961270) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909905995) (lf 1130511268676403222) (lf 52232909905995) (lf 52232909905995)) (node (lf 141304358756543) (lf 8781541973183208931348) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 1103512761730449446) (lf 15101321437) (lf 15101321437)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3293535) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 981879282806915112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1117019159478976596) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 6051162634893771505672) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695883) (lf 981868287690473483) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 819749697295401004) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 1103472078054785036) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 828752500785184780) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893331) (lf 105560230330379) (lf 10268893331) (lf 10268893331)) (node (lf 4362592303) (lf 1008906378532257846) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956382669815962) (lf 138001058578458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248821441) (lf 891813891356016662) (lf 17248821441) (lf 17248821441))) (node (node (lf 15101075601) (lf 1117019159478976519) (lf 15101075601) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 981894675970031688) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 134702523875376) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 8191246178216592326704) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532859376786292748) (lf 900825483422728232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323589) (lf 9372063002007264231514) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538449985582) (lf 7305586267904576503816) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187981) (lf 119856096297000) (lf 1187981) (lf 1187981)) (node (lf 2523156) (lf 918828889097732140) (lf 2523156) (lf 2523156)) (node (lf 1728659) (lf 1130517865075179532) (lf 1728659) (lf 1728659)) (node (lf 25233924214) (lf 7305586274501646270484) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393367) (lf 981896878281670732) (lf 12416393367) (lf 12416393367)) (node (lf 1144019871287656622) (lf 1026920777712959542) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 134702523777060) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 882806692369694746) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 1026904284635398168) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 138001461477438) (lf 56631493189671) (lf 56631493189671)) (lf 3440955))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 548869) (lf 548869)) (node (lf 6778298403) (lf 8043555118842196099096) (lf 6778298403) (lf 6778298403)) (node (lf 15503794375) (lf 9150620998433449492552) (lf 15503794375) (lf 15503794375)) (node (lf 13208400242012121219110) (lf 138002266783818) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79791760605869320014209030) (lf 3457387) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1117015860944126048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 6272631650169745866760) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940553) (lf 126453166161960) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161703) (lf 1035922479140995116) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531274456545771588) (lf 1130485979774369812) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2089211) (lf 828752501322055700) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 112159515033676) (lf 12416393365) (lf 12416393365)) (node (lf 1581121) (lf 9371981917422762115126) (lf 1581121) (lf 1581121)) (node (lf 69825364451359) (lf 1103490771363348516) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 9150485864056349065240) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646791) (lf 8412724216084984234060) (lf 1646791) (lf 1646791)) (node (lf 1892581) (lf 1130534361105285182) (lf 1892581) (lf 1892581))) (node (node (lf 3020005381) (lf 3473785) (lf 3020005381) (lf 3020005381)) (node (lf 1433647) (lf 123151745450024) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 1712305) (lf 999900281473581064) (lf 1712305) (lf 1712305))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9371981911925203976236) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 1103472078725873686) (lf 1843401) (lf 1843401)) (node (lf 1941693) (lf 909828289731313684) (lf 1941693) (lf 1941693))) (node (node (lf 1812111373) (lf 139647305891924) (lf 1812111373) (lf 1812111373)) (node (lf 141300197695665) (lf 1035933474257272896) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699612319) (lf 1103486373450989606) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 1071957877390688292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 1026904285038542872) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1117012562409111636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 1103503968053215306) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1117018059967332392) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1130514566271811592) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 7674512144379207122956) (lf 2056419) (lf 2056419))) (node (node (lf 10201768068) (lf 100064887128118) (lf 10201768068) (lf 10201768068)) (node (lf 1116998273120780440) (lf 9150485880549023481910) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12765570287955624935450) (lf 1103496267982045206) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9445881521099733975230) (lf 6272586621870053474326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1826975) (lf 1117015861950873696) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 9371981922920320254016) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 138001058709546) (lf 15101305041) (lf 15101305041)) (node (lf 3408169) (lf 828759099868315690) (lf 3408169) (lf 3408169)))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1116987273641295912) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8412724223781565628506) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941677) (lf 6051198663690790535176) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 94567060045864) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9150449846254446313516) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 1103478675124649996) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 828755799320117260) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253401) (lf 109960223162440) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 1144014369366638646) (lf 8523341871) (lf 8523341871)) (node (lf 761947) (lf 1103492969715548186) (lf 761947) (lf 761947)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880251703440) (lf 136347495776267) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 112713432342661) (lf 1117002666804412488) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603340847750594628) (lf 1103490772168654896) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391797) (lf 891820490707484740) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 819738700702728216) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 9372062992111659581512) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007335) (lf 138003608961118) (lf 15504007335) (lf 15504007335))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 1008916274136809512) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1144039658134257764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712428351662) (lf 828753600028393480) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 136348770959400) (lf 1204243) (lf 1204243)) (node (lf 1396180759832092694) (lf 8265123224305089069100) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 2105595) (lf 828753600833699860) (lf 2105595) (lf 2105595))) (node (node (lf 12416393353) (lf 119856096297044) (lf 12416393353) (lf 12416393353)) (node (lf 21475369008) (lf 900825484228100160) (lf 21475369008) (lf 21475369008)) (node (lf 12913288357382577569822) (lf 1103496268921569316) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326221) (lf 7010528450110397169700) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 981868287690965016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 9150611993433217990732) (lf 14027399365) (lf 14027399365)) (node (lf 1892553) (lf 1103503967650562116) (lf 1892553) (lf 1892553))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 136347495596072) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1130496974085505032) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 8191246156226359771144) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 864791189650931766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2039961) (lf 1130496975025029142) (lf 2039961) (lf 2039961)) (node (lf 69826975227999) (lf 7305766418486741418004) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1279072873453092876) (lf 1035947770391609434) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7305703377987562766374) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732491784) (lf 1143997876692402200) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 120410416455883) (lf 123152416637012) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355938164705535279146) (lf 1103503968455868496) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187979) (lf 112159246352395) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 136347495776296) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 1130525561388253192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 105562445086784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21072691226) (lf 8265060179407863906358) (lf 21072691226) (lf 21072691226)) (node (lf 122610245066955) (lf 1130534358420930582) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 7305658333195195957270) (lf 2105599) (lf 2105599))) (node (node (lf 12819095703) (lf 1144037459110920203) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 918844280784126024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1130512369530224682) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 882806693846089776) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 100061195714600) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 9150612001129799385178) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 100064886702120) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 882806691430170636) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 1035937874518523976) (lf 10268893333) (lf 10268893333)) (node (lf 106115691372703) (lf 9150566945342316298294) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1130534358689366042) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 1144050654123114616) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 981894677043822664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603340847750348836) (lf 1103496269726875696) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3522869) (lf 909835988728627270) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8043645190834743672856) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477224663142137864) (lf 112157300260940) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577781959) (lf 1130511271360757822) (lf 16577781959) (lf 16577781959))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1117002666804314152) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1144050653250650218) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 828755799051681800) (lf 1958097) (lf 1958097))) (node (node (lf 1812127763) (lf 94563637493771) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9150566939844758159404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 1103486372243030036) (lf 1826967) (lf 1826967)) (node (lf 2105589) (lf 828755799856988180) (lf 2105589) (lf 2105589))) (node (node (lf 745499) (lf 126453166162004) (lf 745499) (lf 745499)) (node (lf 12953575609) (lf 900825485704495168) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 1103512761596231716) (lf 17114603743) (lf 17114603743)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 83569997938712) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 9371981929517390020684) (lf 13490495625) (lf 13490495625)) (node (lf 2040009) (lf 1103496271203270726) (lf 2040009) (lf 2040009))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243495) (lf 1035947767908483112) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 138001058430984) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 6124985642184786214924) (lf 2056437) (lf 2056437))) (node (node (lf 5704458261) (lf 100064886947894) (lf 5704458261) (lf 5704458261)) (node (lf 106115288719513) (lf 8486367065097252634678) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 7453376399873705295892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112411) (lf 1144034160575987719) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 1130517866820010022) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522845) (lf 909828290939273254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 11074117765) (lf 11074117765)) (node (lf 7181000739) (lf 900814488306286632) (lf 7181000739) (lf 7181000739)) (node (lf 981897982156300426) (lf 125351439925332) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742821) (lf 1103512765488545886) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 918817895927611416) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 819749695819005996) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448525) (lf 1130484879725854732) (lf 14027448525) (lf 14027448525)) (node (lf 2007269) (lf 6272586616372495335436) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 1026926277217255488) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12886450348) (lf 9150503894947532996662) (lf 12886450348) (lf 12886450348)) (node (lf 9224371956933029675162) (lf 1130496975293464602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 7305703369191469744150) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075615) (lf 1117018059967332363) (lf 15101075615) (lf 15101075615)) (node (lf 55530505183301) (lf 918844282260521032) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459491) (lf 1130525563669954602) (lf 7181459491) (lf 7181459491)) (node (lf 3440941) (lf 1071957878195994672) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926672416781) (lf 100062672109608) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 9371981937213971415130) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 8191020976244990836744) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957257) (lf 9060384808) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 918828887621337132) (lf 12282388627) (lf 12282388627)) (node (lf 12470404363979179180050) (lf 1103492968776024076) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2023607) (lf 1071957875780075532) (lf 2023607) (lf 2023607))) (node (node (lf 1253527) (lf 1117002668079775816) (lf 1253527) (lf 1253527)) (node (lf 140200551833775) (lf 9150593966940080570422) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 1130496975964553252) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 828755800259641370) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 900803493189976088) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8486511190180933402696) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1103512762401538096) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 936859785516154954) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 9371810764144247308312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 8412697194487219961932) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 1103496270666399806) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 1026932871938015272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1103464381204840456) (lf 6375989323) (lf 6375989323)) (node (lf 1941713) (lf 882806691161735176) (lf 1941713) (lf 1941713))) (node (node (lf 12013707411) (lf 1026915282100977708) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1026915280154820652) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161600663) (lf 1130514567077117972) (lf 14161600663) (lf 14161600663)) (node (lf 2007277) (lf 7674638249566820237332) (lf 2007277) (lf 2007277))) (node (node (lf 981871590588432522) (lf 136348502523988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 9150503900445091135552) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 1103478676869480486) (lf 14967070927) (lf 14967070927)) (node (lf 3211543) (lf 855785095276511268) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 8486484142194890063896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1008926169741606996) (lf 1663051) (lf 1663051)) (node (lf 59930565173323) (lf 1103512763877933126) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 139275) (lf 3359103) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 1026943867054456872) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1130511267736879112) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 1026920779927552054) (lf 83572884127876) (lf 83572884127876)) (node (lf 105565532897432) (lf 8043681236124437119030) (lf 105565532897432) (lf 105565532897432)) (node (lf 52232909840411) (lf 1103490770423824406) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 7674755343157132083220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 9371954901322555981888) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 7305766428382346068006) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 1008900880973791272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 1144040757645852756) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 6272523563778688778248) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 1008889885857349643) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432137) (lf 1130493675819008012) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 7010501415318493364236) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 1116998269764829248) (lf 12282175639) (lf 12282175639)) (node (lf 4362592287) (lf 1026920777310175286) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1130507970409906202) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 909828289865531414) (lf 3162371) (lf 3162371))) (node (node (lf 105563720712336) (lf 1117019160485757030) (lf 105563720712336) (lf 105563720712336)) (node (lf 97926681079912863791333380) (lf 1008916274136907848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 138001058758704) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 882809992917844030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 105558753935400) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724033677) (lf 1026943867457142880) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538181550126) (lf 6272586614173472079880) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 123154362794024) (lf 11879456909) (lf 11879456909)) (node (lf 20669825044) (lf 9150503889449974857772) (lf 20669825044) (lf 20669825044)) (node (lf 14698569923) (lf 1103503963892465676) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 7674521155976508391444) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393365) (lf 1008918473160097803) (lf 12416393365) (lf 12416393365)) (node (lf 1144019871287656606) (lf 9150611981338590085174) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701915) (lf 138001058660388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 891813891624452122) (lf 3211529) (lf 3211529))) (node (node (lf 15235080355) (lf 83569997578264) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 1026930673317609544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65428391780423) (lf 134703329247300) (lf 65428391780423) (lf 65428391780423)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p40538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95412b841706fe195c2e988e511ce23a43848a5d0e0e29a411086cb0d7e0d6486f837d07020c0c06a82cb058236fc1988df9045a1efc3b487950886033407880f51a0a334c39dc189009a0222221caf508861cec32588c3110722d444150df872e384a48fc8eb0e1229740e790cb123d43763e180cd0eda1e62865c7092195436e1638260a1ab406472c4221a1aa35bc0da8d4f21b2384a10cc219003e088286cc7070636435e1cb837ca1ab06cc869c70921a3027c0d050cf813e432a866c1f10459432e09181a4a18f0b6c860c0cd0fba42ce4568790a1631c2407c82db0fba1d843c880cd092a125c4944e3380aa02d257ac7090946127c494ce4120c23932492c70701be03841c248c58e0e21f606980d5070920a603882cb0eeb07cc11d477380da023a20bc4170e0a384a20bc635082e1c1c5968b2906b22bcc3ba8cd314ce189c59285d50dc220a443e8773118a1cda414c6052162181a3bac9250d6e1dd220bc70706b218c420b86dd0c4e2c9a3bac18b011d1ade38886c70d6e014402985f8882f0d6431887070c6a2bd459589290e221c3c37d889f114e1dec3ba88791052189c5348b270baa181430390b119a6105c25f840f0d5638cc08280530119105e66987110d8e1adc72a8417020e0f4404680510bf142c620982491caa1a9c6fc509d804200cc10b509980a610c284ad0051add424e45f877b116322c438650058e123ff604f81a4923f065c6b746318db640121bfc70706b22c8c1bf8b210db61cdc45f877b113e18c2431c3191c2518c638390c086ff14a43848b110e0e2c8c58c857f1cb2074c31880e90b590df61bf80e506f91fde38382cf0d1e1fc607383808eef158c84a473d8e9e1a043a24631963215f40e9877706f60e143a98741160a16842d48b1109e21fc457686310e7a2c82318c4f115b618c437290928ef31de43fb484d869e1fce85987f88ee342643fc464983fa07fc369463195b60d643248aed0c62298458e8227061a1fcc3b888990d66175458f46498ad22b6c3f88ae506f60b0484e85b110c61dec3fc884d112e3ff42a186b30c922c7a3f8c91f12421fc483c90c68fe3218c3bd884d032e401a39ec77715b60d6458c857d0dbe1cf486590b10ef61fc444b8a61061a088c1138b1d0e7e1d042d08407162218942e786b309e22c12858cadb0dbe42c2865cadb0dbe0d64865473d95b61b7c1ac857d0e7a0dcc865cb232193430c852473d95da2b6c36f81d3123e24842be83850e7a1d0437f88a30ee6219c86385a920f1431e2b685b1213b131c84f866515f51dde1ac857d213a2c843bb83711646431636d90af218742cc45f50758ada16ca3bbd09d16422c6457290750eee43068548b22a17f057c198477786b216843bb8b10a17b1b7437d47778ac215f43bb50bb832e06aa83ac3590afa227c3bd88bf215e41d459150af8db61ce283ac89f0ef622fc83a88a30ee6219c40888a10ee222cc1ac857d0e7a168458885610e1a16c432a90af213d420684087f8a173228485bc8b50fcd42d6451877310220e22859c77b2163227c37f50af85a60e22856c10b03c9427e25f86aa8b6b1c342da909f116542761ac8b190afa14bc5048b050ad204dc84e88430ee242ae43285b2a13b2c142b4857d0a1242ac2be86af09e21ce484e47778b6621a43bb8813071542ae45f877b10c616ca854c6db0dfd429e0fc8034901b1dec406509da13a2c8a852c6e30e71428e3bd880d0715428646087f0a13f22d4432509d8b422c423f4c7e907161dcc408509b917e426646087e4a12f0bf4821c70d20861fa284ac4f10a11424e3188b1ca1231994395508f844e0c3244dc89b0d65423627286aaa1171ecc422c8a51089422638386e70e89421e74e8e9706963a0a3d6c7770f594216420908391822132840c8c1113d41fe08482f2a0e741cc369507d8f6641ee45287e8a0f30bc417480eaa0ef1a4439550758cde15f41ac87410e762c8a839c02f0062178a12ec2c704b941c6162825ea0df16c4836c8a3114a219a835c6e306c60c32834c01d00620fb2833c06d020a0222832c06d20c710f4047501d878a4072830c0a309620f1422d505f82de046c09e505d85ba416e3de88ad0fb94166383875320af0d54395505581ae039c0f0505380e61bcc20550519046413e44787a2a09b01cc258904b8816183430b86d2a09303740718034a08f17bc822c70d10e2410e45288b683f307dc0fc86d2a083028c667903f8966116a81ec7052077063429a502780da042c81350398206070c0b981dea06f12ec07550358af21232819c103038605cc0f05031820601b40c48088a05f040c810502d830214d22c6c49909a2163441b8857915a215a815c579092107a606880df03c9078e0f480d303c540a6036902788760232812c0e503c9408e03681050119408603684370119407e40e88ad106d407605184b108a517362e685c70e55406e663853f199d16f60e381df03c21d742de872aa02f028c1df9016883312ac0398419077a102a218c06d020e10c40465019838e170c25685aca02f11b42548452a02b1c341c488b3116a203a809c8c1116140461648260a01f1964220864ea01b2284437c8b510dd402e38687d9112a22e2804c5790e55401e2b08544a00b1bf439b9003913e400646088be833f04ac0cf4fff8dbe1bfa7fec35b0699) (q (ReplayFast.packedGroup 6 0x36ea8a5c093012e02646aa8d9d0396452a39dc0ed01ea32ac036873aa31318ac6969189044246641578707072e0df48cfc303225946760338150a337191c6d951998e12128425291979b6641846d7512d80ce44b239dc0f501e232ac39d8ce2a313043c08b9188a32b0bec8c9c771069d464646087f8a31f042c2e481e6a31b0efc248518b81ea03c488888e7193546268708d54a30f039c1c2518585f6460e85c86fca303247c07680f901ea03c46ea8caf19ca07141cb806d03120134045809d017213740f3517f8396434a66fc26919bd45f601d8080a2f71f9c17d51798e0e1b2c35f81c521d245de1988384a2eb36cc3008e348f1722bc3c55173a1820b728b8c303219945be3848d551ad218048308d64a0271acc3869013112d424e8498738917f424c857477b8ef622fc39c503f9c72148472847698bd21acc81f886c884b026c21280690a42375c38381b922de03348638795070e1da41be87bf060608ca212c06f01da03e407a80f11baa32bc2128ce4a2df073c2908dd70a7e06e404d806904ce1d9406680ed01ea03c4657911b19c91d96133809b00d21c1c3c987950eca1da441687bf046608bc1818015118a0e1422280db08ba02a405d8ce4a2db22bc3e6442582e60134212808aa25744ac3df516b80d245428b4cdb3198e454407a905ca2cf1e444568788a2cb016405c516381e209cc16e511b813a446a3b0c0390eda0214117877d002a1d8440e83fc91cf12a447351218942129471a476f904e03343b7879a8edb1ef43e187610eda1df44129120a2c31e54066515f819a1e443ca87610ed21df44109121a24202128aec3b1019a0ff43ca915b913a20828aac1cf21961c1c1c08385070e0c0c17087dd0ec21e443de80cd046645528acc7c310be20928abc06900d636ba8aac19b1aa9454e0f58264a2a307c4117514f8c024532473c09d0e12239a8a6c3b70805452e80282c7229300bc132514780d208b486681eb1b860b1c13251458e12128425291439bda41846f450cb813e432a886c09904d603c40044ceda0c238f2315c62b21fa247c8868ced1b8d45063d0814ea27f1c24383849b094e375480c8dd6a273043c08b90e11aad44d66b290611ad133b689a82210c56443487e82cb0e0e07141c28303064e44e4676513d8102000c0a7513b80a240a289ccd3700e244dc0da811700ce03c413582b5013244e489d80eb092644b289dc7110e1e042c35551398146248c3238e06a26f434c6ae47df8f1622bc3ef5135a21a377a889c0a3095203aa886c2cb21d118ae1658071221a07cc88981c50c5544ce89780cca25344a40665131913a1e82897c7a1225722743ca51298f2e443e827814e8c570b2c07e910d03e6015c04e910700e208843838381070a03ac1c3832721a6443c133911f047a44a46ef81f300e2186c315912b1a6d44b606687950ed21e840ab512b80ce124c36486bf225612b4292512b855e444416fc0cd0f320b7c3f1c76d0fc544a669b81b51ab9449e80c86aaa24b448c6b681bd1a49448e0da81b91a95448600383fc8c5718ac0464009855e1c2416d90c70fba0024033806b0ec234bc6a087cb20c209643238d44a23f025c04c8d56a22303e407a8ccaa21f07cc02b8216a21b0b2c04e910700e2088438a87110e0e1b2c364829d222207141c08385070e0c6419380fd01d6434c8868e33025a443c6e38d371bbe357415a81b5012e124c04e86c90d8e019c86380f901ea382c65b804d095212ac05c904908fe0f3a88ecd57036a34ba887cddf221e35fa719c09d1c65443e1348dc68f3b22b43ce510d8e0e0b2c1c28319221e0134886511b809a02d288cc6470a7e2ae2873c06721cd445e04080cd216742cc3be5115859601c4889c3190475444600f910f8e2a1c44165809d220e0a7407e80b4a21b35fc6ef824b196d442e1078ac4a2131c1c5328a690ce2298a883c1fb04c943fe2fd84029c271c1c1ca831906f90dfe18183872209088611090ef1bf108861bf82210e2a1c44169829d058e43a47094863855601a438380cd218e1e541c3876906fa1efc181822c86ff071443190d31ade43fc11082891bb6384c1cb90d91a9e06d41bf4417882e1ef2858c7090e0e42c48638e5515ea4352431d0ff04420a446fc805710c636fc1248cd32062384a431c071059607cc431823a8c5718ac10e510585b6416c1165103915a1ef2880c06d011143fe11090ef21fb1c5438890fb85420a9405082c721ed43e615290f783ea099287ac8ad103943ce06687950ed220841fd50f1915e1e4a877c1c50e0e0b04876c399070108861108e12924b1b2c35f806f00e20cc44924221844243a2875c0d305e543a638381c5072e0e02873c11721cb03343ca876921c71e840a850e183964012110c221123e376c06a80db058237e4134826b1b32341486fc0570169436e3d1888f0f8142560a780810f3a105e456877c8443436c70983951bf2071411084170e0e08646cc82451b7e425418c8384a1b707143838381212b088420b82cb058236fc6fc82450432366281fc8c1112d247e05090da91cf11c422b437f86fe043c08b90948887028c81f437f80ce1c1c1be838106060a9c16581571b7e1e940f8822d04af1db43e142218e121b2435f8a5d123e08840e981cb1cb235bc29f8e4d04ab41842924221923e299447590db1bb6) (ReplayFast.packedGroup 6 0x70c12481651aaa00bc28b823f0c2a473a3fcc9470ff11ade35b89470e12478465146b7825e1bfc8ea81030316250c4f2808900a21adc5be8b63041a04dc686412f8e1204bc184c09f203504be37f91c718da05bc692812f1aba0cf418449438e0e27ac1b2894286131c1c1848b8b171231fe45182fc86131bfc38383650612460c64b4c6d9aba1c141a249e58e0e284c1b28a4e91471fbc40b88ab2151213e15f8774901b092c6a947f98e12478237fc7f90dfe203442783971671213e3fc8d5d039644da3fccdfd101a1c1c5c5834f0ff2230444f90a90e0a2e2239dc73b1b41213645a884e901b203437191d5109a0d3c3fc87fd1006230445288170fca1fd446382fb061a0834123822711462794646873923d60d146fe8cb7118a1adc04448a3a14a228c314870918e615fc2948c8291471c24636857f0a5231fa426c6e30dfa228445a87fb1c652036383880d192e1b7c426480d8e0e47541a787f911821f943828dfd1aba072c1c282cb058236948f88dde8dff475438386ff069e1fe440188c1102e1f9444f88c711463ffc8f7880d05f608343198c8e901b0d3c3fe88a50fea1fe446087e523aa203483591f1848a0bea8f7c707192e42948f5c707192e1c2463c857f0a56321a451c707070e0df419f8dfc8dff1c1c5c591eb17121b6c1c58811114a228c37f51ed8db61fca8f5d1d5069e1fe446087e505f608343198b7ca147428c3fc51d5a3aa2a143838ad123d30d848f2c38b23ae203a8ead1d523ca357c1cb8d5ca3cb1c2448591e0a3ab47540a487090e0e2b4448586cb0d7e0d641b28a77065e0ce41d28acf23c247928f3c8a5114547963838ad10db61c543888d590dfe228445a87e70ff60bec1a9820504d2094414e8a64a3c71e6406651df9abe432c69c51d5a3aa477417e91e302ea477a8f1c90b0e1234948f0c1c1034147568ee870715a21f9446087f9069e0d845428e3314ee1fbc40b88ab23a9460e8c182fca3bf04cc4ff51dd9a6e476e8658d5ca3b31bfc278856311421424421c8b51085475e45a87fb069d475619c90a9159d474e1328dc8a3a30e1c8e351cf9ade1ccc6b651cd80d2433411691531aad472e6af86cb0d7e0cd48e351c9872a35728e3c707238e0d6c1b28bcaa38f1c1c5c58361167120367198389101a1fe28dcc4e10d55469e70e84a11c4d465e04f9196a343072c1c2519784c6098401780e5200945560e090d2a19707248655109813e1c2401d8d19203704740d14e3386ca0d3a111c0fd1c65023e383808f0442088c5348a652212469c53386db0c4e298432b85d3203543866ab86471ad1406e3848a5d14b615c4278901284470b4c047862b0446369412282491afe32dc08182d30e1e1c4489d86aa8b0b040c0b98088811f088c36586bf0e0e0b3c0e2838521c20cc42c28da5048a09246bf8cb700a205cc04748e5a036328a2c2c91f038a1afc3658707059e0e1411190e10662432c88f913907020e1c492870914d2297447588e5232e1a3c07585fb01da07748aa85ad0b0a065c6b65197892612d425784bb232e431c07c8e511c8a14fc6b551978336161c6b650e1859e1c1c0e283850446249448f83270c2a1a3c11e8493095e12ec01790e1223e44943838385064e0e041c38d3700ce371c70582a901f20b7a8c0c4af01d544e615482ab1b3919e60338dd7227206f40ab422385a6088c33c873aa2ff128c24f9196a2d31c1c0e7831b0709436607d911aa0bb1c1c82e50d78e0e0cf419d837c811f01b43838089011e035c317868ea0bb0e1419b838096571a3c309852491d301bc0e788e890c71c1c347849305bd1e8e16782ab00d21c1c0f8886309261a3c2fd905d22a1088e1118679859e43a2111c6790f46088a570c4a90d551e8e0d987a291d30c6c0b247a383124682111c679018a06cc1558069123e1c243838223162a29945958249234a066c2c38caf194607c48028259005e0074018810f023a1f3c10d9041193a22742fb8cc70ece32fc1d98049002d088e33c8221123e436487480db01d2088c8bf911c84470aac11180690e121b1c35f86470f46092488485fb0fa3189483091688f4706cc3848ca1198e06d422d8ca30062401233cc221055601a448f90d92372059c57090d711d209240c4817f194232bc64e809903e204440a787a3111e1f4433c825923164602887d10f0cf301a43cb87c1019a19e411a48e9a3722b8411082ab044601a438486c70d7e442453288e90c4a19dc83091730312460286bc7070606435a593c259019a43c43e647cb915a1f2a570c22106b21c1c5348245164e2b841be833d165a468e36f9184964f1c1c595833b165a0bec3f787e5102e230443b88ab0ff21bf41a686ad0dba18f459385e90c4e2c8a66fd1a319be33928e2c0fb0111470e0289064a38301b4083843b012146fe3848dd120c2373a8dec0a1058e0984132826703d6218a8ddc38705c146e60e290e9072e03540ef51b783e2180411a51b580d2433411986011b9d46ce89590cca36322743df51af822e44b28d6cd2f1a2232bc8d5c169029d46a607a80f11935460607a91810c8e331a8d3c62d221146961228249194d468e139826b1aed46861cb810303bd05e60bc8088a31322743c0517d8e12331c8308cc2a29701a4124917c8e774364315914b0e761c4438787090e0e34b48c481bd224e))) (q (ReplayFast.packedGroup 6 0x20246ab4bb5848e0924593c0e5069635ec53d83a5032e2cc253dcdc723aa35fa536c2550292455407281c714f648346af809714da09241238dfd1bc60e945934a6da2aa48346af825523a6052436586bf066a03940e38a7b05be01945368dfd221a2ed47138699240203d48c64bb5a2aa357c04b91d3029206cc07280650e120ae4253922b240248bc11787c310be1e6441280cd245a03bc70e8cef0a7e47dc5da92318c8e3722917c7090c02386c8308e1d0a7e2a02915c2b900ca03d4904510da2aa357c04b91d30366034c07280d900ca0e9490080f50556463471384a7218e099c1308dc9221a437e1348cef21be360a8c6c2ab01ce0394383868f0bf608bc686d05b05c12c9e0d980d301ca01948e98de31b060bcc8ea8d0d0d3246341338dc919de389c15880ef094e2c9a16fc14905be1b2c35f920d066a37f41c3922aa45b039c06c870920c2116c70d83af0946100a915c18d0e0a0d0a44cc8b511321aca536d1d3022e06cc0328a6d2453406c1164a6d81ce039406c87130e121c4415582b10572378c6e48e2704ca47dc0198cef0d3a116c710848d1c3a1194536520d829203948bc501b8f86217c3d2815694f745e471142df84aa05248aa86cb0d7e0d64182833505be252c0e3901b0e0e0d8453d501b8492091c6fa8d9523aa2cae1a58dd69297071c6b642dfa3a20c1490682b7070e05248aa80e701ca1afc38386c90afa0b7c4a58733165635ba4a5c707129615f40a491550366019438987090d7e1c44364852520c235a424f844116b248a4066912d0f2a004444e87bf045a08d480d85fb091e106424652298e1241848aa80e501ea03bc07b8d5919b635ac8fb90e10d3a35ba16fc197241909560a4915501ca1c2436586bf0d9235548bc81c7066a36a46dd82df04aa45fe1ad920c85bf071c6dd917f01ca05248bc8da90d961afc19a91551aaa025c0d980e701b2019438492291b3a0994130803304ce116c6d9853f16620bb46d080f5055a0b7a598c7090e0e2cc41b28bb8a45303940a491791b5245541a58d5484ab14fc12a8db2a44f0194123803d0101489607380e50e0e18b43475223a3121f828e9c0e501b207ac0f891d2a443145470d521f8bf61a3a90ecddb23aa366280dd15501ca0924123901b1ab1486e12a8dd0a4330acc1548de2a42f039c0728707093a128471e8e59242b1884347517f8e1245fa909c2bb1bb535de8ee87751aed43fe07380e501be03643848e1d20c2116c70d8033075e43fc121477581ca037c3ba52118bf608f2907c0e701ca1c1c89ec6150d1d4256032913d10be1f0c1168011000a425289ec0650f0a1e9489e4af5894e2bd2895d12b04654836384870706c22dc2905c0cd06d61e5c4478806a31b47546e480e701ca036438987090e22343434c86a71c4e191c70e8457231a116a904c0cd0f2222b43ee82e0a40f099c1795205a3ee3362901c709093e128c6a290611a8148066f183051a6543c600b80cd21e21d8a3e9c85f0fa535ee6bd8dc321ef028487b480983e220241b5834b0e661a646b748098e0e2014404889d10be1efc3cc8235019a17ec2538af505861a3a8ffd1ff1add47560fa91d4a3ff0d2c6ed51fd83ea0a828fdc2bd1b3947e64058826a3ef02741438260a3eb459c06651f380ae0a240fa8216a3e31e4c06651ef874a0d228f5cdc323c30d2c6f151dd814225128eac0a10506098a8e7c2ed054144560f99114a397069c67751c7a3121e32427c071109d45ee0e590b385820e02831d15500f1342645a917a99070b5c1c749e586c20e224a0c7150e220a9415187fb857a09923f3c815102e22ac380416f918604be45a87fa80f305bc6418d0900f2328c036804f20c501e68ea812f00f235646ae89411abe09246aa831d1a4a06ec1568c831a12092c6a9805b00ca05bc181870506920e1c3f3836b100a22743d08157021e050a3f3c70918fe31e417e87ef102e31844258776830b22840b8c8b50fce0bf20b7cc831a12061c6ae40799906342403c806d009e04140c2808880f3328c03c91c900f204bc36586bf02de0e94197416f990634240b7811b23aa27946aa8247216501e609790ef02e2059c03c89e50d961afc4f5832c93cb04bc18e8d5c80f34754877817100f2059c6af806523960afc08482f304ce27940ef5137907a441e405878e93cb34940dd86bf0d9203640e391071ada355c88f82b30a4a04bc181870920c235a424f80cd0f261e54457889d0f9a1e8412c801102ad05c66418d09025e1b2c35f8d5f13ca061c0b8832e93cb1c1c4f250b39aa641ae02d813ca037354c686c0ff05220bca641c7f9031a3572636c0f70d4e35aa4a0c31921de25025c5c09d01fe0a4486f4b75a1de3562527d1e7102127ae382834893cb293c1b08a1a928b07ec1628264928335541248d588ff304cc09d8a368f9310446b146ff857e08ea35bc6fd06cf1c3445088b51165068644a87c8825f0684097836706d3455468443678e0e1bfc1b289ed0e12478437f83650e0e318c37f8d5d031a04dc4f241a1825e1bfc8e387090e0e25045c5894516da251c1b383690d6e1fe40b381d503b606845ba8d090afe00ec6b685ad2032124c25b8d6b1aca03dc2098943819a42cc04147f9928e1c2409787f923c234223fcc6ff13ca1adc3838b8b1286471c8ea816923ba0e943fc8d251ab2) (q (ReplayFast.packedGroup 6 0x1c249195235877e03fc2485233895204348d7d1af08b545a61c283270a49389e1108e268cf31e840048707070a0c0c33c8d2f22d2371a917c70f0e221aaa916c45d099d48ae01c80aaa45305d40ef4799819a1e6442f88910cfd481607a9204a4370d2c6e8521780ca43341248e07072a37b280fc49701ee1c1c34785fb099e407c909521584923432908c49500ca0edc908521380ca484620983fc9a1b3434866520f872a383a906d0ef1be94596133916499d303d40778ce884ab0954066520b915a20dc2675205a1de37b2871c0a104ca009438a87110142098413280eb03ea438a8e6c065082610028d7c02701d54506134808ea1c70404152485981420b2413280330e1212d422d436b80ca374472280a1128a0b2407b8265082636cc0fa82b71b1a0334123803d04ab1e548c480848013455400480f501de03dc12a8d5919b635ac473869d228109560e28255001203d407b836b069638848ee86a723d50dae07280e704aa002407a80f706d6201c8ee8ddb038a37240e38dd70e66070c69781171baa373c8d780c30366019438487070b1e108442c8bf3113a01ec87148078eea37a434e8e38801309548aa80e701ca1c241b580091aca41843ba914080130dac004915504aa477488f81b301ce039403291af038a071c90091cd019a1e4c3cb88af111e1f34416885b24061dd4384920320c21c1c902920b0696388c70e8647226a112463d801507720eec2b9872f100e0962905c34b1c4d48166e491bf1bae20146ed52039b9e0d2c70d479b8f3603328d7c36b04aa07140e391af23ba0d2c8cf5201a4020acc15a8e1b0eea389a900d1dd1b92373c3ba9120a3a722743b351d1a37e12846ed518da24246328e6c0e701ca1c248e68af51c7a485c86e51cd8eea1a7471e84991c7124a63848928a35f1c2470d8e2320c214fc70e519fa37e14fc6eb518d9b920ad47134ced88b633b41df8e16a2f31ccc2c7515f88ba115a8a0c25523ba455489fd06321c235ba89ac647089544861599212a21b15f487fc3f71aef1afc364852499db1e5444e8821075e00cc032841124220ff24a5ce131c1d20368c4883a80130954004880d1bc6483c315480d84aa47740048dc322aa0d2c6ac48078cc2404a3bac70724290dae1fb86bf0d92070c0e3852480130954907800884db01948af40798ede1002004d15504aa477488f81b300ca1c24383862b1a6e09b46768009094243fa004c1c704aa4774676915500121ccc595894a8013455412a91dd03860024697834b1a4900268aa825523ba447c3158d37036601940668797111e201c03c836b06061e4445687dd0efa070c67687150e2200246bb8775007a092c14e82db0102337c0b482231a2100268aa825523ba447c0d9834b20c6094c3ba880d001133b68aa825523ba47fa03cc25523ba18ac69b915500ca33b48ff806522aa095431591dd1a6e33b488f81b301ce03643848079221a191c87f80cd0f2a2274410834b1ad2418422d8d650f930ebc1df87c907f543fe38484a721fd443688f81b30e121afc3648d57227e070c0e380cd1bae1e5c447885b100a486a03cd11f036601e48e88303069644fc0e191af1a5d43fe25281c7176943768308e4899db477488f81b30e121c1c136c1c71abe389c6e48e23038633b469c80cd022e1e4c45787cd105a4374323853f08960ee42248c7b002a0eec2b9872f04b209b480950dd836633b40668795113a20848cf90fea16322748a04d7fa242390424e8e4c9a7b1e440664d37a4320ab46e4425583860952699d11f1aae07c45934d2d8e12127c25191349a53184c6f44d078d323562676c709093e128c70e90611c3531b663682b9057636a2636cdbf056e389a5dacced1c9129b613382dc900b1ccc29f858e85bf1c243838dc91ba21ccc29f8c7684ab071c12a91550366039406c80651a4a34b46a5809705be480c4028d2f04ca00cc0fa8d29048e29b46a782b9176a2c9c07a80ef240a34ca5dac0e701be17ec3008d41084e102a536c25522aa34940e38d4b01b2039c07288051a5e099469681f51a52091c90182df012e06cc03287070d1e17ec5da8b27056e29b2593d0dd045d201612a81c71a96480c69682df22aa349404b81b301ce03940328707056220146a7868f0bf62c9c11787c310be1e640668bb581ea03dc699869d1a912c9e12486991a65201612a8d2d038e352c90191551a4a03943848707100a351429f864718f61ccc536d1791a71201616f91551a4a025c07380d900ca1c24830845b1a8200c401083af077e180469e803f08220ff440f88af0ec6005c0898d071a6e05fe0bf813e85bf039406c81eb03e2099469742558d961afc0a4825505be29b41ac8335176a2012404c1b3203520161828809100a045c15b81b300ca2c9c0f69228976b095416f8a6d060a052436586bf06b20cd44048805056e019407a8bb518da071c72c8097056e2cac0d980e701ca0364384826504c200cc133845b218e12847244c6d80ca0adc182880901ea2ed4402809722aa06cc07280d918da1ccc253920a98db42c48ff826704c12ed607380e50e0e1a3c2fd892d9a1a08ca402c2b722aa06cc07280d9129647343de87bf115a22743ee880506d61ccc6b786991ab203d41704809860a0adc8aa81b301ce01941248247176a252c6ae8d591aa60e948ea8c6d125a) (ReplayFast.packedGroup 6 0x2274410924b229e18048ea826d2422091c6c64079897e065c04b80650e1201e4947929514f6388c6d48e1b037201cc8308e1d0d3231b471380cd0f221e4c3ca88ad115e22743be882d0f424a6c1d78013002a4a64206840b0bf6146c5938d3900fe054294ac709093212545da4a7ba51e01e40cb80090e121c1c34c8c6d254a01cc53d8dbb1b7e1ccc4dd834b1b3a0af4680c10901d529ee3849061012e06dc03280cd1a0229ec1a58797111e216c3c988af105a06dc0cb8097252a492a53dc40d00e6025c0db8065019a1e5c447885b0f2a22743df81970e121c1c1d78015081617ec1a58235164e4834925836500fe091c8bc8a4514f605f46a54d01a54e0d2c384906100e61e4c457882d032e025c0048707249634043998bf3254246fc222841b08be3732953c791115a1df40048065000e020c0428167048e0d2c53d810925214a9638487071c7a390439989b90696373c950c2bd25414a8e03280cd0f2222b43be8085000a2c9a950c0a104c24a7e17780eaa53b04240f0528f80f2065c04b80650e121c1c06e80e909264a3c7118e1b0372418425c8e1d18da389c06687910f2622b445787890f9a20b494d8007002a0ee41dd929d1b92191c63d825908921cbc330846120254a768fb826119de099c23280aaa53744d42228dc908ca47dc67752998e12418470e80650e261c441d780070766021470b82471b0610742fb805f171612341f75295897e1c4c38487070e223404399858b098e111461291bf23ee1232680ce491bae11148fb84651a014a3e03c8065032e4a3c2498097036e31b406692971b121e5c447885b252a06dc249920d22f2146c6a552978696492a94ac1b709264a4e6dd91791b7d4a461d281de9b13065c38487071c7a36bc72087330696373c8ea8d89048e2af2947c1b7092603a406e8097096a12e471a8daf056e03343c88793115a22bc3c4882d22ea1114003834b251b373c8fb826119ea099c055517588ca33d48fb834b1b9d441e0328007069602146e7824723aa362203cc09700ca125c20980790d3231b48ba8e230372441a8bac0790d3231b42098497012e01940db9107819a1e5444e882106d5338e6ce91f719c50dae1fb83fb08020ebc1db928122ea393203cc413092e025c032836b1c4636a40dc86991c4e31b43008078904f33bc8fb8dc886d7125c1fb84bf012e01940db836b18da12f40668795113a20843c888ad106e1df406b80dd0826125c00480650e120fec1d7800708b2020c22e8167099a16bc0f0436b896a06dc07480dd0826125c04b80652516033415982b706d636741db91f704c20fec6718267104e1194883922aa51701943ca889d10420fec944c1b7012e0edc1a5836a9a531a5c713492d8012019438382cf07020e143478387060617ec3098d291b5e09244965287800e0fea942c7090e0e4064710527d8826125c032927d059e49ec1fd83af076e4a0470e5283864e0e12907d1dd0e121c1c90785aca4fb125c383868f0bf649f292dc7090e0e40648778e209a1f12941fb87090e0e00242d680651a1e0ebc1db928122ea496c20052818e1249fe051845a924b24940754d0f894a1c2438380090b5a019420186011a1d49f6200927b903a22b441b84d2a4f3104c0329274a4ef03343ca889d1042104c93ac3b707f549ce15782b91b4149c625684b71c7149be03882bf01d549b63848707203237c267eccfd23ee3752935cddb23ee3412924c707093649244945269882a1332933c0a30e12116c1df802708ae1c4415f923301d603fc8154775859a1dd2932c51524c71c2438390191c7149863839248a07f40fc6a4525f80ca17ec59382491a5148360db80972419497625b84bb1c81496e20985bf1c8949662e085aca4af16fc72a5255895a12ec72a52538e121c1c21f91bf092e40646ea52518a2a373a927d1dd00ca0edc927800900ca1c2438385ad07f6104c907524f895a375420983faa49b14546d74d0f8b7e36da089c0a10f2622bc3b18791115a1df404b806504ca007c01781eb03ea35cc01e824b002e020408981670286343a91cc3b700ca03343ca889d104248e2920c0650c02091c593514f8576025c0db8065019a1e5444e88211ba236748a78dcf0a4249028a7c065229d492e3ca889d0f7e1e44456877d1bb602844a28dbf06b231b40048065243a0af412381ed244e09941168167004a00bc181830502ca353a91dc707097648ec924c2cd227948ee34c924324761454923d2451c6a125434b8e38a48b127424b86971c89490e15682b71b4148ee34c84bb036e025c0328707019a1e5444e88210f7e48ec9218dcf247a0b2490f5243897606dc04b8521247e3674920d20d1a5d48fe38382c90c261a3a91ec0651b5e373c6f480a10592099412481eb045d48ee3848707001212ec2d6806506d60edc20183fb0bf6104c34782c9241f16fc6ea436b8d2e0daa906c1171b2b0c14896494b9cb2252c15a84a5012e01940f88d950c022c9c1248df4a3ef0af48fb494b9b76252c3154d9580121c1c160920f07011ef600480650e0e02844a282c7123e36ec13283850702099c15c81eb03ea0c0c1c38d95048e08b43de88ad0fba0b6c90652398c02100a8afc26b22bd48de0668791115a20dc3ca889d1042028c3848413099e11741fd83af08b1457e8af922a8e771cec6d252338146)))) (q (q (ReplayFast.packedGroup 6 0xee694580cc80f3065c00487090e0e0b4c03c807123ba0afc1dc8493077634844038af51c06389c2508461021a03ac4dd86771361380e57a9265165534861dd8493057e0fdc24e84a308c248cc34e8d7e88c31c243838e511c8a499c2d643bb89261c2438384970936125494a89290b5a1dd49338e3487730ee41dd81b721de496c6c443bba1de11841dc8079057e477403882d3032e002470188071a420eec1a58e0a9a433884713810d246634840754e0b8e121c1c6ed8dc91baa1ccc08689bb01d5380e4dc834b19db38842558e1a88c7118c72a84ab1c8126e66ea84ab1b9d118e25784b91c7111861dc8079057e477404b80090e0e33b41c28e1306060c9c23089b90442382c08b910d08c6483c15a912c88c333b403c80090e0e0afc1c28327077247740cb809700ca1184110910d08c612b42598dd51c8a0ad47014d919b220332705cced00f2002438382bf070a0c9c1dc91dd032e025c0328d491a5e48cc15a8d451c0703343978d91a2ea1e4a230c3f70d7e1b242304ced877201e415f91dd032e025c004806519da1a648c680cd0f2622bc4168e031b22025c032807923ba1a648c68e0a99db0ee403c91dd012e0194676903f231a033486e8e21095a388a86ec793115e20b41dc807923ba065c04b914f165612b425992550e5e391281fc4bb095e3942676c3b900f20afc8ee8197012e00240328ced231a03343c988af105a40fc701cdc91c42389c919872f1c3933b62578e21069637521dcc19321de01e467683b9077648847114d2182a238721ddd1dd16560d2c92843b9812e01941dd8079057e33b490080cd0f2622bc41691dd032e1c2438386991a4237247138e1b20c20ee470e4ced877601e48ee8197012e002403287090e0e33b434c918d019a1e4c457882d1b2237247138e230e5e16b49338e1c9b2301e48ee80090e121c1c59585ad24ce0d2c8954ced877601e415f91dd00e2065c04b80650e121a648c680cd0f2622bc4168d211b92389c3978e1d014633b2690c3bb00f20afc8ee8071032e064400487090e0e042407589bb0e6647fa1ddd0ef0775252e25c8e028e5f0edc89a44639296375a230c4bb0a490eee6c883bb036e362425b8e1a8777364403c91dd1a4246340cb809700ca1c2438380cd0f2622bc41690dd1b92386c7139061096e387471183b98c8e4a6c63d844907720eec397846108c6404a86ec07923ba34848c6809700ca03343cb888f10b636440cb929722f20d2c6eb84b71b9d36466908079032e025c032841321ba06dc0da8d891c4e34e42598e1d076e4a6c417889d1042364286ec07923ba34848c68197012e019406690dd0f2622bc41691531c46389c2598e1d076e4a6a8a9c07923ba34848c6809700ca033486e834b229f47746eb84b322571e5444e882123ba493c6e850dd8826348403c809700ca03343ca889d104240fc8868d919b2237f281fc09700ca382e066834b0f2e223c42d819722f2492a6c8c2bf00e20c7412085fb0801348603c91dd097612e46c48d21240536260db81b91c45348604b80651b1203346908d91056637f26c8c07923ba34846e34d899a4212d4209928b1bf9348625c84bb00f20afc03886bf0d921a0c120831d0a4929ee3ca889d1042484490992891c3926e634e8e0a8f7b1ef46eb4079a1de01e24d6d12b019909b615890cc82a31c240509231136101e603c81510d4e38820a8c079032e00240a8826d0d32499438484930e0e00242d684a524ad09b624987090d322bd472c84a5094243749524151836e01e404b806502a209b434c8c6d019a1e5444e8821135a343c926815100f209b40db809700ca002434c8c6d019a1e5444e8821135a343c38487070b5a15f490685bf207d26b638487070012495c2d6426d832e1c2436386bf0e0e037407484ad096e12ec259925524e236dc72286250c0231cc63b864706c2453c5d982ed04c1054603c819700121c24383826d0d3205446dd8db71b7e1ccc08689b9137603ac1a591fa82a306dc04b806500f209b434c8c6d019a1e5c447885b135a05441a58073001229ec7288dd7021a441a53dc1b7032e45e24d6c19700121c2436386bf0e0e189495292970c0226b463b834b0e664a846eb426d836e01e404b806501ba03a434c8c6d019a1e44456877d04da36242558db7069637548ea82651b22007c017922702ce04cc09e8d2084db06dc04b8065019a1e5c447885b032e1b1c35f83f70c4a4a4c0db809700ca03343ca889d0f7e03a406e81970e121c1c0a8860118ee0d2c1b287331bae454c11a4151836e025c0329297019901e653d81511b5201e400487090e0e4a342d686990b5e4884209927b04d94a360cb8097096e12ec2598e1b1c4e387430083b724224a6c93cc81f22eb22bc416415182a229ee24b849b092a1a64494415180f2054434c8c6d0a2a29ea883c0a1057a03aa53dc699012e06dc03280cd0f2a2274410826d1b5e483428b8d4086d7028c22b426d80ca104c1b54151836e01e404b8065096e12ec2598c6d019a1e5444e882102a236bc93c8db282a3025c0db8065019a1e4c457882d0f2222b43c484b3096e03a406e819702a2104c92e8e3522ea11242228647000e4a320a8c097036e01940668793115e20b43c888ad0efa12ec25b84b3032e054471a9175220e11120a8c34b012e06dc03280cd0f2a) (q (ReplayFast.packedGroup 6 0x35ec7108e270e5e387405188e70952457c6774d7b8696343e1dd91dd05c637546e48ced1bb6290404b8065125a01e469b80cd0f2e223c42d81970e121c1c80c9179165533b617183bb0e0e0b34687834b19da3882687c2cd23ba1c1c6ea8ced895e44f21ddc2e3148224b40cb809700ca1c241dd8c6d019a1e4c3ca88af113a20b43df8d0f19da0d2c7108e1b1b52389c83082491c3a454489a85fb0766106470b4d73a33636fa676cd0f05c6290404b8065077631b40668797111e216c3c988af105a1e44456877d125a01e40cb80090e1235cc7108e1b19da36a46e4906121c6092470e80d51af6106470b803f07660214222840d08ba13b428a85af0b12388a6bdc0a10bf635ea6b9cd0f05c6290404b8065077631b40668797111e216c0cb8da11b7e49346b94da185c6290404b8065077631b40668791115a1f7449681970e121c1c1248abd06c20b82687c2e31482025c03283bb18da03343ca889d0f7e24b4687834b1b52389c124860122a1343e1dd8c6d05c62904496809700ca343c6d48dc91c4e092405086011af72c9c690c1eb04c6099c8b94d0f832e01e417183bb245e290404b806518da03343cb888f10b61e5444e8821125a34846df8d9d0226343c6b9d1791b75044e07484a902260edc6d94d21832e0b8c1dd86bf0d8e0fdc3128a41012e019463680cd0f2a22743df8791115a1f7449682491a4202848b982e104ce45fc131830303d608b2690c3f70e121c1c6ed91b50c020d9463b4a41836e4a146c443bb87761a5c4a5c2e3069638821ddc697125a0b8c6db8dd51c420adc05082c904ca09840db81eb04ce0eea496c2e300f2065c00487090e0e37c44a5892d1bf218ac6d08a7b1bd21cec2558d0d1b86191c63d8ab9048e377c2118bef00fe290486b8c791147228c17d4d0d858e438a53dc62b1b4237e438a87090d8e1afc38883f70c0218946398ab7048e29ec128864704a637b458988e7054129ee6e182c71af5252e03c809700ca378c0db892d1bf20aec0668797111e216c4a58de91bc637e40db81970a2a45e46fa494b80f2378c0db809700ca24b46fc82bb019a1e5444e882105c6065c4a591dd23d5252e6fc8df110c612b4687492d80f20b8c34b8df0925301740a142e380f21c2417184930196125c24d8495252a24a4924892d1296418470e834b2475252e24d8497092a24a494a8e1b1c6a21641a592528e771c248a142e3897e01e4387871105c61aaa33bc2490e750eee04b8065019a1e5444e87bf032e0924863822d060645fa171c2e300121c1c1dd82cf070a19dc9308319129519de03c867714f624b489c82ab247e36ba53dc0090e0e0b3c1c28303012e019425d84b91b5e38f412482ab037246f406691b31b9d19de6f484b9247e1dd449686771b850eee17183bb23ba498425c920287770b8c1dd81b7036a362470d85211a710eee1718a7b1a1a01e404b80650e0e0eec70d8da9247e09241558dc903e2497c34780db01aa45cc133826b21bd0eee1a58079012e01941718a7b055a03343ca889d0f7e34346908dcf077601cc309840d082a102c1de8dcc9a431c1c164923f0d1e17ec91e4d0d832e025c03280dd01d212ec25c8d891b5e386c15b8249019a1e443ca88ad113a1f743df917305c2099c8bf8261060643346e74a7b80f237a425c923f23d50b8e25f80790e1e1c4417186aa90c70fdc35f86c70c4a1c243838de31b4237e46fa83b98e66180463b42e385c6104c0cb87090e0e19bc1dc8359059e1a3c317862d17e618c45f843b985c6498400487090e0e0ee40db8d890b5a16bc93e43b9882601e404b80650772486406687910f2a22b444e877d1042218c1a58da904924a1c042486380f247821dcc0790772218c92182ab1b51218e1dc82e30826025c0328707019a0eec42c82c9243e29ea1ddc09700ca03343ca889d0f7e1e4445687dd0efa36746e48249010a0014116835b05c10ee603c8de31b8621641dc42e3897e01e438787110d560b8c07480090e0e12ec1dd8d892506448a1ddc4bb05c603a41fb80090d7e1c1c3649169096a01e404b8065077648640668795113a20842098065251649d470e43bb896a0b8c8ee841307750b8e25f80790e1e1c4417186aa900f31b4939822085c703a403c800900ca1c1c25d82e3018e06e46c48dbb1bea0e041c28249070e0c0c2308d0d1bad118607480dd04ca09840f5826722090b8e03c82e304a2118489c867785623682230c2e300121c1c0748461070a0c0c1c084b5012e01940668795113a1efc33b92171b6519de04b806524ed0b8e07480090e0e11841c08387096a03742098079012e019433b826504c207d4133880710c60aac6b9803d049602143c0889d0fc20b8a431c0e900f201946d08ded1af60edc01e8247010a1df4456881d07f5201e07480dd00121c1c1c083870cee098413384b500ca03343ca889d10421efc4038863218e17ec12492111b65201e004870701d20e1418180dd1b4235ec12391468cef01946e18d9d055609249044461896a03a406e841300f2025c032867708c209940fa83b91b52378c6c182ab049200f412a43b9882601e404b806524860ee233bc4b501ae03742098079012e019490c80cd0f2222b441b84cf251611746d48e1d1bc6119422f824922e633bc8b28e1688c312d41ddc079012e01946e18dc9055a) (ReplayFast.packedGroup 6 0x12f600490d288c70fdc6bf807900ca35bc6aa8d69077618041db91d50806354c41281ed048e217c3e1822e877701e489f40758d3201e483180090e1203a41dd876102a201d48ee9121097a118c4dc86470f9a38d42558e44897b03a4071869923ba1094865870901ba00240d2802f021e1d8424983f70dfe0c0c25e92330cf235246ea87a1813244b225ec6a70979109603c9063001235ac6b7923321c101d603c83bb0ec2054407480dd0d32418c004870918da109423187a121960694017810f023a09944dc864700ea1f3683092331c7101d603a8679095638d23d0cd6b095635923b0c0e901ba01e483180090e1212b492a84b31ad639140d28647005e09946ea44258d7e0fdc1dd80e900f20024364842524661f32212c07902a21a64636800921a6124c07480dd00f2418c6b78d551ad2438404d91d523ee09946a98cdb03d603bc92043bb892603a407180dd0d3201e400480650e1203dc3b0842502a20eec8ee912110c6432c0d2802f021e047411e87a1087e41848df8d411a3a02640b480cd0dfe1e5418190b08f4312fc30d84bc877701e43b0842502a21a6463683ba884b03a406e807920c6497428a84b3084a191c71a43bb81ee124c07480dd00120194384886321960694017810f023a099403a843f20c246fc6d78d411a3a02641828169225101d6249807920c6019403a8099019a1e5444e87a10776191c6d98d45125a347a1ddc0651a9e348c4968dbe80eb124c07480dd00ca01d41dd8d9d1a5e026c18280cd225e46b2431c0f7092603a406e807920c601943848d651ade41848708d6923aa47dc130809b1aa6336c13380cd007a11948b380aa8ec303a407180dd0d3201e483180090e121d8486581a5005e0474132912110c608f42fd89250966251420980f7092603a406e806500fa0eec6a28d1f013200ec0b48942924b1a64492876090c703a406e8709001206940178265023a043c865807920c61b2c35f8335124a12cc43189458376353c6a286471a5d218e89080f7092601e4831806510c620b404c80cd0f2a22743d08d7300ca18046a78d23125b0c148d5486387ee1afc363862501ee124c07480dd00ca1c1c03e8e4d1b660eec6a28d1f03e202644314925a19643fa431c30502d2443c5c3482d9bb618046ce476181ee124c03c906300ca35bc15d876123ba447c87084b302a248da3b0c0791ade0aec20980f70926418c6aa86010ec2438425988068ec301e403291d523ee354c66d82470ec1201e03c8d6f1aaa18041fb86bf0d8e189415d80f70926019438381511ada1ccc4f187d1819a1e5444e882123991f366b590cb0a491e8e15b8d9c8ecb1dd48698d648cf301e400480f721a635aa33bd0f50ef90b8e03c80090e12357c6e4809f05c5109603c80090e1235941718dce877701e400487091ad23744171d149034905460dd81bf1a96432c6b640cb819a482c3c8407d80ca026c3b7921080f30024384819700f203b407a80f7019605446748df1013a239c90282e3044229ec6f484ab1a1a370c323807d15710b8e16784af21d224920a8d0ef019701e407a80cb02a2478203ec07d08462fba089cda91c4e1c2436386bf0c4a386c3008c728197065c03c80f501de03dc08980cb0e121c1c0a88ce924da378c6fc8dc3013a37d44a2873310c637a455e8079032e1c24383807d08462fca0a8c07901ea03bc07b86a70195044e03c80f701ea002408984af0d3a47840a8411380f203dc07780f5019737c4710834b19f901e60cb800900f2044c24980cb0cee0b8c110862b0cf21d9425291991a1a4744124842485c71a5c03c82e3022619dc1dd84930192065c04b87091be249846db82490f46094c55c43bb8cde0d64249800902a234a41dd46778cee0d2c08987cd15ea0b8c38491a71c4e388c83084a524c51f3634b894b0ced1ef68bf8b308cef044c38487070cee2bd43b287bd094a128480c870917691ef6384870721a91d960898af505c61c2472a8e51094a128493190611c8919e68a28df88cef044c2248dc90cee46fc21f849f2476375a33bc4a3248a494c6eb44498926216491f924682a337c46e182c921c5044e03c8197125a054422482210c56201c0898677084b019403a87090d8e1afc3838abd157219c412986470fa22ada089c07902a211243158807044224b41718197012e064400480650e121b1c35f87070776044c6868d9d04922af455c8671156e18941fb91bf084a4474066876522e5044e171892d02a20eec03c84490c56201c110809700ca12b408980cd03721ef2089c0090e0e0544074838506060e041c382e3125a0eec25584ad00f2112431588070f2a227433c8461022636ba230c065049211821ddcdd5058e0eea224c151125a0b8c0048707059e0e1422482a90f9a1a5c18180971b6e0c9c6a48117036a44b23e6c92d08920aa4004870702a21e4e167838506060e041c38065242911260a882cf125a0b8c34b83bb80121c1c1c2830307020e1c0328dd50142251448f82651b6e099c0f58249055644120a8c92d05c601e40cb809700ca1c2452083bb23ba34dc0668793115e1f344168ced1a1e35ec1a58e211c4e386c8308e1d02a2191c89a8449002a117412c826704d633bc08080ba9af7343c67682e31482025c032892d00f20eec8ee8d37019a1e4c457882d0f2222b43c481970e12))) (q (ReplayFast.packedGroup 6 0x434398c4ad01d512f634c807901420af413283b9020a12f21dcc6bf0d8e189400487090e0e32ac6698cc311ca0ee46674585876e010c23280f30156005c8e9878c89e700242308cc6897b00bc01286cb0d7e118e0bc832d02f705ec0b24179804a007c0bc4461801232ac6658ca719360adc021846501e6044e8fa80aa80f301e434c913f036e06d46c48e1d1b92389c69c85210c8e066c089407980121a6489f8079069632ec6fe83bb820a0e940c481de860f406c11a40798d3244fc36586bf060e0cd403c87090e0e37246e88d9d1a5e376c18284a107760fdc22d920d20320024657810500da1c4c3888dd501e633940268461090e107c0464461809a027408280b688b71c243838dd7233e115e3998b708777376c38486c70d7e1c1c6e78625105a2dac5c38b830a8214ec39886450c76404a183c3070d3244fc212903902e601bc36586bf07751096004834b19750eee1d2832d02ca00742c2430780de01e488f80090e121c1c6578dd11b3a01a434c8ddb094205cc1bf80cd060e00246578173020a355c0378dd705be10a4048437f9ba2376c2508d9d00d21e543cb889d111e208442d837f0776375a1bfcdd11bb612841bf8d56860f40641838dd485bf376c36386bf1b9e189441682de87bb01bc04643bb8a42373c1db882d08050dfe4028dc8860f03cc67281a5809a471203cc07905660ac46d440798f46372203ac53f1c1d002603a90ef001201e42128074801312f403a807900121c1c1658385064e47741ee9125034a0eea03cc4bd06fe028c18383dd0182031c03a807900121c243838d551ab2115c6ab82c707020e141328387060600cc230845a88af0c1c03c8d591aaa0924384837f20c2359421f83dd01920304063807520c6019436386bf08ae0884312916f04a6298c8a890fd0eda239c2098d6a88af0f7406080c700ea0024383879286ff12f418383dd0182031c03a8079001201943838d551ab2092422b80a1123e0b1c132826707020e140f5837e88af01e41ee80c1018e01d4004870707761e4c6ab442588c618aa1eec00921a6002403a845709e612f41ee83070e12418403a807900ca1b1c35f8d551aca356412482ab084a088431284a50c0234cc48291bc87bb0024869807507ba0024279c70705960e1418c80791ab90f761ee8457897a03d403a807916e90f7600483dd21a601d40048707054e0e0403c8d55055647246ac43dd897a0c1c03a835900f235646b48d5507ba128424a8d291ad50f7612480791ad2026c03a800900ca1c1c06691bd0f2a0eec6ab889d059e1efc8b88384860f01d403c80090d961afc38382c107020e141ca91db0661069625d926080eb01e403a84bd1abd01d603a8079060e06948ee83dd08c6115c3849061014601e400486bf0d9213cc3b28d6489e71c2483080a300121afc364873b0ec201e403284f28e7701e403290cb09e7356488f8d6f01ea12940668795113a208427987c9250113ce387871115c1118e25a9260834b0c1c03c81a508af05442598462834b01d49218709060e4184051843f00f2002422b873b1aca36bc07a90cb034a092408e84f288af01d4183870920c2028c00486bf0d92115c3b2d0cb0ec30694018845b0966149222bd243084a10fc03c80651ade35646aa916f094a03d4124845725020efc6b1841125461db4006822e88af01e425484b3100e35aa212c70920c201e40048065096a21649408031077e40146b18d591aca355488f803f082203d412480850efa22b43c880cd092e1a5c6b54307860e115c1838c6d00ea109425e80791ade0eec6ac8d691aca355404d84a10ec206ec0a885211a491d8612480f5014201e403280cd0f2a22743df851b1a4a0c14690822c884b0c1c2128457a3ba12f41dd442580ea0c1c63684bd07ee35fc03c87090e0e1c3c3888d6f1ad23554212912702a1109604d80791ab203d491c430780f2002418384250eca109418380750012434c22b467994aa0d8453444f39a8213cc68e4457a48601e46b48d651aaa145403c8d65247e355c831809b1ab2092407a806502a235b46968456884b0024869842489e70c140b4909488c701e400487090e0e49640a84425860e01e46b4926100ea01e46ac80090e121c1c92c80791aaa092421282c91aae127404d82ad01ea418c032815108af03343c888ad0fba094c16e4425876e01e483187090e0e1a3c31786971ad6104c80f844115190f7690c8d371b850c1e03a84bb060e432c35f86c909721492183c0790976054425786790972124c0328d591ad235ac6b282ad013649da171c3b721e501d603c906300120194384869900ea357c8ef8e27013e06948848031023a34640b482e301320ad43238e1d20c2116c70d8493095212cc33c8e211c46104c0de894285c701d417182bd1b9101d634c80090e261c243888075060e477415f90d3084a0eec25f80a308ae116c91a926e860f01d403c80090e120c1c1ee80a320c2116c6b2803103490f76183869900ea00248698079001235941dd807325410c1e34c8c6d00ea01e400480650e12118c21f80a308ae116c22e803300620ebc1df90051ac635bc6aa916f007e10442528403103a207c41288ad115e217c40c87630f860f7c1ee87fb00f2418c32b85d300ca447c6ab81f122a246dc00b8247060e13cc3b4446380121a6463690d308c5) (q (ReplayFast.packedGroup 6 0x1e438787110e121c1c89381a485bf150429d9012834b00240d28cc72436101470341a5834a01d403c800906fe112416f83b9199e383c202c10300da02840c4843108b602221dcc4a1248606dc36586bf0a7e1ccc20287bd066a070c0ba9039012e0ee407e81de87731c2438389b7077246a406a80cd03ce1e5c2d7888f10b6162a16fcb2b00f2069436586bf0a7e0d2c20287bd1b3a0b7c0e18334889337d4231853f08ae10121bfd243036e002436586bf19a637e46df8e59020601a457a853f080a1ef40c4843106060cd46cc81c303da09140f3822d0b5e1f0c42f885d0b11069603a8079248606dc04b80090e2a1c3c1c383ad034a331c6d98ded1c9201b4218806915ea363412284f3077633e20d2c70f00f21c541d6807500121c24383837f034a1d846558dbb00da14fc39989b7077611223b0c1a508ae01a422487650012239466787330e121c1c55e91f32349112625084570142490c0db80970e2a1c441dc80e101aa11240c48431054a098c00f808889e709cc07890c6889300244728ccf235203343cb888f10b645e20d2c457070e490c0db80970012334c72c806d031210c457a8449034a3412224cd9901e209cc2244457814200246598103031210c422b845b803e01344a0826288af00248808cb286ff1c3c03c8715075a0dfc16f84f286ff1c3c03c8715075a01d436586bf0e22034c0e183350f2a115c218829d22350b7e03a91ff09421b2c35f837f05be0cd43b284568777013422d42df89420dfc07e809d00ea01e4168806f01d60b7c212879107750b7e0048caf05be12ac1dd437f80d201e42318075248606dc04b879506963394078837f0199118e1a58dc2889336fc6cc8069048a431a1dcc0a10e2a1c4487c8260860f12b4355407580f2002438a8711060e0284164826104ca007c01281f5054a0ee403a8cc708b6381a1dcc7110e2a01e418380a10592098413281f5054a03f40f5802524861c1c073868f0bf60ee43c981c3001232ac8d28ca100d208bc08b8305101101d6388871500f20c1c05082c904c209940fa82a501fa009400f9243036e025c22480eb095e12ec25c915708c61d8422d807508091d8616480a104ca07d41308267001232ac88891a522e5118e0048cb308c637d21dcc025003e00243b08cb2860f06dc38383b901ca039c34785fb0f4636cc6e881c3060e35123d1c7070772039c072868f01a6037c0e181c70f2a1e8c3c984248f47034c06f80090f2632ba3cac07906961c5438882a10d961afc19a80090e1232bc6e18d9d1bae34bc29f8305080a2b642188cde8f2701343b0c62f01190ee690d807907720d2c3b04791809a409a3b0c7090e0e406492181b7001232bc6e18d9d1bae01a424f853f080a1d843b2c04d20611d860048caf03121c2438390191bae042c04b8ce501e203343cb888f10b607842d785888b0b1e5c06644f3869636721dcc07907721c2438383bb097b12ec92c43bb87760d2c026806d1bae118e29f840508b706248e243bb8e261c44246834b077510c60289030880b1c5436586bf0e1e0cb41d687bc87771c5438882a10e121b2c35f87071b8633946eb8dd50a7e119457c8c2519be0d940289031065a2d321dcc009069632ba03cc00900f2036407281b30772357c6b48ca31aaa026c03482b7077644fc6b791d523ee098413284a11aa6336c133801f0086101408980f3204e35aa202c0091946119c2328d63086235aa1ddc2d31a0d0ee603c83b903861b2c35f8335001232ec6fe8189074a0cfa1dcc079038e1b2c35f83b9066a1a641dd83f700f2039406c840504ca12f422bc0090e121c1c6558ca119a62394667830508ad10161a58ddb1b3a34bc182845a860f0c1408b82b700d207c418343bb80f2071c6bb83b9838601e216fc2df1bad01e6004807901420af413283b9194612f403c80a1057a099401280090772328c08280eb0d3235bc6aa8d691abe47dc38986cb0d8e1afc38387110c4a359430083bb066a34941828761170e123439984ad1ad90eee1dc8009194601e405082bd04ca05e46ae43b980f2028415e826500120ee465d84bd00f209441dc882723aa360c0218da900d21a648d38e271c3a025c05082bd04ca07ac70d83b70c020eec69c8117002e1d8c457881f22990eee35f8009197601e405082bd04ca00bc01286cb08c50ee604b869900f2028415e8265004a098413391f723aa06dc1dc8461080a0eea25ec105004a007c215c42b01190eee00483bb198d118608684ab01d5101603c80a1057a099401283b9003e0414075840501190eee0048cd3094232ac034846082f304140bc43b9836e025c34c8c6d00f2028415e8265004a47dc36586bf1afe12f419a84f30e760ee46d98d451c8a33e4079920c87731c4438991f7091a02848ea82bd04c2099c1328025012e06dc1dc86bf0d8e18948ab81eb04a216143b28791077636923c8c7110e26123438383051a9233646a084650c020d9461b4765a3ee094438387610f22338c3b28db68ec31c243b08b6a8f231c1c3008e3919ea1d962328b550ce22d623b0cb8308822d4a2c2c0971a9e3954935921d1c82045c2c244f3812e06dc35f86c9097a14921dccd7f22ae002466384610e760ee225ec6bf0d3235fc8ab807901420af4132802f004a098413391f723aa1b2c25e873b09e6118e08284628e77) (ReplayFast.packedGroup 6 0x51a690c10903bd347e07281de9a3b0a4c39543c787920f1c3694d19a3f20fea688c579090d343e20b822e87570eac1d1872a9a1b12ac2054d078d0e1d0a682c1c303bd33f620e840a99f301bc0e780ea99eb1b5c10c4cef8b86079a1cfc39f0e5533b637787510b2e1d1a674c1c3074a48a2672c2930169338e0e782c1072a0c6c1bd4ca1856207c404c806922c246c4650445780de115a66fc2b522c1336e07484ec99b3170c0f24cd38ea61d12667c2c103a61cea663c1d3198d332e1d883fa8f87073c03787c286530ca419186d2998f0b3c81b4cc386ae173265fc16720c910d621a8772997700cc10e46a3a33a413c00b469f895613b214cc6a30d3e1caa14bc299052e1caa65bc101090202da659d191116132be435879b0efa47e40428cab800e0fea653c74107093096612837a9947009410b4ca1845a0c0c1bd4c9da312021264dc4b9077a102a639c051220130961678742867f08b4181833e976b0ec41fe4b8384ce02d25bac397067d2dc6377874296b3046c0b2429f836a045c8ce429b853e1c9c14d4b53877a10741f84b4d80ae03f414b80b4966317dc1f84b2b870e0dea593c3bd07e12bd608581e095c31c341e1c81507150f061e183c10da529ee3a886ef0b2e1d0a4f1c30d137342843f249ad821613b2460c7c1209e055a45ec6f706690cce898815686570cac3628332917745641fe48b9822e055a089c095022522de0348b26916b01a44d648af80e6412a03ec49d00f91db6035876c915b0f1482648a581ee49a244ec09b22691cbe04d872e91370adc9064897893e45323c9c06d0f2510ae039842a88c301cc2304895892e484a449c095245522463849040810b0194042408180ca0202041c0650105021e0328086845b01a411640ab812a02aa12cc09904b10ffe03583fe87fb01ac1fe44478136111a1fdc06b07f5100e0358402880301ac200423180d208c211ac069046908be034822e846701a4119415780ce055a0a9c06702a505560338154829f019c0a7444581361112225c09b089512f60ba84bc911f229444d47f5914a1fd23d5c8a50f5521c64528870911722d444b47b1916a1ec23b3c89d0ecd21ae4568d3c8ebf22b43af482b915a222a40bc8ad1055205640b88149007205c40147ef902e1fba3edc8170fb51ede40b87b690d321ac434485390d6214a424c86b10911ed643587b4910f2254443487f912a21fa41ac895106921ce44a88728d67230435948819182220243cc8c110f1202e405889290c3202c430483d901620f240dc80b1035217e42f88908f77217c3dd44f7911e13da42dc88f10b51d8e45787628f7322bc3dc470d917a1c32459c8bb0e19225e459870c907f22e4386476b916e1c32359c8970d6513de41f84f6802f1dac00b47678ece005a3b1c763002d1d7e3af8016936f0b1c132426d80d209b24a5c0fb009a440237fc0710dfd1cf6383873c928b0284838425d81420972229c0a308a502f604e80bc8173027405c423b80e208ea22ac0a308a911660518458848701c4121423f80e208fa11ec07104790906038824084cb0284132425f8142097a130c0a104c1098e05082628e971c1c3a547498e0e1d223a2c7070e891d0e38387428e8f1c1c3a345578e12155a2acc7090ab1156e384855a8aab1c242aa440b80e6102a0b2c06f02c9022e036808a812301b404840b7813a02da05ac09d016902ee04e80ba8bf31b5c2fc408d80da02320cfc09f033d067604f819c8347027c0d1455d8e1215724a1c43f0311250624b929482a306dc0a8492d801245f2492c05120452416083913a91cb014c81748638012334a42ec009199d20ce0048cca905b002466348278012330a410c009197d20760048cb2903300246574809801232aa403c009194d20160048c9c8ff7002464d47d98012328a3e6c00919751f263a8872a8f870b3c8c047bf8cd21caa3dec06f038605d40b247818f0222743f082e08f4709fc3cbc7eb0f2b22543ec479181ea452a3bac355053905ee03781c302f51d86336829c8cf3091416e458b838e17040f0453b8b5a13e42ad44f38e361ca41d64449901620ca0c4d0ef009d022604f81cd0e75013e8aa804e80f3002465b40758c6e0d02027c07523ba013c6b4913f00f23594035849d089235646af8d5d0012328c08191dd1aae0acc88f8071031210c40448d53003a00dc026805304d212f466d8d631a4a03c423381bb02251126027807523ba1a6489f404f889237f42248075001232ec081807103120224027804d2396346225ec07103860c740b2444986961122231c1f3059a116e03886150479112603a91dd00e2371c0048caf02060624224808888af070c0754449809e013468881a719c90eee0f9821c819b03343cb888f10b6162203cc4b90ee901d603a8079077644fc6ae8009080a328a1ddc7090e0e112203cc0751ad2026c03c8d5f1aaa490c1dd8d5d1ab2002465187150e0e1c4421884051aa6355c14e824504d219e21ddcd5f02a235640348d6d1a5a0024651806d0e2a1c3c1c383ad0862354c12284f30776336a1dcc0a1202101d603c87090e0e1c3c38880751c3a115c89383b888af1c2438383b90893071c25e43b99b52388c29f8dfd1bc6002465d84311b0609142028de31b061c5438487111b920a741348a5c86ff0b2434741a580da0144046407580ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd6133802b0036086c05087f504160e5c7c747f5927e1b7c1a687fd0fea0c34113868113a532ce133802b0036086c1ac919b19653d1e06c80cf0aea0782659c01b0d3240c48cf490384ce00ac00d821b01b608ec05088ef1206197c659834d06b2466c8b34cb38abe32ca776c3650c6123d606d8267220a23d276fc2531dab157c4a3913f0dbe15dc4c386610d6d23d6133809d003600ac1cb8ed5069623d410b8ede9dab099c00d802b1da90ea689a87051e8a45e41d44e7f81b600ac11d80a1013e3d1c7b88f751ef239fc1828eec87530ea40ed8344a343091c1228e94a33f036c015823b01423e147c591671d0e3bb612488ee91eb09bc1348eec87530e841d4839701b600ac11d91a1233e23d28d0c8ef127a44bc2b68ee984123b8682182fa91eb099c00d802b042e0274050916723361b5c395866911ea02a47708ecf060a3ba28cfc253121608248cf497d832e25f28cfd1a3128d3b6668488a09dab3b6410b8ed49db3027404f826f04d23b6276fcedf04d63e628cdc209041e240a8ccc2531b6523d610488f4a2ff028c04e84e1091945f6051809f0b2a15628bcc0db01b2028c3838385009d3b5e04e80a1013e065c0548ed51db209a476b51718cb6261a8b3cf8f1e920c147c249399a7224e27a2d13512923d140cb89b51346028c04f813b05fa1f94800913d09f227bc2ae836522cd450e2848f6f85fa3dae3f7884a9dab0274050809f1daa3db41358f6e9e8b3d147b5890f041246527a2cf6b1292036c015809f228608ec48782091e89450e133801b0056085a7b5c94901b6006c015892706aa45c41b289ef0476243c7b5821d0cd6450c8b24f6b813a028404f82a30cd627641068f459ed60c147a2517186aa0274050890f232a081410682a30cd627628b7c039010145a63a987468c17182c36951678afa42928b2c355013a006c050802b20b2457e6ae82a2a2a7199c1505151907e21cc2f3514f910e19328a6c94706ca27b28a5c5d90da545261519147803600ac10e51459b8619328a1c7290e4a027405091cea27f065c4d8513d8146027c89dc4f90b42157289ccd09101d44d601480d9226705dc0b2430f8dbe0c3c37d87798ef222aa897c65b128d44ae2bf8544a24f13e42ad51258072020c8e388929be337c43b551239c72141a890c17d02c9447e32e86b6a23b0b140fd823ca2370afc884511195522a6c1eb8a8a84f342dc44582790601443e32d8253116246441a642038402080c369510d81320aa48f1510983e608f2225c49d076e100c93c844a8ebf01a40f6875e99fb0ef467e510582120e9417950ff89420edc87cc601080543a63008400a1cb115493f90e38aee376a870c09b093e21aa86fc2b7037e45827cec0f501ee3e7286ec1cb0339435e3708736a1ab0424869c1c501d5433608481c701d5432e79484151e4543267e88fe1038a0b041cc837aa1630e941cb8fd8a01b403437e49838ba617b24b1d0b112c60f644c150b187b60f544b6506588ca117c7604347a0ca0d1a7fdc3d708823fea838c3671ffd41960e2852903cd418e25c8742a0a3042c07e8ec6879314541e487430c3a102a826c53f0889412e3108242a083191c223503f85820dea81cc2c105e540de43488b2a05f03dc24a901ea04f191c33e502381420b1c0755021859608ea72cc3030d8a40840e283971cb20792810c397038a0c0c06a837aa03f019c872501b80be404e2fb821ca023017c01a4e5986f60df416785971cab1d443a14e5182060232175c2eb06aa19b405882a0817b17e4334866b017939062588e4082ab44cc0aa4e4d83960b1c1bd40b981fe02e2724d07b102139161b290c89b7f17442f447698ba21da20a3c7570e5505060a3801d0281265672289951b7d39164008dd6932b15c44ca4e41878a102a71ec87111090fd6331872a87d70fac01083f48eab1d543954e39909222ca71ac57f0ac216ca6d0c6571b41388e421886f0bce1ac4283435186c20d42710c15f1c3b1bdc2924e1b8dee0cba70bc8a1025e375a709c11d0339383e3fe907b05f9382e37b815f065d381e2be85569c0721143fe4dfda0da1bea6fcc57f0a8d37d604b809b1b1213c4428c8511be321142844ded858e0e026f4c8a10df5378e3ad872a9bbf17742ed80349bb713e42ab4dd7812e02641a94dd585ce4a7a6c4c5631b11374634480ea9b9f293c1c54dcd827606ba6e4c6ef0e8d370e443883e9b7f02543da8097035936666db870b012e02646cc83531b7746443d74db78ada025c04c8db3916246441a94daf8b421d1a6d4c1f504bd368604d80991b1936762b68d99812e02540d64d8d8ba619426c4c4f10a91360e16391a09aff01a4412915b04ae4584006822e9af7026c250886a9aef027407e80ea9ae7007410b4d6d8aee156a6b5c059016d358e1b5927f077e40aa66cc10b19b1357e1fe867701091cc60e3810b0e61225e033889720a2055a6aec6d7043935660788467008a02aa6a9c03f08220ff433b80829a9f013405b417b824605ea6a5c0231ff935260e4812303391546336848e833f15440cf4d458dde1d121cdc2c105e60e6c8484d41820a014c8104d3d83760c140a74d3989f215d42c885549a6f07040ce4d3381e6011423480aa9a5f0674868812b0aa934b60288d29887a0232674c10919d11a4e349872a9a4b00f40424d2380aa) (q (ReplayFast.packedGroup 6 0xc140aa5213915221a4909522181c6037c03687070e1216b442e521f841a0bea0c2c1850e014876107865f0bdd486e06f80d102ce079a467c06d012a026c4678e6308ee3a8a90cc2b905563aa434c8e98a42f482c75052158fd20bf2909c5690b65357e00a80051abd3d9e20a8f66a41f04ec4b3520d80da3a7a737c0731cde104c20a8f309cdf01cc0368e71081e39ba0a5c14d029643c2905c413082a3f9a904c77d21ea0fea2fac027003217d41f852058cd61caa901c1370a1908ae913877d045621aa6a9c3b11aa5255e1068956a40301cc038806d1d263e241258faea3ff23f417d51fba4460b728fbc16723a5230646082348287008c00c8142a3eb05a47b051eb81c6034433284ec9ec73a9c7b181691e55231e40a88c6a3c30a0c1794f7d82663df28efc52f23a5476e038806d1d1e3eb41258f86a3a7034406f81e0a3a3037c06881e6a39f09241238f96a397005420148d1849223428e4c07300da3a841248fd0a38b0064012821ca2bf1c8c8af51bf887a02428dec7831046104c1fd91b7800e020a8dac2ab1afd46ce15588b68edb1db411751ad83da46ae15c822e993b327441d51a9809a03ec045443580a610d2824d0490815469e25c840aa33f186c8844d078e9e341a8cdc0e701ae05dc0f3519988ee45fe1df8452a2fb04241cc85c103c945e63788744a2e31d9c3e78258a2d30abc0789160a2cf04840a25153888e19ec42f8830917306d445c514d80ce06f48f1514381fa02d289fc4fb079a1b4a89ac2b1046944be0dd8156a0af03ec0464fcd80d6180404d864703e23f341178fed9fda1f127e6cfcd205309643ea8fed901619ea7e6c2d90feb1fd433d4fa99b9e1c027d0c4b5079a11527cac191087e15627c9cd6320693e4644087e49f0b04cc09d8a329efb04ec46c4f7980e208f401580ea9eef1a0437687429eeb1bdc3694f718eba415a7a2c84b1dcf1fbc17f4edb87b23a362e985e69a1f057c37b852d138927b6357914293a31bc41b89168938b13e42aa8e410a49269e0e290228a0b1ac428285ec930f0d8c1c549819fda3aa42088ff492633a3c7d984111f69244e7d58fb70c8e3ef23edc8f504f919066878084875315b435b427d8c8214a4320827d0752249c45f898901521f6c12989e88fb702740508ee68c8309f43ed89a31226272c2b489270c820ea4051809d0cca24c42468577136a065c76f89e89263137c498497d86b21cf6376873c928f0d643a24931924e036c01589e904a608ec050890f1262189c4f082271f5524c648789771346249c016801b014200ac4ec83f1126124f61398ee692270ea413e87db122618d448789891346249c016801b005627641f9821b07b6082c7d049139312268c4e580dd019e00b400d891312ed24e60cb8f76926f0edc878464184fa252432087da9263086c1ec820b1f21246e81b85b2922713b41f684c707aa3faa3edc0d9019e14bc0f04641875219040cb87db12251906051893884fb028c320891b04fa24f449c89370ae244bc0cb870d0f6e22fc49880a9035922fe2bc8e8c8fb7028404f8f7704a6251a13ec64112360ea413e87db117e26444be85731d1a25ea4bec2530cb6443c6d98365032e269c8be898e917f094c32d809d0052006c05085711b6622fc77381a71e2e076c09f48bf8cb6094c2b88db3032e443c1b289d1227a26aa3edc91b0fb6271244cc70d0fde3d123edc99b0c820ea413e80a3013a027c2b88e8d130e19840548edb227e45f42ac89ed229a22fa13ec3a90c82246c4c085750af22264129865b0abe443c3868db306b21f6c13e897c9133190448d83a9130215e42ba8987227e22624c0c55f130215dc4d58197138a3b7e32d919893030ea44c080a9013a028404f8ee71dbe3b6a7b6c8490a0d3d1610782fa9cff19848b8491b923639fc49b48bf8afa22fa73fc641123639fa13ec4f301520b4c13e4e7f8dbe15b435b865b1335246e32083a91235248e44588a10e01246e2b6891b10920274014801b0276051428486af0df63af413c88a0923722a44598fff225d19061d48913123215c436f86409133028c04e802d0036027c76d8f8108ce11947be8f8309ce0fb2320c0a301421bec450888b13b6245448d8899124618fc3208fcc9237028c04f84ef09e235b448d43a98e0a3d141d48e7e9e8f0bf476ac7ef11563ffa73fc8f51cfe244a746c66522fd39fe36f8919196704ec8c149db8cb2248a4e9c66f0e8924fe04e801b014200ac10e82a29207027405082a1053619ac8a348fd90e61faa47ac355013a0284176915291df04cc17e47f590be478a322d07b05f50ea689a83a911ea19143fa801b074a0e5c8188e7f032e23f40c68f468feb00ac133801b042e23bc06d802b0476099c067801b01423e144818f8b04921fd4743490381b64412477c0db005608ec13380a111de240c746824b220a3ea2481c0db014244148d048ef803640c23fac6350119191647a83a9226a1c147a280db005608ec133801b04361fd43228903127d1916133802b0036086c06d823b0c8a23bc481d19b01420e5c8b346458cbe028405187250e36036c015823b019e006c04f820b1eda3e4c7c28f951daa19142f488770fb609ec16982491d0e40a435547f584ce00ac00d821b11ea0ea489a87051e8a036c06c80a10cde240c65987f50c620e144ed820b1f1d) (ReplayFast.packedGroup 6 0x9cc055417f8b9247aa0a1c07300ee04647f3923f1e61046608c81670826104403b81430b9247dc08cc4130822052c251807700e601c4036806302fe06f408c923b1f661a5c35389811f9e180407a824922fa494208cc1190a56484a08cc0770822104c08c921309c2050e0a18f3482ff01bc7ad923f1df50466209841100ee103407180d100e604640a181870a5613b491d41199e463cd4066c5c9242501de206802700320fb447b8023003205fc3d5811900da01dc2708e7480ef23dc382814b019a1eac08c8e65037a15e422e84a3081a39dc038890d07f2347423f84771e263c7c79f809b076e01da68ec5c91d8d0fe62068e77094611742bc8e65037a243427083f91e3d243603688050d4234741cf86a71d8e00e4077890c9ccb01bc2e48efe8233484c47b40778556092407a806324a245840b3807722b604642018011045244b268ec0e101a20e7c17983a78d4a34721cfc3a7073d24360388f1301c2034403182f30d32099c7a182b902250fe6077803900e23c4c0318019004a092415583f902263c2c13385f704351eae0a580cd094623dc20684130f5616bc81e47ab80da24343d5806f1cca06f422e80df01a2018c79b80f91cd60634948490d812a026c72d84771ce5033647b814b00e6243473c8f39019a16bc90940cd80e601b47388f1d0e0a01bc77e81bd093203dc0388f11081a018c0138019019a3be48b0879b231246c441e8f0907de3cbe22e84d09e1317dc784824703da489c116816706060c141a183971e5d3cde3cd883d09a1033629b807300da39c478e806f1dfa06f424c80f700c63cdc0664f3d8742077a79bc0d100e6006404a809b1d863cdc23b80b69e3b01c40398f1105560ae478e86991e793be60718073012a026c76191991e6d39e691f88f6921b1724206807311ee052c07180d100de13b4236923f1dfa3cdc0de849f00e6038c06884ed247e11fc761870500da01cc738809500de3bf40388f1100c614d40b392510d4e3c7247bc07324aa01b492c8ef91f961034013801907e20f44598925b0c661a9c8da88f7121a23fc38085691cf1496e29581429df33f2c206802700320fb423f845d029601c403780631df23c3c75e81bd007203bc5988f07048e0fe43538f1aa4af39b479284131e513f2e92b8fcb1e51495e92b806d082649667e58e6ca4af01cc92acfcb1e49494e36886c50a49494607a8249055621ac80f877d00060202927ce37249b1054714524b83e222da2f7c8fd0bdd3e26158916a9dcb492407a807300e23e24772803d04e6224c8e38080a4930b4c1249200a48f15e41f6524581a2006405b43f9855607b413983f8a487034400c80b487f3044c05583f90f1a48868d8822ea28309148d94f3b81c201b4012826704be3cec72e82691cbd3cee13582731d0d39de01380190dae0fc24e0d1411031250e4a1882c90cf091c7d2414b9f96052c433807313823ce479d807300da39c473780711e2210345988e771e113cee43380730b823cea7a0c267070e0d5a73cc8a1108614324e0c07310ce3cec2df814b10ce01b40398e7100e23c443538f171e39219e433814b138239e403892130d4e3c3c78d8f17849223fa73cc41108263cd473c91c51e1539e60388f131cef091c47f49c190ce104c2e085c91e81219e0368e7710ce14ac9108e6c90cf17048e947ab80da01c473482b9055639e434c8e6a8c071bec359889e8b9f0f442e785f1137a270432b85e6829701b42d78f170296484c73645fd9046456c8279161001646720a5c5af029516de2e986570bd1052e78b8b8323be16dc43391e70f5605b40c0870111c50466155806323e2478c8d9876304ae180c2fe8119045a1acc0a5889f0df6238a920c5531ff948fe0c381429e4f42dc1804f17a4263c5a4efc0df01a2277a78bcb83081a038c07080d100e601c4012923d1e523c9478784ed08221174791846d0d2e3c9c796849d076e0ae430091530c8e099478b523d8302474a91dcff123b710447f54b31804e006459851b5a39e476a8bed1b5001e100a816c07300e23ed435391c89f97008c00c8144970710348ef807302aa484c5c1902d1e492e0e909807302aa01b4750920b1fe601bc7ae80711f6a131c26580df02d2044491d877d0efe1e143ce878b0fc634f47f08fcb1de245f403980711f6a034400c8fd123920aac5c182dc9f9701b40398ea101be0094449826704ba45f47e5826b1fa148ee03680731d4201bc7ae816900e23ed49138fa3238b17dc8e252398bee0a4410d43f58dae0fd291bc4831a3948d62bb8d4aa467232c43552318db61cd2914c701115221a483a5213831a474a3b7c76f080547461cb81e6932706340f04155882605543ad8695081a47444c99228a3a3037c068807100da3a3c4efc18d03cd264e8ef8027003247441f8862700da264c300818d1d51264e4ef899324261c02917c361215d48a6207841300da48a2915c7010cb60d9a0aac40f082601b40aa9229a4423a7a262c3b70889055620984c5098e132c20691df00e201bc036853502ce05549108e8f1d4e39ec46792190b42352c74190e7836a439a910c40d2079352e06f8d4a82ab01b40aa903d1d4d05568ef802700320fc436b83ed0bea488407180e101be16b42bb872b02aa0e4c1c041558a6a059c81e807100de01b40318e8f1cf6233c74e92190376))) (q (ReplayFast.packedGroup 6 0x5548ef89c703d224ec1958359218a27343a0873f1d520cc430086cf0c4a26fa0f4d1df138e01b4753806f1cf601c47478073060a0c2c74e90c50df6273445087410e7e21bc7548601137e173c312417f829601b406680e31d4a103c74f807700de39ec08880711d1e01cc69e8e9d071a3a9c2e0815523be271c86289cd0e821cfc7548601137e189436785cf066221cc49d88a706161bea071c14b088a038c3d391f9019a01b474f83b100e23a3c03986971302129487c40e3881a038c06885c909da01b40a585c901a201c4747806f1cf601dc0888d3d1d3a32d403c80df03d2398c0bf846f05320e4c0f241e98902172414c839303d105fe066806d02963a8c24e809b08ba01dc2228e9f00920ec40378e7b022201c47478cb500f2103403180a5119a05fc247872924321a9c7378e991d0603c40da91f0888b01dc036806f029639ec08880cd1192398c020844508ba11b475183b7119a1e7c3c881b505163a0a466c09500e201b474780e100c600943c5876311ee07b474b8e8b04be099c14180ab01e23a623c8c14b00da01dc03787e71cf511162068229804e00641f6414b829603d407780cd082610441148fd51f9e232477542298d4e052c07780cd082601b403c840d01a201cc00c923b1c123bd411486a10d4a33943954229804e006424183ec82970334209807300e2052c114923b1f72489c8e28fa4845301dc0a580cd082201c41148fb30f221a9c7e7422980ee00ec0a580810d4e47148da414b829608a42228077019a104c06f802311a2491446648d181be008c23b88cd9dea069c0ce8f82888b01dc066841300de3d8408880711f721df401d840d1fee026c1db875f16623e92114c14b0efe1e2c3be882b00ee00ec066840d01c60384068807100de009446482291e9a3b4c2e484ed0d2e117423686a71eca02ac7af8f55094a1804157867b0c8e099c12f8f52845310343be879d00ee00ec06680e301a204442e484ed08da46740a980c5019206d4114828b1f0108a622e877d102e43d43bf807100c60edc22284030ec614dc1148d4b1ee51f9e088919c871b06f48ce414b819a10440388fb308263fac3c287e30efa440c070807300da009434b86a713023f3c30082af04920b748b5826704be3f22066c07701be0344039807100de052c0668fb51eba05a41c6920b1fe2172434b902d0d4e3fd47e882af01ea1e443c287e305c20e1c0f2438d80ee01bc03980cd1eba052c0b480711f6a00ec2068019004a23447f880f7071a1df491390131f450e36066814b00ee01bc0398f5d02d20444206803b11a23fc407b838d0b823fcc0de84990fce0d643ce814f0606432403980711f6a018c12482ab24650e360a580cd00e6103403b803b00de3d740b488d11fe203dc0388fb500c60e347f981bd093223347e88e7305561e44919877c919b03340a5807700de01cc7ae81690222103401d88d11fe203dc1c68ff3037a12643f380df01a20e640f247e780de01cc7ae80711f6a018c1958fe1056e0c144669128871b0334039840d029601dc01d806f1eba05a44688ff100e23ed42be91df1706271c46b838d06b20c14195893a871b01cc7e88fe1073225543f3838c91af052c03b806f00e603347ae8169081a00ec4688ff10afa2e0c0388f171f69234603780731eba038c06f80d100c6172446484ed0d2e3bc4236902d0d4e3fd404a80ef1fde02047e882af09421df43c2886b0fc606f41708ff3070e3362464c0d1003211fc05b40cd80ee04cc066448581be034400c81df03c202d405b85c5090a3dc2066c14b00ee39dc03988e1238a3474382818d007601bc06680f701021df43ce88c911a23d5c0888d3d21623f644ef89630b820c0c7ee81bd029d232603991c50e0a39dc01d807100de3d3c7d7811100de01cc0388f4f01ee063446480631a3a02043be879d1cfa3efc15681bb10d6130424a88d71dca11dc7e04e7d80de01cc0388f4f031a0e5c4b189df060617040a781bd1f89258e1cb8342819b052c03980cd031a39dc0388fc311a23f6a470c0df01a206340f0814b00e603340c6924f00da209c06f80d10b8a172c4708f3d0e5523860a58077019a1c140c68e7d02d2238c46c87011142195420686650cc6258c46b88e10ade388a73ec07300de3d9c7b44e798b92078273bc3a50e0a39d60c683489ce701cc03891c91f6939c61b090c49cdf48d414c4e6589020a6268ed24900e648041238f9a996f01cc00c80251aba361a651c0191945052e036807302963a8247bc09903e21d8a3d5c72d0705052e0c6807100e601b4749806f1cfa037c06880230b16077c0f08eaf074a0e5c2e48e9b1d563ab407c84991136052a145c0df004606720a5c19d1d09050e0138019248d046632d86b680ef1eac90980e30f560344206814309da046403b814b00e601c4037806d00c6006403c8cb51d423a3c73d8e9f094606f41d886970d4e48644c08e990c02100c8fc88f71cc632dc23882991d46490c7e6828b1d2d050e08c807700e601b40a18ea11d3e103c752414380ee04640a1490d812a018c15580f11e76431a3d5c11900ee1eac2e48143a47e050a47bc095055603c43cd47ab823201dc039806d1d423a7c20785c91d49050e0368e6f1ce904660a185c924260464039923d1e49050e0a18415023201cc7f8923f1e710fe63798524830f) (q (ReplayFast.packedGroup 6 0x16c2934c20f14b908de11b8624a4cf04cc0d7ce7b035d49962b68bbc986f1b6c36e8c36a4c7082455f52618ae615b4614525f8ada497a5cec56d0ae62e7292fc573184d49762b685731855052e331814aa4b7312c5818e6f154d496632c865718293c4e331836b08b212a425a8f13029548ce1079232a4ab199c789524f8ace15b461f50b5a16a1bf2924c66f248f0b4c3555245a0de42a2806c657201a3a327b6c65f111521d67b6887494ab083c1068a54a4874114746523b84761892438c4a9247520464388810a483017c1f8523f8dba1ada91ec6710dc21cd291dc4e106d548e6107865f1dcd48d62b890c8a467082455452199ede1432909c20d14d1483600f86fea4031fac4398dbea3ef320c55751f58ada31328f5c20d14b528c60998a30a3b31bd419851c9902a320a8a5c6f72295347e0848d1f05e547163738742a37b46f43f582faa37b174c43985e8a36b12fc8d5c66f0d553b9e773870ca13f18b431b8bfc95f7195c57d414b806600840a54c2d8baa19c43254b1f85a6427a57ecb1f0cbe197457e4b1f963e19846164afb8cb6196457d414b879a0efc0a551998bf218d41f6517d8ae215b42b98c12a2d7015c05b51698ae630628afc573182d454e32b8ee4a2833b9c43b513589f2387287cc6590cae30ba878c20505f543a622a90df895212d435550d5841a36fa867c4a908a9432e38687ef1e21432609d90c29c7338e428650c393da460a6f8c13b1be142ee263846aa1630f142588454a11312d4347506d8cae222a82bc4f11f5d412e10690378ba6195c816d0450bd1404e0c683309feb0b3c3554dbb9b76375a7f9c6f30da53f9e0698fe69fdf1c1c7f74dfd9bfa16ca7f7c6ef0da53f9e7fe80d7006249fa0a3c355028d221644288711d193f763a78dc89fb71d3477f4fd9803225e27e8c01912e9253600c894c9f9f00644b84fcd83960e027e5c1070119363632b8d8c9f930d246be4fc58dc60d8c39b4fc3879a49fa7e0c7530e853efe37986249f5f175436e86029f370d84854908106993e0625a82c904ca00cc93f4f77a1361cda7b4c1c9219d3b6676c87009ecf479c3804f658a5e05027afd0cb1cd93c9e79388a09ebb13f43694f5b8d9a05840964f5789fa04b27aac0f901951d5636a87549ea704d48ec4f4f804208727a2c4d7096a24320a3c6d5028d3d0e83687009e7b0d4c3b882fa90971754338865287870f0c4254f3b82763d1a79ccdcf1ffd3cc61f482150bf13c7e7908f2d0e663caa78ec1c103bd3c5e0e080ea9e270bb44864f1182760bf2785c13b1e8a14324b3c01912cd3c2606a80d304ca00bc0ce4eff8dce1d1a77ec11d02893bee0e081e49df30d94719816f0e6d3b9636d86b69db712848a943c98a320f22722c6e31c893b4e38f915e9d5f03dc8de4ead812a45a2755c0f905c139f603490de912f06f444b407d81ee01f24c1c6571305061e02181869bf3195c76d4df5894a43a26b7c2c121a935a62b08df8913b128444e472f893a1cba4b1c05f12c5235e0c588d691a307344684d65839a49026abc2cd209535561b190a499b3158c6fa4793838e336207dc0fb0f25224e0778892912300244484859812e1c2404d8d6920c2359404c8d5723ba355442c8d6f0d8e1afc73e4e738ea639ca3d5c60f0f55276e33089da9d4f1d3c7bb404d809a415a0cfc1cd033d3a6e3a690889d2718043b64e8589760b240754e7d8c0218944ca4e7ba0fa0bf273bc1f3047539ce1b891789cdf082c32f8dbe9abf0afc1204d4f805e007410e4cd38dde334a6a5c1f3047d0d1e1cb83469a3b040405d476d9abe1db2672c1f122692e0e2d08dda9663016c0a2498387b6260a4efc13b17c127361ed83d91511260607d8d4e92c70a0c2fb81f504352556528807f15a52516079849b022524ee2b390ba84531b6c114490d8eb61aaa47bc613234d23860fd894491af040c8df48d18966154c2d648cf8cce0bca466c03b01ea0202464c1cf07051eae36086b90d8e1b343248791857e08f22fac0590169045e04b8117036a43c22f3c3b1092e34cc3c68437a2b60fea045c053086e022a2e7c1e11ee2077a242c105237d111632e85e680ef18048d54019803201da185c56309e2141a03bcf7d00ed08a6861873483d307b48a04019831a00620bfd0370b71055635d86b50a49052e10b85f882870c0c72640e38cfe0e543d540cd8ada16e2031c74f0e55006603b801902ce01b4066806f00c639ec20980e323e9018e03b801902d2018c036801902ce0334906840f01c63a92031c01902ce037c06881df02960e1c036801900ee05a4206807902ce32d40718ea500c63a2c066849700e23a3c0a185c11d4e12140de8e630bea0eac74c82451219052e8fb801881c717248e94063881a2cc200cc0cd00ee1034037806d003200940a58e7b0222038c752840f092e3a7c0aa81bd03d23a640318041008e398c91c8e8a80c708a4185806d0296103403b806f1cf604440718ea5019a125c2078e9f02aa06f40bf879f00e23a3c0318b311d1607b43b183b71d4611dc73180f32432407a114c06d029610340718ea5019a103c1148e9e8617052c03680cd01c63a942078e9f012a233c731845d248907a6036806f1cf601c4747802700320aac07c901f119e11741f64155829601b406680e31d4a103c74f80711d1e01cc0378ea70b82) (ReplayFast.packedGroup 6 0x155a9d3c2cd048147fe8c286ad23fd4e962b890c2a3f703d48fd8084a7471254267421f80be087a9d0c56d12354e7e2598452a73b19bc92a539b8ace222a9a3c5d310e6221c9a385e8a733017c9955397991a197461c50ed838a43b212ac06504a923ae050809d053623aa9cac61b19f94e4e0de87e6a723028416280eaa71f12741db83fa9acb048c6b2538d838605d40f0538b873a0e4c3955389837a055a9c3c101095211c405b802108a5141e28385b2a70b199c82c538386b2141a9c0c0f501094dfe2b490c2a6fb41f40d552c586b60d3a45dc4a503da22ea750c1911c65271e27c85a10a4926f62b8850c92d73a3c3008ea091ff23fc4de89c7003218dc4b549bf86b60c324dec01912d618d44de92c5137e1b7437e88a126f742dc90f5347a49e0814128829ca58b0064317896aa50f0dac33288711ac53abe24b8eae9d570abc755464b8cae192a927c6572589018e3838062a2b315c49274f318cda3cc2746c6571d19061e07881869dff1d3477f51298aea4d1a115c069045517f603391288917019c2fe448989161c9424442338c0243fc8ac82329177180445d8076a50b105401f80828f831f043c18081000a08ba873c09721cd09e6942827784ee09e4943528591161dac407907b250a0e3a09fd069027d3bfe3738743059e3bfa346c6ed0d1a1d129bcc10b230124ee73d893aa6ef04cc8c14dd18d0e37429bac44f0aa94dce2cd8d06a6e3159c278813521171424845893aa6df0b0c866536d86ea0dcc0754e499c924c42172c2a505460b94132536b8afe42929b4c0530ee54d9e04e80a3091d4d9604f80a30ab54d8e7208d0d090d4d860b083309ebb4c047ae535f8da2386a9aec3610fd14d6e5ca8671172d4d6636786c1065d4d5e0e98380a6ab12a4276535386b61fa29a8c68504c94c4e9898bcca69f3ec41238e9ca69b0dac0274f8d8bba3e32959c6f725654d2e97c86aaa6930a8c15282e704c93dde1b08f7705f509ee129827aa68f16446ed4f9184a64a2c326cf910c99023e40e808f0ff54c96128834ca2730d8489c4f8d8cc64c9249ecfc7127a3e32995c0a326554cf6384933ca68b0d841a749c1903a013c4e08806a68715a42dc5341819e036c179533f865a22f41a4533da6023dd299dc2bd04c13dd627c8f748a7714ec2ac53398296115299ac0e926694cde129834ca56f034c95b50eb81ca43aa99ac0d705e5023e48f808f04d62062999c1c902460592998c0d501d213b4355532f83963ff2996c2531e7935ce0178d72a6570efc01a532988b2176c1df85f8a64f4c5c1679186a64b007c0199198a6470bb41525321a1be49fa4e0c91f13814c7e3238258a5034a04027531d8796114a3f4c7e905f54c6e196817d06694c660af90bf1c360b2c11e5317859e1a3a98ac4b708154c4e1ad8b8ca6230d841c55139a2724a7a987d0df06d54c3600c8e9911e54c2e3008aca8deb1bd498086d2a5f70d8497d52ad8076020a76dc6471db5473e2b592ac9d333a6474591cf1f0d4c26558830b15794c1e06a80d307013d7637b8f5ca60b4a5c35b530185ea4c02972c07101c24b92981c3170da54be606a80d70d1d3a6697c8e98a6030bdc01a52ff895a13b297ec2cd04791fde3fb804ea4a301a492852fb86ca2cea235c65908d54be612582451d1d4bde37b84fd05ee1b4a85fc6f7217d4bd60af832aa5e71bdc368832ca5e3388429a4e999f5a473c74c52ef85f20f020b1c1631c39048608f81210da54bb60e28380a5d713ec1e752e98d320a72973cac1044e3212972c06f01be0e0419552e389fe1152226d0351ac6113422145ef8bde0bea970c20f11454b7e06a80d30705192e2e9864aa5bb0b041c144e387b6138a96dc5971d4d47ae10791eaa5b3231c39b44e387b22f6226ac4e309aa03aa3bdc57d0ef547fe8ff85e8a5af137c7f9c6650921177e27d85df1fe54b5632f865716514b4e07c84cea5a31d3c3a352cf8e9e1d12966c74f22f1221644292c48c071b7c30152cb8cbe195c58450918e9e4242964cf6b0a154abe95787e4a35f028c8d75213841e484a934c20d24d1401e3579006a58f19943aa52c58ba61932961c20d23794b061ec830aa57f083c8de514f907e174c8a74e499c920bf295ed0b70f514aee1138606a08b08245484afd8206024257dcafb15f9260e8228982a57304dc90c52b781ce13b295ac4b306d54ace27d86d2a56310fc1e88486a55f420c2a252ad898e05fa955c4b308a9382e19b8e0aa5531514283c57d0e8d11ae278844107aa131c283846b106a211a953d06f0df54a9695286610cb22c22952cc170cb62bda45ec15f11790fb600f803307d9452e36b914aa25713c48954b618dbe1b745b052a18dbe0c3294fc2d707114a6e63584f118a1235600c88d4a53315a428652978db61b7c36e8b86a52b12cc25a91c4a05f026c817529386b21d1a948c2bd04bd018e36b866300c54a3e1df8454a137426c17e528da51a196432d8afea51b2ca43308c38a517082417d528991164a1e407838ea4f749ec0d8528584e60c02941c3bf08b147163a691c4a4fb3c9c3804a0b91de282a93dc7b70e1949de2b681aa9133197c44c4a5f841e083452f5275a4ea15942b08c28a4eb31ac2b58c228bc31bd42f086d2a4e7083c1068a66a4e315b42b38c6aa4db01fc0b642378d9a1b0c11b526b898e)))) (q (q (ReplayFast.packedGroup 6 0xc146d1414f8d7a1aec1e9812d0462054c17686d502b20d2436b8d4f1afa1a9c70480f7021e00c400e802f05ce053a1e9c1c305da056417781de8463054c17686d502b20d2469482ef02d2341469a415d8386463a0acc15d0d7a1aec0ac81c1025905760ae810f0dae353c0a982e7004600a46ea873b2886124c0b38031003a08c46c78d0b1a4e00ec1e9840d01061df43c3879d107a0e342678d9308ba12cc1f98d8b08be36121e9c4930dae1ad435d83f11b0a10549428787107a133c22f8d8b096612c429242318d7a1aec09682ed021e1b5c0a982e7004600a46ea873b2886059c018801d005e1d7c0a7c3d307e2124c36b86d505a61a6431c8763029e1df49e49227250a104c6d5861b1c51053e36a86d70c7217ec249879d105608c43dc84090bf61ae435a923b0606053c06381bd037619fc86288f90826493247cc6d70daa30041068a968f7317ec7188dbd1aa6186c71f4231a2061e741238d3d046246b47c483031c4a39346ec47638bf6353469d9407250a186c3be8d2b2206091c8d643d382a600f4249810f0062007401786d705ce0b4c133840d084e020c3be877f0f0e1e74881883d099e11741f986990c5e08f41e98d4d1a7e34ac300940687a70f4c6d5838d08be36e42598db087a71ee401e8065048e07b41088e571c520f6c1e988f90ec5395e1c680771c62395c22f84b31c951d7e0a9803d021e0b9c01180291baa1ceca218167006200740178d47288e1df43ce90e1084e38dc1c68e4f096618bc721823d01360edc3af8db4a1c3124c03286d70daa0fc471686990c72394c2fd8d531c6e12c425b861b1c86393c6da81bd05724382a23c1530062007436b86d52792489c2068db507e218e430d8e2d082238daa21c0f720270634704473b804600a435a86bb08c21cec0ae85249a531b541a48d1282b704ec4fc4153803a0bbc69481530d4e33220a9c01d00621b5c0a9843307e1054ea2382ed05de0b9c65e801d288651140ad802f0d6a1af434c8cd10936054c317823d2025054e00e9443288a056c64f830302ce043c36b86d50c7217eca248cc107620ff4411904f02a551260ad802300521ad435e861b066a10246b7544785da0bbc00e9443288a056c01886d70d6a1af436a840d07e218e465e840f1982186c80954458daa0d0465a5443a20250eaa20d137099d50fe36b872305463b4c920543da23a446c151543b8daa0d2465a4ed38066008476954398b9214d2593c059164d50de39086d707d6017c24683bf07e150d625f849119e238a4858889308ca38aaa19c16703bd409e15a9026a863407c245885180260fea2a1c4f110a2150aa17c6e125b150b6094819ca85708f419a542996ce0d6c5d64a8394aa2a0a9e2c10500a7014c046454b88e6152c9e2421f87e200cc10f4d5582764f9a4bdc5710ae615b44bd88bf1321231e4638d548a7715dc2ac40d98e12037406c80a3013e14ea76bc09d01421c6438e82a29d2b09bc1358f049d130dc46764e618ada2b8272fc1691e4124de24e89369cbb15b494449bb8f1a456c9c7498b9cbe262c72e82691cc1262e135826f1d1124ae4dd898b1dae24aa743d191069d397e72f8e8704e63a52a13c4f90ab93c9e1068f2721515096019803105f1508e3338754a84319642b9888aa587195c96150c1806213fc6b690c10aa9507e2b68ba2a83b1c2c9f047c98e0e1f225d7c56d0ace2ebaa0dc2a301fe02daa0cc5a116e14b661b092d92621505e2b6888aa82b471c44954138276283aa08c7230e3e028404e82a104f9501ea038d3f1a7603dc6a9540f8056028400d809d1da609f2a06c65d23fd502e07b80f51bdd50260888152a80f351c3538d30a80b07b417d52639b1e1a9c6bc423183da091c1184cbb88ee35aa58cc05f19760fc252fca5f24c62c62919d2330dae501452d52338dae48caa02c20d1609500e09d8a388cef19dc9c754018ce22932711c65f1c454ffe05882a4a7fb11dc1f953fb88fe35aa9fcc1bb0fcd4fde2e89150a7eb03dc94253f383ea4e62921c65724854fc62d48d06a7df04ec6284b278dae2c9a9f6c13b18b93aae07c8eaaa7d7094c1a953e9841a228a95dc6e525754a760e0929c90f31b94113928b0c0e21e43f253e78ae2425a4a3c66f128d388e10791fe9bd3388c6f453e58da6189432482cb064208ea9f1c19723294f8610691fea7bf040c0f04f5d9eba00d29b7c4bb26dd4f7637785ab0e8d1de61b286df211e1de4854531d89f24c729edc7150e220a744e053d9a77e092c16d53d783aa0dc48bc81d91ba14f568e28ccf1d3548c62bf9230a7a71c9439482a0a7a34a041df804e9a230d941a64bc789c2344259bcbc706ca2cda749c4a51d254f3e0778084a00f0b2413249bf8dca089c4df47358afe400484190070e69261e3a9936d0e8d231e4638986a79b15c444553cb841a082456d49738c8e25ca9dfc03d277d4f2601e80828f8309243e053c7848208f418f864884bf080c12f53c5896645fa9e1c1fb08b50b6e91182daa783183c36953bf849602029ded1550fb14eee15b886aa77300e404153b789524a3a860c1cd03393aae15790c11d554bbe019803125dd431e04c82a904d2431a40dc81b0f1d4ed60fd82c504754ece08181e6a763003c00a88b6a75f1eac88d85f8a75b0efc95553ab80ce01a418847758cce1dd29d4c5750b2a) (q (ReplayFast.packedGroup 6 0x6dc0da8ebf1d620b2c19380eb119207640b243838366335c66a83af07624aac2218ec10aee11d42a98eb3036e06d475f8eb105964e2c1938382996f2e1c75e4c9d82fa3af25c3c7bd02ea048c75981b9036e3b2475f8397068e4b7c2cb81e2966f18041d884a508052816707834e8c171844305441d883a23da183c74f01d637441838d0693372cdc1ad8b8690af2e041ad8bc290730d841b28b34902f146428886d28f974bec989478f8f1e09bc1348ed08f1f3b341358f4a8f1304ec5d54763827628ea3afc13302762812260c74f27b9115e8328f3487a70f4c79f84671d8d0f4e234845f1d890eee1dd8f8b055a3e3a1ddc2a905663e62118c0f7193a1cea0c0c13b1335030e17680c311ae50ec0c680c311ae32d20aec6d70775053e0be8cb4825b189431c40c385da1b5473a814f018604b417782ed0ebe06046948d051a6a078c35381691c1203dc0ae418182ee04b40a7875f050e371406182ef05da1a9c6898d3502ce3824a21815d03ca3bec0e28d5b069637ea0aec5af0b82383424c81810efa20dc797815c830338340de879d0fcd057636b93c9250a10341f58dfe829f0bb40a78ceb031a205a0a7c14f01ee0574061803d0302020c3bf878b04ce4494699845d07a60bb4177818d0461105e1df883887a71b5c3b18dfe84631b541a481411a52069c78e8d5a83030bbc17686d502ce0d24a1981411a5205a40e18d34829f1b5417681810692053a0c0c6a72025057636a82ed0d4e057473a8e0882bb1b5436b840d0c721a64061812d05da03dc20a841302ba060411881670692115c70089291a52146c0b48d3484631b5436b8639244e08c430d8e751c0108c636a8e751b4506062098415081a1b5c133877d0efe215c3c5889308ba131c260846507d638ac71484b1203a01cc28a81810a6e38bc0d9858882bb17ec40b8d0319e6059c30d8ce1048e489c20b91ac81871b5c36a866707a61e2406184bf02ba103420a86991a7a18e20aec0c301ee0f4c3c482831da61b5c8a382e705da057440b816704621e3c67892850f0e20f426784930932125c67f8cb721991e3e1e9878905063b4c061815d05da205c118816701ee1b5c02f821d03e6338434c8d0309362d4c2678cf3107618048ad9189236e2252118c6d708ba08c42c3c05f07e508c622e816701ee33c422f928519ee1df434c90f51a0642c424d8ccb19e5057606184bf07a61e241418ed30dae451c09687210d760bbc17382ed0cce099c118849102ba119423488391c55115e36a87ca82bb03dc36a91251126059c3c7834920d60572118c0f70dae1b5402f83f308ba449444981670f1e0d24494815d9a5220f40b484cf1a6a124c22b40c387a61e241418ed3025a1b5c176866704ce0574061943f00be10341f9845d09be33ec077912481871b5c3c4914707a60b9c1188587018633ec34e8d03094e129467f8cb70e61030e118858701860bb4096878902ba0f4c1418ed304ce449422e8cdd1a7e1a743c98d4d1c96129c7234d4d8942119c7184d3f9c5a119c72142318f120a0c1e987210dae1b54333840d0c721a9c34c85fb1a7a33ec6e984911ca6104415a82311c6d161e1e98d3f05da04b43c4815d04ce03bc2c3912482bb1b540b3834920d634a4704816902ba34d22c3c3d30b0e34fe3538cfa902f1b541a48cea8b0f11741e9878905063b4c09686d505da099c66e8d3f08ce38b46e5869d1c62161c0b387cb869237fa2c3c647056a00e404a806501061df43e58817105621ac3c98259204e38bc00a8587113934fe3538e4299bb1c8435d883988aa4aac22c80e7033a155a3c4cd4d07a6337401c878901de0bb4593816701061e1c41e8267224a117436b82ef08ca11a46c58d85077e20e41f98d8700ba125c68584d3034e16bc77d8d50964f1b547e44839883a1e241e98cdd01de1b5c13383eb0d3211746cb8893093651023c4c3d319ba03bc04a86670e460a8c03287210dae1b5417782d304ce103431c86a70d32498c6cb84150826126c6c28d87196e0fac30d845d091a35c444984b105721e2488381b310d50f4e1488dbd07a620e42068415164e361241cc3d31b7a34fc1488287107202cc02c8d850d3235d46cb90b10936362c6c9c3b31b2520e61e980731b7a12fc69f8291050e35d404c80650e421b5c17782e70cce02dc22e869916a6365c243849b056a12c406581b31aed0f4e34c8dbd0522361c20984971a7e0a1c6ba82ef1b2e0f4c3dc8d8b0c8e0edc6b5845d1072133a3dcc0590dae1ee21e9c291050e35d46cb82b51b7a361c20984971a7e026404e82ef05ce0bb46c2803f0762364c6c583d300e2037c6b886012866354a1e9c3d3096643326c9c45f0e76191c41cc83922ea111a1e9c6b50e2e1d0c6c983d321da36021e9c0650daa06fc435877d07a536f61488d4d85a6498a69fc29105a603dc9314d3d881a1c841338283286e38b42488dcb1c62104c15a8e29286a186c85887891b5638ac3e581f1263d23e602e81448f730efc9fe476388660faa3afc05502891cee22f93a2846342c41188e4287a7020c0b38fc884630ecc2338eda83031b5c39182ef0cce3754883809d229104b60968159830205020a9c1670281053e3538e08825b008c014802f0d6a1af436a86bb05de0b9c1768159069234a411883d3025a34d40a780eb03960cbc6fd823b2826) (ReplayFast.packedGroup 6 0xf760dc853f262e1cb42c742e3a7823afc9068eb700d2048c759809708b600a406b849307fa0f7420f8ec319c63b2c3e184bb096a0b8c7634ce39a0a338a20fc3dd241a3adc1fe93811d72124c06b93c11d7e01a40918eb3012e116c25b84b109723b247628ecb037214fc3cd8449113a107c72d824919c73af46718eba87bb4e0475c81231d66049c1ee8ec3096e12c425c8ec90aba3b1488c8eca87bb4a14763920d1d6e0ff49c08eb9092601a40918eb3012e116c1ee8ecb097612d4171cec91d8a06e46a682e287bb07c424981231d66116c00e80770c021f1469e91f903720f7476483b7286b12cc762528587fa4e0475c849301ae4f0475f920d1d6e048c759845b005212ac3e184ad1d863b2c7648601037234f21fed3c91d8e235c9428e5a87bb124c06b83fd112a10341ee8e5aa86749fc22a85770aad148e2918ec9093e4c7c762452399ae33542908ec3092e3b1c291849d1d89148e2728fa10a461b4aa09d05101d5501e0118029056e03b49e480eb095e3b1a9fec2651d714f060918eb3005e0994870520d959a4832311c61f0c461b4a9d1ccd519ae1bcc9e0520d805e08ea22dd3a3054e00bc11d93a308b63b2c15d920c88b74e8c153802f08b54e8e75b82b11d720a9c9c0c02f04c94c7e25a90e4970f06fc5c3831b1d7d17863238eb8846f0bd411b85e088c3126c25284a11d8e3b0c76280a308c1460624d82bb22c133a675f81bb19d23ac27e4c24927013e66161918090a305dc8c747d18fa206fc0de8ebf1d6236f415b81771a411f4620993c9094a01ac15a80990b0a21ac3cd904f0efa47e47e487d10c023adc88d8d5f1d6a0c0c01e80851f323ac442893888fa3026415a84a500d64f243e84fc980d64f243cd91f91f914576207915ca627447411e8eb903d646de15a931e8917122c1fd50ed84ae339215bd23b056e4c4c76391b71d86039c20a8ec119fa184c8768eca856f4c4c76382b709323b248db91258a2a3b0a15bd3131d8e4f249d191251d6e06cc46b81c1038a396c7598ebf012e0adc951824921da38fc75d53c981ee48ea9d1c5fb236e3b0c9898ec7224a3adc03481b301ce4e8c9e4840b1c820ef4762809b20ca032a9d1d1251d6e0adc9d153d999fa3b029e4d1b7276f109c76151b7a76e46da9e1c40f19954ede9898ec7092e449475b88d70382071472d8eb31d7e03dc44d5313a62648ea9d1c1c51d7d4c4e87692df8d2e3b2a942c0f51da5498e28d8eb0a49b080c132524b81ea48ee46b8e5aa44f03d49df512591ae4492906cd3f1d7d473630d823ca24b449476590ed1cb5449689281fb1d7207040e28eb306963afa8dbc1c31d614496072845aa1db3cfc0e181c1038a3ac47598ebf21da3adc892889aa293146c76150ed80ce43b4892c0f501ee3b4475d50ed838a3afc15d81c71d921ccc25381c11d66025c0d9879b101619fc2fd911d21c30d2c75c505b801e3ae420185fb223940a69da80991d714076181823aa02703dc12a501182123aea7e4c5fb23993e6615f911b0482394c75a4f8f8d2e3b1a460cecb093603e42fd82a70a363ac403381bb046a3adc1628eb9221a217c33f87331e6908d60dd8067060a002c8b0912d2362004411a400b80160034460467981f20a9c16582c71d6e3ae42188d051d6a3e2482d86789f1702640f881e923663ad412481a51cb522e615382bf05823adc75f81f1060a08d486d88b89e973b2c79fc4a5094e3b0c79ac5151d913cbe75883271d7d3c76154826905b907f60fe81ff19ae335440b4edb82ca3ac2595c2a904d22cac9ec417b837a06e47588eb302f6374e6e98e5a9da71a9c75d4ed18d4e3b1a766c4130b7e3b1a72bc19d1d650ace04c82b322c1394e1238ebd063a3ada1e0c3c12021391e0dd8ebd063a3ac271fc6991d9538ae15382a905560abc75c8eb727863b2a67fccff0ee5389612281ed055603e425d84b51d923b1404d849700d635349c7882522b6095c8b0822d037a06e41818eb102f63aca6e9cd4d1d7603e4125803d010a1df487a8dd31d6e33ac7124dd39a9a3aec07c824b007a02143c287e30efa43d46e985fb1bb2389676584b5271e3b126eccebb049603e4157911d05ba09a475c4dd3a4223b1425a899b1d95372e08190511cb63534125803d1aa136f61ca8ebc9b2f07146904d65803a39426a8c0f701093536209840f1cb62394760467984d219e2446c4311d6e07cc07c888d22b6217c252806b133617ec88e91091d720b2c8868ebf03763ac411f8acd863a3af24cdc413094a1002361d20d01190f2e15a902882f30af417986d10506477475b8eb50d9a1b0c13283cb01ce12d425884b31d963b0c3128ec91a0e18041c08ebf0e66266c56692f3066a091c0bc8e5a87970f2c27c927e9a7f0c6475e441f876e0ecc7618ec1083e014a69ec099249534a67268eb29a0b09141248eb51cb6340e21889051d8d10c66758e5b08623af267fc18f1d7933ae07c82b9049233862098e9299bb11b49db48c988da3b0212ec2ab00d222dc8b981eb03e2099c12e8eb890573ac42908ec88c830004006864088eb11d475f81b703763acc6b28eb088eb06cc66b8cd50e824e2c1c04383892e0e0c446882b22b620dc1fe92d3075e117495543838966028c03881b3055e03e424b867f0e5a0e0c1fe915b10764b4c269845d0b5e4aac46880311d66))) (q (ReplayFast.packedGroup 6 0x492c75d82bf05c70b8c2fd823c84873afc199825d1d86043c0918eb101c64e243d391f9226202fc75b81bd00ee3acc094806708b600bc89682b3001e3ae420182c50bf6386c121433384ba3b0c08781231d62038c9c487a723f244c405f8eb7037a019c22d8333225a0acc82d433380ee3acc0958cd719aa492c75d82bf278e17ec17140e3817e3adc181812304ba15f403b8eb3025600bc1fc823e817f0d1c75d825d1d8612bc76586010b1e048c75881bd08b60adc19980bf001608d418180e28b1f048c758810f057a0b0475c8ebf060a436c9c44333868e3aec3058332895f0d1c75d81231d6206f422d810f056e0b0ca0383fd203e44b40b383051d7e0e6469043fd805e02649fe434782463ac40de845b021e007492583fd1cb612bc7658347197e407a1a3c02f068d12be92581231d6206f412e8ec308b610ae3008d05024d0ff692581231d6206f412e8ec308b600bc12481270c023b2c19983478132401c75c433382463ac422d81bd1d7a043c80f912d02ce0c0c1828b751d7d049e6bf93b1080501de09380771d96008c01482b70586501c68080771d96048c75881b5012e0974761806708b6124c25a84af0f363b1476391f90665049e03b8ecb02463ac40da809704ba3b0c033845b1d76492c1fe879b23f2049c25a84af1d8a3b1c199c3b71a9a0fea093cebb2496048c75881b508b6025c03383fd0f3621840938eb7068e0c1475f8303066601dc76582b7194e3b241c281231d6206d4018872d0b1e14dc29f842a87fb048c75881271d6e0d1c1828ebf06060ccc03b8ecb04ba3b0c15b84a3194e3b221a3c33304ba3b0c0118029056e0ff475d924b068d0ff6249849728250cce6718077824e3adc0918eb1036a025c12e8ec308b61804252807706663aec92587c307fa396c1828d571d7d0cce03b825d1d86049c75b860102463ac415e88b91d7101de12e8ec3024e3adc30081231d620adc199807724960b8c75d830501c73afc6948ebc80ef097476184a5024e3adc30081231d6206d404b806708b6478c3cd825723f2038c75d8d0500ed038e0918eb1024e3adc1fe8ebd060a3afc12e8ec3094a06d422d809700ce478c42f83330c020adc07143fd84ba1f04761433384ba3b0c25281271d6e18040918eb1036a025c22d810f060644b4171c25d1d86048c758810f004600a415b80ed279203ac76384ad09523b2444b8ec4824f00bc199812724961e4475d412783220ccc093802f05c60d1a093c25d1d86048c01784a51d960b340938242866700bc19982cb1a7e08ea199c3fd1d7e1854199825d1d863b2c3e0c4a5068f048c7588097036a043c22d912c86670c0c9da90e084bb333c72d83470bf60ccc18181231d62116c01880230052335c66a8cff1d6e0c1475f8ebd04ba03040de81b5029a3b2475984b7072e04a40958e4d1ade3ae475d81f1049208bc881877d10b6021a12ec1231d620ccc67f8eb71d7a0c1475f8ccf1cb61f041a385fb0606116c15b8d5704ba3aec694c39506f5097622d924b0f820d1c2fd8ccf1cb6092469e8eb902463ac419983051d7e0c0c12e8e79012e0e1c6944e79a4960974170800d24421f826abc2c1058e3aec75c924b049234f267fc61b068d333e1a38407003a33fa3e0c3330606048c758802f056e3cfc75e8ecb1aae3adc1828ebf059e0e5c1bd46219d7e408c75c44fd82463ac40118029056e333c0868ebf24de0c1475b434780620d1c213840a868f0ccc18181231d62116c087802f01d2035c24984b7096212ac1218ec91d8a3b1c75b81bd01364f241828ebf1d7a407c0b383468667048c758845b021e0ccc24984b7096212ac7648ec51d8e06f404d93c922590cce00e842723963b1c1998fcb1cb50cce1998ebb23963b1c018842709fa102c0918eb1021e0adc28a8ec9037a055c827862102ce414473c4621a49617ec0918eb108b6335c66a87c11d6e188c31081291d963acc25390e68667472c763802300520adc199810d1f323d2a8e5cf35279200c4213840b0bf613f40918eb108b6043c66b8cd5037a1264896809700163acc75b81290c453d5e7ab8084a23309247e48f57800a08b2199c1231d62019c22d810f00623d5c15f82c1057a3adc75f8eb903760264199916127923b1c211840b0bf644bc86dd0db19c93d5e0118029056e3402681c45b021e00bc89682e3860608fa093c2f71ead048e0918eb305c6049c671cecb059e0b248708ebe8c174f24768412782463acc17181271d760b0475f82bd21c110ae93f8ec4824f10ac75b8ebd024a049c017831d274608fa215c2e301aa007430582491a0a396c2158ec28c17492c28b8ec9094e182c91d47c3a49618040f48d031d69182e305806902463acc04b845b22c2456c8f182570f863b0c3008077a39601da3e1c60b02463acc04b845b05c603a409381250062335c66a87c310b7103445747c3a54609542fd803f27b1182e091841f9d6606e41eec5171d910b8e8a483dd1d96107c0148023056e0b8c075920d1d6e116c07688d720a2148e6a68e931cb5107e1718127024a00c466b8cd5083e3b0c21388ae883f4f0475f920d1d6e0f746718eca87bb00c40918125024e0b8c0148023056e03ac66b8cd5241a3adc305852301da4f0475f80691d66025c22d841f0e823b240dc858510b60f74a198ec4883f0adc1c2831b1d79) (q (ReplayFast.packedGroup 6 0xa14762921122b620ec0718eb9014249bc75b8699099e3b2c83282b908c2258c1238eb481c73b0c08b88d71cb63b1c1428ec52422209412b82bd01c63adc1588ce5056601f40cdc303196e3ac2071cec3022e235c72d8ec7050a3b14908881f22ea01dc15b80e324de3b2c04f82b50e5e3acc0cd807c857b0a147628ec311ae396c763841300ee0adc15e8eb7057e3de4071926f0c5e25cc76542bd822e235c72d9211103e45b40f882b100fa1a6475e8ecb19d246dc16092068567125c46b8e5b2792019475e83951d7e33a418282b323623392142c077056e028c9378eb71d8e3b0c46b8e5b0d323b2c15c8461048e3ad414282ed194641e2142c8d71cb61a647658ec7057211841238eb50d421a9466b8cd502f23ae43e88ec9050a1cac1478219213a17dc24892aa850b235c72d82b908c2091c75a81791d721f4476484972792045c15b854b1d82354c0b385bb03cd05e615e91e080ef3b0c08b88d71cb6335c66a8493050a1c94394839f08b61a643538ecb1d8e10c475b87ab287a112c30c862f0c4e11d476284b31d921f4475c817900ee1b4a23ac8d71cb6104c9e4921122b620ec39d84cf1d8211741f5443184ce124c46b8e5b057211841238eb505063ae43e881f10861118646b8e5b2792338222dc2ed073d112e9da884f05450e7e99a83a51d790a167618cd719aa0a1499a86a1073d0a163508267022e124c46b8e5b19ae335434c86a71d963b1c352872b050a0a3c75c8eb503de1f44218c3cb1d92191ca1a439f873e3af21fec4131aa1045e76883fd0d323b2c08b8eb70c023b0c2fd84271c823b14250809b00e60ae446b8e5b00ca0adc66b8cd5279210c415e9107119e0bcc25b8283050a1a947648eb50e56091c01e844b222e059c690444b837a3ac42e2919a88634f241fe86991d96045c75b86011d8617ec2138e411d8a128404d82b911ae396c75c81f1083a3b041de8cfd262a4cd47648267236e1f4c8a69262883b128420a8d9287fb045c75b85fb0d321a9c17482ed1d963b1c15c86011d86109c9e482b708c2235c72d80650332390425b8ec51d92026c6de8ebf0e6606fc3cd880b204e4cec75c43f98cee0212108c24703da00f46a882110f761e120ccc07301d600b420541179da217ec88e8eb9056e1a6476582b501320afc7bc83471d86235c72d911b1d6a00f411e81eb0926019401193c908261f4476484b31d8a0edc3238117266a099c98987cf0faa45b40ce8767089247c475981990e5d045e46b8e5b22363ad401e82bf047a07ac6af806519ae335417683f91ca63ac475e8117278e067c75943f9952a299431a910a868f0afc044433382ce0592171c649047907ee24b840f1769055e7618eb702ae3ad40fd8ecb19d648ea0abc2ab00d64f2424984311d9612d425d8ec51d92026c1db8d4d21e6008c15b81bd1d62235c72d938f104a47e412b8787010e3d5c0b3815683f70b4c7128dd282f70b4c76584b51d8a12ec7648d4d076e026c03593c9092607cc0fd8eb51d720aa4879817b04bb06f40df8f2e83fb4f2416582c5059a3afc75c8ecb037602648c0415786060592091c17d02ca144c28e9302821f437475940e3859a18547bc40bf877a1072044c61b03fa08f203bc3151d79008e018825d1d8601dc75980230926128c24e8ec91d8a154c93f4023804600a415b80bf1d92043c0448ecb097603ac8288157021e022476583fd017e3b2407182e31d6e097476181231d62019c22d80230052235c9b78d4d1cb63aec6578333104a47e412b878722320534043433384ba3b0c6a680891d9602fc764815711ae396c0918eb108b6019c08780e307fa32bc34884bb00ee3acc018938f07f63b141d8855308a63b04239847482af022476582e31d6e02fc76480230052235c9b78e5b04923aea044c333021e02fc764802300ee3acc0ab8ebb01123b1c0918eb105c63adc071845b04ba3b0c30082351d7e00a446b90cd0732353472d84b3266a37d41238ec5104a3ad442f82830bc219ea199c10f017e3b2401180771d66055c75d80891d8e097476182e31d6e038c22d88d70a45055e12e8ec305c63adc05f8ec9021e008c01488d70e62396c6758ec6821f0b8c75b825d1d86048c758845b0666043c1a38ecb0c0208d475f82c1058e3aec75c8d050cf23e2476387c523f243fc59b8ec5202e3b02087c0e905c63adc05f8ec904ba3b0c0918eb1021e03049e4924b1d8e3aec27e82c3057a055c7658eb90f4a1804876434785c63adc0918eb108b6043c16782c91d7e3ae40dd83050f410cce1718eb7017e3b2403b8eb302463ac422d810f0aa63b1404d8333068e3b2c1678ebf037636521a3c33300ee3acc05f8ec90aa63b1429b82e31d6e097476181231d62116c300823508963afc32382c71d710cce07480bf1d92048c758810f01824f249258ec71d7613f416182bd02ae3b2c75c879f22ea0cca171c2e300ee3acc095812927450cce03b8eb304ba3b0c29b85530e5e3b12171c2e3057e3aec92581231d620b2c75f81bb058a3ae404c8d0285c701dc759812b006200740118029005e335c66a823b047a183c37a42438b5e1332071c02300520adc07693c901d612b476340bf805e02fc75b80e30596407405f8eb701c60b2c0918eb1037a116c0878243225a02648ee8eb8848700bc17140e3817e3adc01780e30486) (ReplayFast.packedGroup 6 0xaac46b8e5b0492492c15b80891a7a08cc310408980ee01f475b82ab249600dc762809b11ae396c03281571d9635ec3ee81171d86092415b85fb08323b0401f8089222d08ce0ab807700fa3adc15588d71cb60924925806500460adc45b88b5000a0c0c182911706663ac2118cebf037606fc415417b822e0b0a01bc1171d8605ec08b8ec30bf6101c03e82b7022e3b0c039911300ee0b4c765823105a23afc1e280a30956055c75b82ab2496008c66b8cd520a608d4758851f0a42080c3a58035006e08c475f81171d86055c03b924b00fa3adc15582351d6214847648733037e147c1e284ab11ae396c124806519ae335445782331222445a119c023056e059c0b283171d7908c608b8ec30956055c039807700fa3adc92582b720463ae42118e410bf63e2c0fec51b03cf145475881bd1d9105ee2118e4082af045c7618073056e3cfc76581571d92126424f8ec71d8a108488986851c81055e892811782f6008c15b81e70606045c1184123993a059208bc15703ce045c75f88d71cb601dc03e8eb704920aac0918ec70336492c3b682b7037a3b2475e8ecd031a47420a6c30300460adc0b3814d1db5079e0918ec711ae396c03b924b00fa3adc155824903361a5c765876d08223b0411982b48337180496f417b893a128c7628ec902463b1c25688d71cb605ec20684111d9a2324276417b82463b1c03b807d1d6e0aac46b8e5b0492492c74992de82af01dc03e8eb70556492c0ab8ecb094a10aa0abcf8f02470fdc03b807d1d6e0aac46b8e5b0492492c15b8ceb02ae104c24b8ecb02463ae405082c901d601bc758817b119605e20bdc1bb03363afa091c07d1d6e235c72d8077049233ac76583f702ae048c75f82cf02f6066c7588cf9013e107a0cdc2cf056e06d4759809f051603aa0bdc07d1d6e026424b88d71cb6104c03b82ab0492492c0bcc065195d048e03e8eb703e2026424b88d71cb6104c03b82ab0492492c0328caf092e235c72d841300ee01f475b82ab0492045c11687c522061df47e480071a31045e0dd819a80fb01dc92588d71cb6019403e82a7059a0b141658ecb1d723afc04c82851d8e126c0918ec308260af475a81f3111a045c2fd867f0cf61ccc3238ec91d8a406c1c1915d1d81045e03b807d059a0a141698117056e3af4382818d0c72198c48686ab0b96079a091c117050a3b1c03e82c51d720b3476580e900ee492c46b8e5b272a186c7608e41083a3b1208bc07d059a3b2c03b82851d8e0b1475c809905963afc15380db2496235c72d840d057a3ad409193b7081a126c92588d71cb605e42fd8d4b022e07cc03888d71cb6008c01b803f006a3b041f0821c82f305e40bd412380ee109c76182b31d82235c72d80771d7a492c03e82cd1d960b1475c840d057a3ad41428ec7093601941d881231a960c74758843703f9048e46b8e5b00ca008c15b8cd719aa17ec30788950246456c0fe8eb0850b10e414242c388463b0a15ec03d049602143c287e31e390ad666e8ec48567235c72d824b1d6a07cc80d42859d7a1c1412ec5c92075045e723825480fb01c403b924b11ae396c03282b700fa3b1c8898ec5013609747618117093a0edc12586971d6a3af47659109222a39dc18e82af0bf63afc75881bb0edd097603e8ec700e20adc25580eb005a186c2118d0c822f01f47638071056e045c76484ad272203ac75c86970509045e03e8ec700ee008c15b86971d96045c12e81bd046344cc7584117855e0edc24e809b2496235c72d806522c2456c20182af2496235c72d80651af61f743be82b70bf6442475a93bf0113059c15791bb231d01f603b88d71cb60adc66b8cd501123b0c24b81170bf6185430c860f1d960abc0bc817b04963ad475e888d222a39dc18e867f1d7e0c5475887330da606ec764807d1d8a12cc2a791ae82f7492c46b8e5b07fa00dc003803f007a22547608eb5104a17dc0f987e314da086a0bcc8d71cb61df487a899a822f0224761807705a6235c72d82b722123ad401e824b07fa1e143f18dd9047a05ec7bc40779d7601dc08b83471d6d045e7698ec71d7601dc03982b70566045c24d84951d963b1416180a301d5045e75d8e3f1d76045c0bc8eb905623b4c76393c911ae396c03282b5013245848d88ce506060acc75e807700e6008c15b82311d8a028c07582c11d7e0c148908eb084633aec08b81791d720ac47698ec72792235c72d806504620ad615981791d7207c475e8ebb00ee01cc08b82b7019233a4160839501d61a6417980a31d96099c762864707950ace0bc8eb90562235c72d8ebd1da63b1c9e48ebb00ee045c0328493096e12c425c8ec91d8a3b2c1188b87037a3ac2118c64701321fd20bcc8d71cb608c475e82471d6a3aec1d2817884633b4c76393c91d7601dc0398117056e3af415991070462124c25b84b109723ad47648ec51d9607b404d91ad0572095c15e88b685673af47698ec727923aec03b8073022e235c72d8065056e3ae404c82b11f1246c412b82b5056603ac24984b723c63b2415ecb87229a3ac2159ceb90146241c1598ec4856b3ae404c93c911ae396c03282c305823b2c75f8ce923010ace30982859d96191c48542319da63b1c75d807700e6235c72d82b7220e258c2588ec11d8a038e01f8415046101de35380771d86045c46b8e5b056e3b1c9e48413092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7463b8c7b0c4e1b6c63886db25862af20abc68102ad066e336829b054a1ca47c0848c82f7124424683bf24fd055e36e8c690dba1b7c5b5859713a22ecc676814d86b23ea20a1c4270c363902091c7190e4e0eb208bc4dd2055043e7b08f2902d23a92062c1c127bd02260e68ffc80fb0bb41d64077812a0aa41359172806f15c409d9218804719ac2fc401584a63442008c5710ada3142006c6cf0d820cb2005c499037e21aa003c2cf21a5001623b928280070ecc8204001800200dc0848e2b1d75000601b800100063b0c82884991e69000e01b849720a1000600880011d6e000c69f803711ae396c4148eb504964042001c0011d6e004400181671d7a0c645ba40038006001c75881b51d66004401190dc800700440008eb7000a001c758803701da235c72d8065222e000c01e85fd1d6a0c0c091400580460012000c0111d7a0e5c0004005812e043a000c8d71cb60adc0008eb503da00dc07680d500220054002877d220608b4181800b00ee3aec5958eb9045e001c758807d1c9a08ac0da8eb28017000475a81ed002a00143be9103045a3af4008803701da235c72d8065029a21ac1cb800c800b000475a81ed11ae396c01e80150022001c758803701da035c66b8cd5010a103475e9051021202241fe8ebb1d823b0c0fe83bd19fa14442fd88af236639640054001802a00dc06888d71cb6008c82880c50efa022476080010f8a095c8fc80050132026c75c93f31d89001646b8e5b006e001c758905101da453476485151d86104c65583fc8003005401b88d71cb6000482880c50efa0224760805f000a004475e839702ce0cfa002c8d71cb60224760803701a2033c01181eb000a00d41fe83bd1d85031600888d71cb6001c7588ebd072e005401b80ed00ca008c881800d10d606d4087400d8132025c0068eb91d66050c1164001802a00dc07680771d76055c1c38781002a00dc07688d71cb6020408b80010189055e03b8ebb002a00440038eb1006e035446b8e5b056e01f406281bd1d9241440fe8ec319d63b2c3a08380822f00dc0038eb120a206f476480ed11ae396c0438d4d2249031603b8ebb000e3ac446b92511cb501f60038eb1006e03b446b8e5b0132025c0628eb91d66050c84a4015806e235c72d82492021004601b9011002a235c72d8011049609240ab8eb503e63ada008c03701da235c72d8065000e3ac475f81bb00fa45848d89131022e3adc182817b002244ba091c1f3006e035411d4117802a001c7588ebf0376235c72d8065006e03b403e886b0efa048c76080d51cee045c75a407d802a3afc0038eb1006e035406880230132026c0068eb91d8a01f475a81f527323b040ab81230efa440c0bd8e771d6d05ee182822c82af00dc06a88d71cb6092411d8eb6824700dc46b8e5b0112414203ec015000e3ac475f88d71cb6092c03e8eb7060a23b203ed029002b3afc00a807d1d6d045e01b80d7022d01f603e80971d66008c15b819c80fb001c75881bb006e03b406a88d71cb6019443591610efa456c091807700fa3aec760808904963ad48cf91091d8617ec0fd4123a0a200da03ec0071d6206ec46b8e5b00ca00dc076886b0efa035c06880cf0046335c66a80771d763af418a831f00fa3ad408bcdcb272a3b0a03ec1f3078101de0848036802b00dc0038eb11d7e03b401182b71136395a003c0370212452475d807d1d6e0aac46b8e5b0492001c3be90f5220601dc08b819b045e00541ff4117800e1df487a80771d7601f475b82ab11ae396c124910300463b1c24b83fb002a08b418187bd1d7901de003877d00fa3adc46b8e5b08263b1c0cd851700ee3b22003c023056e048c75d807d1d6e0c0c1ee82ab11ae396c1248037094641446a683fd2232001c68c87c480fb008c15b8c9d159a059203bc4a321ea00dc46b8e5b0802104c8284037806e045c76181e7022e452201bc0371d8e055c08b8ec300e601dc03e8eb70556235c72d82492496008c15b82311d7205ec760803f082a022412a86410efa026c00685fb22063b14720822d09620c0c8118ebf060a3ac4296816482f708c475c80a1006e3b1c0ab81171d8601cc03b807d1d6e0aac46b8e5b2496019415b83bd02f6458404d8ec50962408c0758ebf0592230408b8ec301363b142588cfc82f708c475c80a1006e3b1c08b8ec300e601dc15b817b0466102c81180eb1d7e0b24460423380ee01f475b82ab2496235c72d806502ae045c76184b11d8a026c124917304ce03a41188eb919ae3354288851904bd08c601b8ec702ae045c761807700fa3adc15588d71cb609249258065056e026469e910d22c217ec42f918901123b041de817b1c82469c2058ec51d9603a43238eab0cfa0e1c1b08ca11d7d05ee46b8e5b00ee01f475b8249006e3b1c8c480891d82045c20d8ec2811300fc20a8d50806f1a5c08b8ec3095601cc46b8e5b00ee01f475b824924960adc044823120463ae411985fb08323b0401f8037105e46248d88081029a09b201bc17b022e3b0c25582330bf6102c1d780371d8a3b2c15b8073011208c48118eb90c8e055c011889d088e14dc22e869f0b863b240dc8ffd1d6508ce01b8ec51d96045c76184ab056e01cc044823120463ae4323807d1d6e055c03b82ab11ae396c1248fed1f11022601b8ec50136045c76184ab02ae01cc03b807d1d6e) (q (ReplayFast.packedGroup 6 0x3f441f085d9137f26fc17e8789027631746308c650dc219c496c49bf8fca1fb4800886920ea3214643923d1911147628e88b9983204ec45c451d937e0f32013c84f09f21ca43918033004e00c401085db063e4cac28e8780937f16442be89bf0bb230dc37d889f11524004434922f20ea30aa4dfc701137e22844558205108620542fc931107a2152c60d461d828618cc394888d0b46213c01786f7080213e49b283550e461c54972861d0d9e50b4893851d07a20efc1f08a35006e306251ac3cd12c6273691a8c1a8a3b1b3c427802f080213e4394936506aa1c8c38a871d0e4e17e41028297042a4c0428e89bf9db230f49ae8b9e8c3b452c21b43cda46a2e6a0a1c61d109e13e43948ddb1a92155470e83cd02860caa4cdc701114222ac85b881505f64c441068ad091db195c49b8bc927d22a12467d1ed268918760c6861c915b48d4554461d8e0a23b21e6c84f09f21ca46ed8d491c3a15543918715039650b421388ac805f1bdc27c87290e461c742d0941917061d1c45a83790aaa12d46a483cd033a387401783c90c3a18d42f1484f86aa1ca438e884f0b42233c5c1484f8e160d54427899b06b60d84a14813b218608cc4dec52f1215266e427870b09f21ca41c5880f102642dc097886905fa0d3c0c891290aae15f42d9813b18a6231c5ae49638a9e42a2464c6e306ca1ca486286fb0afa22846ed812f1d41213e1aa870b09f21ca4464884f21922cba464c355133623242948bcd25f6258a464c8c9082d148e09d8e7b0a45266e464898386aa16440f149738276285249bcbc30cae2f2a464c3550a5e24dc5e68b3b0f124bec4b1857d1191258e1aa87890e52376c0c88a04926f0d5439484f9109e244691a8b2e909f1b7c37d91831142227c25b812f20020d94719884f2149242e29481e2920f04ec72448c9a1364292311c4f918621684a0c88c911690cc6311833091fb37b48ee832a91db0d541a448cf8dde1d1c465c1cb056d230627c93650b3e168c6ea48b9973e392461e485b8db64dda20bc35503c5100642d86331172216c20b88c108021c2c86444018c4e0d54394871d0e4e1c04450889f115222ac85b90a110d2205422e84f905f6081420085f90b425064464cfa10aa9230632c8c611172196444a8c0a882f22e422e84f90e5241a420b831e88030bf420093111562317c4df813316ce28ec687857d0b2241d4629440194fe2e3c5d38bad02661de450a8b2f1a1e15f42c88401174522e631a885a916f109c29248b589f216845c186ef0e8e3fbc44ec1cb2859226e44689c490b7197442d852b1f0a1c2c29485270cb2226c8618c569137316444a8c0090b7197432c885b06aa225e29781e2912b0f5401b488d8a2e35246ed4857a46a316a41cc83910ad221691a8c0090b73234428d23518ad213e0c88e0690571b1435e86cb0da249322adc5a920c50c7e18f855a89bb1b8426e4829879a4c7a2a1c5630a85114622890c084f7196c13d4825838e33ba405c49b25a51fd62b88dcc8fbb15b40d644c5893a13123e8c49727851b0e08286c28f8f070c428408fa1fa023a3e2c665178d1f0e07793b88eeb0bb43ba47c180724f3a3dec07127211dbe333876e8f771bbc9f847ab82024fea2f3c40f0bcd0b961aa82e48f4b199c9a447a18cae46f23ccc65d13051e4633191988f1f196c95f47818e123dd23b7c35526451db632b888488d7158c23547318ac644aa397c6651e891a6e07e8d6a8d27016c8534691859236a2345c1bf0e661e6233fd2171fe119f616582408cf315ac1ed8de8868f1d4c1a346498dca423a320c42711ed18863408e728c17169468344198cce0bb420c93228bfb15e43e445e98ba24aea2f0c6d72409172e1ad8f388b77199c7b8458f80b2450a2a7ca4f26211136058844c80fb0d543ad807c8a9704ec4de421f80be087a291c13b0ae206aa290c3eb07e2016481a451fa28217a228ec5770cd211441f1848e89fb04a469b44dd8baa19c430344b782762eb2257cd2f0ab10a06054857320160a02249c6d50dd24c743694125824a0be223ac5c913590cfe19f878f1d9d1186a1283c6827f017409f445b8dd60ce44e88e7306e218b428b832f06560bd497e444b89363d5221bc32f06620b2c1714347868e1d1a218c7c7049910ae1068ee08847125c267441f902a4c4220ecbab0a5e285220cc219043a199c8fe44079c060d3a200c56b24d50ffe34d869287c31b5c798933c87bb4db42608dd0878318549d3439f8d161d0a1c1c6dd23090d1e3a983ad26de1d1218fc19d034607342aa40038942000a18bc317063e2a7a19fc0a50f1e3d241398f5086670294135893c863f444418b83d515210c5e4e69110860b04ec0998a3485a303f405d42c38ae23c2a15ec4910aee49fc24442b7984a1d1a15ac49f20990ace1fe849724110a1604d893684db197432c8c8e80ab015405b42578dde4b3a11ac6250cde08a2119d2fb171908c66118661162d07b610681ed0601086e017801d043508be02887728457074c39e41fd8cca1d6480441fb8cae453a0f3c71b0921055e0fd81e70dba31a439e81fb156607ec36e8c69045607f432a86df03f62da40f3837906ee26ac47f81570db2197c32e8b0f183a1d3c9f88dd5211a0c1a115c1fb0dba31a49f081fd8c4e319a0fdc1e702ae29ea0f6c8fd0bd5055e0ab81e78db6) (ReplayFast.packedGroup 6 0x2eb2528c6dd174d233e09d83550a0e2e94464c8c90cae2ea2464d3e114fd1ebe432880f0f5e0e2a283c13b0a0d1ebe9c185b28a0f1ebc013816f22b20d0c38e896311922d6c62486f70e023ea4454835910d2141a464c7af032e1c0476c88a1115608143d8812f102a1f741a9838f014a23223d7c16f004e1ebc09d8197187d1ebe09d802702de45643d78359119e0d0c38e8c3f16ba314c37b87470afa1c0449188a1025e21341a985470c86313a3d7c34f1ece1ff227ac7b30f5e1edc83d908323221c3417d85450a8e0d4c27a864303de45c2527ce5d1dc21c346d982d3040a1edc128829b014a1f7251dcf430b6512de2ea92ba868704ec0b7802706aa172c38e86df0df622a443488a1025e0d0c0cb8ba086872ebc1a78e3306b22e8c25b83430b6528d60e282b69467027414d4a1f87020b047fa4a17832e285609d8c469193094446449bf8d9e3d6a4b9c19712e508e611c92f492e74abc17e485b8df20d020b7c52b02dd210602f85f716a512de5dc8bad096e0f82379c0ef22dd13f6099813b145d101e09989728467159c11943c38ace065c099823282ff183467e416f82fe05bc294802711960f0c198813b119e065c51743c3878631fc51c43c38ae2430c5218777032e21048c8934482ff05bc2938529004e1c740bf85710276430c27e86ef0b2e1d1c1ac83c314861ddc0cb8406878704ec2b890c3004e0f0c5f886d985fa1fb43d6816d00fe2aea1e1c13b07861dda27eca5126e231f20bfc17f06b233b44df893b189105fe20b8a2f147228ec0cb8597069e1ff483d91e702fe0bf220bc13324290f867b7877682ff42f4753830482df14a4013835502de1c740bf9235174228545d681330dde165c3a3819705fa0d648c943438afa37220bfc5290e3a2edc5d58331179a1ddc37785970e8e065c42083591d0d05be1aa816f176e2eac9b88a1c82df1b6c9bb8a17142a00be2b184f10276422a013c355004e22e40bf816f005e0d0c1f08571142a216c5d543e18ed641ec772841686872eb44768a1e82df14ac0b7417f82de14ac894819106aa00bc0bf83430266233c3b14343830a05fa119d37d05f905fe45c872902de14ac29391291a9216441aa802f004e13e41f0817f0dee38744e2834904650cc609994028467352427e833082ff05041be834325f63c84a018f211a923d640b48d371aca3a720b7c16f0dee1bcc36c88b906aa009c519802f02fe00bc394856d1162464451a90930afa376c0c89305046528d698292fa9467009c6aa816f0dee0d5445c8027005e1bcc0bf8c51189a2d743bc8aa682ff28cc1f0856d260905be1aa802709f21ca40b785570afa05fc01793a11467355462949bf82661d8a4dec13303091e261ad8ae082ff05bc0bf8788919704cc72447898e5213e42ab8355004e22e42be80110f120d8484986af123637c4628478980221dac83d841682ff05fc1aa802702863b920bfc72909f205bc2ab857d1ce105be013819102fe15f43c488cb1dca0d542b68571174648bc0b7934491970d5401788cb133715b42b88c52919705fc2be8355005e009c465891b177d232e0c880271dc208146d9825111661ed40d69289014a2326169829a8f1305fc2be88b906aa00bc0138789274232223c4c19111720d5401391e9177a15b446544178f120bf21f0cd5518c905fe0bf852d082d05fe46484f90e5215546a48525078a01cc0c88355004e2714306817f07c23b94467814287c30d54017802709f21ca49b2892324ba0f8442b93e10ada2b0a0bfc355005e23dc0c888b9004e1c74393899b119605fa4cdc8b90021232e4589191212e35540999345083905fe6448bcd0ada397458f817e86631c8c38a8330919306441aa88b9004e00bc465899b11922efc5bc92c521023ffa464c8cf11922cca4cdcbbd23d23222465c02f0ada22c43b5919123ce1c04119c8cb04660d3a465ce33258a2f32017c7290e3a16845c186ef0e8e00bc465498386c2050a476c13327cd22e61aa89bc909f1b3c21b4401a85a41cc0ce41438ae2507a013c0270c6e213c017840106aa050c51a88b88287009c31a89830e5211440a1859f0afa213c01783551336195c4768e71246a318a4cdc63509be15f438e8727133619bc355829308660af24cdc22910ad260e01381430b2215f4427802f06aa18bc4df4937878e22ba460cc4b0cae313a311ca330cae28da11ac0f10225009e11a8027109e00bc1aa86230a5e23045e088fd98b2241c64848c18cae318460586f587b200da311c983028518768d493692382124211ac235004e147637c8638846b009c394888d028615f4427802f0dee10041aa87230e3a147411a86cf0c3a43141ac860f0669187649b88570cae266a28ec3cd1ce2188c32b8c3a846b050c28a85a30b3e15f442786f709f21ca49b2871d0e4e147411482350cde01c411c88c1211a03aa28ec72908a20d5437c81430b2214d444685a30b3e213c01784f926ca1c8c38a8727062a00640c686f51baa23f4059829b00be1e4c2484315a46a2fa2013c1430a2a1ca42c8857d109e00bc37b84010e1613e49b283550e2a1c9c319861d004e14745278a6d2296176418a83e1046a3f62536ca6d150a08a48648acd974e19c45d44a85a46a2eb2536ce71245248d46294a4f8e4e1ca41aa8401109e00bc0a180270a3a16442be84f926ca))) (q (ReplayFast.packedGroup 6 0x72e32f81ca888b15dc5c141cb841e285a0b2c8d5088a1b9c30586d50e9e1c1c442857709f21684a0c8fdb1d4e072c2ae8829216211542498525006214bc1918164910b221446a41cb83960674280840091ff16549d492e30ab1111646a844511e715dc442c5a112d9111646a844517c22f3c32e8be70ae6222c450888511fe2f7a442c59511e5111646a857112de22142d08ea7088925c6858855c888b25a43b591e7088a138c9218c0a888b42f45ea844517ed25be46a85950aea25b6753896692d3197432b8bd692cf1bbc44d495f8cda416243ac5a113a11abe33681468d5b228433cd0b71e2111162b783db0cf21ab435788750889235646a895f005e2a349618bee92bf2fac4ef83e092b343dc74c444d803222fc27086650e9e16746ea86ab089a3742497ca351fb523fe3b5891b23ce15f4479d0bd1d4e2f8a478c265200e0b1c3a248d597c22f949618a8a91771104598485b827623e400044e397ce138c60046078b2a395219dc6ef1bb64ccc4e2428b8cca40aa03ac3991b2d006600c852923be0062039c3b11175009610291a2803301d47e88073003201d4012892f01c31b7c9bb402580ea01cc00c816712ce14d40128ced12f2037e36d806f826e460a012c019004a0d641b889790db643142be806f1ea625a2039c07511aa14ac03a88ff00e6259a068c245195101d6293852d23a501ce2b490c880df01cc037913480e33c3473582471e09009606f89eb0a5a0092036c6590d6d009600c88f301a208344b6862700ea037c19d8fd1003223cc06888f100e201b44b786dd10b60c4c01290b504960914748402581be006403a885b06260cec7e888f311e225bc85e88a710fe1b7406880e100da00941b089790e9e45e433786991f9e09942ea86070516091412391a106963a0242dc075003223c4038806f10b60d6419a86f106c225e242dc0df00ea0cec7e8801911e225bc6e790bc81a3037c03a833b1fa2006447980d10c4e25b4a0e903712e1034600c8fd112de42f445090b7241e0c0203ac01900ea216c068897491c719b415248d98182020a33cc65d0cf101d603a80de90b7216c06fc95911c6236429680de91c7037c471852d1ef9238e06880df12b214b429388e326fe23fa4acc0df0a4e486a06fc0d11fa223c400c895901be24ba4acc07100de053419540df9ffe22ac40a91a3071e081416980de92af255c7d140df80e201b498640d181be03444ac853303c9256606f80d103bd255e3008fa6929b1d6427386aa91e32534317895916d6257c31a88f112ae0e0a5b5c63712990d1e9b6834694eb1b7436f8a7496cf0b1c4154b53a6a218e259bc7051f2d26e643f92ba862326e418844c186f213021eec3dd26da095a599c46511252cc67468b2f9c7a192a595c6471fa52c7e04f8f1695a32b4477a80f91dd52b4607880f31fa9122e1348edc801f50c4007848a800711740014ac3a5663d7208bc66d022d134e24d84d280a3014410e48f9966223e42fc4a85890635aa536c0570439294627586aa84b307c41588258949f397c74e4a178ae204ec773499f896a11524cec0a11d0925f627981d9000d22e67ff90031f8922ce2b891688ee33a54000463f8aea164c2ac4165839e05922fac74526de1d1a2f5c0990552458227ac4c524f24e3a1a1c48d0bea121a119c233185e198459042338cbe197457f416fa5aa2c8432d8c8c82630834900921e804f05bc1a18027117217ac098927118a231ac0cb871d02763c443b887e50fda2ddc84191910f6a1bdc53641318686009c45c85eb0e3a04c409d82331e221fb485b8869101e39241c58c7d06b21bbc31f87468467065c2918130835b1b842bf8738826317ac0b78343004e22e4938871d04ce311c4cf899d134626840cb8a5123ca47a45278b6506b20d7463286f727ba1d143a3857d097608cc09c813109ea06b40528dd118c2196460c84e502f51cd685b87ae8bd7009c1aa8735068622cc5db8bb3174204ec4be8bb11502174410682ff0fd621cc31b85eb07b22e424bec8b3004e0d541a18633176d22ce1a188b306aa00bc5d548b386aa0d0c0178637171e29fc467841c916304ec3bb41a39ed61dda095c1a321a23da4095803101ce102c292417b8e521c9c0bd4853839a434239ac355068618b450b8027176e065c0b78bbd24e225f45e68a8506aa36cc45988b110a61cd46b48647179125f61aa83430c5a285c0138bb7032e05bc9388a85116246444be834e950b2f2432b86271781285e50b8343004e18b45618e4915092b0e50b893a8ee30bf43b892c4950b31f417e90b7101e25f41c54a6d869e4d1493b8359191231ac94d92a8942f0d0c013862d0276285c8f491e512fa3192528c35b21464b12467c133109b0bf495e926c8fe71bbc1de855b08150d0e1a181848b6715f42d947df830e1f7c8b1419b83361aaa321c74710d218fe2be90748a8b13bc1fb8e208a7b07149ee4507820606921a1c50702de009c1aa8baf02762e8c5d085450a7a1abc1a18b2f0dee1c743f98197069e0d645368547109a42aa29ec6af06aa065c29e8ba90fe60d4c321891a8a8b0d54283813b06862cbc37b80271742065c0b78ba3119e2ebc38e854510ca2a143fe88011006214c3868549175218fc447862714a12a160cb834f06b229b42d94545825e21341a7854506b229b62be857f0e8e) (q (ReplayFast.packedGroup 6 0x1ec493e818703612b8e32b865916a129de09d8b08943715c46bb4a139e222ab24dcc5750f9105b62e5816d246a2ea2285c6b10a1505b62e5816c8d5b028404e82a2852315dc4b3416d802e05b429581430dbe1bec45090b724560a420b6c0170a5605b436f8a13137229dc37e889f20021ab45d08ba3143648c24dcc6df0c4e2b8c65986df174e29fc37e85d513712b8e337825706b23cec36f8ba714fe1bf41138c6b113d284e0b68027142615dc03186df0dfa228485b8a771dda3c4450d4a779a7e2efa50dcbad0c4e2b320b6c0170a56050c36f86fd0d6e228432b90b702d928662ea86712575284e00b852b142524fe333893e937326e44534a138b962e7436f86b70cb20f32507c6c5200e2d9c3a249f5961a4a2c55849bd9d463aa43238e968ec701346a082a48c0748d492c42919e222b8a0b6cf11174903861e89242802f005c0708a1314ee05b459c40e1802e038450d89ff0dbe1bec44f90a1114242dc1ad8290802f005c4de9235141d05b638088ab102a22a43d688a1216e0e3c0998301049605b2148c6df05f642d412292a0802f005c0f186030dbe1bec453887f114242dc17e862713ea0c142ea92bb052219bc4778a7b0ec527d685b88ef1e2227e2301c6df080f1bec45090b7080e0bf2249cd5f274e1aaa1c4c2d30d32124c1c4453984824e9c16582568a0709246a644f78cce0354177882b0539081e4b7829c802f1b7c37d88a1216e005c7c282fc802f005c10343b58ada248a00bc6df0df6228443785b71d1a220c32b889f214204bc85b86b7022a005a103c6df0df6228485b886f076a081c2db43b591de2862103c20d05fa04cc4fa41158cae3ffc44f86df0a061ada00bc04b1b42174c36f82fd040e180c9d583b5022a005c27b8539258930962d58c248ab7196ca0b43c98ab60f225dac6651769187e360861e864b1b14192430f8df20c3a226c595089929463ac8a5089a703e4269428b89c20a2a2adc6ef0ab511462bb8450904b042c4124c0382ca300a66ac75119a90a16035828480ef03c403b444b855e112a159c41305650cce16983328f3315bc3cc45038ba6403428186b29aef15b46274d6f8ae2159c5ad45a999a616a45c848b98e321c7414e42918ce222e205cc2910171307e2b98c1e9823159c6084d658ae247d26abc57122bd354e2b98b509aa343245af4d4d855647ea5b8c5ab16e12dee36f86dd16f533861aa866719c21dd269fc56d21922eb260ac57118292d3e2b68573169d306e2b88573183534f62b8856d16b92a762b9856d15391a2e253868a95bb34f456d865715b934f632d865f16f9315e9658b050cb6315a694c5710ae62d2a675c57119d534862b6857118952f5e2b8856d154d2bc607e82a095d32f5c574865915e12f5e32d866117ad346608082a09a1f04048b54c1f8ace307a686c6d70cd217f2682c1410001340e67681dd17213406670829c80ab03fc02a4ce9a23a33a267fc3770d124b3267cc25327d63e543274cef8cd63dc2675c573153533a611e82bf05392ffe5ff804e99cb074c2d64ce3a56e42b2670d16b0541337627284d701d5335e06b80e703c9335637883790b3a1d1a667ce4125e130ce32e86571865331e0c890e2997f15d43954c158ae6305265bd28b1569168e9af82e282c713e42d18162995f3524a13441986aa10625ffc943011d136626c84e901d52f4e1bb80ea864b1b4419285248a03009c15144ff89fe140422a8d370ab125a65e9896917fd29b614e8a6d05411f1606190ea8a4314843e2461f8d9a187c2924bd392d219645e94cab8db615842bf92a6994f0d649404c8f93a212ec73942818cc20a024b9c56712e532261b780ea979f15c42b98bce98d742849504be986ca4dac0cb91d711852f7e2b184f125920bf2430c30f0f9f30045f38c6b1aa916260188d36861f2fa464786df2152228444f812f21420d947228631061e0c347198d11032a162443087cf0ae215b45ef47cf837a1b7c35b8f6d0cae09643e79131233a059c29a4861825e34445f093cd0c7a2ffa2c4d0a9114204bc6888e33032e064444f90a10dbe0d941868e450c62129c18781bd0afa16bc65385890aea376a2c4c6df19121adc7b6865704b2162443087d4994f42dc7888be097d3323c0b28f3b17d1328e25f92549943195c9a34c9d84a21dd2647c16516922d049f48a6a991315c42b38bdc98f70a840fc8a6c84c7080c1314c778d3247125dac2f12119166e3a78bb4889b166c2264c6b8cae302a39ac73505f931a61ac8c678dde36ba61bc253249d22064b6829a90db21b4440924e97a3159c2b98bd092cf16844b34c2b81aa4092612c5a901d52fae5f58c2508ca117c7774c259fd211a47794beb9dea3fdc2338fea873f1bbc2d4839e9797073c2924bc78e7a18e25e1c2f107bb1eec1ee499d81fe02ea00cc01913392c7e00c8b1e868f00641a34ac380322b0a4bec01912f91a4e00c86928beb00642fa43dd80320f725dec0192731001e00c8006860f00641834bb98032377a5dac01927ad261e00c8986973700649ea4b9180324db25c3c01926f12de600c8dd096eb00649b74b6b80324caa26ac01909a928d600c9300934f00644d349eb803243324bcc019204525d600c8d6e92df00646ea496d803235da46ac019198d221600c907881d700640754035803200d2249c35904ad) (ReplayFast.packedGroup 6 0x80c1034061937e009c7c6866b00da008c67f84c114f609943d28daf013a02b2011c9bf1f1a053437c8061069201b4013866b0dae1e9404e898100f214340118af9169514360138ce90dee213c00681cf136e42cc14e43cd8a1a0c2c27e40ad815a2de20a6c52b22fa248c03089bf0a5645f41e6806d1f1a0534013866b19d222f436784f70f4a35ac0114b4b8dae008c02c8ac295f313dc6b543cd879a19648648ba8937f26fc33186d700c22be44bd89338e0224cc4914af986ae32fa4bdc70b12f526fe4df917d124527062bd835700c526fe8be897ba1924a92495c6350a691fc607487f0909f1b34363884e91f319c42ea8b6880c318d403043ed9e260622030c62700c1048609088f880c301b403083ed1256198c7c682e90bf208f41cc800c92570e9403043ed8df224ac29a897b07da018403682e9047a0e6497a497b925601b437c812a9257018408483a30eba1b5c3318cbf00a64a0c4a185c507e9226e1f68d5080c3189c030459f838e25b22cccbbf20aa26b46e54437a652013a182cbbf04c9018637c806d00c20c1429a8f8d0cc61b5c0ea93190da21b3ca1685f9086e15ec98c86cb03b24e2c97a823d25fa03a4276890c886f1d6c43a81d912e24bc49d692ff0b3e449c355931709e50c1637c806100da04ae19b853480c3198c182875d0dae17e436385dd00c20d5414e8f71200e171c35540618dae01b418285f90d9e1b0436386cd025610dc0b083050bf21b1c36086d70d9a01b4367812b086e057c030412b91360c1403685f9066e050403086c1137e43442cc812a80c3226c182806d0eba3a240a085f90bb61774610898b0122018401a897b122a3b94495489b8ca201b2182c66300da3a244c58d6b0ede01b474486630ca20fb41e889c11136306c2959369060a1b7437d88a110864c2474c92fd0b9224324e0c06d0eba1944789833726d227042e28af787420fd2182c3052186317a44dc6db215222844218af88ca31bdc2ba8591113501b63138e7716c219446948b4b00da2d8a328c01715ee1dd4128876f13020d543138e7716c21bec4508883216e3e3411f86630dae0bf44778e7b1cf219641da8e8115562a9c2ea8cbf0ca211045524e8185da08fc37c8e991cff06341a24e7985da2a6c73c8a2a9cf70bb455687f91cf3063474c4af78c4e39dc5b08af70ae61bec952836695ef2a6c6ab8af69cef3cec69490c89ce304141524d3f83ae34fa735c66b054939a683d88ee8de7505437949459fc23f942098e9c85730ae44a24e678e520a9272fc1cd01d5355e10491a294e329c455c8abd002a297265fc759197d308605d92f913392be66ab8c21254a0c2c57c86591629396e88e8e989cb31d7465f4ad58cba197c56a4e578cba197c52c4e558afe48a254fc5750aad29865308661153d394e9a78f9e9c8f252c8e084889c8b15dc71c4bd386f22f4a71fcd0f27a538f655180a914cd2afe9148abe9c731c1c848486d90da16da715c253221e251c8a240b980ae02e2712d0f9272d080e383820311e11a363a983730d19381e0ec8c2485cf199c06a82e7058e340415084810d550d1e30581d9068d380e2b38571154926764ce8d1d0d55308695286610cb60c2c6104c2998a20f6c61444d589aa40d26fac4f91fdd37c62b88c609bd315b458d4ddf8ada32026edc5731869138e6cb84e2856f145c15b491f8772247c3a24dd9838a1d1a6ead32f1ffa07343a44d578d6e1bec499cd570ae224cc45043fd807a0ff26e9c7711e05374605a80ff1315074e0e98a1e91ff15c447f4dcf8ae2159c5804dcd86b21c6c3a3498ba5f2294219fc33f02d2262a6e5c68f0d5536f66308c5d0ce231921e7c6d1079d141641f8e39224621cc2824dafa8360a726cbcd971b5e31626d9c5710ace311a4edc197188d245673f89db122936be1ea83d9185d365e1eb83d918313656129892692e314544b84cbf8e1232fa60ec5670ada307206cc4510aee036401a4d938cc617e24b2c0a3013a2fac4b24a4f949e3d62613cc4b07aa309a6bfc3d707b2304a608c7130e121c4402793d1182126f627280fd091118364de891288af183440b43d387a6115c7994d7b9cce09147344d0780620fc21b5c36b256a341a6bbd1a51011354633185dd0bf135366a68e8e9407404c12a80ef1de927ce50089f31dda280a6a6cfb508263ee269fc1dd16f12bd62e68af488df11bc9aa4c6b9f46104c7d24b2b86e60c1a4decb2b049226f2595cfc716563f5a040c2e124460202608c49106d52efe06a80e503c12cbe59785b6973b00ec01c8000967320cc410840f104d19fe33f8b3923b63a921e7c6cf079d2da61299144969f19b42e74b39a416103c74f493581d2461a499d421182123fe2b38c488c0f335437885750b2a181c25784b508aa23fc018819c8c9721bc4418e8d2562192a488c5710ace31023eec451146905b637892d0802f05b400b8113a46a2d8a00bc1130a56005a3d8c6350099132e2b38b688227044c0b68d3c822705b4089923516b9044e089892302da196c09cd23515ad044e0b68b4f173a48d4488870111562054454886911421ec4133845d126624d431a838b20ea2cf42dc838f055a06fc2be8499099647c43c58b390272044c3ee819121c6065c5ad4b9d82da1c04450888b0cae35425a7c16d169e05b44918659246a2d2a59cc7011142)))) (q (q (ReplayFast.packedGroup 6 0x395e31392f88e6b08144514311844e0c4494545698ad204dc39a4e338cb63e426c6cd8d00f9372e1b286488c9b196c129864d05f936be16b8797841209ec3cb928a985b1964616428185022e626cac6fd21521b746044d8d868a07641a04035842a084c01a4b9d973a020a092c1250da507e61b28ade824b07dc09241298da607e40948bbc9aff3e947528fb91fe23fe4123930a9a5318d43318d070bf242646a086aa9a0f241449286aa9a073f742d092b499f30d545784ae5980e303c3388c0a950701ac04d849d22c11c6689b842283cf1c640f34a5594aa2a0c1048ae4856f1b9c3a68517056e3f6a675c05f00b24d2234ac69520ed338604e80a30919336e63a8b6f044e2aea08ac4e10eb215e433281150d55307636b8c1c856f073c15b48a5892a117c4524423881e108a655c1c5038e3f6a650c5c11a6e2a7a613c667184d317e00e8d06986715c44fc4c27929639c40484c2181aa336a60ec6692011306e33e93a71d35305e7418f8308263dfa60acef11cc6104c77a4b9b9e4a39b42088f228d3b1a745cd4bc79f6a128c7dd4bb59b2a27a2140caf305ae0a025b4c96d05492d56335911d047a4ebc06a8d0085cb19ac00f821501660b925a8c66b0bba084c2fc4af195e23402537c7090aee1aba1f6c6f714dd0eae33186d707561c241f64b4b88d206c2598ccdd09192c7609d83b5876a42143bb48f98cb623e2584ccdd1fe528d61f183e914692b6e09d8c5a95ab13840bd4abf841a2b2a550d07d03612a7609d8c60953715b45604a7582762aba538c13b161529963fc88048ee315b42b88b028b4708342d146eb87b214122d1c20f14c90cae37586d50b460caa000c0010ee209cc78a49f1841e08344f84a6f85ee4d82528c65f14a129a64b682a094a3083c8164a338cca3374075872f0685284e2b98c1c87cf0de466e411781660f9c08b4a0f83b2167a505c43f07a22cc24dfc01b005a0fc49b3488381ca039c34747d3814228ca398c2510ed9192e2d293748c0f00cc7a7406f843201ba1dac1970e61044e089801684b31f4c12c43a987a21db208ac66f0c95044e505865702260ed436f83a92586045455343b58226282c32b9235076a2d7209cc3550cda0bb426f8a688227181c09c888314164b0c0898ab11416045432b8d5527c229ba09cca0b0cae26fc71181390dbe0ea46aa8b02937f09f44df87bb1a0526fe50581130cae26fa505c701114242dc90f8a12910719b42bc916505da34fc5074739a46a2c22089d0a9114221bc08985b7040a195c50583550c0e19b444188a705da1dd43b78a71194209443378d8d24aa10fc24090a9113e40044508a7514a20d5436d870905321aec2aa857d06ca1ce253acd3d1dc929c61aa866d05da13845344113941642a4450812f0226468c102877504a23442505ca0b2152228485b92e114e24f34445856d160529c678892ca9417181c505866f089e42a4450812f0bca29c49cd81971c662b72538c72d27d229c2505c60709c215e433290a9114242dc3258e2303b6282a227c4e103ae22fc2bc866512ca24341a1844f1109132e2b684ca94a3456444544d980fa18bc47a81c5177e415426c868f24a9181e3038603040a47fc32b91a316a917a633785e88c0f180c102940c8c07181c0118c151246181c01186029267009c1ab460794ea181c8be8a9a90a3195c491460794a2214454e870b1836181c4994a9d94ea2a6e54e93e1212e04ec54d4a9d8cae432460b4a758ae619744914a638bf618e2528c06f002d28ae2b9865d219517be1eb85ee910312fc9ce4749934e2202091c75d0e92048c2e1890c941f23d4333875d24aa294426d8b910b861d224e6c201141d25963ad8bb4909f196c67c4401a2aa100212fd19704bd1a2e15d868a84ef1c2c13b459f85da33821e5c6ef1f8101be1e5806f0ede213c4e88c8f19fe167a427c06f07961dd43b786f90046213c4e68a9d145609444b2866f0d0207ec53a911f1541273603783cb145608344e6868127c20e0c61949cd939a01ba515c6f900de0f2c011884f139a1a045bd802324be180c35b49cd8ede259647a925502020f72427c8f51a7e23d4176866724aa294426d84e717222f1a1e5c06f004625944e683cb0c422bec4278a9d1c4648fc53149cd8796259401189cd064a2a7451549cd939a4f82515ce2320e2294a4e6d21f1daa2b524b2c06f00460f2c4b289d10afa188455f925f15f61adc38686dd0fde4a2c58e496580460f2c92f8965064a41c453949658046497c4b286df16a22b6c9e586611dc125960118afb24be1ada1e5c06f25b6008c37c85270c71089611283ca80df01bc51589cd12ca2be691a8ab0945701bc011885690a32d2c515406f80de214457c8ee527c22a7257cc8510cba28ae85488a1216e3c44610485180de008c92f8ee50c07180c428406fa152228485b852b15f22da436d8a2b00de30869f48a9a94573c445154b6995f22d2e32e93e119d63b9257cc52b00463e1463f4a69a4aa19bc6504a61a46246d465549bf9c464f8453449658cba4f82427cafb27c11d7e6bf8c268ab33e14107875e8a1b0b3c1c243259cae2982191d425227d081e04f80a30ab1053633f896480c31e0427c8060815b186c19240238c4e008a030c3230a49008e4df802700da1bdc33586d700c2008c3a784c10f76018c2bd84f9227a) (q (ReplayFast.packedGroup 6 0x50c11a899a82eb018c31980170021050e0a18d210c4e157c8ac863512cd050e0318113002218b46b2870b02622f5a031d17d22b2018c69087090abe050c96381750021018e50d80630c4e3592031d1590e1245f42af8143258e0044031899b07ea1d6c33889830c6105d6a0e8bd6828702f40a181751aca2f5c1108d211cde472443b422182ea35945eb8143239222ac85e8220828705d40a1835517ae1dc46b2928b0fd61fbc43988ab1cde42f469082218c6600420bac17502860d541108621133508863b882211a4218a40088235914608245eb42218ee21e3c50d41759e8202f60138770808b04ec0998a20808704cc4fc40058e261c2422e866b04ce02f48ee800504260a0c2fb8289136e401c2a8849118da10fc83084bf120a24b48ab8821277a20743fd8863094a01145208234800b02f48ee915510b21c5438486cb0d8e1afc364845d0cd6099c30083e507c61d8c9de8807101201a400282a50ff6250c021846d1f022244419886303720ae2002d1dd101201a4050870908ba0014058847f050e013c4168833103a125407c82ab2356218c47b88d5104e21741db82b50372364205ec6c71e621c54384866b02ea0a8c05e8761000a06220bac7150e2619ac2fb81750bee1c24383845d04ce2e2c13188e7120a40640278821277a2064416885d0d2e18ac1d982b504422024418864704b1098e058866b0e2617dc9b3848704c61ec49de881910c612d4003842484c719ac5c591aa82eb0a843538490814f029c5e28175170a0d6c1c5880f216e098a0bac39519260a4461a865902ea099c1b78c95014e2f144ee8995061a32147308e5d0e1a0d641ae835f0fde05b42be85b5098e130c2648c0722e618d490f8c8a8523324c1c88657191618d41b78c9518ba00bc1488c7487234fb484b436f814e2f149f68e48861b0c341ac80a7178a0d846768c94861b317478887e523220d3c0c88197225231d2112d34d0e55029e0538b85072232541b286e30eb605d41b78acb0cd61b5c1aa8267073631d43848e590bc2321462e85771e2230d46aa87e50cb240048509191214a1cdc1868d110b0208921cdc02f18b90e4662e817506de19ac36b905906aa14ec09d8f110fd61fb441a87b5005e31d44dc8577190a30d40d581910b42324c31a94270cb2301c21f83d521750dbe6458c93157e195c2e993ed0a3d0a162b68133154223ba0bacb251926196c0ba8c8527da15b484b419585fe45043f685ed0327212428541758a5605d463a8a4b026623bc3f688490eee31720bacb251926094c89481910a560d4c5258e690ff9029e0538c3502ea2c943308ddb208605d437f8b2482eb029c0ba8337141e01f4128871082eb029c6ed8c35149604cc17e87ed0f6a21a40d58191032e31d462e9129190a4d0c5a58036814f148456587290e4e324c1cd8b2504a6196c1b7839102ea1e5c104928b1c660b5416c8f3d0fd61f942e985d70322065c0c981950f2a221c8c88c8b18ea09fc327863508a2213c05280a7034e10fc98a848f050a35b41f491671e3114861cd8b2506de0e4464987690a422b2c6038e330ba618d464547698eb60eb456582d30f2d0e6e1b781750cda0e6a29dc56d0ace321472c8c7487370d5403e82ed0eea0cdc15082051496029417d81330fda1ed40d883958ae231721c8cc930cde0e44592807d24aa137c2908c068723196c129839104122b2a1c8cee11e7a0bec0d487a286df0db41b7837102ea324c4f0866519ba1da459282530a7625944868395072237146e3839b0aee31d486889388a77324c5928253192a278497c931711aa12d41a1853b0aee15e463a90d1190a15fc7bd476986de27841b68cdd06b20bac3ba925501d6081446a84b5232a14ee0c881970a7631d20bac25102ea1c461ac834d0ffa41ec131d3ed05f905d637b86650eb647740ba82e90592243426f8c070a420eb4979807d0e2a1c8c1314521866e2b2c4678a4a82eb19943ad91dd13c20984132882b06aa01f4176801f006607d419a81750386417c1528a4b19ba40c407e896d026620149c6872f183a149c29041d18eb6477467f89cd191e2744478891f066a07440fa896d0edd1bfe9458aca8c031b5c2fc87110da515067c2811306611126319816486cf18d43138d9515d20d9a19fc13b16c90c3e2a9939e848b0cfc000c0011ba508ee04c8cde83e33e9c7eb82731ded023e9398ac704122c82001c021005a00cc3838c11048a08ec404808f009e20b44a1837d118a24d44db881927b607c4303909d000e099c40c8863236e17dc3ea88210892000c2cf408f901201a43848707004200c4019843f20c22dac4968b39270e1fec3538697012a2074047886323161f34300868b2032217211dc7090e0e1c3c38891dd047e408437f823b103217ec3e6804f103a437c07282cd013210fc987918b10c61aac49684e100d616b4345885c848b0c3c0108c110e121c1c01880331a522184316823f10122a4c5a08a6b168a2d245a186570ce21b844318699244a207480282450fb21da45978541167d2a4e0108c11006608fc4048e2717fa2a4c9618c049c4f1c1c1138a95153219c41b28e27264e1f32608c707009a023406b810710fa3042694c7090c662fc40cb8d28861f00841878d29032e0c3c3848707167e2fcc54687790c4e2fb2694c6c70e0e1c3c9de8d29011a) (ReplayFast.packedGroup 6 0x54c20684b1001e11b423b8fb91dc603cc24c817f1e9a014c08e417f812a0564787805d001e04440de901f054e2c7a0b4c40d02b23c3c7b9816908ee069c77141699c82054e31383ea827b4e4c7a641298852062c048411fa7ea2034452411d8a36353208dcfbd055e3eb2063c4bb01d5030631c86a70511019e13986f280bb003c0b3805d1f7217240f0811f023501760b3805d00ce252c747406780ce059c00780c10b8a0782060c05d02ce070c7a681690279019e08e8fb5092e017425f8167001e368c6d2817f0b5e06d40ef818702a63534060806702ce003c0bf81b503be054c06080c70eba0e1c6d28da300ba061c08e8fb504ce173c14b82951f5a3a6416d8128836b01740b3894b0237070c08d415382fe16bc08e8fb5092e017425f8167001e368c6d281d7030e3a3c6a680f702a6019e168914308ba01642668fb300ce20ea0a9cda51b46003c0b3805d02fe075c0c38e8f01ee1d741c3811d1f6a125c03582970b9e3e1c146829502a5061e4c08b4f21b105fe02e81671296003c0b381e103863d340e281e300ba3a3c0b48f0f00fa088a0a9cfad1d32431c7d5411d80ba059c4a5805d02ce047409ecd231e1d0476747816901db146c7a6405d81da017408dcf4d1d1e05a40a98f0e81db03b47d98167001e022a02ecee30386059c02e8b591e1e4ccc01c405d9dc6017478783ed1a6e00e202ec0ed1f66017482f40ed82ce003c076840d082a024474740ed9dc6059c08f811b01da01d408e40ed81da11a4079813d04ce5104699413d82ce01d47d880ed1d1e019423480f31a3e133c41b813d03ae0e8c07680f3012a368c6d2888502fe3ef415d886b001606ec0db8fbb1e9a3dcc2c98f6882ff17141ff413d82ce4a747b981a702b23c3a08ecfb1013e02847b9834b1f55046e08f8e8f1f5a3b8c08d84690f1a20ec44981871016099c1358f8704b23ef208dcfad1d1e11a404a816722b646243e08e9902fe3c3c02d813d1e1e0194018811b023a3d347b981b508963ef432087d11f6905fe0b48f4d0fa2146c7da411f82ce003c8df40ed893612647de8b751f7502ae007808b1f66146c21e91c3090a3ed48d48f871f5a3b8c13985e680ef252c7714067a2b6332a007c0d701a603544b681091dc63eb408f8f0f001e097c01cc1a71ee5003e007878d01a6035406b896d1dc6040c747803904c6042c7dc80ed1a662ccc0558fb31f6e11748bf400f823e3c3c06980d501ae25b477181031d1e003c03391890f8605a47a6851b00ee3ed208fc0d301aa035c4b68ee302063a3c01c8263001e3eec13d86c50da2019c0858fb9019e368c6d2811f06123dcc0dc828302fe07dc34983af043a085c2f285f704ce3ecc2348d3310360f7a0bfc0d301aa035c4b68ee3012a040c747803902123eb40858fb9001e3eec24c806701da3a647c387c1140609cc3bf82af0f163ef459980ab02fe3eda141c1091f5a034c06a80d712da3b8c0818e8f00ce042c7dc805b00ba3a647c38fb30f8209cc8e38d3284c7003c13d86d102163ee41318f730aae1c94394857701fa3b8c0d38f0f020604247d6828300b6017474c8f87054a3ecc139846914b10a0e13d82631ee603f477181a71e1e047c0a2426384f6034ca16425f84f61b1436880d51b46099c135825e801f003c7d9810b1f7214547da80d701a603544b68ee308d20ae2007c10b1f72003c24d849704c63ef212fc25f1f55003e13d810b1f72003c28a85171f6a3d3414881031d1e3abc82782828523059c21a816704f63a3c0b48f0f023e24a2141c29f113a3dca007cfb1019e035c06a89eb1f5a0ab407e8ee302063a3c01c8065012a09ec03380ed0a2a145c7da8f4d0376003c3cd825502d247e474c8f0f271e07dc08f8bbd1f6d09ee08180fd1dc6042c7dc82831f6a09ec03380d701a6035406785c113d60a4415a82b91f6610cc15185f71f6e05942d6853709e90ae60858fb901da108c41d915b0fa10ad67d68f870252471c0c342a3877e10cc2fb92408523117413d80fd1dc6042c7dc84651f6e11a49d68fb2851317dc74c42838a2a09ee06b8da31b4a01dc7da8221884e1464288893680ef034c06a80d71f7625b4771827b1f6e088406980d501ae25b477181091f5a01dc06980d501ae042c7dc896d1dc6040c747849900ce03b4a20889284f7042c7dc81091f5a034c06a80d712da3b8c0818e8f00ce09ec4dd8b3284f7035403bc26704e609ac03b8f868443042c7dc80d708ba11a49478fb283eb07d4803417f88ba11a44cf83bf1f6504a67478e9907fa3e1a03bcda91f55019e13d810b01ae019c30981030441019e13d80d71b46369414182891f6633f41de817f0bf6115c30b851b0a223d34081806702123eb2033c06701fa3b8a033c10b1f723ef415782d31f7606f4033849b01da035c6d18da5012a4534345885f1f6219ec5b38fab122601dc87281291d310a260858fb9082a040c74742838a2a09ee08581031a99098e05f8fb484b31a447d542358a2e3d32110ce8f1f72353420a8cfd1f6505d64088e6e8287082489c40bd84f619143eb4063a1f60eb200accff01d500462af915922fa1c2403181431a42044c00886650eaa005405e414382ea45f42af82210022456438486af0ee200560a1899b00c634f450d80150ffa41ec9458bd6844305d42af91590e121d6c1fa83550ee2))) (q (ReplayFast.packedGroup 6 0x9603a8025189501d6553820d0f42313a012c633004a314403b8b5d0dbe1bf4453887f0022314c7728c4f0156313450c8aa6804b314403b8b5d0dbe01d458180c50caa03dc62586d7004a468c37e8205114204bc2e58ba320b215dc61f8197193a0d4a012c0f7189601dc5ae8c51004a008a07bcc5100ee044a076c07d068a07641ee407780ee2e8c6278c51002203b46298ee51f3618f406440ed81da313c03b8ba318a226440628655118219646098cff0c4e1d3c9668c4d06b20de436e90b519ba491a062cc5100221adc36e8c4d0c4e0312076c07717463144008866f0192314c07686b70dba1a0462640ed8192314c3788c4f00ea2c0c46086590dae304c313874f189a1b747d786fd09de22844558203216e2054013838905f608143b040c986c218c2062cc4b27c22a9a03bcc5100ea2c0c0418c5300ee42a2055c6271181020e176866706aa0dc464789d10de233fc0e381d114d101de450812f216e01d458182fb05fa08143ba8251069a0d6403e8337146101d61338075154e4a2c3f588730c5a18cc92d8c4c80eb31447118c4b0c4e313436e86fd114242dc9458aa680bb18b460d4047941208244fe40418af2180a01cca67159e023c99640199e0e3c6c1258e6c8027009c735400f8b520f2a003c00f081a00647478013000e3edc02e842108363ee47d980f727ea1e1c41e873a801f00647478013000e3edc04d81591e1e01740078fb300723eec24f8041082a3ee428d8f4d022206f403b86a7203e03d47d6404180723eec0078fb302b23c3c00c8e8f0026017403a904f0f064fd49568fb901ea1a9c7d640398a2a004a007c1591e1e006474780650026001c7db809b00ba003c05f8fbd094200e47dc80f70a2a146c7dd8f4d00ea04440de879f226240bc8c0823b0f160a9c1578fb11f563eb41cc82f304ce0a1c5998ee28073004c076800f00264fec77184ab000e3edc05f8fbd0942006474780391f76170c062403980323a3c07781591e1e05fc01c40198252004e0098fb5000e3edc0ac8f0f00ba01047dc801920663a3c6a6803b01ee04f200cc0411f72004c2d7801902e602aa00cc0411f72001c7db8fb5093a3a3c6a680188083172400981c3001e05dc0f04019800e3edc0ac8f0f00ba00ec07b811f01063ecc3c3883d099a1174232869b1dc5004e00980071f6e3ed4020879f22ea131429b80191f7614fc7b981c121a100667da80071f6e0edc24e8f4d0026032420180410f3e45d426285370bf6003c0e3804700323eac0248fb10696214c7b9404989761d0498b40479f6a001c7db83b7093a3d3400980c9080601043cf9175088e17542628fbd0bfe18ec02382df1ee5011e0038fb7038e45d4262853721a101060038fb71f6a3d3400980c9271e10341db849d00820564787811100d6026c02e800f0fce50241c6829f27f206cc1818fbb1ee63ec40d28f87008e0124223882f0ece07bc7d589a71b0616948684049801e027c46a80071b460122064c1591e1e04440038fb7076e127402e800f1b46207c4119175209e111ca04838d053e4fe41818fbb1ee63ec404f88d50093244c0cf8e4d1b060e7439f820280833d347da80071f6e0564787805d1d1e00ec0248041271d012602481591e1e3a3c01d80131e9a04440038fb71f6a0edc24e806b013601742068d4d0b921a5c7de80c51f7606f41c686a30f3e1e9c0f5917523f2111c20189130cea407c07a80ef1f5a3b8c1439290818b05647878111000e3edc04d805d001e368c6d2811b08fe11ec23e80771dc603bc80f90e703763dcc7d8938b1df501260ac8f0f1d1e3d340038fb71f6a127402e80491f65004e0ac8f0f1e9a001c7db8fb5093a017422e80131f66119c77189811d1e012649880491996010641191f9209e1e1c46c87e680273d340628fb908ba3ed40208ee30192004a08dc5c325fd032607781591e1e04440038fb7093a026c02e800f085a172497f8fbb037a01dc80f40418082031622e80071f6e119422f8ee30d363eca03bc6a70d2e046a020c7ab1f71001e0208ee3000e12a4238843908e9001e7dc80071f660174062877d27ea3a3c0c58076818b001c7d990f50f3a1f4408e8fb480ef01dc020c0071f66056478780c90316054c7da80411f7203cc23487d1092e103c0d3915b1ee620ec12180c482a70324094c00f02510326052809502b23c3c02e800f1d1e03bc0d38f73019212c41e285150a362c7c7dd8f4d054e04440de901f094e19047de40c99d1e001c7d981591e1e01747da8931173a1df487a879d199603245e387e7046901060c591c0800f01040038ee2827b19dc041411d8a2a3eec03ac1591e1e017428d813c8083003c65d400788660564787805d000e047428a851b1f763d340de87e7209e1e0c3e18012800f001c7dc84a908da11d2003c00700272394747400782b23c3c01c83bf1f6a054c079805d02b23c3c02080830f0e20f424b877d21ea0fec00981691e9a072428b8fbb0a2601ac04a80a3001e05dc9998075096a03ac00382a700163ec203acfb5092e01740ac8f0f008203cc041877d00d602547de80751f620aec005407580ba0564787804101e6020c3c3883d2312368c6d2807506523eb42f884d31d5a05942c18a2882d30174757904f092e0a7c1c68f731f7648b41874153897e23946a6411d8a2a3eec0b4840d1c82) (q (ReplayFast.packedGroup 6 0x48d44fc4287830e27ea141c4351c8d046e085811a850315dc325427ba2021c1c97c862f0ee5018637b806084eb0b3c173426b8a2225c2131c13b09e2065c4b993831409097e2b6827304ea49ea12cc13324ed091612c8a7d048a2a6411a852f119627da0b8c13502e1096611a8529151604ec1228a99046a2a3c29789f7076a2a34476825914de2a2432e824284b3295c32d8a94848b112411a42438c6607c211dc00d03e108d654b9235151500163878004844700dc575421d862a303a0fbc1f10c662d1c91a8b3c83e307c460181f717260d8420b852f144507de0fb81f1043a0bec3f28c0320021fb4434823504762d0485082228477300c19c85290432427c5fa807d06b216e444090d6846b07c410e82fb0fca428411a833913be3d94783423583e2300c5a082239522372c3168bfc843b0874601822316820d9410282ed0ede1dd4548804d04a24ed41a68e990ffa0cf483d88ef1445088e1028339152218b41048aed05da1dbc3ba804d1cb508768228aec83e307c460041f78ae22f820f8cc0313be31fa0f7c6711eed07ae9738b7683bf17dc542876e83af08bc61341d186f225ba0e4cc6b1d15070661b8947266d069e3828f28831300448648024830f1654753852b030e16542ba85270675061e293865082b3283409b8b0a82a331bc1068aba827f08345004129936e3402091c62708c63e3497e410f87aa0b0a079c5f7079e00d206dc6591dc102ee0a5844281532aac9458b068033373c7018d571add003633186d70eb200342fb80190af20a2c5a6872b1a1a00140c340198b8a003431a85070eb200640ee916b075602ec1fa83a102461d6433180190c6a0eac006850703ba45ac05d811f213a43a41fa83a10bee189c05480f3081634e42e48beb01b503ce00c800d0c6a141c0ee916b0176047c05487590cc60eac84e90e91ae634dc1fa83a10bee136c31f86ab17d623dc06dc67f15d22f447728bda81771c247898bfe815318cc31380a7003218d41d58663001a141c2fb8759213a1724355866f11ee02a433f8b3915ed02a66058af3152e022e2ea8e3280331b5c331808b0176003431a8507003202a45ff8cc28153136c99c4019811602ec00c80a88177343c006401990e2433c2c4801881531b5c006808b0c6a141c3318bff004e1732045c00d0c4e198c3ac808b0d5602a410990070176262c0138d00817702a436b8663004e1f22054c6630dae02a41ab87c881531d64331808b0d56003431a85070bee189c31982050382427447b80a90173063433f40a98c6a02ec054408b801a1d642d785f70c6a141c8ea86990cc6189c9d780b901160fd4147835681772f3c1b3408b8e120624877918d104220cc3e688190ff6202495a84691282054404c80f300d23cda036c9af130a1594770400d8c660032018cae5181e50bc5cc400d8a56003200cc5c70b86136c27084ff153d003600c91ef001a006468f802700321b5c3ac81090cc618d404880308083305460b81a724ad003600680190212022c1d186630dae1d64018c0790b8a1caa006c01907320e8c05d86d70cc632fc17681090c4e1d642fc93af0d8e1b042ed8699001a30742de874b08b22674036814106620f4c78f8c3c8033198c36b86350062075c0ee80db012200640118041117e1384094807d021e28cc1a185f9051603a43668fc322860074650412980f24e2a087c0310c6a036c3ac801900460504313866309c21aac3378041117e117409181dd0122075c2d783ad00fa28cc1dc858f01d20b3456a8e9915a222342c8865113e6043c7b18245149e06fc2c6836514a5036e33186d70eb20e5c1d08cbf017617141fa86c7009e17e4941847721be358a05dc6d70cc632fc3ac84e109b6171c11240198c6a00c40ee80910c4e029c0eb86630dae1d6409180190d56138426d85c30b8e01e408f938b133a4ce405d8d2f1d32447406d8ae5210e255403f940081b73f5c7d3824b1d5102ee5678ad314ce19c40f840198c4e00c431a81dd0122029c337801905920b343ba8e99159e280453385d50266193200cc03103ae189c09180db170e198c31a85c50d1e1d6486f81dd012201e408f8159017605041988129003238f206dc0db01ba1a3a091c1231a7e3a243ed41238e0e198c36b87590d56048c2e3938a80631d6433180310d56470436b834900f224cc2e640318c4e1b5c3ac81c10e0e1a2434380310046010400b88bf183a33544b68b0915aa17c445a40318c4e07043448663039213ac07e8103069200c42fc8d5105163e8411e8beb1d322a8a018c6630c4e070438387590dae07242e2872b01fa1a1c2f88031116a2b52018c627038218d464d81c909d6171408180fd0eb2198c2f883490e0e1b5c3958635027e009c19892570061072631381c10eb214f40ef41c18cc6262c44181de8153070454b403197b22bcc0548be70cc600c442d41c185022f620dcd3e317e100c600e80311ae61e420dac2050c05067e37b933e830f138433285f70c4e3fcc02b8dd082ff00dc5574173a796294c1078a7282d3484c56482091645011e4f8804682b31994246834302a703fc9a5413d8afa438a097c20510d904a61988d04823f1b5c677411d9f521c041ac86431151044667f84c119b903de67f874f0cca1aac1f39178818b19944868e9b12ca135c5c840ab844e001a03ac96b1d51) (ReplayFast.packedGroup 6 0x293432d909681330cc42bc81af013228741aa866d028208f43848e59023e088a11ec099143a06bc521819706d2047c7b88223949204fc68541af866229340068a490ba6195c102851e813713ac33380b11f2502661c38a3903c635540068a4d0cae292204bc00d0051024e70b87010125025631381528127026c11180990e9a1b9c04a8093012e06bc4c683c311b506be16d89a912a215a446e40978a5e088a04acd99012e025404c8187035e009204cc099012e02540d789a4813714a411140998126025c04c809b12ba0d443fe880120f61ed46ce89c3001a275490f89088137375c111809b01320a12049c0930a52024c11e89e71b420c3c444423d801a275a049c09b012e024c11e8291136626846c488550f6e02543fa430f9006375a148c52f05220b6c46d82db0ac2026c04b830f0a8e15243588d690afa026c04c89a5079619bc6eb87ff110e194c4cc430f812e21543db825885b704ec66c42918a5e23744c681371c1e375a11ec093139226a4297802511be04dc66c40938126088c04d8099047a273c4e18dd7050b1ffc443884b0c5a265211ecdb70c661c2404b8095047a29bc6eb88010f6a1fd462b423d8caa1d5c57d8355028e0bb4382862d0c6e1c0c03e81230b3209d40e28b6723ba05dc8bb42239342025c04a81af9b761fd2049c097012a088c0498dd710021ed43fa89a08127024c04a82850a5e375c3fe907b2516234a049c56d012e02540d786e7012604cc09d88db122e0cf41aa83468447025c04a89c904462474537897f0ae6499c29788de8447088c04b80991e79088e1048900842f0db464441858aee257a0c0c37505da199c595414d8cca46e20a2cc7b0539048e33382ed15e1010601386670f760102086d1fd054901c633382ed19f101b637b81610521011617a86f7004e005447882ef14d901064b782a4805300043dd86f1008200d494780290057168465789c68053000401a8029002a00ac0868101008a1a5c73989c0808b17dc009402b80021d3c383802b004e15ec2f0402b800200a401a85f700460f44331874f0e0e1b5c02286ab0c6617c497b812300da166c21a8929066200aa036c001138100ae038802a808b000401487bb098222144e04035808200040228d03028a05b42d08635005218cc03680150e9e1c1c36b85f325ee00d42bd83f506ae076429a404580da189c02280410002198c3a787070dae0dc449983f5029a1aac2f9804900c215ea0a6c74f00521eec37882da828b176c975406d8002010403683710e9e1bc4383893307ea05144e3857a828b057c0f1406d8de2198c2fc86cf19fe189c036816d0177145c19a406d847a44246a840458052042c00a40418052005431386630f761d3c31a86f10e0e1b5c3f9840b006600842ed83c70bf2085c0138041139a0cea020c74f0052189c31a87bb081600cc01086630fe6176c2fc8217004e1c1c2f084c112de33fc355900712da4f4a000c029002a189c33184c119fe1eec3a7863519ba00043f9840b1c8200cc01085db091217e40588216800333fc26080010f7625b2015cabb17be2aba000c029002a33fc2608cdd000218d431982350dae1eec0158a350be21e0438383e925ee0102015ccff19ba198c0364001805233fc2608cdd0f761d3c37886d7000225bc34c94190e8602ec24485f1146a143c7f74001800200a467f84c119ba00543dd86350e0e1b5c01583e90be228d497b8781008305147fe8103207a0102000c02919fe130466e80150cc61eec3a786350e0e1b5c08486ab00560f441f485f70be2004c97b81450772088c00080450276166c5c78daf17c9052e4b7801280db0af4244802b12de052a015c66319fe1bc438386d7057a12442448729227e052c41582a0805300a406786630e0e1b5c01583711ce6274434b869919c213cc19b830e805744f4378806d005606040c2402b8e9e1bc489e806d0056254c08e89aa80571bc489e806d0c4e00ac4a7905712b500ae378913d00da189c331809d005605344cb88fb0dba36bc8c28919040a0c4e0139348829b1d3c131406d8c661d3c4da8263134500a689e8635005218cc313806d139626248e78976805324540138903019e006c31a808d013a198c01593490f7613b401680290e9e1bc438386d70be6189c2fb869920921d143a1814d0626143c369406d8022008c10286b70dba01b219dc6a71a31071e6898d150e55031e0e380c686530fac1f8805911c507b61ec81ec80d301a49dd40b5816a02dc0138760862b0bb410c430f874216f20cac56f041a19741ed8194861b00448164309929631cc15242f39a9e41aa173c35528450b7e36a85c50b750b6e4ba85f4806300c405342d18ea216746ec42cd96f203ac3a282c10d5501c60388d7b0496092478040678496019a161c8671d490aee74c867f04890ae62418e38856b19642b28dc3201d0a8e4f182fc853f17445284297a52a115200ac7bb0982005214ac7350c0505d60ba929e852326dc19a41ed8276064e106830103da064c3f6428d851a2892147d0151dc21c34169820510064c9414e428d851a07c49618288851b18cc5139235144104d632e856b0855010e09a8042851330cc1444287851227e40088563050d0a261468a0112460a2414789fc851b18dc122828d13f10a3e32b89fe851b0a244fe83d9248627fa144c6331402))))) (q (q (q (ReplayFast.packedGroup 6 0x25631a862716a208fc6c985db0c66000c1a0808d009a00340118ce301da001c0538cdb012a1d3c35288b91d3209445678aa315a619c415a40ed8d3223dc15d40959b26003404686c70cd61b5c35582930af61caa046c66b16a20c4a031c19301aa3192001c00d0cd61b5c47a83550eb60254001808d0256018c10b857b0449018e33582ed00c624340768e56825719ac1768063121a025409582eb01623e043b785f7091104ae00188f50c6a023400682170245023633582ed00c6243433780030c6a03b431980950eb60d5400686d701ae12e405b800505ca1cac04681df16a2401c3ba8205025601f433f8359037218c410e40b79a02401c04dc01f016e0432031c63505da0d54006866b01362d440318c21030a035c1328d0080c7000c176875b06aa19ac36b800503ee399419b806283ef026c5a882ed06aa003433586d7000a399418282a0830b18d400689ac8173040487d40038c66000c73f807c8007061416390f70006495404d8b51030a003431a83550cd61b5c3b785f90d8e39946108264813717dc3d5876e800718cc3138185012a03b43ad835505920e141a280030bee02e41fa888320ba026a05cc00301da18cc0ef887d1b19000e3198385068a063c31a8633070a0d140fb86970dae02e447b80030a3211821c2c0ed030a0b2403e81c507090a16026876e83ef19bc0c28627223a18cc31a80ed0bca09140fb828500fa001c1ac8227014e18c460442858c6639fa0c2c2ed0cd633e433582ed0dae18d41aa82a1000a3994486800d01da189c441850d024740f403e40958c6a1d6c33586d706aa1c24395828501da0bb409193d30b3e0e3404a41238eb619ac36b83550e121cac0918275050a0e22091c00d00fa18d481e40ed8eb603b463380ed0dae06141aa83730c6a0e2409140ed91ea0f7400686d7270a0bb41aa866b0af60bac058810d0c6626dc076438d85da38fc3ba4389936e43dc44d438385da1d6c1aa866b0dae1dd4301876f000a1cac241848116a2401c486436f94fe0dbc5d2863306e30dc400b8baa86e30dc41bc8a7f06de00a45d2437187062eac5d6873506f200945d683890afe2e842be838317560dc41c68017174a1bdc01186350aee438c6a489c4871b0dc45d4838317560de40088ba7217a41b4450438987062eac5d68371159a08a21c1ca7f0c662e941b7c20d1db20dbc20e437994fe00345d2820d0a522eac38088a110de00345d285b717510dc63138ba50c5a23245d542038f761b540138e4504050dbe0b3837117560dbc3178ba70dba101a1b7c36f14fd0dc653f863706df233c5c743698b562f2c9ee4367806e296a1afcc87017a2c6a029c1a500a6364a1aec3730d12334a090cc6102422eac1ae80250ab6203c8fb435d801a31643c78c608243318409087fd20f64a2c55741218ea64cdc9f5835918ce276a049c6d7024101a6049806882f3024c0bc400b8126002a12ac09304a907a604981e886a3024c928433b812639f2065c09301950c1e049858485ff024c43542d78126458215ec09323c508ae98e8e1c834703a43f88409285503b604180ec820b082499640d58276068c17f409b8cd6001421b405d8bca017410c926901aa1cb404d805d26821a74875933506861d34373822b0e0a1a841668105039108ae06a851518ed035602e926901aa08ac32f8dbf10ee1fbc180852f09f908ae02e822b0a5e281a115c7050e5a017452e92690bca08641a1807f11ae3a2a06ac62d013601742f28bb31626083c10c8ab705ae2cda062c22b1d4d026e297872d0a520d0c02e926901aa00441ec83cd108e21cc2db921d16290176373866700ba026c15e82ed06aa23d406286870d1232ac183896d03b20bac16dc10d06090af602e809b05b632ac15e42db8bca027405189ab127e26c4394856d01c2154215ec72d00ba0d0c20685e50f76080a143c7050cfd080e04d896f0cce30ac4b68cdd02f60a9430392410579026e3739373089a026c45f8cab1dfe03aa02ec2030e0a0172101c2030e0e0b7a101c707004e15eca11405d8e5a199c1a1840d0e9a1b9c36a805d0d2e47142df84ad09da009c2878203067501763968343081a17941f587bb0a5e14a402e8667081a1d3438386d50a5e009c0eb893f0cfe011411040d583260d0c3838a2f131e2a941ee807f01aa0a1c19c89d106e2188428b832a850f2a945ad82db0c5a310a02ec1930dce00443a6805d004a2e843d790b7243e2a9202ec34300ba0f6400892b880bb064c508862d0e0a017451f80ab050d0d0e0c9834306a2059431b8c7918de2aec293927120950d6e43990d515750d4631a844917e10d3632d8e2a836b06d476c4343868605941a39235154a18bc106838318850d2e91a8b00868f48d462043438c6a48d45ee433d8432180a19ad235188909fe91a8aa4835306a413f4193866a064c63e4335a46a3122199c70111420c3e85b90f085b7089c9bd820d0861064e3198c7118920b6c47f8abd0c6e2fcc1ec8193026e14bc52242db827631f49bf8157196509be49e833304de3e5a028c10d00a10a461068c8c850b15dc3df423d83b207545bc8cd2844712b472f41af8dc63be209fcc91030e320208fc33101320044526811f1492195c38687ef027e0c0208fc92b01330034524813f001a292404c8a2d149a1e6451c4099866202645068a390ae2) (q (ReplayFast.packedGroup 6 0x17943968291032a0c0461c87ed0f6a21240d58777032211141a14153823a31840a9811d0a5e31820a9c5e50ff228dc556820d06021fb43d6926d0c6e05920a5cf110049047606d80190dde052c012836f0e9e04720a5c0db00224322095c011124504a63dd805481b7036c0da8cd50dde4dcc67f8125917e19940c3896d250e135206dc019002d03662e885d5191902360c58afc80db24f4137848b1dd5006600c80030119006604680970031008e3dd86970061006604680d904fa008c37786d70f7601b400c89bd07b9006604680d904fa008c37787bb00320f44313803101b619bc37d88a1114e42dc421887f024a043c4914125a5161ce41a5830b15ae12dc054410f86ce196c2a58aac81e712d403640dba46a2d8206cc08d001a008c509897b124503068378700811b0364011872d011a10341a180c10e02020c45090b701da1584445923518ad030606d80c102262dec37c8541230503b652f82fa81b714b404640d98a4e0232060c62f011902d69208328811b147404680b50e7a1f6c340868d0dda180c03790f706aa199c17692551a32060205ac08d0a3a1f6c34086ed0ea60e7c018408d8c421472036c707064649fa018c7530e8a25945c840238b4200c403689d10226008c0c380110c0608148d18b7d16be2b8c865406d8ea615dc4af82070d761ad414085570e8e2e4478482ea8063008c19e857700622e0a031cadd1e76315a018cea70aee352437784f90a4a109c4e2402380461b5c3a988750a5a50646338375006a00c42bb89670bb222d201ac6ef227600aca1683c91be900c637786d70e0e0c8c4cf40238046061c37c853510ea168427c86ef0dae1c1c2f98125116d008e01181870df200c41f285348063008c2bb86690df217e436686c1030e14d42d0888d116d004e1b08027051d00060028003002617dc0068001006a005a000c005001a000c3138633002600040189261014e08146a58341000e01b45ab80db1711001631980030026081431380051a960d0400b8007014e01b45c6935d1675001600680030c66000400982050c4e0234031843f0666029c93082fb0fd61fbc85b88870e1a203c0028c3d0cb2325a002c0b5185a00145cf40b5a6222f22046ced9014e27bc4f4800512c1018e00186330002004c10286350c4e018c17b80f307ee3b640468c3d181e2254632408d814e0bec3f5887f011a2b943388dbd021e30e2046c6e10c0a17549ae8bc880c7189c00080130bee084c0138b550be6085431a8633000619ac36b8ac3033e1c3c3fb80631a0e250a031d307025100060008333002500c62fb80348003189c31980a70062000c00985f7040a18d417d87eb0fca21fc800800117322f2454385d5119e287403186e10ce248f435986050afa1512031c00d006a2f32002c6e103dd00063198013040a0bec85b880f006200142f98213042a003436b800125ee03649888062806318cc0018013040a189c36b8d4b0682001c00b80a700da2cec01387e90f9639140188cda80db089c9a98a86806300c405580d516c900c606a8aae80530bbc9ff40138052001431a86330c4e000c006866b0dae004c03680b50bba354404680c11a82009c280943d040214d440b818d217e0df400b87cb128a00c2060c2a505361c74394825b0d564224246408d80da023205ac06d004e1e92036c0130052001431a80030dae027405980c101da2d446c985db177201b436086cf0d9a22bc0b081a280db00a40768d930d821b3c3668b51000618d406080130c66189c006866b00da1c6c394848119d214d497881d3263501b601480b3013a364c5dc86cf16a202c400286270cd604ac01380b519d201b2095c66b0dae0e9a076c0270052120c060809d146a000c3198013000a189c1fa86a5117244740cf81c51bd9030601480050dae03040138e64818318cc0098003002e1f2c1be8635009a00a400286270cd61b5c0608d5f0d4a0a4c91b872b08f20d047f18fe51ca63f7c0718e9c8183189c33580c1223a22e424940c18c66004c00180170052189c053800d06823a645698a79150e2b0456788c70ce22fa40d7857d198e2aea009c74f0052001431a866b0dae009c37787bb0d5a004c15c80b11b261b341e483691cca0b32009c66b004e1ab43dd874f0026052c34c8b7080eb169c0b640558e9e45e40e886aa8053030402a86270006003433586d7004e00a40f18f8d02be33a403a8d930d9a1b1c367872b117a15ec13a87f11f9a4d5c110822b0ab901d602a8f8d001a00a401380c10c4e19ac3d287ab00e9030600680030c4e015435288b9223a078c7c680c11b261b3c4db88bc8183015433586a50e3a0a947c68ed70e1e1b5c2f880591ad613dc56140958f0215ea03ac1531ad501563198003068219ac00686270c6a025402a8075278a01340094095a23a0f041208d5f11724cc203ac635001a008c319862700aa001c0f5807507a205fa046c6a7002501d600380a7044e03045a38b57098e0b0a02ac6270c66008c0538635000600342f2826716a2364c11f85db0682001c046804d19c603b402a8e4112ae19fc03a82111afd015631a862716a208fc6c985db0c66000c1a0808d009a00340118ce301da001c36680a70cd6025409586ab00aa06141138b47067e3d7a0c2c24514ea3d7a095c71b0e9e1a942aa8e990afa29e454388c715a5) (ReplayFast.packedGroup 6 0x40f40d540678b82002a02dc00b0b821b5c0b0841308ba002c02386d50a6a145c0b3805b1bde351c0348e43077e1ee49208cfb00ce363a034c1610826011c6f787170e3e1aac0b386d718be10fc24e817f0c2a01a46da81b306a101a600584bb0e421aec340831f0b59016e272800b0daa1b5c38f8721137e1ae435a869700b6095c61282cb0259016e34b847f018611b400584ad0daa14d40b3851702c2104c36b8c5f0afa016c2d68ce5011203940d9808100d2004402386d70e461b5438f805f054a09841dd808f14be49140b44069876e127436b86d500d22a0a040c0471bd6392c6a18d67055e1294873405b88da1b5c62f87210d760c7a005c00b00b6057421c800a80b7002c02d87c7010205dc273804702161c8c38b83ad039e0782040c6d502ee50e2035c0f50101016e0058155084201ac70680470daa34d46ee81bd0d2e384415784a700b6059ca1c405b80ca011c6ee80f505fe1df4183904f0e421c8c38b871f244e1f9c1a88d7d038e016c003406b80d6002c0aa8cb508420572035c00b0daa053c2e484390a6901a68ad8a630805002e0058cb50016072c64f851b198201ac6648ccd093203e436a817d00d232f43e8915b068a0c6c18e81eb197101a600581cb193e05f46648ccd093203e436b86d5086614d41f58c5f0b5e117447484d1097a32e441b8ca9037e01a2005c1cb008e1c5c38f86ab0dae1b54032940b03a6068c09381f1081a104c20a81df07d6317c05f845d035a38ec6f3853511d212642d78e19001613420f8c161084e0584023843303e238046ff8ddd076200fc159824b049235f4231800683e3011c36a834506360c740f88e291bca38bc70a8dab092e0ab40df8179849205e20f8c047007e07c471d8de71c3236b424c81bf055a092412a41f1807e019402384970fa20ec48ad82b303de07ac6f982491b7107be0238da7049237820f5c047037e0cec16b82ad1b3d049e023940b0daa393c704851b1c6e128c093816108660d14716831b063a332c70f8db522b60cea093ce4f094638240238def28161b5c36a840d082238b462f84bd11d236d470f8249055606fc53181268347011c38b871f0d56072c0e9852d0a3605f40d141df8a3607420e9c6b50d76351c45b815502c202fc20a8d3a801720dc156800a83a338a471684131979038e0238def1962038c6f541cb8292011c38b871f0d561b5c35a86d50d7622dc0aa86130c7103e6023940b01f232c20dcc13b16bd06be8d1822d0e0242e4a0240d1835e034465282491ae1034612580d0835f011c6588d79048e367a084c0470dae1c8c38f81f30211068e0d68160832b042c4d3415d8daa0972077c0ef1bed01ce65e8cc1194a01cc65440ef808e37946f38d7900e6367a061c04701ea03bc673404b818632f40258ca4821329b410c405f80be011c36b87230e3e08643038d5d07e611fc08640c3807e00f46c2405b80b60572023c0470d72030c0d7851b0d323efa061c0c302121af40d180c302121b5c18e8195062a35f20cac0c30212011c30a8e73040a0bb40ca41af8d7a042406181a3874a0e6470d40c382120e94023862f02c21a9c34c8109281e1ae435a8e111c12030c3128e010d86104c65a40c382121b5c06182191afa0bc41ee81690a2a383439983991bf505ce3e581131071042608480c302e50606123800682e71f1436a83410dae08646be808f14aa05cc08e92dd02d20d8c6fd41098d6a1af436a810905820afc99f4109818641fa06fc10903c902860478d0a808f06040d180470daa030c36b8219164e0d2404781090d6a1af481c832d002d011e06186d70daa0bc410c804700320f7404780a1176a35d2023c6d50dae030c10c82e9008e023c06f404781861b5c10c82e9008e037e8828d7c808f030c36b81692466068c06186d701be011a0d5c1ab02c106b670481ab882638020d1c6d70daa061629686388303446c15f824102fe149c29680c30302047438088a1216e1a640ca84270309065636b831d064e145c6be8e111bf638343998168830b05542be80110dae28ec076418181861b5c36a808f164e0e946be417f8dae1b5431c416182fe14a40b0417f82fe06040d1828c830306040c28bed26e22f8a0c2c18502c218cc0c0819502fe30245f18907172906560f881610c5a09140b0818117ee2f8c0e5813515de29bc5ea4181835605841218195037205840c083590e0a01f20c0c1b9030206540d78245041a179421589691a12230c0b08a6f17de0bb43ab90d7035a19bc0a68bf88357058431981ab03e106e60d786e1030206e40b082450c6607c4106904b1eee2e5a0dcc1610c6607c412281af0bf64d6c106935c835f05841218185181a06ae0c08657107e21cc86a8244832b09140b0863302c206040f88219041a0a7c5758f650e0a3c1c09b8194834714bc0b041958a5e0a320c2c44902c106060b0863303e20914385813082ff18b40b041658a5200420b0c16102ca05fc11d870111420604445417f82c205fc0068165802205840b287011142222c0c2865b246a2baa0c2d23517c905960b2800103e105960b087011142479c0b2876b0303195c33c8be482cb05940b0417f83e20596a0e823482c31f3c0068bfb0ada0584579824504123b8432d8c0a82c300043e7415382a617940b086f502c9058608e8637153a10340a98011159e))) (q (ReplayFast.packedGroup 6 0xc58b82311dd22aea01ec01903261b6c001800d0092468c854834b041200f4450404989962b6408c8b6c808f14a42978011009618dc0b08047009218dc0b08aa507b24ae2025c63702c228bc01b83d90c6628f2024c6331569011e27e884c807f4954176827b103900f652e8ab9001a156c559403b84da30c42db8c3a80730c0c00b400b801600e4083843b001602440c5800a807300e402387170e3e1aaa01cc03b001600e40c7803f0072002c02386d70e461b5438f822f23520a94198803d014100fe01c800b0076063c00587210e3e08bc30e8602807b002c0c18140807710f400540398d2e002c21e80391c0219040108e508073002c21e81611c12103c4728dfe8017015c02387170e3e0204005803900ae18bc0244039807201a435e86d50076067c033403b808e00e46f080691b4e0aac65c80f503de015c20686d7070e0b843f091891f923494043803b1b02059c1798d1680731af439180690016011c35a8717007e095c3448039075a02ec00580470daa0d14a088e06807300fc00585a104ae1a5c01e8057007201a402d840d008e1af436a819f288a0d04a058e091bba356c0038e011c0a125415681b702f100fe35a806900161af405d8723008e1c5c36a806b1cfe0eb201ec43f0016011c38b871f0d5612ec33780690dae1c8c36a811d24fe181c7c080d1053a2b1c567808f165d00e601e800b0072154c9c380390016154c25981cd013e015c35a87170e3e149c4688fe7059900f600580390aa612cc02b80470e421b5c391871f007a0a9408686071a9e114c5de92d6807b002c01c8553087e015c206857d0daa149c29688d10e5a04741a1803d161605642a1403d80ae149c01c843f001615f42a9840d11a21cb41a186d50a5a047408f8121026e150a01cc00b00d2016c02b840d0afa011c38b871f007e022405280d1009601cc355940b0cde02143c3883d00b2099c01c803d07f2017c6c3403980e600e4023800b039a1c5c38f86ab059212ec4b6407380ae0224052804b00d2034401f800b013e016c206804709d2137c1118697054e01cc68e826723f603ba039c06901a2016c02b840d008e030c01e83f91bce361c0398cf2814b015c01c8439008e1c5c38f81f50d5502262198056807b01a40688057081a011c6f58db11b1633dc155803d00e709cc8fd403f807201a412880570c5e002c02387210dae1c5c38f803f07a210bc355866f09760dfc08e807301a2181c8f9848d0b0d01ce36b86d5159e1db4563403f80ae1b5402d80690c5e3314206800b0e421c7c65e803f01a201cc66884bb0d2e0dfc2438cc9023a117c551403f80ae016c660804719621b5c8f982191932099c0788d5908ce1c6421c8cc88073002c0e687210dae1aec044866f00720294005857d008e1c8c38f8ca5053a017a01cc03f007210b402b40398e46015c317800b0e3e0224024866f039a15f402380bf053a00e402f8d788073002c0e680cb00720302065c03b007a384c68540398556011c391871f053a01a4068805728160644206800b0afa1b5c36a80850efa440c02f81af0071030603480d100ae10346d38d9b055a35c401e826923f502fe39086d70d7602966a7831f1ff900fe032805700b601a4317800b0112012433781cd03221034023803f014a502c05f80c11b5a36ac6da8da71b62125c156845f019606ec28b8d2a818301a402b840d001615f436b86b50d7a1b5412482ab0a063f24133878504321f8c17083870072017c00b931b164d02fe02b805b00d218bc0058089009210340238def1bce37946f08dc11bd6367c24b82b108be032c0dd85171a61029634b8088807f00ec01f8e131a35022602b80470e2e1c7c040c4390d5501ae36b86d502e501a602b843900b6015c206800b0afa011c36b87230e2e1c7c355862f08c619bc97e8493223a0a7400f803300be32946c78d791b0e3e746ba8d7d00ca125c154831d0632349c6c081bb0bd6032c8ad845d07e61f446c2405f8dae1b54047811d00bd019e1a08dfa80bf08a40b4405980ae103402380591bca140c6d54059808e502c02b840d01c6140c6d8873b1b69015e02b8cb500ae016c660816100b232f4207815d199101660bf86d707d6015c02c805f1632011c005857d0dae1c8c38b86d50e3e329415280d1011e047430a8169029a1b6c0088dfd14bd01662fd86d707d6011c658800b0e2e1c7c23f80590f721aac66483f1198a12ec342861501f212543038ca9194a07a40d9896c80bf1b5c1f5845d00ae2c6464c804719621c8c38f8ca5054a1f7c15582a919522384656405b8a2a002a02bc00b0a2a0584005857d0dae1b5402b805b082a10446cb8e370b7e0044060875e80b7058436b83eb0016046c0e8405782c2016c02b8415082238dc0ae8e0080af058436b871f0e4226fc00580470daa07446f28e290b7e139407a86970a6a38c428b8167055e129469d90e71ac2088c02b824b049236146d582c50211015e0238de50d2e38c415781670016015c025806b070e1e4a02bc0471bca1a5c71882af02ce03d4005805f19e2015c67a826705ba3bf43f08d1b2312233202fc45d0e421b5c38b871f014a1bcc247826711a2154c10d8dd480b7117400580470dae1b5402d8de700ce16fc23f853519e6059c02f86f304ce09cc10f8d8680bf011c6f3824b00be361a033c0671c6e) (q (ReplayFast.packedGroup 6 0xe4c1cc807902c2051402e80b50cfe019c26b809480bb1c044548869114242dc076805d1c6a215a0a2c3930732085c4b687bd228e240c036805d124104ae1cc832124a6102410b896d134e451c0368e9911d502b603b80191c164bd4024857d0159044e0c6811d0032057c37b8c2b25da0cbc97a935f05ea4734710857d0091036e0e2897516d101de37c818480bb1c0445088431c4601742bf88b11619017638088a1216e1be478880768093004401cca3b0311006600c80db0032076c08980391702258c59a40198092044c02e8113246a04ac317801882572aa408e88570ef23152093c6ef0c1603d699c86270dde1d3c04b8709005650640778635234d033662c813b0ae2425c066852b0255033664080f5023e377c099909705fa049c3f68c2f0f6a21244348c590362480c23480cc81eb03d42968161028a2f043848c591aaa00dc6cb857702de04de1aa813681eb320407a8c91007a2c7462c414591fa03d606a8e2518b204ec07a8c8101aa30bc2b5909681eb1d440c38145007903560a780d5126603d2096c12d04f249ea0a7c03d005e31620a2cc59027f1bbc13140d5991a04fc01e856713b20f740cb81450b2e3b7c59083550152199c62c857b01aa08140144145827e00f44e88ea71fba2dfc05383590dca17541a787fd111e13c462c413f93b20f7406987bb0dde1c1c27c85a110ea3a9c04f913b01f2439209bc6650eb6017a096c70b04ee06c43d987b520f6204c180825f071d04ae2d78a490266195462c812b0e1204fc2ba82fd0fca1fb485b91910f6a203c894931103222f041a987f500d209c4590412b949200f49b88c58824f04cc17e87ed10d21ed43858c810786096401e81910b66438a08dca0505fa06443f2877b0aad046609d8a04821f19b42bc8068821b2e241b28c968213183c30c805a820f08640a081c90ab2495a021c04302b503ce3928e668017002c07940958016025201ac00b006903e6005832281eb002c72240f180160512077c00b08c1038e005869481a3002c171406180160182065c00b197d030e0058e588183002c71c40bf80162bd205dc00b0bbd02a60059384814b002c2fe40a18016493204fc00b0801026600581fc8113002c11b40878016205a042c00b0f91020600593e480e7002c977406f80161e02035c00b1fdd01a60058f7080cf002c14c40638016173202fc00b0e55016e00586d280af007c01085e2808f00640068001008e17643808011031248d402b8aad2456296a02cc5770079011e00c86270032198c02c85f9040a04740234057a46a015a02cc019001a0f440c48001023a4a5c37d88a1108600340088923021e015c09d929880af228485b80a900ae2d8c2ad8ad680af229c43f88a1216e047411389f51e8e4a2c26e8a76808f4a5c8c240198226006401c805e8033015c033805b008e0164031801902261b7c37d88a1216e0bf456d8eed0cde113c09540678226017e5af81b92749016e089852b0092016c02ecb5f03724dfa02dc1131222011c031907080b301bc023c0470c06081400c8113052a468c5c040578032044c7c28c7f10ad01260898b731e760092023c0470312002c00c811310ae19b41aa8e55007a1c242bb8de2808f044c00c804717021b7c56d9182808f002c1aa80470cda396401e85791ee2065c9de88a3040a0a12023c1130c0608148d18b7d1aa62b8c770403d80ae0034024803d00b231ba01ec057007a012402385331575012e3178160808f011c106804b007a012402b85311b66311c375816080970124023805f00950166299803d807a012402b85290131012608e804900b100f602e805700b600f202ec03d00ba0d0c91a81331e4e2a9201ec05d02c218dc02e8343007a232c5db405f801a015a02ec16709fa011c36c80570b5e055c9bb405ba46a0034620405780ae064c02f805b09fa392202bc05700be18cc396805d068628f44678ab480bf14bc02b405b807a0dbc01e80570c662ec45d7863702c207b45404057807a015c5db8059807a48d41b7405780ae3b6402b927100b23b84025c04b18dd015e02b815100b349c431380a700b2064c3a78c790baa1bbc1a68001162d016650a8e4880af0474024c7010a9e064a01ec05900b600f4024870100ae2c3c45090b725162aca02dc057007a012400c8193001a016c38088a1216e4b8465b405b96224fa452e4057807a012400c81930db64614102838300ae083413f40598b5e00f4024812b0e1600f4024801903260cd48a9865b00ae000c1a54057807a0d1c024403d8a5e050401e83390c6618dc0b0805702662bf4736807f156a1bd45524057947a1bd45174049809231bc6238d550097195c63c4049800601240538b17007a012c6378097001a064c93888f918f1012e02480a7162e197c10782fb06b61faa024cb1700920034637865f041e0bec3f587e50f2a464463c825327d606a47704049a4e2189c44c8c6e807b00f4023804916de31bc6d98c4700962c5c37a8161145619e4611887b09be18bc92a8abb0bd2029a025c13b2471012601e8113068d00f601e8049008e00349388003162e2dbc623804b032618d4371816102762aec17e803704121fac3f681a110fe21243138509014e336c358824d08221822025cc470276000c58b89b50dde189c63c80a70baa1eec018866f0c990126023800d24e2) (ReplayFast.packedGroup 6 0x3c00b81610006033401f83d9008e004400180cd209600ba00bc3550006199c00b8284807f003c01f800306aa23d4176875b0cce208402f804d090202c435586390d0a1a0c0ea80ea809b1d6c1aa86671042017c2bb82ed00061dbc303804d26421222026c2ed06aa199c150803f09ca135c0c689a700f900fe29a800f805e000c066835505da1d6c333800f09be1aac337803f05d60454014403f801e00fc07382ed0cce1cbc026839706aa14b482a83090191013603e804f021e264a01fc2ed0eb6199c00784df0d5618bc47a803f05920dfc06386ef130d00fe00180cd001e04e43f590f10ee9003e01f925509d2013447a800e809b0bb41aa8667007e49542748d0104a225340a2862f000603340fd80a70ce24b0c076403f8cce0bb402681d9007d013602681c5072e1d6c33382ed06aa23d405b8b79061201e402f85c509b10456128812e816f0d540ee80fd05b62bc2026c62f00fa01340ec92f901060d12026c2ed0cce00fe1aa80b6805f045401f8117005e241c0264183801a0332002c00527dd033600280cc81ab001406a40d9800a03620bfc00506bd0486002812082fb001453a4179800a07e2053c005014d023e002808e82ef001454d4173800a29c20b7c0051c49059e0028c2882c700146f4415f800a138a0aec00524c9056e0028db282b300146cb4157800a22ca0aac005046505460028330829f0014946414d800a49d20a5c00524e105160029260827f00144c4413d800a252209bc005139504ae0028c18823f00145ab411d800a2bfa08dc005173d045e0028bc8822b00146304113800a2e22086c005167504260028ac081db001456940e5800a243a05dc005161502860028b1a813300145734093800a2cb2043c005124d01de0028b7680df0014632405b800a2b7a029c005154501460028a66809b001464b404b800a2a1a024c00514f1011e0028aae807f001401f803d153a24ea01fc0051be23184384803f06aa1d6c001866700be15dc71290ca807f0014594803702de033410782fb0fd621cc6308df10a0a36fc1ec804b014d00de0028037251a35546304037801a001454e802f192e321c01b8b89021a1b8c5f4803d09f215dc08d4037800a318454e8c87005e19a46f8803f192e0cdc37b815f163a27b401e86350e1213e4228857702c2046c01b835907a207649ac862700a6024c9b18b9a807f001408f800502660bf43f688690f6a00bc64b8c611be200346438b1d04b2425c83a803d032204f4946402f800a00fc5c4803b005e2f243a98627014e318454e86e5159e0f84113803d18d20a8a01fc0970077001401d8005019a16bc0a9402f800a31843778f11005e148c85b803d0322203c5c185a11b9a0e2a01dcc87000a061c01e8751027e318200cc005012e05ba00bc04d124a0142004c2f900b5001600280470011001638088a1216e021c9458009000a000c38088a1216e005c08e86350e72189c7888701113e4004453887f0df22c3458386db0baa48f43388faf0c0a15f427783f725e1001608e8009010e001438088a1216e4a2c45090b71e220dbc2a78b0c802f0034004c11d010e002491a804918b642a402488a1216e4a2c5824009823a002402488568013009c00b801903b6149c33380cb010e075c00486030eea1dbc04c84e123ba02cc6bb803e8033199c00b80cb2152228485b80190c0613843ac80771e220de200cc527001308143ac90a9114e068408e80870df2181c00c8099001218e412782d3029a19bc3418ca70c61006685488a110de012460f803b1dc1005e0c4856d0032005c17683550eb6199c85488a910d2227c8008a61007a1c2402f85770c0601c487b85b90592328a00cd0a9113e400400c8359215e15f408e8e55007a1c2433380270dee13e403780f1058e0282037c2ed216645ec0b190e304d5006672a803d0e1213e400c856d0df206d422880bb00de067c0ff81090bc502ee3338709004e06d42bb805f127e13e437b82f505ee02ec3ee819d19d602cc07281e701421aa453640bb804e1c2485488a910d206d42bb90e30fba017c2be8ceb016616c425f81e680331bdc013866705da03c400c8bbf014100ee451803a80eb2f4c03a80ea810f012445680bb1146081404390a91156228491a841f06de2ab42ad838314b502ee08e8af8810f021c38088a1216e00340a540878e02228485b80491e222aa2023c635008d01762bd805e80931c04450830f0c0602ec38088a101da0124437805d02c237e4a0e80870e120474008810f06de153c55840ed90a202ee04385770e121c0445088ab0092047433c8c63083e04dc1b740878e02228485b82fb041a210c02e8161007a4b0408e8ab10e02228485b80bb05f608348a9808681771c0445090b705f6083470140ad8cda0a9438e819a810f19e4556405d8a5a1c04450886f114e012437c80ad022e02ec1a480871d1a04541e8906700ba032603c8098810f42dc04340bb822e137c0a0866d021e0bb4486813904f62992056c701114242dc453804903c604e4043c7f905f901de38088ab102a279492480c880bb0a2c149811480931c0445090b71db23c448f540398aaa00f200cc52b031a01dc00c811300720db411c40398a5a062c08981d503b2063403b8011023a00640af80ad009215f401c404980f204ac05d91d90c3e021c024806f007a)))) (q (q (ReplayFast.packedGroup 6 0x6c31b81610c661c1c38288250cfe1dcc00f801d001100a600386370dce18cc00d870700e6317c1f8801f05f2015c03540238a5e001a004c0570011002e3dd80070dce1f6c01d80230e0a18dc332804106ba18cc383803100161a64014823d12fa0dd45c88b31090e02bc03983f080531c1c00d80070dce18dc019804100161f6c01d802302c21c14332863305060a1c1ee810700e649041aa80288077001c01d80490a5e2bf2024c049000e18cc01d83eb0036306c020800f0af602a410c87051d320c5c297804b8282010c79140498fb62f0a020c0070c6e001c02080490dce006c3a78707283200cc01540498dce1c1c07c8296808323cc01dc637000d00ce07791a6805b083c17d87eb0fca221c8c881c0800f006c3a78007274e19f46a24007805a000400780110036029c01680030682001c0668033007600de32b802e8067089c9618112805b00bc00d80a70baa003c3a780110dde00b41a68050805b1bbc00d80a70e9e00b402d82270dca05cc0199293054500ce05d86ef04c6168401e402d8036029c2ea802d0cca0824019813d1b5e022c05e810d0cde0b4c7e08031095a2432019c01b014e1d3c372928b0fd61f9443f90a1211e0d644e992ba805b006c053874f005a014c08f803301560d04001811d25161fac3f28873214239bc32480cd06b200dc37789d3011500ce00d8538805b00b4000863502c2003c00d804907aa00cc00880a7005e1754020810900ee02840bf86e5257221e408282d905aa0c4433990e6808300b4000863500920584017846b008200f2024c121017501060168001024d00ce01680010c6a0584007802f0082082405080330175010601680010c6a0584017800f0212011c019c46b0f7603d401e402d819a1974016808f0066083401dc00300921e24025402d819a197400d80a724020bea00dc627003618b4066808f0f4200ea00dc01b0c5a000a00dc04d0e9e1a0400d8627005a199c31680330d563a9c007862f25fe040406780cd018a00ec81b8205008100ce0078144805b18bc01980c5001e00b40c593b2805b18b4047804d02aa086400d873d1d4e1a040b080cd0dda1c1c0168e990c1e186c2878080806718b473a402d8bde014a00dc62f0d021d3ca0c87bb0036189c31680cd009a003c0a6873d02c20b4c1ac80c512de22140aa808f208e0f5c019401b82c20134007801b005a028c06780dd09da44f401e862d0c4e04dc017813f019a0fbc2638ffa809b1cf402782c1009a0314753800f0c5a017c17780270022189c06a893f19ba03ac259848901c200ba02fc62d001e004431380d5011e40dc017404f809a199439e80c50d02003c3a786ab09ae1394316862712f2033401786570ba6013c1508011011e40b2027c6650e9e1a0431380c50d5618bc394804f137e3372027c6650e9e1a0431680c50d56135c39e84e512f200bc31380cd009a18bc1b98cff0682013c0d2806d05364b0c028404f8cca1d3c340862d19fe1cf41b983410596031435584d709ca25e4313804d004e08640368e9900a10136332873d018a1a043a78707013a189c31680cd01f6013407b86ab19ba1204238806706e60b2c1638341005e18343c7802700a1013604e873d1d4e0b0407f8c24801f013c294800d019a0134007811d041e14a4095802f0cae285a007c1870a52003c026803d19da0d640cb81190255003e294874f089a003c6e4404d8a52061c01e802f088214a4017800d019a149c53d804d0cde2cba026c02f040a05842f2818714f600f4337804d009e056445d820f0239013e53d86890dde1eec1688124809b058453d866f005e17943338027014a05643b6825125d100ce80a811a804b1794008876b22a221141ec8025019a4b04730836e801f003c0e28003216640fc3788033001a4dcc066802f12de00fe96180e48067000c0e280df001f003c0018e74801f0004066804d001e0714001804f0cce000c0e28033007e003c3a783770d5600bc0f28cd70cde1d0407e805f053603cc12883a90921017e10290f7165e0a849e9843f095e05ea026c00f00060714026804f98560e02026c0cd0cce000c0e28033007e003c3a783770d5600bc0b7868712da013410287d3008101362e9830c807f0df41bd874f0d121aaa019c00f038a000c856400f8006003c0198759038a199c50f87590cce1aac1678103038a1a1c69687488067003c08184e709b613840ca81a513020a6a007c66700f2003c0138062801f199c00181c50eb2287c2e280270109000e176800f0066000c087803f21fa02cc1cb8e5100f100fe0198003021e199c1aa80c305da1d6c03e804f03b6437c943815102821d9440240038066003c001866702be0fac01f807d00e217140348405104100fe01981dd05da1d6c333803f0d5619bc001800f02be03341aa8d0104a21db4017403f80660d54176866709d6340404d89b68067003c00b8003019a0d54176875b0cce00cc0af83eb1042017c2bd803f0d5619bc31c861109f200bc39880f0807f00cc007875b06aa199c00183eb002e057c410805f0af61a5ca0c800f02461a5c00780030c7200cc3ad83550cce0fac00b815f1042017c2bd82ed007e340497f869f08de013404489b6809b360ca13403f86aa0bb433380b8806700fc007835505da000c3ad8667016a00cc0108a6d08321eac5a986aa807f) (q (ReplayFast.packedGroup 5 0x2ec33c88c30036189c053401b8ce217ec00d923d21ae15f40bc8ccf007100ee01e800d007602ec58e80a0807b001c049803b8cb600ba01ac14302f900ce04c81731c92024a018c13b00dd00b6295852902a100ae0048ee68053103c0b0402788260582012c41502c1008e03d8160803f01fc0b0401b89f200f200cc2df0005003e394800e802b0b9c001400f8e3609d2005c00102dd00260048011030600bc005820b001e15c405d400f82ae056c008866d004e032a005c00b02ae056c00885d30ae2003c9ae8370801f1c241c3810f089e003c3378e32801f02ec087836e801700440ad81870ae201ba004c571008d001e003801b012e0054004845b0c7100260048707001e038c0058356801f00540b080090016025c0078e7306ae030457d8011003200a42d18ee08033003c378800b012e1d3c3a19179001239cc1ab80c100222bec2be835900322b8448d8bba8033003c00580970e9e45e40048e7306ae03040088afb06b240dc52f8e6114a9005600580970036003c3a78637014e00bc066808f002a45e4739903706b2058c0ae817502ed005600580090e0e038c1ab86370016025c066808f0036029c00c8dbf10ee1fbc378874f003e166c01140098016025c2af80150c6e00bc00480cc804705441804015802a006c37884c1012e008c3dd840b09f6027c89d8cff033233f400789bd0af5008e00a8161012e006c011803d0056145c01287410c7233fc00d87070e0a0caa012c00f1ce6225c3a7917906b239cc00580970036003c012402b802a008c01e8161001e15ec0b6835913a2002c04b801b001e00ac012c0a7019a036400c802480571d3c37887430d2e002c04b852f05061c1408340238de200aa00ac01b0e9e390400a8c670b4250642a6882900c1005600d8e4101461eec04b86f106d649fc08884730042058431c852f0ee60a1a005c6ef000e000400d800f005a00c405380cd0cae0054305800b028a00cc9fb816707b604d4023400b80020334005857719fe199c088802300aa034c058866f1fe6282c5984015800200d40078031019a00b40a59037040a00ec34b8699015a02c400a403b806a0004018801b0c72000433384df001604a201ac00f0cce1d3c383802700b900ce0988052806318dc04180010cce003c3a78707004e1304a11893f008a080c2bd809528323e8401a402d8002003c017863702c2054c014c02f158a233c2978a46802b009c49f801480471bc43058cff00e9007e01780cd005a021a005c02f007e0332004c08f206d001e00580070dce006c3a787070c6e1eec00e80090a1e24ba00ec0ef0815002600386e70016008c15b85250052) (ReplayFast.packedGroup 4 0x4002828902e21ea40038529000200140a0804300123ca468a828900261ba40b5808d072641545df814900060cac00e40078002001c319800f000a010c0a082191e0e05a468a800d002a1d5432a9096802b0a240b888650086297c71a8059064a425a007c0010c6600140a080431a2a0d54333801705da01f44818147003239b40e2800f20aa02fc06d8f291632009402540138c5a0002006c5290001002e000852f1f09002600085c902160e1c004808d0a5e0504021828903c2162c34b86a71cda3cb478d8f2b004606cc03282af05c2129c3f182bc80130004004835511ae01e4316866705da01f400a8903038a003c05f8cdd141e44744ac4009800218cc00082190a5e00042e4810b03c22efc57e862d0d4e070c0e280791d320cac12040058a5e0002001ce6d004e3c92000c003001600440009096800700140be800302e6002c104800880170014016800d0006023c000802a801300440008ee0800b00141b780010012432a002c0090016004c002801b025a001c01a80308037001c01940138026002c006808f001204ec0008ee6800b00240008005212d004e005800901760004445880f1906011a005c0010012425c0038667001200040098030800300040a7800b0003000401b80cc800300040068635007a00ec02c802f0cb6))) (q (ReplayFast.packedGroup 2 0x10c01680110016188c2154007800218dc003813b000200140a080038006002600481a68007000400281410026003c7368d150dd200940018f230a2233f442080e91e0e03440c0400fa6d2470404887731e463ca406b80210052102c792400d804a000c67e804a800f00040068637000d00360b28000800f) (q (ReplayFast.packedGroup 1 0x1c0028141002614a431b800f1cda000c00f9055001200140a08013001e00347364003800218dc00380050282000c1444007800218cc00280070266) (ReplayFast.packedGroup 0 0x852f0002242c00087050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40538 : (runProg 6 (evenMask 217) (s40538,get4 s40538 0) p40538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4766 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),Z5696,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,(R Z6542 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z162,Z3801,Z162,Z162⟩,⟨(R Z1102 u30 30),(R Z5119 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u120 Z2856 120),Z6768,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4163 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5269 u106 106),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6092,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7082,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z4528,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R Z1603 u93 93),Z5498,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2409,Z6366,Z2409,Z2409⟩,⟨Z3353,(R Z7356 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4839 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),(R Z5728 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2658,Z6584,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R (R Z5144 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4232,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5301,Z1378,Z1378⟩,⟨(R u107 Z2233 107),Z6152,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3205 126),(R Z7128 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4583 u106 106),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u80 Z1644 80),(R Z5609 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u107 Z2439 107),Z6408,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3425,(R Z7523 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z4879 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R Z5762 u106 106),Z1879,Z1879⟩,⟨Z2726,Z6652,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5176 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2031,Z6002,Z2031,Z2031⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4353 u117 117),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5448,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2313,Z6208,Z2313,Z2313⟩,⟨Z3257,Z7164,Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4658 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6450,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5067 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1926,(R (R Z5784 u106 106) u117 117),Z1926,Z1926⟩,⟨(R u62 Z2792 62),Z6720,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4026,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),Z5221,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2070 120),Z6050,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3029 57),Z6959,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4464,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u29 Z1557 29),(R Z5468 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 Z2351 62),Z6262,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,(R Z7252 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4704,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1741,(R Z5666 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6498,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z7734 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3611,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z875 26),Z4778,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u107 Z1808 107),Z5701,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2637 u52 52),(R Z6550 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z188 u84 84),Z3809,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1108,(R Z5127 u84 84),Z1108,Z1108⟩,⟨Z1972,Z5852,Z1972,Z1972⟩,⟨(R u120 Z2860 120),Z6795,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4175 u84 84) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1360,(R (R Z5273 u106 106) u117 117),Z1360,Z1360⟩,⟨(R (R Z2159 u44 44) u58 58),Z6108,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7088,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4548,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5504 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6376,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3372,Z7494,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z4848,Z932,Z932⟩,⟨(R u108 Z1853 108),Z5736,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2694 116),Z6602,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u14 Z267 14),Z3863,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1132 7),(R (R Z5151 u84 84) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5978,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2924 120),(R Z6847 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z5308 u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6180,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7132 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z661 14),Z4623,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u80 Z1651 80),(R (R Z5613 u106 106) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u107 Z2444 107),Z6416,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z4892,Z976,Z976⟩,⟨Z1895,(R Z5767 u106 106),Z1895,Z1895⟩,⟨Z2738,Z6664,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),Z3895,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5182 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,Z6010,Z2045,Z2045⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,Z4364,Z493,Z493⟩,⟨(R (R Z1446 u84 84) u90 90),Z5453,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2320 u61 61),Z6216,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3261,Z7203,Z3261,Z3261⟩⟩,⟨⟨(R u71 Z742 71),Z4667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5648 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6460,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3512,(R Z7644 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5072 u84 84),Z1077,Z1077⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z6735,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4123 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),Z5247,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2075 120),Z6060,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6973,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z548,Z4482,Z548,Z548⟩,⟨(R u29 Z1569 29),Z5481,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 Z2360 62),Z6272,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,Z7273,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R Z810 u78 78) 80),(R Z4716 u117 117),(R u80 (R Z810 u78 78) 80),(R u80 (R Z810 u78 78) 80)⟩,⟨Z1757,(R Z5671 u106 106),Z1757,Z1757⟩,⟨(R (R Z2582 u52 52) u58 58),Z6508,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3566,(R Z7742 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z4805,Z887,Z887⟩,⟨Z1822,(R Z5709 u106 106),Z1822,Z1822⟩,⟨(R u116 Z2644 116),(R Z6566 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3824,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1114,(R Z5132 u84 84),Z1114,Z1114⟩,⟨Z1976,Z5862,Z1976,Z1976⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6809,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4187 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5286,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6124,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3197 126),Z7100,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z599,(R Z4564 u106 106),Z599,Z599⟩,⟨Z1634,Z5590,Z1634,Z1634⟩,⟨(R u107 Z2428 107),Z6384,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3382,Z7504,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z4861 u106 106),Z941,Z941⟩,⟨Z1857,Z5742,Z1857,Z1857⟩,⟨(R u116 Z2700 116),Z6626,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨(R u7 Z1141 7),(R (R Z5156 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5986,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4328,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1391,Z5435,Z1391,Z1391⟩,⟨(R u108 Z2286 108),Z6190,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3229,Z7145,Z3229,Z3229⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z4636 u117 117),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u1 Z1663 1),Z5626,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6426,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3452,(R Z7588 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z4903,Z1023,Z1023⟩,⟨Z1902,(R Z5772 u106 106),Z1902,Z1902⟩,⟨(R Z2744 u61 61),Z6680,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3978 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R (R Z5189 u84 84) u117 117),Z1177,Z1177⟩,⟨(R Z2054 u56 56),Z6026,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4439,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5458,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2334,Z6238,Z2334,Z2334⟩,⟨(R u126 Z3293 126),Z7227,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4672,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6472,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7690 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R Z5094 u84 84),Z1086,Z1086⟩,⟨Z1954,Z5827,Z1954,Z1954⟩,⟨Z2836,Z6741,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),(R Z4138 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),(R Z5254 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2089 57),Z6070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z6994 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4498 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1586,Z5487,Z1586,Z1586⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6350,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3331,Z7320,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z823 1),(R Z4751 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z5685,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2589 116),Z6516,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3572,(R Z7749 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4832,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,(R Z5715 u106 106),Z1845,Z1845⟩,⟨(R u116 Z2648 116),Z6574,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5137 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z5954,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6829 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4216 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5292,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6136,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3201 126),Z7111,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z612,(R (R Z4575 u106 106) u117 117),Z612,Z612⟩,⟨(R u80 Z1640 80),Z5596,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u107 Z2434 107),Z6400,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z4866 u106 106),Z961,Z961⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5748 u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6636,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5994,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4340,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨Z2302,Z6200,Z2302,Z2302⟩,⟨(R (R Z3234 u61 61) u64 64),Z7153,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4646,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z5631,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6438,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z5062 u84 84),Z1046,Z1046⟩,⟨(R Z1922 u117 117),(R Z5777 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2780 62),Z6708,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4010 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1194,Z5214,Z1194,Z1194⟩,⟨(R u120 Z2062 120),Z6036,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3018,Z6921,Z3018,Z3018⟩⟩,⟨⟨Z520,Z4450,Z520,Z520⟩,⟨Z1553,Z5463,Z1553,Z1553⟩,⟨Z2345,Z6252,Z2345,Z2345⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7248 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u80 Z801 80),Z4688,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1726,Z5661,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6490,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z7698,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3784,Z158,Z158⟩,⟨Z1095,(R Z5100 u84 84),Z1095,Z1095⟩,⟨Z1959,(R Z5833 u117 117),Z1959,Z1959⟩,⟨Z2842,Z6747,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4151 u84 84) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5260,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6080,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3071,(R Z7043 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z580,Z4510,Z580,Z580⟩,⟨Z1598,Z5493,Z1598,Z1598⟩,⟨(R u126 Z2388 126),Z6358,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,Z7334,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4758 u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R Z5689 u117 117),Z1771,Z1771⟩,⟨Z2611,Z6532,Z2611,Z2611⟩,⟨Z3589,(R Z7762 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4767 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),Z5697,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2633,(R Z6544 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z163,Z3803,Z163,Z163⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨Z1968,(R Z5843 u117 117),Z1968,Z1968⟩,⟨(R u120 Z2857 120),(R Z6769 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4168 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1341,(R Z5270 u106 106),Z1341,Z1341⟩,⟨Z2141,Z6098,Z2141,Z2141⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7083,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z586,Z4530,Z586,Z586⟩,⟨Z1604,(R Z5499 u117 117),Z1604,Z1604⟩,⟨Z2411,Z6368,Z2411,Z2411⟩,⟨Z3355,(R Z7357 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z4843,Z917,Z917⟩,⟨(R u116 Z1850 116),Z5730,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2659,Z6592,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5146 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z5968,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4240 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5302,Z1379,Z1379⟩,⟨(R u107 Z2234 107),Z6168,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3206 126),(R Z7129 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4584 u106 106),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u80 Z1646 80),(R Z5610 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u107 Z2440 107),(R Z6410 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3427,(R Z7524 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z4881,Z969,Z969⟩,⟨Z1885,(R Z5763 u106 106),Z1885,Z1885⟩,⟨Z2729,Z6654,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z306 7),Z3882,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5177 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2032,Z6004,Z2032,Z2032⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4354 u117 117),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1443 u90 90),Z5449,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2316 u61 61),Z6210,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3258,Z7166,Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4659 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),Z5642,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2489 80),Z6452,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3505,Z7613,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5068 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1927,(R (R Z5785 u106 106) u117 117),Z1927,Z1927⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6721 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4042,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1208 u56 56),(R Z5237 u106 106),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2071,Z6052,Z2071,Z2071⟩,⟨(R u57 Z3031 57),(R Z6961 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4470,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1560,(R (R Z5469 u106 106) u117 117),Z1560,Z1560⟩,⟨(R u62 Z2354 62),Z6264,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z807 u78 78) 80),Z4707,(R u80 (R Z807 u78 78) 80),(R u80 (R Z807 u78 78) 80)⟩,⟨Z1744,(R Z5667 u106 106),Z1744,Z1744⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3550,(R Z7735 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z4780 u117 117),Z877,Z877⟩,⟨Z1814,(R Z5703 u117 117),Z1814,Z1814⟩,⟨(R u116 Z2640 116),(R Z6552 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z189,Z3818,Z189,Z189⟩,⟨Z1110,(R (R Z5128 u84 84) u106 106),Z1110,Z1110⟩,⟨Z1973,Z5855,Z1973,Z1973⟩,⟨Z2868,(R Z6796 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4176 u84 84) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1361,(R Z5275 u106 106),Z1361,Z1361⟩,⟨(R Z2161 u58 58),Z6114,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3191 62),Z7090,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4552,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5505 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6378,Z2425,Z2425⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z4849 u106 106),Z935,Z935⟩,⟨(R u116 Z1854 116),Z5737,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2695 116),Z6606,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5152 u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5980,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2928 120),Z6849,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R Z5309 u117 117),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6182,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3210 126),(R Z7134 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4624,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R Z5615 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u107 Z2446 107),Z6418,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3434,(R Z7568 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,Z4896,Z982,Z982⟩,⟨Z1897,(R Z5768 u106 106),Z1897,Z1897⟩,⟨(R Z2740 u61 61),Z6670,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3903 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5185 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6012,Z2048,Z2048⟩,⟨(R u121 Z2960 121),Z6900,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z496,Z4367,Z496,Z496⟩,⟨(R u29 Z1461 29),(R Z5454 u106 106),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2323,Z6224,Z2323,Z2323⟩,⟨Z3263,Z7204,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z745 71),Z4668,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5649 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z6462,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3517,(R Z7645 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5090 u84 84),Z1079,Z1079⟩,⟨Z1945,Z5821,Z1945,Z1945⟩,⟨(R u126 Z2816 126),Z6737,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4124 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R Z5248 u106 106),Z1222,Z1222⟩,⟨(R u120 Z2076 120),(R Z6062 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3048 121),(R Z6982 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4486,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1578,Z5483,Z1578,Z1578⟩,⟨(R u62 Z2362 62),Z6276,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3323,Z7307,Z3323,Z3323⟩⟩,⟨⟨Z811,(R Z4718 u117 117),Z811,Z811⟩,⟨(R Z1759 u106 106),Z5681,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6510,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3568,(R Z7743 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z4809 u117 117),Z897,Z897⟩,⟨Z1825,(R Z5710 u106 106),Z1825,Z1825⟩,⟨(R u116 Z2645 116),(R Z6568 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1116,(R Z5133 u84 84),Z1116,Z1116⟩,⟨Z1977,(R Z5864 u117 117),Z1977,Z1977⟩,⟨(R u120 Z2908 120),Z6811,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4196,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5287,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3198 126),Z7102,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u29 (R u14 Z602 14) 29),(R Z4570 u106 106),(R u29 (R u14 Z602 14) 29),(R u29 (R u14 Z602 14) 29)⟩,⟨(R u80 Z1635 80),Z5592,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2429,Z6390,Z2429,Z2429⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z4862 u106 106),Z942,Z942⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5743 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6628,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5165 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5988,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6885,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4329 u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1392,Z5436,Z1392,Z1392⟩,⟨(R u108 Z2287 108),Z6192,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3231,Z7146,Z3231,Z3231⟩⟩,⟨⟨Z705,Z4643,Z705,Z705⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6428,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3454,(R Z7589 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1032 29),(R Z5058 u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1919,(R Z5773 u106 106),Z1919,Z1919⟩,⟨(R Z2745 u61 61),Z6686,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3979 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5192 u84 84),Z1182,Z1182⟩,⟨(R Z2055 u56 56),Z6028,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6907 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4440,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5459,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨(R u126 Z3294 126),(R Z7228 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4676,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1718,Z5657,Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z6474,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7691 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5096 u84 84),Z1088,Z1088⟩,⟨Z1955,(R Z5828 u117 117),Z1955,Z1955⟩,⟨Z2837,Z6742,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R Z4142 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z5256,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2093 57),Z6074,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6995 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4500 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1588,Z5488,Z1588,Z1588⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6352,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),(R Z4753 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z5686,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2590 116),Z6522,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3574,(R Z7751 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z4834 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1846 108),(R Z5716 u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2649 116),Z6576,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R (R Z5138 u84 84) u106 106),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z5956,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2913 120),Z6832,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4224,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6138,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7118 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4576 u106 106) u117 117),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1641,(R Z5598 u106 106),Z1641,Z1641⟩,⟨Z2435,Z6402,Z2435,Z2435⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z4867 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1863 116),(R Z5749 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2722,Z6642,Z2722,Z2722⟩⟩,⟨⟨(R Z297 u78 78),Z3878,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1149 7),(R Z5170 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5996,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4342,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1430,Z5441,Z1430,Z1430⟩,⟨Z2304,Z6202,Z2304,Z2304⟩,⟨(R (R Z3235 u61 61) u64 64),Z7155,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4648,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z5632,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2481 108),Z6440,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3495,(R Z7594 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,(R (R Z5063 u84 84) u106 106),Z1050,Z1050⟩,⟨(R Z1923 u117 117),(R Z5778 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2781 62),Z6713,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4011 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,Z5216,Z1203,Z1203⟩,⟨(R u120 Z2064 120),Z6040,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3019 57),(R Z6922 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z522,Z4452,Z522,Z522⟩,⟨(R u29 Z1554 29),(R Z5465 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2346,(R Z6254 u28 28),Z2346,Z2346⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7249 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u80 Z803 80),Z4692,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1729,Z5662,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6492,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z7713,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z159,Z3786,Z159,Z159⟩,⟨(R Z1098 u30 30),(R Z5101 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1961,(R Z5834 u117 117),Z1961,Z1961⟩,⟨(R Z2848 u56 56),(R Z6754 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4152 u84 84) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5262,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6082,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7045,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4516 u106 106),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1600 u93 93),Z5494,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6360,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),(R Z4760 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5691,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,(R Z6534 u28 28),Z2613,Z2613⟩,⟨Z3591,Z7803,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z4774 u106 106),Z864,Z864⟩,⟨(R u107 Z1796 107),(R Z5698 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2634 u52 52),(R Z6546 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z164,Z3805,Z164,Z164⟩,⟨Z1104,(R (R Z5123 u84 84) u117 117),Z1104,Z1104⟩,⟨Z1969,Z5845,Z1969,Z1969⟩,⟨(R u120 Z2858 120),Z6772,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4171 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5271 u106 106),Z1358,Z1358⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7084,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u108 Z587 108),Z4536,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1605 u93 93),Z5501,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2415,Z6370,Z2415,Z2415⟩,⟨Z3357,Z7489,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z4845 u117 117),Z919,Z919⟩,⟨Z1851,Z5731,Z1851,Z1851⟩,⟨Z2665,Z6598,Z2665,Z2665⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1128,(R (R Z5149 u84 84) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z5974,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z6172,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3207 126),(R Z7130 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4587 u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u80 Z1649 80),(R Z5611 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2441,(R Z6412 u28 28),Z2441,Z2441⟩,⟨Z3428,(R Z7526 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z4882,Z971,Z971⟩,⟨Z1893,(R (R Z5764 u106 106) u117 117),Z1893,Z1893⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z308 7),Z3883,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z6006,Z2035,Z2035⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4355 u117 117),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5450 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2318 u61 61),Z6212,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3259,Z7174,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4660 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6454 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3506,Z7615,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5069 u84 84) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1928,(R Z5788 u106 106),Z1928,Z1928⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6731,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4121 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5241,Z1210,Z1210⟩,⟨(R u120 Z2072 120),Z6056,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3033 57),Z6964,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,Z4472,Z540,Z540⟩,⟨(R u29 Z1566 29),(R Z5471 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 Z2356 62),Z6268,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3320,(R Z7256 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R Z808 u78 78) 80),(R Z4714 u117 117),(R u80 (R Z808 u78 78) 80),(R u80 (R Z808 u78 78) 80)⟩,⟨Z1750,(R (R Z5668 u106 106) u117 117),Z1750,Z1750⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3563,(R Z7736 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z879 26),Z4782,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1818,(R Z5704 u117 117),Z1818,Z1818⟩,⟨(R u116 Z2642 116),(R Z6558 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3821,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1112,(R Z5130 u84 84),Z1112,Z1112⟩,⟨Z1974,(R Z5858 u117 117),Z1974,Z1974⟩,⟨Z2869,Z6806,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),(R Z4182 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5276 u106 106),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6116,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7096,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4559 u106 106),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5508,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2426 u43 43),Z6380,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3375,(R Z7502 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z4857,Z938,Z938⟩,⟨(R u108 Z1855 108),(R Z5739 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6610,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u7 Z1137 7),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5982,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4319,Z436,Z436⟩,⟨Z1389,Z5312,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6184,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3211,(R Z7136 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4630,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1654,(R Z5616 u106 106),Z1654,Z1654⟩,⟨Z2451,Z6422,Z2451,Z2451⟩,⟨Z3437,(R Z7578 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4899 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1898,(R Z5769 u106 106),Z1898,Z1898⟩,⟨(R Z2741 u61 61),Z6672,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z3915,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5186 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6018,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z6903,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5456,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2330,Z6230,Z2330,Z2330⟩,⟨(R u126 Z3291 126),(R Z7217 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4670,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5652,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2500 80),Z6464,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3519,(R Z7646 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1080,(R Z5091 u84 84),Z1080,Z1080⟩,⟨Z1951,(R Z5824 u117 117),Z1951,Z1951⟩,⟨(R u126 Z2818 126),(R Z6738 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z334,Z334⟩,⟨(R u120 Z1223 120),Z5252,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2078,(R Z6064 u28 28),Z2078,Z2078⟩,⟨(R u121 Z3055 121),Z6983,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4490,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1584,(R Z5484 u117 117),Z1584,Z1584⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6284,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3326,Z7308,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R Z4720 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5682,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2585 u58 58),Z6512,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3569,(R Z7747 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z4828 u106 106),Z909,Z909⟩,⟨Z1831,(R Z5711 u106 106),Z1831,Z1831⟩,⟨(R u116 Z2646 116),Z6570,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z5134 u84 84) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z5868,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6818,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4212,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,(R Z5288 u117 117),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3199 126),Z7107,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u29 (R u14 Z605 14) 29),(R Z4571 u106 106),(R u29 (R u14 Z605 14) 29),(R u29 (R u14 Z605 14) 29)⟩,⟨Z1637,Z5593,Z1637,Z1637⟩,⟨Z2430,Z6392,Z2430,Z2430⟩,⟨Z3385,Z7511,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z4863 u106 106),Z943,Z943⟩,⟨(R u108 Z1859 108),Z5745,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6632,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),(R Z5166 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5990 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6887,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4331 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1393,Z5437,Z1393,Z1393⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z6194 u28 28),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7147,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5628 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6430,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1038 29),(R Z5060 u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1920 u117 117),(R Z5774 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2772,Z6688,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z321 71),Z4002,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,Z5211,Z1183,Z1183⟩,⟨Z2058,Z6030,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6918,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4442,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5460 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,Z6244,Z2342,Z2342⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7238 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u80 Z790 80),(R Z4679 u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z6476,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R Z7692 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨Z1089,(R Z5097 u84 84),Z1089,Z1089⟩,⟨Z1956,Z5830,Z1956,Z1956⟩,⟨Z2838,Z6743,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R Z4148 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z5257,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z6076,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R Z6996 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z578 80),Z4506,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1589,(R Z5490 u117 117),Z1589,Z1589⟩,⟨(R u126 Z2377 126),Z6354,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,Z7332,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),(R Z4755 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z5687,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2598 116),Z6524,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4836,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z5725,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2651,Z6580,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5141 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2914 120),(R Z6839 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4227,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6144,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3203 126),Z7121,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4581 u106 106),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u80 Z1642 80),Z5601,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2437,Z6404,Z2437,Z2437⟩,⟨Z3422,Z7517,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z4877,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5752,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2723,Z6644,Z2723,Z2723⟩⟩,⟨⟨(R Z298 u78 78),Z3879,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5171 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z5998,Z2024,Z2024⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4344,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1439,(R Z5444 u106 106),Z1439,Z1439⟩,⟨Z2306,Z6204,Z2306,Z2306⟩,⟨Z3247,Z7157,Z3247,Z3247⟩⟩,⟨⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2484 80),Z6446,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3755,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u93 93),(R Z5065 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1924,(R Z5781 u106 106),Z1924,Z1924⟩,⟨(R u62 Z2789 62),Z6717,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4019,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z5218 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2067,Z6046,Z2067,Z2067⟩,⟨(R u57 Z3020 57),(R Z6949 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4455 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u29 Z1555 29),(R Z5466 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2347,(R Z6256 u28 28),Z2347,Z2347⟩,⟨(R u126 Z3306 126),(R Z7250 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z804 80),Z4701,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1734,(R Z5664 u106 106),Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z6494 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7715,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,Z3787,Z160,Z160⟩,⟨(R Z1100 u30 30),(R Z5115 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1962,Z5837,Z1962,Z1962⟩,⟨(R Z2849 u56 56),Z6757,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4160 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5264 u117 117),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6084,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7046,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4524,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1601 u93 93),(R Z5495 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2401,(R Z6362 u28 28),Z2401,Z2401⟩,⟨Z3351,(R Z7354 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R Z4762 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨Z2629,(R Z6536 u28 28),Z2629,Z2629⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z873 26),Z4776,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1799 107),Z5700,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2635 u52 52),(R Z6548 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z166,Z3806,Z166,Z166⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨Z1971,(R Z5848 u117 117),Z1971,Z1971⟩,⟨(R u120 Z2859 120),Z6794,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4172 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1359,(R Z5272 u106 106),Z1359,Z1359⟩,⟨(R (R Z2157 u44 44) u58 58),Z6104,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4540 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨Z2417,Z6374,Z2417,Z2417⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4847,Z926,Z926⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5732,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6600,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u14 Z264 14),Z3862,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1129,(R (R Z5150 u84 84) u106 106),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6845 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5306,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6178,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3208 126),(R Z7131 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4588 u106 106),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1650,(R Z5612 u106 106),Z1650,Z1650⟩,⟨Z2443,Z6414,Z2443,Z2443⟩,⟨Z3430,(R Z7530 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R Z4890 u117 117),Z973,Z973⟩,⟨Z1894,(R Z5766 u106 106),Z1894,Z1894⟩,⟨Z2735,Z6662,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z3886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5181 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6008,Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6896,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4356 u117 117),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1445 u84 84),Z5452,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2319 u61 61),Z6214,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3260,Z7176,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4666,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1700 65),Z5646,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2495 80),(R Z6456 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3509,(R Z7633 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5071 u84 84),Z1076,Z1076⟩,⟨Z1931,Z5817,Z1931,Z1931⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6734,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4122 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z5245,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2073 120),Z6058,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3045 121),(R Z6972 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z546,(R Z4474 u106 106),Z546,Z546⟩,⟨(R u29 Z1568 29),(R Z5472 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6270,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z809 80),(R Z4715 u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1751,(R Z5670 u106 106),Z1751,Z1751⟩,⟨(R (R Z2581 u52 52) u58 58),Z6506,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3564,(R Z7741 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z882 26),(R Z4803 u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R u116 Z2643 116),(R Z6560 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3823,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1113,(R Z5131 u84 84),Z1113,Z1113⟩,⟨Z1975,(R Z5859 u117 117),Z1975,Z1975⟩,⟨(R Z2877 u117 117),(R Z6808 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z387,(R Z4184 u84 84),Z387,Z387⟩,⟨(R (R Z1364 u25 25) u28 28),Z5285,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6120,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3195 126),(R Z7097 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4560 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5588 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z6382,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3380,Z7503,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z4860 u106 106),Z940,Z940⟩,⟨(R u116 Z1856 116),Z5741,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6618,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨(R u7 Z1139 7),(R (R Z5155 u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5984,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z6866,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨Z1390,(R Z5433 u106 106),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6188,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3228,Z7138,Z3228,Z3228⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4632,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨Z2454,Z6424,Z2454,Z2454⟩,⟨Z3451,Z7581,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4900 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1899,(R (R Z5770 u106 106) u117 117),Z1899,Z1899⟩,⟨(R Z2743 u61 61),Z6678,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z3931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),Z6020,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R Z4432 u106 106),Z514,Z514⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5457,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2332,Z6232,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7220,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4671,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5653 u106 106),Z1706,Z1706⟩,⟨Z2507,Z6468,Z2507,Z2507⟩,⟨Z3521,(R Z7689 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5092 u84 84) u106 106),Z1082,Z1082⟩,⟨Z1952,Z5826,Z1952,Z1952⟩,⟨Z2825,Z6740,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4132 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5253,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4494,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1585,Z5486,Z1585,Z1585⟩,⟨(R u62 Z2365 62),Z6292,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3328,Z7309,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z817 1),Z4732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z5683 u117 117),Z1761,Z1761⟩,⟨(R (R Z2586 u52 52) u58 58),Z6514,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3570,(R Z7748 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4830,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5713 u106 106) u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2647 116),Z6572,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5136 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5871 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6819 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4215 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5290,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6134,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3200 126),(R Z7108 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u29 (R u14 Z609 14) 29),(R Z4572 u106 106),(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z609 14) 29)⟩,⟨(R u80 Z1638 80),(R Z5594 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2433 107),Z6398,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z958,(R (R Z4864 u106 106) u117 117),Z958,Z958⟩,⟨(R u116 Z1860 116),Z5746,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6634,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1146 7),(R Z5167 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5992 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6888,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4332 u106 106),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1426,Z5438,Z1426,Z1426⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨(R (R Z3233 u61 61) u64 64),Z7152,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4645,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6432,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3458,(R Z7591 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1041 29),(R Z5061 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z1921 u117 117),(R (R Z5775 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2777 62),Z6706,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4006,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,(R Z5212 u106 106),Z1193,Z1193⟩,⟨(R u120 Z2059 120),Z6032,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6920,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4446,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5462,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨(R u126 Z3303 126),Z7241,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4687,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1724,(R Z5659 u117 117),Z1724,Z1724⟩,⟨(R u57 Z2525 57),Z6484,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3530,(R Z7696 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z156,Z3783,Z156,Z156⟩,⟨Z1092,(R (R Z5098 u84 84) u117 117),Z1092,Z1092⟩,⟨Z1957,Z5831,Z1957,Z1957⟩,⟨Z2839,Z6745,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4150 u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5258 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2105 u43 43),Z6078,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7000 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4508,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1597,Z5492,Z1597,Z1597⟩,⟨(R u126 Z2382 126),Z6356,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R Z7333 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R Z4756 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5688,Z1765,Z1765⟩,⟨(R u116 Z2602 116),Z6530,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3579,(R Z7754 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4837,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,Z5726,Z1848,Z1848⟩,⟨Z2655,Z6582,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R Z5142 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1992 7),Z5962,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5299 u117 117),Z1376,Z1376⟩,⟨(R u107 Z2230 107),Z6148,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3204 126),Z7123,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4582 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1643,Z5606,Z1643,Z1643⟩,⟨(R u107 Z2438 107),Z6406,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3424,(R Z7522 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z4878,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5761 u106 106),Z1871,Z1871⟩,⟨Z2725,Z6650,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z5172 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨(R u121 Z2954 121),Z6892,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4348,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5446,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2310,Z6206,Z2310,Z2310⟩,⟨Z3256,Z7158,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z725 7),Z4654,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5637,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2485 108),Z6448,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3501,Z7598,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),(R Z5066 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,(R Z5782 u106 106),Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z6719,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4023,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),Z5220,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2068 120),Z6048,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),Z6950,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4462,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u29 Z1556 29),(R Z5467 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2348,Z6260,Z2348,Z2348⟩,⟨Z3317,(R Z7251 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R Z805 u78 78) 80),Z4702,(R u80 (R Z805 u78 78) 80),(R u80 (R Z805 u78 78) 80)⟩,⟨Z1735,(R Z5665 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6496 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z7733 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,⟨(R Z1101 u30 30),(R (R Z5117 u84 84) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1963,(R Z5839 u117 117),Z1963,Z1963⟩,⟨(R Z2850 u56 56),Z6767,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5266,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u121 Z2126 121),Z6090,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7048,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z584 80),Z4527,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1602 u93 93),Z5497,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2404,(R Z6364 u28 28),Z2404,Z2404⟩,⟨Z3352,(R Z7355 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4764 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),(R Z5694 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2630,(R Z6538 u28 28),Z2630,Z2630⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40538 ok40538)
