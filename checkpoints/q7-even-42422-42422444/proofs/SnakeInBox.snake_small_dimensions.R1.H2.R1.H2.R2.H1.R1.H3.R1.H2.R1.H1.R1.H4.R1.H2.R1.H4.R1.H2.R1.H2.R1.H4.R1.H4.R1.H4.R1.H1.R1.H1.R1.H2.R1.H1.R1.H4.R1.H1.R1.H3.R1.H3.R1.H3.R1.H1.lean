import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37413 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 909828290133966874) (lf 155653)) (node (lf 1351717) (lf 1026940571136852058) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 136347495776314) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720846534) (lf 138001461313572) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 614411) (lf 3383707) (lf 999903582021730342) (lf 614411)) (node (lf 1062946280693907596) (lf 7822320292945868685340) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 8412697192288196706376) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235982) (lf 1130517869235929162) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 100064886734902) (lf 972888582937837642) (lf 12013756563)) (node (lf 12953526455) (lf 7896107278036934131756) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 9150566962934502342742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 855777396815904776) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 105560230330379) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042021381) (lf 8486457137089800208438) (lf 55531042021381) (lf 55531042021381)) (node (lf 778331) (lf 1130512367516958732) (lf 778331) (lf 778331)) (node (lf 3227927) (lf 828759097855049740) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3391835) (lf 936839987327189024) (lf 1204359)) (node (lf 127005875298467) (lf 1117018060974129252) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 105560230428736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121000009) (lf 1130534359494672422) (lf 8121000009) (lf 8121000009))) (node (node (lf 702640716170477700) (lf 864776899422322716) (lf 1071961176328224810) (lf 702640716170477700)) (node (lf 7583834161) (lf 8412670146501176623132) (lf 7583834161) (lf 7583834161)) (node (lf 5839151123) (lf 981901273039798348) (lf 5839151123) (lf 5839151123)) (node (lf 141303419117745) (lf 828743704423596040) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220741) (lf 100064887128118) (lf 8191327255104513048646) (lf 1220741)) (node (lf 11584825526706189451290) (lf 8486457131592242069548) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311441764553) (lf 9150621008329054142554) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105581) (lf 972878683709308936) (lf 2105581) (lf 2105581))) (node (node (lf 33537319477261) (lf 1035937874518523976) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 9150611981338590085174) (lf 1630279) (lf 1630279)) (node (lf 6376103969) (lf 1130488178931875862) (lf 6376103969) (lf 6376103969)) (node (lf 3260711) (lf 7969687075554907602964) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 828753601907441700) (lf 2483134469)) (node (lf 58827026571307) (lf 1117024658312331376) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928551661581) (lf 8486484164185122619456) (lf 59928551661581) (lf 59928551661581)) (node (lf 13355929156955920744490) (lf 138001461411888) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 927828394321723526) (lf 85769020735499) (lf 8781532981377116962864) (lf 927828394321723526)) (node (lf 12282388643) (lf 9150611967044938924060) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 1080989262411497548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 8191029983444245594120) (lf 679987) (lf 679987))) (node (node (lf 12282224791) (lf 117657073008698) (lf 12282224791) (lf 12282224791)) (node (lf 175926223011888) (lf 9150620983040286703660) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765570287955625001034) (lf 1130480481410842632) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227907) (lf 8191246156226359771144) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 131948912148491) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 1026930672914726970) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 747680004065984534) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3375481) (lf 8781415882289246978086) (lf 188423)) (node (lf 24741897609229) (lf 900805692213379100) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1035937872303718472) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 138002266832970) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 94567328743468) (lf 936856486981271620) (lf 14026940553)) (node (lf 105015777091751) (lf 900814488306401324) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470487) (lf 8855419056655101018196) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 828752500516749320) (lf 2023543) (lf 2023543))) (node (node (lf 14564139145) (lf 105562176585792) (lf 14564139145) (lf 14564139145)) (node (lf 13356277955) (lf 900819986133090358) (lf 13356277955) (lf 13356277955)) (node (lf 761947) (lf 1130534357481406472) (lf 761947) (lf 761947)) (node (lf 3178765) (lf 765688905285763084) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1117009264881107028) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 981902372551442490) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909249589412) (lf 137999849668640) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162439) (lf 6272640667264605274138) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 909831588668850202) (lf 155659)) (node (lf 125905692565667) (lf 119853881704455) (lf 125905692565667) (lf 125905692565667)) (node (lf 936859236700815496) (lf 7896107289032050409536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720617126) (lf 1130525563267301412) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1663115) (lf 3506559) (lf 8781541983078813581350) (lf 1663115)) (node (lf 3288719399) (lf 8486403079600620503068) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 9150566955237920948296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946257) (lf 1130534361910591562) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243008891726479364) (lf 900819990360948790) (lf 999917877283504216) (lf 1243008891726479364)) (node (lf 136902151184567) (lf 9150485875051465343020) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 9150611998930776129622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 8191120055436793167880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 711654513434574986) (lf 1080969473014235200) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 8412679167994082541622) (lf 125907571876035) (lf 125907571876035)) (node (lf 778271) (lf 1130522263121756172) (lf 778271) (lf 778271)) (node (lf 3195163) (lf 972878683977744396) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3539291) (lf 12752191520) (lf 1335435)) (node (lf 126456052375686) (lf 126453166194790) (lf 126456052375686) (lf 126456052375686)) (node (lf 119860392116362) (lf 8412670166292385923136) (lf 119860392116362) (lf 119860392116362)) (node (lf 991345) (lf 104465014104106) (lf 991345) (lf 991345))) (node (node (lf 385041) (lf 85771235721244) (lf 8191291210914331230250) (lf 385041)) (node (lf 132504104607889) (lf 8043744272225569259548) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 1080980466318344268) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107209818288) (lf 5682272789415183171592) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108525670533) (lf 1116992771199516683) (lf 8191327260602071187536) (lf 117108525670533)) (node (lf 4094124061) (lf 8043744281021662281772) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 1035953265735155812) (lf 14564384969) (lf 14564384969)) (node (lf 7986864223) (lf 909831587460890632) (lf 7986864223) (lf 7986864223))) (node (node (lf 85837127663780156267462668) (lf 1080973871060746312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 1116992771199942710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6241853473) (lf 1130496975025029142) (lf 6241853473) (lf 6241853473)) (node (lf 3195179) (lf 6272640663966070390804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3539307) (lf 8191102056431446442020) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 8486529200181396406336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 1130517867491098672) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 1080949681804935196) (lf 7969930285327948841008) (lf 3288473613)) (node (lf 12416491669) (lf 1080949679992946716) (lf 12416491669) (lf 12416491669)) (node (lf 121510599237829) (lf 1117019159478976588) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023635) (lf 855768600722751496) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 125353654517818) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691389105) (lf 864791188308705334) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287405265141786) (lf 1130493675550572552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3318163) (lf 7969930263337716285448) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 136348770959436) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 116553870311482) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 936849887629803542) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3506553) (lf 104465954029606) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1026906483658801180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 7896161336625625464904) (lf 16040730831) (lf 16040730831)) (node (lf 7584211023) (lf 138003609010270) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 963864887586111532) (lf 999907981276201030) (lf 1543675923)) (node (lf 105015642841255) (lf 1080958476085575724) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 8855464092651374805076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684649324680) (lf 954868679756480523) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624729795) (lf 8412616117599299239990) (lf 13624729795) (lf 13624729795)) (node (lf 761941) (lf 76973665943564) (lf 761941) (lf 761941)) (node (lf 3326221) (lf 6272640659568023879692) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 1026938371845161046) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 1026940568519524410) (lf 5973352521) (lf 5973352521)) (node (lf 7449927751) (lf 16845832224) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 7231871359099246788634) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 7674755346455666966554) (lf 548899)) (node (lf 125905692565637) (lf 1080983766665396314) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 900825485704495168) (lf 1663051) (lf 1663051)) (node (lf 843877) (lf 101166210785318) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 774704900767711243) (lf 855780697632538666) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 981870486714155036) (lf 7449468967) (lf 7449468967)) (node (lf 114912791167120) (lf 9150611991234194735176) (lf 114912791167120) (lf 114912791167120)) (node (lf 7584194641) (lf 1130534362313244752) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220755) (lf 963870384875814966) (lf 7674755369545411149892) (lf 1220755)) (node (lf 2039993) (lf 1026915279751970860) (lf 2039993) (lf 2039993)) (node (lf 66526426882133) (lf 1117010363385987158) (lf 66526426882133) (lf 66526426882133)) (node (lf 958525) (lf 7305703361494888349704) (lf 958525) (lf 958525))) (node (node (lf 981871590588432522) (lf 109956263641099) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571875973) (lf 9150548930943806783542) (lf 125907571875973) (lf 125907571875973)) (node (lf 122610245099679) (lf 1130488178797658132) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391773) (lf 7969876222341210996748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3490145) (lf 111063425695776) (lf 1597603)) (node (lf 3288653833) (lf 1117019159478976523) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162635) (lf 9150539929242110165056) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930565173291) (lf 1130514568553513002) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1187975) (lf 963856091224653852) (lf 909828291610361904) (lf 1187975)) (node (lf 1080969475564863632) (lf 8412697168098940895260) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698569923) (lf 1035945568885194828) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 6493929528659879837704) (lf 958563) (lf 958563))) (node (node (lf 47832447049751) (lf 109960223064122) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691372703) (lf 8412697176895033917484) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711885013) (lf 1117018059967381604) (lf 16711885013) (lf 16711885013)) (node (lf 25636487262) (lf 1071961174046523400) (lf 25636487262) (lf 25636487262))) (node (node (lf 121506572181645) (lf 116557561364556) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497987) (lf 981890277923356730) (lf 118210990497987) (lf 118210990497987)) (node (lf 1585318752055656480) (lf 1130511268676403222) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3375405) (lf 6494019607249497178132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 828759099465662500) (lf 11074117765)) (node (lf 94569476931722) (lf 8855211860285916020764) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 8855473088855513284672) (lf 5436465223) (lf 5436465223)) (node (lf 7584194637) (lf 138001998348358) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 107764891713604) (lf 5435957257)) (node (lf 11946721428) (lf 7084369473998944649260) (lf 11946721428) (lf 11946721428)) (node (lf 990910679573217428) (lf 8043744303011894837332) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056371) (lf 738665108095631368) (lf 2056371) (lf 2056371))) (node (node (lf 12416376981) (lf 9329000506) (lf 12416376981) (lf 12416376981)) (node (lf 140750441922736) (lf 1080963973643714614) (lf 140750441922736) (lf 140750441922736)) (node (lf 122610245001371) (lf 138001058430984) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 855765302456254476) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 981901276328181844) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 7114162234) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806341) (lf 1130512368456482842) (lf 6778806341) (lf 6778806341)) (node (lf 3375425) (lf 972881983183716374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 936849888703545382) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 7379562406379015110684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 8855392028460266979400) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 1130514570432561222) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 1071971072872398928) (lf 1812127763)) (node (lf 135802505322663) (lf 7896071249239915102252) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653084887) (lf 9150621005030519259220) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 7231871349203642138632) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673631771) (lf 981890277923356683) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 954863182198439990) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 1130494775330652172) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 7305658327697637818380) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 1035945571368353878) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 1035953265466703930) (lf 114912455614661) (lf 114912455614661)) (node (lf 65428391780423) (lf 138002668584992) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244363) (lf 8781397861293667696666) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 792724797103849504) (lf 1204357)) (node (lf 3691307043) (lf 1035953265466703883) (lf 3691307043) (lf 3691307043)) (node (lf 58829979639883) (lf 963875879145537600) (lf 58829979639883) (lf 58829979639883)) (node (lf 991335) (lf 1130514568285077542) (lf 991335) (lf 991335))) (node (node (lf 86321394720901) (lf 819740903416971292) (lf 936849888971980842) (lf 86321394720901)) (node (lf 4362477613) (lf 1080949679992700956) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1080973869248757832) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 5534653800828964536328) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295408787) (lf 981884783653765174) (lf 8191327254005001420868) (lf 14295408787)) (node (lf 32439015923739) (lf 1116987273641558060) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 8855464095949909688410) (lf 5973385289) (lf 5973385289)) (node (lf 1711431637323710524) (lf 882806691161735176) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15944730714125) (lf 963880280480464968) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 9150566945342316298294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 122610177917086) (lf 1130512368053829652) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178785) (lf 7969930265536739541004) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 130854635290656) (lf 1409359877)) (node (lf 401445) (lf 136347495776267) (lf 401445) (lf 401445)) (node (lf 59928551710733) (lf 963875880487796800) (lf 59928551710733) (lf 59928551710733)) (node (lf 58830516477995) (lf 1130534359763107882) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 909831590145245232) (lf 1695883)) (node (lf 3959840787) (lf 9150566931048665137180) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 1080983764853276748) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 9328754746) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 9150566939844758159404) (lf 105565935550622) (lf 105565935550622)) (node (lf 51133398212635) (lf 9150666050922397696102) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303889133760) (lf 8191237149027105013768) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 990878240020267148) (lf 126450682920971) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023060679) (lf 1116998268757737530) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040483) (lf 1130522263792844822) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 972878684514615316) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 7969903257133114802212) (lf 13221798021)) (node (lf 1417261) (lf 8412535038512355262492) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 954873077803089992) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 138004682702958) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 118760007991384) (lf 9731940489)) (node (lf 1396180759362289702) (lf 8412535047308448284716) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 1126035161941164210) (lf 891787497707929608) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14564139159) (lf 136347495383051) (lf 14564139159) (lf 14564139159)) (node (lf 5033730115) (lf 7896071254737473241142) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029609626) (lf 1130517864806744072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 855768600991186956) (lf 3211529) (lf 3211529))) (node (node (lf 2214846493) (lf 1035944469373550603) (lf 2214846493) (lf 2214846493)) (node (lf 5973286983) (lf 1026937269984591930) (lf 5973286983) (lf 5973286983)) (node (lf 125909316706469) (lf 1130522264061280282) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 101165404782618) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3473789) (lf 891817190964641830) (lf 1138699)) (node (lf 130304007577765) (lf 8412580074508629049372) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 8486466154184659615816) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 999907976779907142) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 936857586895552582) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 8412697199984778100822) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 8191102041038283653128) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 1026926277485690944) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 1080963973643862070) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 101164465954828) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 828755799320117260) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 1080981567642140758) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 126450951569466) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 1130494776941264932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 7674611231267590848538) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 936849887898239002) (lf 286725)) (node (lf 3020201989) (lf 1035947770123173978) (lf 3020201989) (lf 3020201989)) (node (lf 119311039013001) (lf 1117024657037197370) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365720846502) (lf 1130511269615927332) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 3408255) (lf 1071961176059789350) (lf 1155211)) (node (lf 1062944631225090188) (lf 7896107269240841109532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965261) (lf 8486484168583169130568) (lf 7583965261) (lf 7583965261)) (node (lf 16040902862) (lf 1130522267282505802) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 999910180702109770) (lf 14161240211)) (node (lf 1515703) (lf 8486403088396713525292) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 8486529212276024311894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583256) (lf 7231889363602151653384) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87421711769747) (lf 105562445267008) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926090784102505085681668) (lf 8855392018564662329398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 1130514566540247052) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 104465953816588) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3440987) (lf 972868784883023904) (lf 1335431)) (node (lf 100066766635142) (lf 1117018059967332363) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410416439491) (lf 1116998268757835840) (lf 120410416439491) (lf 120410416439491)) (node (lf 991333) (lf 1130500274902138922) (lf 991333) (lf 991333))) (node (node (lf 774698310208405636) (lf 864776894657298443) (lf 7969876238833885413418) (lf 774698310208405636)) (node (lf 62126769446929) (lf 954848890023739420) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 1026937269984591948) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837136) (lf 7231790284410349322248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295408773) (lf 1080963973643681803) (lf 7969930299621600002122) (lf 14295408773)) (node (lf 1414162721943142426) (lf 954857686116761644) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762043093) (lf 1080983764853407834) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105565) (lf 999900281473581064) (lf 2105565) (lf 2105565))) (node (node (lf 33537050976269) (lf 1035937872303685643) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 8855473083357955145782) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376071249) (lf 137998775877654) (lf 6376071249) (lf 6376071249)) (node (lf 3309863) (lf 747678904554356756) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 58827831877675) (lf 774704901707366428) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947140) (lf 981890278997311552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164155175485482) (lf 1130512369932877872) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187857) (lf 85771235967004) (lf 7969885249331675054128) (lf 1187857)) (node (lf 12282388627) (lf 1035913683316555804) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 1117018059967332428) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651122103079349665842) (lf 8781325793804024987656) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14429708439) (lf 119852807700491) (lf 14429708439) (lf 14429708439)) (node (lf 175926223011872) (lf 1080958476085968940) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765570287955625000986) (lf 1130485978969063432) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3252619) (lf 8781541966586139164680) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 131950724382796) (lf 6375612447) (lf 6375612447)) (node (lf 8486466154191170060422) (lf 1035937872303685690) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3408249) (lf 828759099599880230) (lf 319495)) (node (lf 59926403964941) (lf 85767007715356) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 109958276939848) (lf 14027448523) (lf 14027448523)) (node (lf 7584211051) (lf 114361960931408) (lf 7584211051) (lf 7584211051))) (node (node (lf 14027202705) (lf 954857688062918700) (lf 972885284000301124) (lf 14027202705)) (node (lf 105015777091735) (lf 981879282807029804) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 9150566961834990714964) (lf 47834326425623) (lf 47834326425623)) (node (lf 991351) (lf 7674584199774221926408) (lf 991351) (lf 991351))) (node (node (lf 101165137297544) (lf 105558217064459) (lf 101165137297544) (lf 101165137297544)) (node (lf 13624713411) (lf 7822320307239519846454) (lf 13624713411) (lf 13624713411)) (node (lf 6241869909) (lf 1130484879725854732) (lf 6241869909) (lf 6241869909)) (node (lf 3195149) (lf 101164465258508) (lf 3195149) (lf 3195149))) (node (node (lf 10625612834976808796176) (lf 1117009263874179083) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973286981) (lf 1035945568885194810) (lf 5973286981) (lf 5973286981)) (node (lf 1062975421309026468) (lf 138000118136864) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211591) (lf 6494001596149522546714) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 936853186433122330) (lf 548875)) (node (lf 15369281699) (lf 119853881704459) (lf 15369281699) (lf 15369281699)) (node (lf 972888033719779464) (lf 8043681241621995257920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870067985174806694) (lf 1130534359360454692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3539327) (lf 8781559997477323096102) (lf 1155085)) (node (lf 7449485359) (lf 8855337961075482624028) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 8486529204579442917448) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211025) (lf 999913474338046032) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182981046450943836164) (lf 100064886882358) (lf 1071978769856446558) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 954857684640301100) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 136905708208312) (lf 8781415865796572561416) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 8043492070650799079562) (lf 1116998269764829248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 8486466144289054965814) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087639) (lf 999876090942701580) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 999900281742016524) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3318163) (lf 114361557975072) (lf 1597579)) (node (lf 3288653861) (lf 1080990361923141643) (lf 3288653861) (lf 3288653861)) (node (lf 981897982089117834) (lf 8486457142587358347328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925769) (lf 138001461362730) (lf 925769) (lf 925769))) (node (node (lf 647215) (lf 954848891969896476) (lf 8781650071668893925418) (lf 647215)) (node (lf 105564995944592) (lf 8486466129995403804700) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698602707) (lf 1117009263874179148) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731607728) (lf 675614713043927048) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 8781650092559614853200) (lf 14295474325)) (node (lf 4362575917) (lf 8486466138791496826924) (lf 4362575917) (lf 4362575917)) (node (lf 16711885015) (lf 8855473108646722584676) (lf 16711885015) (lf 16711885015)) (node (lf 210014640652382) (lf 936853185225162760) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85837127663781805736230924) (lf 1117002667811340360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 9150666024534118629430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6241787937) (lf 1130500273559961622) (lf 6241787937) (lf 6241787937)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8781397866791225835556) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8412490002516081475612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 1026926275271098432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 999895882152001584) (lf 7315742797) (lf 7315742797))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 8191327243009885143088) (lf 5435957261)) (node (lf 12349489316) (lf 1116978477548781596) (lf 12349489316) (lf 12349489316)) (node (lf 119311307415701) (lf 131948912394316) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 7231817306008113594376) (lf 2023603) (lf 2023603))) (node (node (lf 118209782210711) (lf 126450682773515) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115624272048) (lf 900819985864540214) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610379350219) (lf 1130494775062216712) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 8191291192222633558024) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 119852807847994) (lf 44535120453701) (lf 44535120453701)) (node (lf 1035953273856082082) (lf 104463940362266) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 999900282413105174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3539321) (lf 882806693175001126) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 85769020981276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 8412670170690432434248) (lf 13893198023) (lf 13893198023)) (node (lf 7584210991) (lf 138004682752110) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1071965575314260038) (lf 1812111379)) (node (lf 105015642841239) (lf 1116987273641410604) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110882003) (lf 9150611997831264501844) (lf 122610110882003) (lf 122610110882003)) (node (lf 974951) (lf 6494001586253917896712) (lf 974951) (lf 974951))) (node (node (lf 118759605059720) (lf 954868683447631936) (lf 118759605059720) (lf 118759605059720)) (node (lf 14161600707) (lf 8486403093894271664182) (lf 14161600707) (lf 14161600707)) (node (lf 761933) (lf 137998104789004) (lf 761933) (lf 761933)) (node (lf 3162383) (lf 6494001588452941152268) (lf 3162383) (lf 3162383))) (node (node (lf 3422904355) (lf 1026938372113596502) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 1035947767908483130) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 16845881376) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 7305658335394219212826) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 8191264180520473935898) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1117012563415990362) (lf 15369281669) (lf 15369281669)) (node (lf 50033081294923) (lf 8855337980866691924032) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098343) (lf 138001058676774) (lf 8121098343) (lf 8121098343))) (node (node (lf 81000833945388945089052676) (lf 774704907143184412) (lf 7231916403891613597738) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1026906483658948636) (lf 1450033) (lf 1450033)) (node (lf 131955422773392) (lf 1035937872572366920) (lf 131955422773392) (lf 131955422773392)) (node (lf 7583965233) (lf 1130525566756962392) (lf 7583965233) (lf 7583965233))) (node (node (lf 14295408787) (lf 963870381587218443) (lf 7969903274725300846660) (lf 14295408787)) (node (lf 16711688377) (lf 1035922479140929580) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 9150666042126304673878) (lf 5973401673) (lf 5973401673)) (node (lf 893021) (lf 7674638242969750470664) (lf 893021) (lf 893021))) (node (node (lf 1286173) (lf 109960491532360) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 8412697182392592056374) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610177982670) (lf 137998641659924) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473693) (lf 7674755338759085572108) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 114361960628256) (lf 7158066364012550996100)) (node (lf 401447) (lf 1117019160754192486) (lf 401447) (lf 401447)) (node (lf 44535388921869) (lf 8043744292016778559552) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 1130517867088445482) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302673) (lf 963856091493089308) (lf 936849889374634032) (lf 1302673)) (node (lf 131954281685136) (lf 8486484144393913319452) (lf 131954281685136) (lf 131954281685136)) (node (lf 14698569875) (lf 1080981565829988428) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 828744803935240200) (lf 958547) (lf 958547))) (node (node (lf 10256632915856606773254) (lf 109955995090955) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550622) (lf 8486484153190006341676) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711885001) (lf 9150666049822886068324) (lf 16711885001) (lf 16711885001)) (node (lf 17249018097) (lf 7305793433487435923464) (lf 17249018097) (lf 17249018097))) (node (node (lf 86321998758028) (lf 119852807847947) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007083520195) (lf 1026926274868150330) (lf 127007083520195) (lf 127007083520195)) (node (lf 1585318752055590944) (lf 1130512368188047382) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3391789) (lf 8781442893991406600212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 8781442902787499622436) (lf 13221601413)) (node (lf 11544125578) (lf 9150359765465805717532) (lf 11544125578) (lf 11544125578)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 7584194605) (lf 138002266783818) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 819749699509993516) (lf 108864403341382) (lf 3288604689)) (node (lf 12349374612) (lf 7379517379178834346028) (lf 12349374612) (lf 12349374612)) (node (lf 972894631594852500) (lf 8412679184486756958292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859795) (lf 747672307484590088) (lf 1859795) (lf 1859795))) (node (node (lf 14563860629) (lf 131948912001035) (lf 14563860629) (lf 14563860629)) (node (lf 140750441873584) (lf 1116992771199549494) (lf 140750441873584) (lf 140750441873584)) (node (lf 120410684874907) (lf 138001461084168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 6125012663782550487052) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 1026937272333533268) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 131948912148538) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1130514567479771162) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 999903580947988502) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 3391869) (lf 972878685722574886) (lf 13490004101)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9150539933640156676168) (lf 16040714439) (lf 16040714439)) (node (lf 7449960527) (lf 936857581996605510) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 999917876880851032) (lf 10134659219)) (node (lf 135802505322647) (lf 8043645201829859950636) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 1080980466318524500) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7305658325498614562824) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437539397651) (lf 981890281211904064) (lf 32437539397651) (lf 32437539397651)) (node (lf 8338874188302428700867) (lf 981884780365316150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 1130496974353940492) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 117657073172566) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 125351439925306) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 122053643190304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 6494019610548032061466) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 101166210138144) (lf 1335429)) (node (lf 3691372583) (lf 1035953267949748324) (lf 3691372583) (lf 3691372583)) (node (lf 99739700883462732043010058) (lf 981890277923455040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 843849) (lf 1130517866820010022) (lf 843849) (lf 843849))) (node (node (lf 95118293082253) (lf 85770967138332) (lf 972878685991010346) (lf 95118293082253)) (node (lf 7583703085) (lf 1116978477548535836) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 1117002666804592712) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 6124949611188743929864) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537312389) (lf 1026920779927552054) (lf 8781560015069509140550) (lf 10537312389)) (node (lf 1414163272303001642) (lf 7896161321232462676012) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 8120901717) (lf 9150612001129799385178) (lf 8120901717) (lf 8120901717)) (node (lf 2105595) (lf 891813890416492552) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025421) (lf 963880280748900424) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670170696942895236) (lf 8486529194683838267446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122609909481630) (lf 1130514567077117972) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244321) (lf 8191291194421656813580) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 936859778536783904) (lf 2483101701)) (node (lf 303113) (lf 136348770959466) (lf 303113) (lf 303113)) (node (lf 59928820162629) (lf 8855401031261475225664) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535475786) (lf 101166881873968) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1302663) (lf 1035913685262712860) (lf 972881984928546864) (lf 1302663)) (node (lf 1499315) (lf 8486529180390187106332) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 1117012562409111628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 7453160220494521352200) (lf 974899) (lf 974899))) (node (node (lf 10671546515) (lf 116553870163979) (lf 10671546515) (lf 10671546515)) (node (lf 12819284126) (lf 1026915280154820652) (lf 12819284126) (lf 12819284126)) (node (lf 52232909905947) (lf 1117024657037197418) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 7453376393276635529224) (lf 3162371) (lf 3162371))) (node (node (lf 120956816359564) (lf 126453166161996) (lf 120956816359564) (lf 120956816359564)) (node (lf 127008023044291) (lf 109956263641146) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181475939) (lf 1130525562327777302) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 828755801064947750) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 8855256896282189807644) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 963880277192048712) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 138001864179780) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 864785695783780396) (lf 122058542874718) (lf 11879456909)) (node (lf 1396180759362289686) (lf 8855256905078282829868) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52232775721031) (lf 9150548947436481200212) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 936823494652723208) (lf 991349) (lf 991349))) (node (node (lf 12416360585) (lf 136348770959418) (lf 12416360585) (lf 12416360585)) (node (lf 5033746499) (lf 8412580088802280210486) (lf 5033746499) (lf 5033746499)) (node (lf 9224362949183415074970) (lf 1130522262853320712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 7453178237092054122508) (lf 3227913) (lf 3227913))) (node (node (lf 4362346527) (lf 116557561544788) (lf 4362346527) (lf 4362346527)) (node (lf 48933166964745) (lf 1035944469373550650) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497435301) (lf 1130525562596212762) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 104463939665946) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 3506557) (lf 909831589474156582) (lf 106507)) (node (lf 130303739076749) (lf 864776897476165660) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 963880278534307912) (lf 5436465225) (lf 5436465225)) (node (lf 16108085478) (lf 1130525565549002822) (lf 16108085478) (lf 16108085478))) (node (node (lf 10403111059) (lf 1116987273641295883) (lf 972886383914582086) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 9150449846254446313516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 8486484176279750525014) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 8781397851398063046664) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 1035933476472012864) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505183301) (lf 1116992771199696950) (lf 55530505183301) (lf 55530505183301)) (node (lf 121510666338460) (lf 138001058463756) (lf 121510666338460) (lf 121510666338460)) (node (lf 3227925) (lf 855777397084340236) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 1117010364392734806) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 1080990361923141690) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 1130496975964553252) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391821) (lf 8191120065332397817882) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 972878684917268506) (lf 548869)) (node (lf 6778363941) (lf 1035947767908483083) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211819716) (lf 900825483691229248) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1071983720075411622) (lf 1130512369127571492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 3441023) (lf 7453376409769309945894) (lf 1269899)) (node (lf 1062946280693858444) (lf 8043681221830785957916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965257) (lf 981894677043822664) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 999910175803162698) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 864791193341919286) (lf 972891881472720976) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 900814490588217388) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 1026938369899003990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754200477912) (lf 7305676339897124077576) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 120407194837147) (lf 1080969472745799744) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681079912863791333380) (lf 9150539923744552026166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778327) (lf 936825696159399948) (lf 778327) (lf 778327)) (node (lf 3326231) (lf 909828289194442764) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3473755) (lf 999890383049900064) (lf 1597575)) (node (lf 126455045701766) (lf 1117018061242564708) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263322349706) (lf 7896161332227578953792) (lf 113263322349706) (lf 113263322349706)) (node (lf 827465) (lf 101166479220778) (lf 827465) (lf 827465))) (node (node (lf 774704907479523466) (lf 864776899690758172) (lf 8781541985277836836906) (lf 774704907479523466)) (node (lf 132504104607917) (lf 8855392004271011168284) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 1035944469373550668) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837104) (lf 7305577260705321746440) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1745045) (lf 1080963975456096310) (lf 8191291228506517274698) (lf 1745045)) (node (lf 4362575931) (lf 8855392013067104190508) (lf 4362575931) (lf 4362575931)) (node (lf 14564384981) (lf 1117012562409242714) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 1071957875511640072) (lf 1941725) (lf 1941725))) (node (node (lf 85837127663781805736280084) (lf 1035937874786959432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376071201) (lf 1130493676490096662) (lf 6376071201) (lf 6376071201)) (node (lf 3326247) (lf 101165002129428) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 7453232293481722200100) (lf 4630683653)) (node (lf 58827831894059) (lf 7084324429206577840156) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344237589254090412032012) (lf 8855419045659984740416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1130514568956166192) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 1080949681536499740) (lf 8781541988576371720240) (lf 1140957193)) (node (lf 12416606373) (lf 8855473069064303984668) (lf 12416606373) (lf 12416606373)) (node (lf 121510330785941) (lf 126450951569484) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056439) (lf 6125012661583527231496) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 119856096297018) (lf 14429905047) (lf 14429905047)) (node (lf 1441187618913386528) (lf 1116987273641803820) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765570287955624935450) (lf 1130488177992351752) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260675) (lf 7674755336560062316552) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 136348502523980) (lf 2080595991) (lf 2080595991)) (node (lf 8486466157489772093574) (lf 1080973869248479290) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 855775198732140566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3424633) (lf 7305703377987562766374) (lf 581639)) (node (lf 26941055082509) (lf 963856087936090140) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1080973869248512072) (lf 14027448519) (lf 14027448519)) (node (lf 7584211047) (lf 138002669486160) (lf 7584211047) (lf 7584211047))) (node (node (lf 936845489248239752) (lf 954857688331354156) (lf 936857586492899398) (lf 936845489248239752)) (node (lf 101717107859607) (lf 1026915279751823404) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 8486529211176512684116) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 8191093033839028895752) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757323341960) (lf 105562445021248) (lf 118757323341960) (lf 118757323341960)) (node (lf 14161584323) (lf 7896107283534492270646) (lf 14161584323) (lf 14161584323)) (node (lf 6241869901) (lf 1130485979237498892) (lf 6241869901) (lf 6241869901)) (node (lf 3244301) (lf 104463000141836) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 1117009265149542484) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 117654858416186) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757741613220) (lf 96764875374624) (lf 129757741613220) (lf 129757741613220)) (node (lf 3227975) (lf 828753601236353050) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 972881983452151834) (lf 286739)) (node (lf 11611185285) (lf 119856096428122) (lf 11611185285) (lf 11611185285)) (node (lf 972891882211819656) (lf 8412616123096857378880) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584145509) (lf 1130496976098770982) (lf 7584145509) (lf 7584145509))) (node (node (lf 42333143932933) (lf 85771235328007) (lf 8781587019075087368230) (lf 42333143932933)) (node (lf 3154468903) (lf 9150485866255372320796) (lf 3154468903) (lf 3154468903)) (node (lf 132505178546321) (lf 1026930673317609544) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584210993) (lf 1130525566220091472) (lf 7584210993) (lf 7584210993))) (node (node (lf 1243039678052057092) (lf 954863185621057590) (lf 7674737355146901635140) (lf 1243039678052057092)) (node (lf 1581241) (lf 963864884029259820) (lf 1581241) (lf 1581241)) (node (lf 5973401685) (lf 9150621006130030886998) (lf 5973401685) (lf 5973401685)) (node (lf 140754200232120) (lf 828759097586614280) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 981871590655615114) (lf 1116998268757737483) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377215173) (lf 963870382929657910) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 1130525561656688652) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 909831587729326092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3408225) (lf 122058139484192) (lf 1335443)) (node (lf 2617548809) (lf 1080990363735162982) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 954868681233039424) (lf 44535388921925) (lf 44535388921925)) (node (lf 991305) (lf 1130511270018580522) (lf 991305) (lf 991305))) (node (node (lf 81605370723245044590002182) (lf 954848888546885643) (lf 104465954111536) (lf 81605370723245044590002182)) (node (lf 131954281685164) (lf 8855401011470265925660) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134467) (lf 981902372551442508) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011597390000) (lf 6124994647185017716744) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14295408773) (lf 105557411708939) (lf 14295408773) (lf 14295408773)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 9150621013826612281444) (lf 136903762026697) (lf 136903762026697)) (node (lf 25636552814) (lf 972881982244192264) (lf 25636552814) (lf 25636552814))) (node (node (lf 86322065875085) (lf 1117002668079775816) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 900825483422728250) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 5973352481) (lf 138001058545686) (lf 5973352481) (lf 5973352481)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 6494019616045590200356) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 8486276978811053899804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 8855464081656258527296) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 1130525564072607792) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 1116978477548142603) (lf 8781623053369664536624) (lf 2214731785)) (node (lf 12349489300) (lf 9150666010240467468316) (lf 12349489300) (lf 12349489300)) (node (lf 121510330671253) (lf 136347495776332) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 7305604282303086018568) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551422750854) (lf 126453166161978) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231119024) (lf 981884780365168694) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122610379350171) (lf 1130496974085505032) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 8781650052977196253192) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 963886877818667092) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 125351037075514) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 138001461231642) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 891817189890899990) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3187075) (lf 891813892429758502) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 1080949679992553500) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 8486457146985404858440) (lf 14966972619) (lf 14966972619)) (node (lf 7449960551) (lf 1130522266879852612) (lf 7449960551) (lf 7449960551))) (node (node (lf 3422724115) (lf 981879286095626284) (lf 936859785516154954) (lf 3422724115)) (node (lf 100617327796375) (lf 7379562415175108132908) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1035944469642133588) (lf 119311441748167) (lf 119311441748167)) (node (lf 974935) (lf 828753600028393480) (lf 974935) (lf 974935))) (node (node (lf 118759605043336) (lf 963875882433953856) (lf 118759605043336) (lf 118759605043336)) (node (lf 15235342531) (lf 8855337975369133785142) (lf 15235342531) (lf 15235342531)) (node (lf 761885) (lf 1130493675819008012) (lf 761885) (lf 761885)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 119853881704506) (lf 5436416009) (lf 5436416009)) (node (lf 6912794663) (lf 138001997414432) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 7453232287984164061210) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 8191291202118238208026) (lf 1106053)) (node (lf 1026915284114751620) (lf 1117012562409111563) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 9150485886046581620800) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584145481) (lf 138001461329958) (lf 7584145481) (lf 7584145481))) (node (node (lf 81000834017446539126980612) (lf 819740903148535836) (lf 104465954062378) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 1035913683047907356) (lf 4362477615) (lf 4362477615)) (node (lf 1080978823360086160) (lf 8855473093253559795784) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488510795824) (lf 1071978764957499486) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537312403) (lf 963870385144250422) (lf 8191264203610218119236) (lf 10537312403)) (node (lf 33539064487979) (lf 94565114150956) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 8486529214475047567450) (lf 8120901719) (lf 8120901719)) (node (lf 892989) (lf 8781442887394336833544) (lf 892989) (lf 892989))) (node (node (lf 18143888236565) (lf 954873081225707592) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276696404162) (lf 981884781439172662) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1004422578034032798) (lf 104463537709076) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490077) (lf 7969903243938975268876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3375461) (lf 118760007204896) (lf 1089541)) (node (lf 319497) (lf 131948912394251) (lf 319497) (lf 319497)) (node (lf 42336231399437) (lf 8412679173491640680512) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 1130522265135022122) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 981870490002604060) (lf 972878686393663536) (lf 1695889)) (node (lf 1466419) (lf 981870487788011548) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 1117010363385823308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958515) (lf 855766401699463176) (lf 958515) (lf 958515))) (node (node (lf 10256777031044682629126) (lf 109960491499578) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12886466742) (lf 981879283881033772) (lf 12886466742) (lf 12886466742)) (node (lf 1117012018962530504) (lf 1080990361923174502) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018049) (lf 7674728314962298044424) (lf 17249018049) (lf 17249018049))) (node (node (lf 120956816408724) (lf 119856096297036) (lf 120956816408724) (lf 120956816408724)) (node (lf 118211393167559) (lf 105560230330426) (lf 118211393167559) (lf 118211393167559)) (node (lf 1585317652275527712) (lf 1130514567211335702) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3440941) (lf 891813891221798932) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 104465954013220) (lf 11074183301)) (node (lf 94569476931722) (lf 7379517370382741323804) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1116998268758081600) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 138002669437008) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 94561892663307) (lf 111063426596938) (lf 5436088337)) (node (lf 1499191) (lf 819749695282135084) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 8486466160781729382484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859763) (lf 792708304429383688) (lf 1859763) (lf 1859763))) (node (node (lf 12416376969) (lf 131950724382778) (lf 12416376969) (lf 12416376969)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029675210) (lf 1130512367248523272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 1026937272601968724) (lf 14966841503) (lf 14966841503)) (node (lf 5436416071) (lf 136347495530554) (lf 5436416071) (lf 5436416071)) (node (lf 6778560549) (lf 936833392740794394) (lf 6778560549) (lf 6778560549)) (node (lf 3440961) (lf 747682203089240090) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13490069641) (lf 3416479) (lf 999900283486847014) (lf 13490069641)) (node (lf 130303739125901) (lf 7896071240443822080028) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 8043744296414825070664) (lf 16040845519) (lf 16040845519)) (node (lf 7449960495) (lf 1130517868967493702) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403094675) (lf 94567328989228) (lf 1071975470918910040) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 8412580083304722071596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1117009263874359380) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 7674593206973476683784) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 1026926277217255488) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 1026920777310109750) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 792710508083281932) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 8781397853597086302220) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 1080981567373705302) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1080989262411497530) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526599) (lf 138003608223776) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 828755800259641370) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 891803990382395424) (lf 1597573)) (node (lf 6912663591) (lf 125353654567012) (lf 6912663591) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 1026926274868248640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098341) (lf 1130522264866586662) (lf 8121098341) (lf 8121098341))) (node (node (lf 95118293049477) (lf 85765799510027) (lf 999900283755282474) (lf 95118293049477)) (node (lf 62126769446957) (lf 7896161312436369653788) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 9150666034429723279432) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 855760904141242376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286293) (lf 1035927979182309430) (lf 7969930297422576746566) (lf 1286293)) (node (lf 1414163272303001626) (lf 8043735273822407524396) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 66526426865737) (lf 1035947768177016922) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056429) (lf 909828288926007304) (lf 2056429) (lf 2056429))) (node (node (lf 18143888187405) (lf 981894679258415176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 1026920777712959542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1004422578034032798) (lf 936830094205911060) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277089) (lf 828747003763834900) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 6272640672762163413028) (lf 4630585349)) (node (lf 401417) (lf 1117024658043895920) (lf 401417) (lf 401417)) (node (lf 44535388872717) (lf 9150548936441364922432) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475754) (lf 138001058758704) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 999903582692818992) (lf 1695879)) (node (lf 1466531) (lf 1026906484061798428) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 1035953265466703948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 7674521149379438624776) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 116557561364538) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 137998776573974) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7674737322161552801800) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 7114162187) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 954873077803057210) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778806339) (lf 1130534358420930582) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 7674737328758622568468) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3506547) (lf 855777398829170726) (lf 1105927)) (node (lf 26941055131661) (lf 9150404801462079504412) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 981894675969966152) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 138001998397510) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 130854635896942) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 9150404810258172526636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 8412697198885266473044) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 6125057697579801018376) (lf 958565) (lf 958565))) (node (node (lf 14563844233) (lf 900825487650652224) (lf 14563844233) (lf 14563844233)) (node (lf 5570650179) (lf 864791191127326774) (lf 5570650179) (lf 5570650179)) (node (lf 9224371956382669815962) (lf 999873891919446024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 7969687071156861091852) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732817) (lf 1080980467862077524) (lf 35736342732817) (lf 35736342732817)) (node (lf 4899528713) (lf 1080980466318344250) (lf 4899528713) (lf 4899528713)) (node (lf 129757741859012) (lf 1130534358689366042) (lf 129757741859012) (lf 129757741859012)) (node (lf 3547567) (lf 972862187813208090) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3539325) (lf 936853187238428710) (lf 221195)) (node (lf 792728653582860428) (lf 9150449837458353291292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965263) (lf 8855401035659521736776) (lf 7583965263) (lf 7583965263)) (node (lf 131957436235982) (lf 1130534361642156102) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 999907981678854214) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 900814488574951468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 981902373625217110) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 6494019600652427411464) (lf 16577781943) (lf 16577781943))) (node (node (lf 85231410240267290920763402) (lf 1035933474257109003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 8043735279319965663286) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 104463000838156) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7231889365801174908940) (lf 3162391) (lf 3162391))) (node (node (lf 15235113123) (lf 1117010363385823243) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 1117019159478976570) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143297191) (lf 1130500274499485732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440973) (lf 7969786158045244817434) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 999900282681540634) (lf 548871)) (node (lf 11611185315) (lf 1035947770391609434) (lf 11611185315) (lf 11611185315)) (node (lf 7969930299079227113608) (lf 7822320312737077985344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1108012517094375590) (lf 1130514568150859812) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1400971) (lf 3473791) (lf 7674737338654227218470) (lf 1400971)) (node (lf 3288719403) (lf 8412616103305648078876) (lf 3288719403) (lf 3288719403)) (node (lf 5436416017) (lf 8855419050058031251528) (lf 5436416017) (lf 5436416017)) (node (lf 7584211053) (lf 1130525565817438282) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 900819990092513334) (lf 999913479236993104) (lf 1220629)) (node (lf 12953526455) (lf 8855337969871575646252) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 8855464093750886432854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477880) (lf 7453250292487068925960) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120407060603027) (lf 1080969471201902603) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 8043744286519220420662) (lf 117111478853827) (lf 117111478853827)) (node (lf 778319) (lf 1130517865075179532) (lf 778319) (lf 778319)) (node (lf 3162395) (lf 936849886958714892) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3490139) (lf 101166478606368) (lf 1204363)) (node (lf 1035927981061849222) (lf 126450951569419) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119860593516682) (lf 8043735284817523802176) (lf 119860593516682) (lf 119860593516682)) (node (lf 8121098313) (lf 138001058709546) (lf 8121098313) (lf 8121098313))) (node (node (lf 774704907278172292) (lf 85770967285788) (lf 8191264189316566958122) (lf 774704907278172292)) (node (lf 132503030833297) (lf 9150539909450900865052) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 116555346772044) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 7674512142180183867400) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10537312389) (lf 1116992772206690358) (lf 8781650089261079969866) (lf 10537312389)) (node (lf 4094124077) (lf 9150539918246993887276) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043081) (lf 9150666044325327929434) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754267504860) (lf 891817188951375880) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85837127663781805736280076) (lf 109958276907019) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687883331) (lf 1080963973644107830) (lf 56630687883331) (lf 56630687883331)) (node (lf 6376005665) (lf 1130494776001740822) (lf 6376005665) (lf 6376005665)) (node (lf 3162411) (lf 104463537012756) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 7674593222366639472676) (lf 9463472261)) (node (lf 58827831861283) (lf 7379472334386467536924) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947084) (lf 9150566950839874437184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194667) (lf 936845487368699952) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214731789) (lf 1080949679992307723) (lf 7969903263730184568880) (lf 2214731789)) (node (lf 12013838485) (lf 9150620974244193681436) (lf 12013838485) (lf 12013838485)) (node (lf 117112149942421) (lf 1080990361923141708) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 6272586614173472079880) (lf 2023651) (lf 2023651))) (node (node (lf 118208171532435) (lf 125351036928011) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187618913386528) (lf 9150666019036560490540) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765561280206010400794) (lf 137997836353544) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3285391) (lf 8191264170624869285896) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 136347495530507) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1117002666804314170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7969786155846221561878) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3449251) (lf 8781442903887011250214) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 981870486714007580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966989007) (lf 1117002666804346952) (lf 14966989007) (lf 14966989007)) (node (lf 62129856897071) (lf 138003206357080) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 963864884028997643) (lf 972886383511928902) (lf 1204243)) (node (lf 135802102669479) (lf 94565114003500) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1026937270387376212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 8781388844198808289288) (lf 8121147479) (lf 8121147479))) (node (node (lf 118759605059732) (lf 954868683179196480) (lf 118759605059732) (lf 118759605059732)) (node (lf 15235326147) (lf 8043681236124437119030) (lf 15235326147) (lf 15235326147)) (node (lf 6241869853) (lf 1130488178260787212) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 7969732107153134878732) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 981902375571374166) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 1117010363385823290) (lf 4899512329) (lf 4899512329)) (node (lf 1892455) (lf 138000520839200) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 855775199000576026) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 999903581216423962) (lf 548883)) (node (lf 15369347237) (lf 1080983764853276683) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211803272) (lf 8486403099391829803072) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121016421) (lf 1130500274633703462) (lf 8121016421) (lf 8121016421))) (node (node (lf 42334217805837) (lf 136348770959367) (lf 828759099868315690) (lf 42334217805837)) (node (lf 7449468971) (lf 954848888547278876) (lf 7449468971) (lf 7449468971)) (node (lf 131955422773448) (lf 8855464086054305038408) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856716849) (lf 1071971068376105040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243039678521843716) (lf 954863185889493046) (lf 7969885260326791331908) (lf 1243039678521843716)) (node (lf 16711688377) (lf 981879282807177260) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 1080981565830152278) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 855780695350837256) (lf 2056411) (lf 2056411))) (node (node (lf 981870491076804746) (lf 1116998270033264704) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853765) (lf 8855401025763917086774) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245099727) (lf 1130485979774369812) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375389) (lf 972881982512627724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3440993) (lf 130854232637472) (lf 1597587)) (node (lf 319525) (lf 1117019160485757030) (lf 319525) (lf 319525)) (node (lf 51132727140427) (lf 8855392024062220468288) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030211084331) (lf 1130512369530224682) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1187979) (lf 954848892238331932) (lf 882806693846089776) (lf 1187979)) (node (lf 131953275011216) (lf 9150548916650155622428) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 1026938369496236108) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 6272568599774962565128) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 105562444922938) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9150548925446248644652) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1080989262411546724) (lf 14564368585) (lf 14564368585)) (node (lf 25636552798) (lf 999903580008464392) (lf 25636552798) (lf 25636552798))) (node (node (lf 121506572230797) (lf 116557292929100) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 963875879145439290) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585318752055656528) (lf 138001461198870) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3326251) (lf 7453232284685629177876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 828755800930730020) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 774704904928591900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 7584194661) (lf 16845881528) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 8781650074967428808752) (lf 3288473609)) (node (lf 101167016476820) (lf 819749694074175532) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573217476) (lf 1117024657037197388) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056403) (lf 8781343808202534502408) (lf 2056403) (lf 2056403))) (node (node (lf 10134659209) (lf 7114014731) (lf 10134659209) (lf 10134659209)) (node (lf 140750441922744) (lf 1026920777309962294) (lf 140750441922744) (lf 140750441922744)) (node (lf 122610245066907) (lf 1130500272620437512) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 828743704692031500) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 981901273039798283) (lf 14966579355) (lf 14966579355)) (node (lf 4899528773) (lf 126450682921018) (lf 4899528773) (lf 4899528773)) (node (lf 7315693667) (lf 1130511268944838682) (lf 7315693667) (lf 7315693667)) (node (lf 3350935) (lf 909831588400414742) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3219847) (lf 909828290939273254) (lf 1122313)) (node (lf 97318390292645) (lf 1116978477548388380) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 954873079279550536) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 1130525565414785092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570207763) (lf 1026915282369413164) (lf 972891881070067792) (lf 5570207763)) (node (lf 105015642742935) (lf 7822284272944942678060) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 8855473099850629562452) (lf 122610110881991) (lf 122610110881991)) (node (lf 974903) (lf 855775197792616456) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 963875879145439243) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 9150485880549023481910) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 747674511809495052) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 855775198061051916) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 1035945568885194763) (lf 11476967587) (lf 11476967587)) (node (lf 5973286921) (lf 1117012562409111610) (lf 5973286921) (lf 5973286921)) (node (lf 61029808365639) (lf 138002265882656) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 7674593216869081333786) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 747687700647411744) (lf 1138821)) (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 954868679756578880) (lf 58829979623499) (lf 58829979623499)) (node (lf 925799) (lf 1130512369261789222) (lf 925799) (lf 925799))) (node (node (lf 81000834017453136398098442) (lf 819740897712504843) (lf 909828291207708714) (lf 81000834017453136398098442)) (node (lf 62126769446959) (lf 85769021128732) (lf 62126769446959) (lf 62126769446959)) (node (lf 131955422724240) (lf 9150620998433449492552) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507192107185) (lf 1130534363252768862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670547) (lf 981884780365135883) (lf 7969930296323065118788) (lf 117108525670547)) (node (lf 33539064422427) (lf 1080958476085723180) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882121) (lf 1026940568922259546) (lf 66526426882121) (lf 66526426882121)) (node (lf 761917) (lf 104465953783816) (lf 761917) (lf 761917))) (node (node (lf 18143888236557) (lf 954873081494143048) (lf 18143888236557) (lf 18143888236557)) (node (lf 954873085387358340) (lf 8855419040162426601526) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 122610177982622) (lf 138001461182484) (lf 122610177982622) (lf 122610177982622)) (node (lf 3522845) (lf 8191264172823892541452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3391845) (lf 122058542137376) (lf 872488965)) (node (lf 3288637449) (lf 131950724382826) (lf 3288637449) (lf 3288637449)) (node (lf 51132458688525) (lf 8486466149786613104704) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 1026906483658555403) (lf 1071957878195994672) (lf 1302667)) (node (lf 3959873587) (lf 8855419025868775440412) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1026940568519524428) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 5100748811) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12886466718) (lf 8855419034664868462636) (lf 12886466718) (lf 12886466718)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 17248952513) (lf 7969876220142187741192) (lf 17248952513) (lf 17248952513))) (node (node (lf 120956816408716) (lf 125353654517836) (lf 120956816408716) (lf 120956816408716)) (node (lf 127007486189767) (lf 1080969471201902650) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859683) (lf 1130517865746268182) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 936849887495585812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 882806693040783396) (lf 13221666949)) (node (lf 11476942986) (lf 8043600157037493141532) (lf 11476942986) (lf 11476942986)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 138003608961118) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436219409) (lf 94567328596012) (lf 114361961480272) (lf 5436219409)) (node (lf 30239992635415) (lf 8043600165833586163756) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573102740) (lf 963886875604074580) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1728691) (lf 101164196823048) (lf 1728691) (lf 1728691))) (node (node (lf 14563860617) (lf 136348502523962) (lf 14563860617) (lf 14563860617)) (node (lf 4765294659) (lf 7822284278442500816950) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675162) (lf 1130514566271811592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 1035944471588290644) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 981901273039798330) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076771388835266596) (lf 1130517866014703642) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 765696601867157530) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 1071957877524906022) (lf 900799099506311300)) (node (lf 97318390243469) (lf 8043645193033766928412) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 8412679177889687191624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 1130522267014070342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1080958477897957420) (lf 1071978769453793374) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 864785693569187884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 9150666041026793046100) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 7969741112153366380552) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 1026926274868150283) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 1035927976699068470) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853149) (lf 1130500272888872972) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 6494019602851450667020) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 1080981565829988363) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 1117018059967332410) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526567) (lf 138004682096672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 855777398023864346) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 909818389160312864) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1080989264223535204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1035933474257207360) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925797) (lf 1130525563401519142) (lf 925797) (lf 925797))) (node (node (lf 6346382602072256233604) (lf 85771235573788) (lf 909831589742592042) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 8043735265026314502172) (lf 4362477585) (lf 4362477585)) (node (lf 6107619411) (lf 963886874261880908) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 5534689829625983565832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295474325) (lf 100062672109579) (lf 8781587036667273412678) (lf 14295474325)) (node (lf 1414163272302936090) (lf 8412670155297269645356) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 8120901705) (lf 8855473103149164445786) (lf 8120901705) (lf 8120901705)) (node (lf 2056413) (lf 936849886690279432) (lf 2056413) (lf 2056413))) (node (node (lf 33537319477269) (lf 1026930675263766600) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026937276696404100) (lf 8855464076158700388406) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6376104025) (lf 1130525562193559572) (lf 6376104025) (lf 6376104025)) (node (lf 3227943) (lf 855768601528057876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 6494001601647080685604) (lf 1409392645)) (node (lf 1400875) (lf 1117024657037197323) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 8412697187890150195264) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535279146) (lf 104465416757296) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695903) (lf 1035913685531148316) (lf 7969876242132420296752) (lf 1695903)) (node (lf 1466515) (lf 8855464061865049227292) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 125351439925324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 7969669054559328321544) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 117656804573242) (lf 14429642899) (lf 14429642899)) (node (lf 35738221944865) (lf 1035922479409578028) (lf 35738221944865) (lf 35738221944865)) (node (lf 50033349713947) (lf 16845881461) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 7969885227341442498568) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 9329000524) (lf 2214846491) (lf 2214846491)) (node (lf 7896134315035445444742) (lf 963880277192015930) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181492323) (lf 137999044313114) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 7674755343157132083220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3252619) (lf 7305676356389798494246) (lf 73735)) (node (lf 59926672416811) (lf 864776894657544220) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731143) (lf 1026930672914759752) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 111063426048074) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 94567060308012) (lf 891820490707484740) (lf 11879456905)) (node (lf 101717107957927) (lf 864785690750566444) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 8486484175180238897236) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 6493992579054663139336) (lf 958549) (lf 958549))) (node (node (lf 14564139157) (lf 900825487919087680) (lf 14564139157) (lf 14564139157)) (node (lf 6644392003) (lf 9150449851752004452406) (lf 6644392003) (lf 6644392003)) (node (lf 1810525) (lf 1130525561388253192) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 747674506507845644) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 1080980468130512980) (lf 2214830097) (lf 2214830097)) (node (lf 5436416069) (lf 1117009263874179130) (lf 5436416069) (lf 5436416069)) (node (lf 129757741858980) (lf 137999715434528) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195205) (lf 6125057707475405668378) (lf 3195205) (lf 3195205)))) (node (node (node (lf 352267) (lf 3359103) (lf 972881984257458214) (lf 352267)) (node (lf 1062946280693907620) (lf 900805692481929244) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436448841) (lf 9150548940839411433544) (lf 5436448841) (lf 5436448841)) (node (lf 16108085454) (lf 936859781019861066) (lf 16108085454) (lf 16108085454))) (node (node (lf 14161207443) (lf 100059450884107) (lf 1071965575716913222) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7822320301741961707564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 8855419057754612645974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 828755799051681800) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590831888008332066826) (lf 1035933476740448320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 8412670160794827784246) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087639) (lf 138001461116940) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1117010364661170262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 131948912394298) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805189808295) (lf 138001058660388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 104465953931290) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a061808336a4ff1c3c718918b1c5d49f642f879e9bf7099412e8dfaa4f71e6c93cc85f0eb548b603c807d00fe370c70681cd245949de70c918b1c2d49d603080ad245e04e2938c0e701e249c2939c8810f8549c68fb8dc2a4df02fc19d526d8e1e49ae0448426a4d317a469a526781a6033c6a35265838207146df425b84b635b2931ce190be639c28a9c86f0ec5215e361871922a6215a930d25d0e5d497e36d91c524bb1c648a9887ea4b739d48c28e8ca4b3014404f525790de1ea28c2c471230949560df8197015a024c3b5886d0ec1494e02980a2a4a3020c023809ea49f198c5fc524d8e3e492e0a781b4a4931c7c0238049037148f6231923ca48f116c22f8e708e971fac056874b0ee91d0e3a192458ede02b2921c0ad07561dbc920c85f0fc948fe03180651c2d48f6041923b8e1e109a91cc71b0da21b1417d8353066948ce1ad84e5075d46163879184a45b4744911c02d04ad486e31b835b0a7a10828f5c08523d52cd68c58e7a8e7f2cd490487a31cb21cfc90d8e26a43f039c07891f71b89486e72c8b350e7e1c6c03f921b06a60cd419b82d505de06f40ea81cd2445486e72c8b350e7e38f26fec08908c6030239fd2090f4601ac38f870f05c20cec11180b7017e06f40ea81cd006207940f681b70856486c39f8de71b8e35dc6fe8e231c9a39140cb853d04c2292239fc061244e487c916873f04b609746b6522d851637bc6c18dd31d0e034c0cb846123f1487e38f81b70e1e35cc6fd8dc51bc638c471b8265032e14f4524521b83a202dc3d1921f1b512cd6035921b03da2cd472c871b245a06f40ea81d1039a0d4c19a82d5246548de91780aca46b217c3c052338106486491392231c7948c62728daca4470a2c6d68de91b92018407880d30266488c917c78110be1dba916c71b23a948ae0e281c71b7548a631b8db4a44f01f403f8dc4a43b21b43be521ba43601ac368921d044547e603091f8a3d347a43ab522589ca04e2911cdad1cae018423080aca44301ac59ac2e104451e36425878c8e7f0a3c03f870f08b618dc59a824b0f521cfc3b680ad01a636fc29e8df4a43f00b48fb80310e1e02fc0ea81d1085636ac6d28da11b6a36ec12d86370a7a2cd290dc6d12436487617082ca9c07380c6a483d11c09486e00d871d0106486413f91df014548660fa8256a42f0fc41cc5215867a078a909c34905c20cd2908c33d05aa0cd2907c1c5026548364378788a41703c429e817ea4131c741409207850a021c0f78256a40b21b43f0520390de1db23a3c17f0f121e3439f87470eda1fcc05680070835475e38d91d6a4031c3c8ffc085031947f636886c500d201ac17d91e0a3f702cc15551f981e202b43b6876f0e7e1d0c3c4878102fe15fc09a51f7839a47428fac30d066947ce43787789cb347cc1868e58a3e70cd41818e588f47021c12947498e921e8a8f8c87510811dce3d180ad0e921dca8f5c70f23d547be3b287430ef604228f6c08523d703ec0c851e990da1daa8f3c04f013d4796387845d08b2478e73e918b1d11478605d833aa3bf02cc19d51dd80d6476e0f68222a3b30c14383485380d607b4112474f8e9e214a8ebc0df23ab0d4c19b51cd80da0d848e651d3809a458a8e8c70f239f02140c851cd8d9e1b141e083c308e2140a3e0c0bf066d1d4e3a987c0a39707dc0fc86d8a3931f441a151c7828a0bea0d2c17703494716371872e874b1bc41d284e6a3870aec16651ab8e3216cc8d58872a3831be41828708a37f1be439a83090e111d4641887510fb20d0a8dec7330e0946ee0a28504a37307cc01947558eaa1f428dbc1ef234b014410a45238946148c8d251b58dde1cba8d9c4a3234d46c63e887bb91021eea8d7c311059946b62d7880f235721d441651a9894614948d3c579234b047c26851a3895614942ba812509a1468618681250599467e36d8702a33b1bdc295919b8e6a4666187870890b7216c361481190ce20428cbc82710661f2a40fc881103d1d363a687bf05b5205e4408816a32b0aa406051938b5e125e4328867105d123e24780b5092d46462ee8725099d463e37782d88a1f1b7c287849b0975463600c802f072d094604381ef04a1462e044846b06d210aa8c4d1891e920f5479f518987d20f6479e5187816602d42cc518589f616528c1c06d07821bec1df51818fce45fe4258782a2fb02e405e8032a2f71c6441c886710ed07ce0f881f30db145e6036846b077d45de351917588ea03028b9c0f9096945c636386d30a0545be39a870ca2db1bd4385516b86ca0d9c16386d8a2d3119c24a516780ce037c03b45078222081c01945018a0e1b2428051659aae14f46af459788ca01b41f883610781164e2cb80bf0b254576232915ca2c7019c07083ff00ed45862338598a2bf019c23283f9078145761fc8494a2b71c641a0887310ea1f4a8acc213041600ca8abc565082e192c8aac5410e32207c8a9c88110e120de43a8836a2a3099c8a7c7190f6e215443c514d8dae1b240e581cd05f1452e2b284170a8d45262b08542a28f1cb48a2c8612287220443f51418206062a89fc6d30d92088c3034cd98a2a146c66c513d8db61ba4381513b894e12a40195139856e0c9418d5137a21643f42f99080a26b15842bf849f0a8144ce328856b088544c628a851f181144be61e8513182944b614e865304cd) (ReplayFast.packedGroup 6 0x6dc6ef8dc100fa1c7c0c681b700be06f46e092cd045a08c43c0885f0f1603c40c991e502fe14f491d8e4d03aa390291dcbb51c1207547004dc1831a08c41168dc11b8d479638f818d036e08c411691e51c0e2ed472251e5817e02dc91d4ddf831a064c0de80bf016e017c3878dc300fa03c4966878110be1e2c0bf8ddf084e38626efc53d0f43387c0ea8e14831b073411a8e15017e02dc38792d525e609048f2818c848301fc03d80811bc635cc718923d0b4e38ca0c6d2d5039a38ac0e6929304824bcc9748ddf039a06f405f80bb016e017c387818d031e00b401780e7085604cc3c1884b0ee21f9c056828f044a39849738e6a848301bc0669267018a09046f3418d80de063497081cd031a4bdc97981bd00be1e8405652f7850e39020c6d2f3039a06f405f805f031a09043d080ad051e37ac735867f0d3a4bb62d38e648f434ba46ef81bd00be1dbc42f87810b0a04da3b1c30305f109060b792bd017e03340688df11ad648f49768dee831b064c96a816f257a07340de805f0e3e1c6c04580c503761d8c12c824104c202b43b5886d0f3206343d092f585920d3a3b1c0c525e64ba46ef81cd037a02fc05d805f01224b443b287630792217c43787810eda04dc05684d909ca0a3c72e8e6b0bfa0f12979c1cf039a39a274bc0bf08ae116c73d8e9725e317f434152e9846a07349748e14a5df017c01e83e700e149de3879276a3cb1164230845d23ca1a0c2fe84271ce14ba611d92e8a5db18dc3e18df6a5d30b540e692e91c01380e05f80b700be01bc3878e07231610ac702835506c6139470183a8a5d718dc71552e98176476a973c5e7246617f472e52e58bfa08ec70252e38bce0892970c0cd24ce379a954c46123c948566f7918b1bd9377e0e692a88f4306f4059871d0506377c90a82aa8cdf0a340f4807f0ee21e84056821f0bce19bc34191e51d2d480e00980ad24061cf296fc82b0f594b761718ae684df07bc13747eb8f9e1faa96dc08304e2094a96cc76d01591de601c805f019a0654038877902114a0e387928302660214073818ea5af06f49009264a5ab021c90c52d38326065c92c8d7a84df021c1378254a44307b491052d180be03140488071259f49e43b252cd81e204ca965c561093e15fc2a152c9839a0cda963c07f04914b0633c86cd0d8a1c6c38e92c0831b021438f870f055602cc06d818d23a203d40dd52c586560a641a352c386060b32960c60108ca1a8a95fc32506814af615c92b500de0c0c8f586d10d8a058c6c982f8a577220c3e2c8750f894ae602f80cd0382078c09992350f354ade38785929b832ed46e052b585720c0c6e4525981064962957c71f036a28ec5658d6324b3036c13b9258a5434ab43ea52918e32218c43a8872a3d302b48f480709c3b006402381bb031d2fce6f08e1f0b4a38725aec151069d1f0e34e867e8e070ee42844497892e16c215cc7030572254438786d10f862b9c6e68b5d1b2e0b441868bf314d6063405982ab1bd609dc0ce8d7e97e71c7c0dd8bb581b609dc1554b5d92a21c3c9504ae786920cd23e1c7c3059237ec15c871d1b9a4ad47209291176a0a1414c8ae68f870ae436882d11bf639041868311176a300414c8ae7041e188c5f942b985724abc3e18b5ca55f0ae495787c3066a393c1888c55256e15f48e2888310ea1f149478623064e312c1078af6a56f1c3c62185811cd14a36368928ca55f0ae436882cb05a20c3495752b58da24ac618682caa55f1c3c19a89831b9a4a86088811d031d247e441882190ea20823e1c30d0e071b449508e4e85730cf419283351c9e0ae415b831d0f861f1c3e6888110ce1f743e887bf11161c0c188891e971b0a841a0491fa36a1c3c432c5811a491c0e37482d904660d0215cc70f172a247c19e8335255604bc69f83250d8a1b3c9578ba90dc64ac418e831f03d60ae495a87d50fb6219c3ee886511161c0c8e2850b0afa162c2818b8ca56b01841a0834305320a540e0824b02664ace91a87aaa5631b8c38d871d0f861f3444087dd0fa2222c1a0872d05260a8433086a5174d4abe19e83350622393a8e4d28f0f8622048e452ad90ce2192955cdcd255347ac6d752a7a3d63722952c81d10662222407c875101d4a8e08e82cca5430b346c98dc8a53f10ac730529d84ae38aa3aac3410eaa1f0a94dc6ed0b0a1cba94cce6108b639aa94bc08504a54a560e6833aa3d7072c8f55291810a1c3c9485293810a1c3c01b80391afe365c948c0f5035a063a947c2b7063921fe440887f23891de63bc886f0eb14a366c982cca473371431b8dd2a3ab0a4c8ea873f1bf608cc70951d78166475a8eacdfb05261c6c91c91d4a2cb45946a2528b8d5a19fa91ccdfb0f460a4c362871b0d9e02fc0de81cd03a20754341922706a648e42fe83350a120b549458e511cae117414a829f1b5a372427280f124e94a2e3878af315e2162c72b528988d20302912c4750b31487e0308e371c5e487c0e49224a4ef117422c9276a4a30744171833aa3cf03649284d9381ea47da6c8c0b3016e479a6b1cd931b22358c0ca8d669b2306740cb8d909b27364c6df81991ad54a1e189830b06694a06940833aa4cb49946d081bf1b454a160de8de3037e07046e291eb1b514a0e09980f101d236428fac24b015a480c3d447a790da1e9a6fdc30323e9096e6fd825b1ae5)) (q (ReplayFast.packedGroup 6 0x4c6a982cdab074606340eb92130f3a02fc9788e50a53f1e740e88dc6a43702fc387921b255239ec74b9304a43719fc978869d1cf6114c73a4d9f9bea462c0ca81971d0e367c6c686371b22096412651e38e1e478a716c79d1b560e8c05f867f25e21a7473d8ded0b4e39d26e3c70f1cba39a48c5853d1cc136c693f853d1c6d1e760c683a325aa489c0de805f1b8e4c343ce8ddd1b8a4c7414780ac8f3b371c1d192d50e1e4c243ce8bed1b6207547158e6b2646382e31b8e609b631c3c984879d17da486c6e383a1031a1b3436281d71cb219b43008bea8f3b4c2490d81bd00be382c6d881d50f3a36ba6d8d21b261a371c0c683a325aa489c0de805f03ae39646d880ad051e38b40788da89b6336c4705d21b261a371c0ba8e0b03aa38b494f5309a642486c9868dc7031a0e8c96a9227037a017c9929309015a4ca41d0870f0d8a1b3c28481d7263e3962984d21b1b5606341d192d5244e06f43b6886f0f1205fc07893091b5d4c96990921b261a371c0c683a325aa489c0de805f02f64c940568e2d26530754993ce2b051e39aa716c3a325aa06340de80bf016e017c38781d71cb20a3c6d48e3709ca14f498d8e310f0610ac425835506c61f9c1d483d11c594c960de870f0ede217c3c08db10afa0754971d30323ca4c6a6d8c76f10be1e043b5886d0f32486c6d583a3031a06f402f81d7242637a46d8921183c648449664db1a4364c341d180bf017602dc3878dbb0a7a36d421592e306c636c290dd30d1b8e06341d192d5244e06f402f812f03a24c0c7158e6b051e02b43b6886f0fde4c8c90d8e60a64706341d192d5244e4c340de805f1b8e39ac715828f015a02fc05d80b70e1e10ac97183631cb54c860bb81731c1607546e38e0b1cb207441d083a325aa1c3c36286cf0a124a7c98fc28f1b5238dc272867519f94a7e70581d11b560e8c909930d031a4b5491381bd00be02b43b7885f0f0236b498d84e51cad382e0c9930d1b8e36ac0c683a325aa489c0de805f1c5639ac6f5828f032a065c0568d971afe1db492c8d9110de380412c873d0f524a7a701c18d07464b549138249049a079c7058e090c6e380a98ed30d1b8e0e8c0c680bf017602dc387931508564b8c1b18dce9b4b36a46b28da51b2237060f38dc0a637017c09a5319817e02cc05b870f084e02846c1853d1b194c5e00d8224a62b0e8c96a818d257a48e691c8ddca62718dc2105311816602dc05052e38ede217c3f283550062017c1e892e307554c3e16a8222a61b371c22f930b9cb239aa6e3cdab017e02dc387867f0d3a371c22b8451084e3a026e3cdab074606346e38dcd242637226e3cdc71bd636ac1d192fda42637a2970d22d1be9371e1ee80bf0d06179c0de805f0e1e371c2be81d5260603c497e83ab0fce212c3c192e0a5fb001497e4dc79b560e8c6e38e6925db484c72b4dc787ba36ac05f867f0d3a1a0c2f381bd25da074498580f11b8d4c2e6d583a3031a075c984d2131b59371e02f93089b570e8c0c681bd017e017c11e8dc71c8207440ea873f1b56393434192f101e2179c72183dd08ba4c26272813523020eb2983d26d1ce14c168c58e86a53f0e8c96a8e2b031a489c05f80b700be1c3c01d81e70026092c1aa8637253d491e9238e7d08ae3a22981ce6903a636ba980c76b01594bfe91e8e60a5ef4bdc71552fb846a3852973c70f08b21174730918b1cb90e8e11a83a303a2385293bce6b0522385259acb351d0d49c60668dea87470e8c11a8da6a47702dc0f281e904ae36a290ac70f08b6117c90a43a3846a0e8a916c1d51bd5388609584d49bbf21d442c86c29b83096412443a39bc20e8c11a8ddf1b820b545738e129b83377c6e083a3046a075470f927724e248b40c68dc3019a06f405f805f259a4ae43c18197109635c43b892db015a38342d3828f1c361f0c7104ddf846a08f470743a39b8203340c681bd00be0e8c70a82311b9a390407892cd25721df40c9819710da4ba46bf875700e2496401d8e00874737041d18e148f3b03c403e92e702f90e8e0c680cd037a02fc05d805f0e3e1c6c6e6929d00fa03c497d8193036a06dc91d81e3009e0d443cd879d25b6217c4258e2b0e821d6c3c08771051a04d405684d91bbe01c400983c907460d541df8e5c9bbf02cc05b803b1c0209dc0514dc1867a370416a83351bbe48ec97d52fd831a3734078812f03ae03340de805f0e1e4bf297dd2e9031a3734078812f03ae03340de805f0e1e4bec97ec0710eae21b43be92e0a5f702cc05b8035006e02846bf529d816e07940f4929ca5d304bc0c681d707924ba497c8e64a5d30f5c1f592e91cba13bc73352f9817e02cc24852f3832a065c6cb8d7f009e0282974c3c9017e02ec1eb83e11cba396c1b083bea477063416a83351b9a03c409781d7037a02fc059805f0e1e164c26c81350efa21b43ab923b07924bcc73384ef1cba0f5c97452f3879202fc05985ad25d31244732523b8e3e06340db82d5066a04bc0eb857d019a017c038803b046248ec72052e78e1e1e2c42f878125c304d48f2c4d90b25377e19e8dc105aa0cd470a4dc1819a06340de805f1b8208d46e1807d259a1df43c1886d10961d843b887a1015a377c11d8df89bbf06346e1807d067a033405982951c1e49641558d7104b200dc6ef47a1a4ee1e826efc1970121370619e818d0e3e) (q (ReplayFast.packedGroup 6 0x109a90cce170462390a73dc3a3255201f40e3817d26160a3c02f80ad0ede217c3cf87e50e1e36448c580ab17ca39ec90ac70f231602ac3a192119cba0cdc744c3491ca139ee6d28e749c8b02ac71cce151c720cda6d8c2d506752f96044870f17c9369614780ab00be386c73281e90be60cec16a821e97cb118c0718da508551d0e02f83d701121c3c2c583a906aa10a20bec70f1b22462c1d192a9038e01f405586c50d9e4c2c3a192d51b6238ac19d833702fa0b54177833d1b5214246f180f109ca4ae493a81770cea2f926ccc2311c811d0e3a18d991b2138e61a48e129b331c3c0448d989c5b198c332924f02ee2b0a3a1c70f1b22462c1d192a9038e01f402f8e391c1a38ac148817d0e861e04055833b05aa487c6d492511c4d382e2e682149aef35dc91e8e4882fb022405580c3019e0314068817d04ae008c06084631c924b6c6c34dab806e02526ccc257006210a26c8c3a30a7a3a246cc8e31051e4aa40e3807d00be364405680cd1bdd364629e81c70156017c3b7885f0f02398419d833705aa36447058e189b3314f46cc4d9f9b5638626ccc0871b3d36461188e53069239121d1c70f0746364423485810cfe1a7411e8e4c9b2316047468d911b3238dc7168e6f837e37d2716c6830bce160474380ab1cd20cec7168df71cf64bc411a8e1e9bef113c02f835b1bed382602f8df787ae0eaa6ccc581010e38226c8c5811d1a02e405a84731cf639a47048e371b2236649154d9181560cdc19d83d70b023a1c1ad844f01a2364403e805f1c5a0eac2f3867b0d0a37dc1438e4d1cd70d2472b4df7889e02b43b5876d10da21bc40287a91bed38b616a8e87089e034403e805f0fca1f9c42f884b0ede1e0c056828d1c3e382e17792cd0831382690c82571c3e07bc1168e089bef122420b842d086609347378d8d04b2494a6bbc0cf018a35da6e0d195069247f26d5c2311c89367e90c82571c3207bc1168e069b2305dc0bd8d911b3e36ec0558e6906760cdc16a833d257237d26d2c0250181367e38783a30a7a36440bd817701561064730833b066e0b5419e92b91bdd36466c88d9b9cd236669288e569b2314f438783a31cc24944729479d810e095c018870f08de10aa3adc6070d050e8e044846f084d092633f92f11c861a7473a41e78d9e1b141d085090e1e39a46d78e6b1cca35fc272923d1c1633f20c6ce691cca35fc29e92fe82fb38dc6b98e330a7a48f471840ab8156033c06683a31bce4bf493880ab8746063405f870f0f3a02ac6e8918b25e24c52055c2490eb6075405f870f015605f48c5929882fb49b492340ab83ce092405f83a30f3a1d6c0ea817d03a602ac0c692d5244e06f402f870f015a1dac3b6886d10de1d5c3f78e6b1cba462c6d78e6125d24c4c002807083cf079c3ad4249817e0e8c3ad92f104911d6e1d192d50eb638b405f879d02fa39641478dab1b1f484c713475b9c5a0e8c6d5879d243602ac0c692d5244e06f402f80ad0eb6484c0e88e59031a0e8c96a9227037a017c056876d10de1fbc055870f1b1e36448c58d99001e03c49898db49b3336446c7870f231606341d192d5244e06f402f80ad0ede217c3c0876d10de1fbc3b5886d0eae02ac6d6931b09b236649898e529b3302fc05d805f06aa00141df83c900e136463ce8e509b1f0e8c3c4d2d51c4d1d6e3b6886f0fde1e2491381bd0e1e1d6c0bf800f1c563974735918b262639823adc0b3016e064c9798dea8e831dd405644199b7614f46da40ab8f3a0e8c05f870f1b3e07540be80ab0492462c9789298849307543ce8e5c82fb4a7c1478e5d25e239aa055c0ab1b3e074c0ea879d031a0e8c96a9227037a02fc02f870f015a1db443787890f5239748c592f103ce09240be800d01e2093c9148dbc8493367c3b7885f0f0207542be81bd0e1e05ec97141e783aa4c12055cd9f03a6363c6cc80ab242a37da055c3a325aa1e746d280ab02ea05dc0c98dab031a489c0de80bf0176017c0ca81970832116c9368db51b36360c73892591b22381c12c803b03ce09243d5885f0e821d6c3c0801300e24c6c1aa83c909b20efa20cc17723c610642098bd09b4b49fc22d8e389b33064c3ce8dab074602fc34192f11bda065c6c0925925c9363e6cf81d507464b5490893271b3e075490881770f3a36ac0c683a325aa489c0de805f0e1e02b43b5876d10da21bc3ab87a9260a36648c5922d02ee064c0e981d51b5606341d192d5244e06540cb8d8f1cd6382c0c683a325aa489c02f824f00064ba40384d8f9b1e359492c8da49b33064c6f68195032e36646c092591b223704702530587464a7e96a8e2aa4231e741d180bf1c074bc472e4d9f8f3a36ac0c683a325aa489c0de805f1b62486c94f81d7260a396414780ad0ed61dbc436885f0f321e046cf8e031b7648446fa4e039b3e0e8c96a879d1b62063494f81d7260a39641478dab2436489c0de870f0a7a380c8c591f91b69380e3ce818d07464b5491381bd23f236ca6cfc18d07464b549138dab0f3a486c0de805f1b624a7c0eb93051cb20a3c056876d10de1ea4387819302ee380c6cf8e7a9c0705dc0c9818d07464b549138dab0f3a486c0de805f1b624a7c0eb93051cb20a3c056876f10be1e043f2876d10de1ea4387853d2612462c6f78db5032a065c6cd8d8324b2364412c8e02a61305d40de8db30b16) (ReplayFast.packedGroup 6 0x2ac02f80ad0ede217c3f2930b1c9239167228e4e9c9315f41d0870f0d8a1b3c2848daf09ca0eb667e866d0759391603582e5044608a401685e7029a13641d64e23838e39a270cc4751c1337ac6f4c5a71cd137869668dba8ed702ac36886c525f60cdc19d834905f61dac2268de11bd21d6c8c28e229bd33964954845f08b6496c5f29247230a3a1a6f0c44d08a22f3c59a476ba5f602ac19b834923fa00ec387876b1bc237a470d80e317ca1f0c0608e191cb2021c50686371c1937a697d803b0ed637847048e5901560cdc1a491fd0e1e37a47288e552316038c72980c1010e2834721c6371c4d38260558337069237fe3e18e549bd337843b592fb01560cdc1a491fd00761c3c36686c507421d6c72c860b0be6395450380e3018137863b580ab179e08d43cc4d7b81560cdc1a48de88ed74bec055833706921dac0df8de88ed735ec97d8e5901560cdc1a4876b1c251e666f085a71c3d1dae05592fb066e0d2419e807d00be0a44056876b045a21b46f48dff0f324b4c0f14d7b81564bec19b834908d2395497d84751c1211cc0558337069235ec7284e09838e39ba6bdd2fb01560cdc1a48e1325f611bc0558337069201f4704828d0bda394c1ad8df701560cdc1a4803b00fa1f8c43787ef083610cc71392db1af53826055833b05aa017c056876f10be1f943cf85ed1c12004410f4e398e1e021c9758a0c94074c2c70a870f0d9a1b141d085f30c16280c50380c09c471134387875b0cfe462c34e8e8d08b23a0270bc7e31c1f21bc3f74e07810e030259ac70f08a6113c59a4253810e094c6d8c2a70181367e989841b1c5610cc96d8d7e9ae31f8c3f2886f10be1fbc3b7841b015a10cc146817d9afe4b6c715417580be35c201dc0ab02fa00ec06180cd019e03140688deb1bce35ac19b80831be20d2423381749b2302ac19b871b25020d4a6c7c47901561c6c38e92f10cfe397419b8e890d593606056922f026935de38d871d251500ee0be870f015600ec2cc4d7180e200141d44bfb82de06fc9328deb17a30bbc19d4bcf8e1e16622f8c70f074702242154175a3fa030201dc17d08e211d401d8e5d02ea390c39f82311c2d05d6055817d08e2484401dc17d08ea119c01d8e6502ea392439f82311c3505d6055817d08ce00ec73283370692395201dc17d08ea4c2c2368467089a15f403e805f0e361c741eb803b051e05d435483a30e7e398469f8e410a7218dc3478bff02f20c5c056876b0ede21b442f88050fca12246fb84310be249821d1c17d08ea119c38d871d02ea1aa4985803b051e11b4238844d00fa017c36686c50c16367c31b83a3015a05e43a1cbd10cca2ffa1d1c76f10be1f941eb805f0e8505d60be846d02ea0e8c73092131ca50e8e5e7817d08ea4c2c01d84710c6e0e8c36686c50c012f3e0ba817d08da02ac0bb817b179e398419d833705aa0bbc19e8def257236d25e7c44d00fa05f423a930b00760a3c02f8179015a1dbc42f87e507ae1d0e387835b1b0105d60be803b08da02ac0ba87431cc20cdc1a48e528e8705f423a86c508e21b34305930b015618dc5fc85f31c7105d60be8475261600ec147846d089a01f4055805f02f202b43b7885f0fca1e7c72281e90be637dc10f8db11cc100ee0be8475007605d496a873f1c5505d60be847508ce1c6c38e803b0d524c2c2368471089a1b34362860b179e05d40bc8bd10be61d0c7074bd1a49e2fea0bacbd102ea367a5e8c28b0522383a5e7ce230462383201dc03b25aa363c715403b82fa11d4985846d08e2113405c807d0156017c36686c50c1635c45e88bcf00764b6c70682911aee4a143a5403b807606fc6b54bcf88662f3a5e8ce3124c63984129924f066e0a945fd4bcf97a219b45e74d7182fa113403e80ab02f205dc7038d9100764b6c71583370692389a01dc17d08ea4c2c236844d1ae600ec6b84e0782fa11d4985846d089a38c470c803b852200ea6c8c03706b610cc049876510be1f946c84e0580d603023adc6cd0d8a1d6a6fcc70f01561662420c84110ea3696441872a9b23017c38783d71b0347941d4417580fa05d4707808704ae07bc11b8df882eb0d6c02f80ad0ede217c3f280ab0e1e17cc6fb83af09b2167423382311c9100ee043807d00be02b40be80ab04de4b6c129825704b207940ba8d6d007639c26b6c70f031b11c42cc403b8eda21bc39e876b10da1d8403e805f1c0a360401d818c82eb01f402f80ad0eda21bc39e876b10da1d846b6803b045a38646b8835b02e935b63b6886f0e7a1dac436876100fa017c7038d6d06b600dc0bac175012135de055805f0e1e0d6c2f983af1bee136471984670b39105620a8d768e871c6c38e84790d1e1aa43368bfe874717a45fc417d874605f473487431aef387c976873e8e8705f420ac4150462393220ac0ab1cd60cda0c6cdab012210540bac175002505f61d180ab1b2235dc0be80cd018a03440c68e7b0e7d05f60be83a31b2235dc985828f01124aa40e3807d00be1c3c056876f10be1f946d2873f1b8e1d0c2138e649b4b0e8c954807d038e05f46c88d7726160a3c02f80ad0ede217c3f280ab17ca485473292131ca935de6c880ab1b4a033406780d11aee39ee5f28df09b4b05f41d1930b051e1c3c6c8918b2552071c03e805f015a1dbc42f8e7b24321e7c3f280890e1e1d0c6d2842788c6)))) (q (q (ReplayFast.packedGroup 6 0x1b1417f92270e1e1b3c91f875b1af611342848e611c2a39747348daf1cca0d6c272853d170e08741d78dad1ae1064671581911bc2370450191850742366c3878e611bd6371c985863701560fe49268d91156a065c6bf4a038d8a1b343058d9b01be1c7c7308e151cba4c2c50185f30c6e2fe40bb924b1585378691c92b49b83366c6e081551ca5370636281910d9a38ac6cd8dbd230a182c70a8e5d261617cc31b867517f205dc9268ac29b7b36f41d08e691b3e2f3a6dece611cd214f433a86372615366e01d8d52832306443ad91851b361f0c6cf8e649b6b055c27f4dad9cca03546f54d998076351c06a8d589b23011c06f806900ed360e29e8e56832311d4067c7c301573824732403b819e0644055833b05c24a34067803b0323033c0c88d909af711d43ad403b81560cec170803b1b9110ae964929506920bea0c8c0cf007602ac36886c5066e0cec1a492a705f5033e01d80ab0e1e37340428191005e033c2148e60819f00ec9558dcd0e1e0214055819101ce0084016842b019e4af40408d7b1c2a4b5471592f70c6e4c2c6c78d83038237aa6c1c05f1b0602b26c7c44d08ae380a6c1c05f0ede217c3c0930f026535ee2158d9897f71a3c24447899af636f2067c0cd019e379a215c03b257a02ac02f870f17f63734955930b010a0644949802f0f1201fc14786371cc2462c2158e5d089a118c2368d831cca39a41eb81c923d135ee31b8da897f700ec055871f0e1e1f0c6c18dcd1cca02149008191004203d46bd803b25563734949805f089a11bc23a84731cc239a472e835b17f535ee6bd80c09b0703340688df09af7036c0dd4bfb87ae139403883a917cb48143ab47c388d21f0a3c4c03b01561c3c6e68e2b0ed702149118190807700ec06680cf1bce1dac01d80cd1af51dae938803a8ceb3854985870f0d9a1b143058e5d0be63472213c089084d00ee11e803a885f1b343628602807700ec2178dfb1c7910be01d8e40882b1fac1d442498e1e348c3368d1e807700ec055870f05261dac0358415089a10bc3c482492616116c33a80e3018219cc5064789885e11341d084570cea2f943e192468ceb49b4740442f889a114422a844f23c64bc498344158ed602ac5fd842f0ed64b540358293007601f40b780ab00be1c7c38784151b1e0cdc19d833d05aa0bbc33a82491cb21e2414780ad0ede217c3c08dad01c62f940608083141a06dc31b88b51bde065c6c14789815638cc6f18da901c603c406092b90106065c6b9467580fa017c3c48675051e02b43b7885f0f0236b42328e189b5b017c9668db69b1f1054217876b00d60a4c01d80ab179e0924732930b01c62f9471c80c0979f39942328e5c8ceb19d474884651cf91e2671984651c5d19d623484731ce91056217876b007602ac3c4833b24260b541778d8f1bfe39646da8675179e10526c7c7890ed602ac19d82ef05aa10bc96a803b00fa017c6c78e591b6a19d420a846708da38cc740828f1b5919d61d086c50d9e15f428486749b6b1e243b580ab06760bbc21792d5007601f402f8db71b522f941478db51b5b02b47228e0f0ed919d603e870f01e2139467e867524e9363e1d0807d0e1e1b14367847508d236b42848e331b6e2f8407884e519fa091493a4789885e1dac96a803b00fa02ac02f87891b1e1f0c7324dad88ea11a47464789885e1dac96a803b00fa02ac02f87891b1f4c9c056876d10de1fbc7158e6526162f947228e608f1311a4732442f8ed602ac5fd842f0ed64b54055870f1c920cec16a82ef0f1236b46c78e590b3201f402f8e371bc20a3c91b4dad8f1239243b580ab06760bbc16a9213085e4b546d6930b25e2169c6f647899c921dac2178789242637e472b47899c921e241d0876b01560cec17782d5066e484c21792d500761c3c36286cf0afa36b4284930b17c219fc6e082a5141a090c4764e399c723982724c42f1b3e37e47344d9f8b4e37aa394c433136910be3b592d5015610bc19d921317f60b5417787291b3e36b472c4e19a59a36ca6f0c05f1bc136b603e805f1c4e0a3c056876f10be1e049668dac9b3f11cc7284729885e1dac055833b05de0b545fd921325aa01f402f870f07ae367c72c8729082a11b43c4828f015a1dbc42f87e50f02479470c4e4586b64c4a70cc3a9001e0d6c09c8db48f131dac90987888e530f5c1d0803b00fa017c36286cf0afa1ca4284828f015a1dbc42f87e524620eb638783ac9b3f10bc3b5921308ea395c367842f0ed602ac19d82ef0d8a0e8423a850917f64b5401d807d00be1c3c3948d9f015a2f841228df78b0a33f25f0c70f0b0a2f826cfc46f085e1dac055833b05de2fec02f876f10be1e046cf8db501e2139409a4d9f8ede217c3f2876d10de1fbc1eb842f0ed602ac19d82ef066e02d405c806b007601f402f835b1bee0ea420d85e709ca10cc33d93171aca34fe15280a28e53169c6f1442f9c8a10bc71184711cb910be722876b25aa3864993803b00fa017c38780ad0eda21bc3f78d3f1c563974985918b08e2398473486371b3e2fb420f835d06be0c6418b8729085e10c442b4e459c321dac01d807d0156017c1eb8e49038a388c9858daf08da39841ad8d9f0fe2217c3f28e449c931dac96a8e19264e00ec03e805f015a39243b6886f0fde39a4985846d1cc20d6c6cf4e4987ae38643b5803b00fa) (ReplayFast.packedGroup 6 0x10dc8ad42b9810236a43c4828d0f861a0c6db85e701aa1dcc10f40ab9c9e0ae4055816f0076298c96a92f72556354c7308deb1c8201840e0815b0102034c6cb80e902c2399c20a81cf1cd22ffc5614415815605bc9558deb057239040698e61010200ec6a9868f0382018496a92f700d6021438f9201037616b406c8e6500ee458c1fc83c917f2396c72e80ad06b2137c20a877497ff116474b4bf980d611340604a63857202ac8f5816f0076096c9558d531cc238546f58e4103821a3c0ad808101a60a246cb80e902c2399c5319201039e39a49738ac389ba3602531c71f0d9e13447338deb1b2e385401d8d5300ce1b3436281bb01b201dc2d68e6522c60fe472d8e5d0c0e141425c85ed09be33523f2c0e902650ae615c80ab1c9e00ec6a9806b1bd605847338a630fca16947344a638076354c0b08e671bd616b473247e5810a073c6bd476f8076354215cc0ab1cc200ec6a980850e3e1c3c15c92db04ae00b40c781bb02b6393a15ccdeb02de47ac36886c505fe0ae4715863726161f0c7328e4f0076354c0b085ad1ccd1a3e02480850e3e1c3c70e425b80c2018c6d3417d8102018c01d87c31ab2366422780ad0ede217c3cf817d043e07940f482571a9905f601d85e70d0611cc2f68d54815737340be92d5244e01ac01d871d0156354c7308e411c561f9498586370d1e038453180770092012c023924904fe096c6b18a4e94c74c2c720803b1aa61b34362871b0e3a0fe435286011cba1a34934468f9cc205f496a8e2b244e02ac3f2930b0c6e390401d8d530e361c7c387871d0d5239943478bff1a4605dc727872915911f967208deb01a606fc01d8d5325aa4bdc5618d8f1cba01941ad80ad0ede217c3f28a6308d21a0c2f383ab079e474c72d4a639bd639946bb84751bd1282609e81048fdf07b410a476d8e1e012402392491ac6299c535841714c51cf60a18504815705f496a806b00761b34362871d01561db46a98e611c564c2c31b873d0fde397430082250bd2006c0f691631c02177c72d85d51a511cf60be876d0076354c39e80aa900b188c68647ef88ce037c1fc84908e7b1c6c38e86a301be4b54035870f0d8a1c6c38e86cf05660abc1a7873d0506011c03b830702aa058411485930fc30ee4282476d815605f4035803b0f8611d4561867f0d061a142f38d531cc237ac6c78e651b5a397406f806506b60f541d587e110da201424485ad085a399c72d804d080201da1d6c1e71be2032c6b541e781aa031c6c340cf87aa490a055c17d25aa489c035803b0e1e1b143678e231aa639847158deb1cd2037c22c853d019e4c2c9938637141202ac6c884791cba39143f887ef10be21bc3f2876d015a031c6bf81e7008e01dc0ab83c91cce13fc26d83ac958711cc9784a03836a028239ec06b060e476a0bec17d0e7a38523d4c067009601da39ec2331c8114fe29f853910ad19d63b880ac837b055417f417d82fa37320c8c03b1a8a10d42198dcf22c6375a0bece1502fa1cf4715417d8cea4a6498592770322385494e8e610076354c0be81bd016602ec31b8ac303ae48b45fc83f91406018c01d8d5300fa35fc06380ad0eda21bc3d480770496012c1308e0097f306440be8e151cc219d498586371586075c916929924ee4a74031803b1aa601f40de80b3016e36b4056876d10de1ea4125825917f2011c0514bf99cca398438f8d7f036e10cc0cb8a96958702cc0e98d908ceb064405f86831c2a00ec6a9817d0e1e2b0c1178e01009619d48b34ac39586075c0c84bcf808e4c42561c7c31cca06440978d9f26051cf6137822f1c0119d61dc859284a738cc6f185a71c6d05f603e8191037a02fc91f875b248e49dc7308e152616397494e835b0be6094c6d780f10cea18dc715817d04de380402080130e7a21bc3b687e3015a48cc06392e08ceb1b1470a80bf0eb64c2c72e85f30076354c366860b0e3e19d45fc81771586393c394c15b0369094e70a80bf0eb64c2c72e85f30d8a1b34305871f0e1e04bc9818deb0a7a19d431b8e2b02fa4b6c0cb81b7156506466e682530322021c12b8023003600ec38d871d1aa64c2c06f80c10e520e846b68d9b1b6a371c5e786a30d160922394c191047e05f41378e010082385403182532532398403e9277010e095c0f28e5d06b61ca46d780f1038a004c39e886f0eda02b40638dea8e533854129930b1cba17cc36286cd0c1600ec6a98191047e05f4730808704ae008c96d871f0e5235ec732814f086606e46b18a949b6b037c1db80769b37038c23280c09af7038c23380c084a737340c8825308e611d43e1808704ae08fc01d870f0d8a1b3c6a98e611cca05f47348e5d0e5210cc29e8daf0a1235c62728cac84a7021c12b802304a619fa394c02d00461b4436286cf02aa0bdc6da814c83231b3436281910e5237840e28e231cc23854715930b1b5e461431b860b1cba19d42f9817917f11ca66e681c51c4636bc8c28d7a832300ec38787291bc238ac0c88d531cc24c2c06f86371ae216646c8c03b1aa60e84036870f1b8e02ac1fc80770092011c9248d63156935c62388dbc832338ac3948de10d8a064401d86cf1aa6398498586370cea14f47348e4f02c2141495b4a03808e01da394cdcd03221c3c501806d074211cc2cc87c30e1e366c06f80c1010639846e38e650e5235fa501c7c30da2)) (q (ReplayFast.packedGroup 6 0xc0419d487d86c20e5a43dc031073121e60f9821490ef48743bb48758972042a439c2d524e921c61ab83aa90df1f6c38c486d8c9e1e0a433d17b0bad217e40086c290bb0374051485b8e321f6c1a1436786ce0d9436c48598e661c3242ac787102a16ba17ec7f70f0d0bd617a86cb05f9213e0e391f8909b031c92a45078242141a425c45924651de60758778908b01ec968483fa26244ba3f2c1c10fc920ee0368d9a9073070498d483380f636aa01dc03b22c901c602f80708baf1b742eb409580f60252125c07f049505fe03e817e875701941d5409180f6024220ec08108390ea603283a8875f01941d7418180fa060210fc063043d04e60308138826b018409a413780c204da099c0610265106e040841a883f020420f409380f6024a04bc07b012d20c6241913289831b7c26044bf8dbe12fa25ec6df0979093e03f824e8843020421044bb8dbe12ea126c07f049920ae195912c904f219c42d481b90ce206a3dfc8670f7d207643388388f0721d43c147fb90ea1fea3d9c8750f651e4643a87908ef7217c3bd47ed90da4c0239dc86d0e751f7643687ec8fb71f743ed47cd8fba1f323dcc7dd0f711e5e3ee8796902b20cc418480b9066209a400c83310391ffe41988148fef20cc400479590661e523efc85510891f3e42a87fe8f6f215441d47ad910220fa3d0c7cf109d1e7e3e7880a8f3320ac426478990de1f7a38cc87d0e311e1e43d87188f0721cc38c478190e21c623bec8790e311d1643b87188d87217436140138e8a004a39dc73b00251dd60788061241d148e2bc85228ee703848ae40a78106029a051c0830145088e0358222884b02242124429811210a2113c06b044d08960358224845301ac1144257810e095a12ac08704a9155e38785568ab31c3c2ac455b8e1e156a2aac70f0aa90f0603683c0829b01a40a640a18106028204fc083013d029604180a480ef019c03b4771810a45020c5c085031506260428188831f02140c7455d8e1e15721e1c06d07850f1603683c4877f01b41df40ad882202b23b6c45116691d6e37a91bc8e8f0da48bc47438096459a39cc03b1abd1ca601d8d5a8d1f00ec6ab466f8076355229cc03b1a9d10be01d8d4c885700ec6a544158076351a1e3c03b1a850eb601d8d4086bf00ec6a2435d8e721c9a18cc8550f6d0ae629382538dee1c12124c2c91f5d079e03683c6832316642cd84ab0ab502b605586d10d8a02b48f5842a815b02ac38f80ad06760cd405f819125b61e8c0db82a50cfe396421781e704924ad20f3c0ab015a0cec05f833503221e8c152867f085e396412980ab015a0cec0ea8ae703cd0646056831903220ae40558ae706761c3c5ca876f008e07548f091df00ee0eb42178d1d043a2fcc3cc84031c350ae618c92b5015602b415c419186324ad405580ad067607540e88ae70e3e1c3c36286cf036e06441ae8ab51ac60d7c0ae85031bed0d76055833b03aa360a0c8c03b22ca064218cc0ab015a2b9c3b7831906ba0eb602380ab067602fc05b833523be34fc33f435d9c86396218cc0ab015a2b9c6e480ad0e3e02ac0db831915ce0cec0e8876f03aa02fc19a870f1c4e18dc72c867f054a0d74533824314910d7636286cf1ac60d7c1ae815d0a050d7e6fa81971b190d763878be104861614594431981560ae619d81d515ce360a0f3cd831b9102b60f386c50da202b415c82fa84931c3c124874302ee38b456442b98da209be0a782cc849309243328d1c84b71f3c3fb42538cc609220f3c76f015b0b5405580810e3e1c3c1a492dd066e499405b81d5057202b495a825304de4b6c3d18257036e096400d81e7250e056c6b18a7b14d62ad45658a97064a14f429c93190872497a129c2d5015a02ac1a48337016602dc38f825304b6011c0ad8a0284b702ac1a4833701660aac95a81d505261c7c387871d0d9e06dc141804b250e05840ad92af09a2358c36d8aa314f629ac55a8a970ac60c9498c843922b5094e16a80ad01560d2419b81d50076352c8b2819100762ed41178d48832300ec6a392b50e3e1c3c0db8d41032e2ad2056c2b901560d2419b81d5016e4b74932825b01021c7c056826f25b61e8c12b81b704b2006c0f3815b2506358c3be878110da217c3b0878b032236fc90592e08323096404083191ace06441294319810203c40bf9319082e094e063809683cf00ec6a28d4722ca35246a080f10082065c063809102fe1d840bec86d0f0d02b60558349066e075405f80b3017602dc96e926502fa02b40f3828d0c6e09146e18e1f1cb21db429e86830eb601dc1dc8be083cf02ac1a4833703aa38341488e590f86094a056c0ab06920cdc96e9265016e05f415c81d501020c6431b8e590f86079c1d680ad1b7e4b846f88d6b02b603c422c853d0866358c3a341e781560d2419b871f0e522f3a056c0bf24ca096c38f81b703ce056c941878310961dc433787a101590c666f18e3702c2169471a417d8076352c6a6828d0c6e05f46b042b981560d2419b81d5017e02cc96e926504b60a4c040870f1b4e36846d18d3d247636ec20c84590556096420a8da905720a34621824b17da0c943d587ad06320d0442f882b0fa61e7c3fa8875043e108442c86eb06ba0d7c361441581564b741a4833703aa368420c8d3d1b460a4c38f870f25b606dc6b2819714ee299c54883250872) (q (ReplayFast.packedGroup 6 0x1b3c50c87271b82395a6c4ce39073e041c4d186df1c3e36fc2b48a051b121df4387837d0fbe1c9c6f48a189c7338e41cf47fd899e38d441283190ff9387e03e80811cf636a26dfc64d144d36b639987269b131b7c2b48519105739f426047fd8cae01ec03f8dbe888b0e7c4dc87fd088a15cc70f48038cb61ab2222c9b90ffa39841ba808100f611243fc87ad088a0e2c50c8dad144d11161ba807b010226e41cf87fd1cc211244018797099a015c1cc8445087628c441587270d8a1c12415c43b14621cd44be8db71c3d1ff64dc839f06ea041c4d1808100f627642b78e5d0ffa204428c84c0888b020403d86451bd238cc224439f934639d44ec8569088a20ac72b8395872a00741cf482b888a268c73a89d90a32375c21d8a3100f620ac7468d890e4e1ccc5158485091e3e62415c9a31cea276428c8dd7087628c40408e830e4e26e4399847f091e448a222c9a31cea27642228379137111164d18e7513b2111428c8dd7087628c403d807f1cda3e4485182750e4e1ccc5158485091e445a222c9a31cea27642b488f1105628641be8657010201ec4dc8a2708fe11147198dac9057268c73a89d911e214642b48dd70dbe395c743882b1d223a5c2ee482b887628c4040807f0b6e1b343938a270e6a1ccc326864112fa28ac42487b910553a5e02c89a31cea276428c808100f626e41cb847f06c63e5442e91229d23020403d8f6720b21794746c0531d130d8c1cb4e87887628c4040807f04023a1c39a8a2712fa0cac31f87330cc628aa743c7050d8e177a740c6d50bc539f63ff87869cf720943ef843b146239f41ba837d143237a473d4e7d8ac6208c408843b1462143c12989ee9baf157c391843b1462020403d8e7d1bae22f44dc847f06f211143fe880310221e5c2878db713de25f437b91989cfb157c040807b104a1f3c4dc847f06f2111273dc5dd0d8e1c1273ac07d010201ec7378a051cea157c4dc847f0a8a20943e78e61088d39d67378a0509a2128c71a89ef10161bb42c58e7191121cba737c575094a134221dc43b0c462862735c6491b5939a66de89b89ccb0dfc2244e3580fa020424c84a5094628144f7858b0a9138363238e0c9c07129426a4de9810201fc322865b1c6a28aa2a3c20f05a110ee6f4886323e220843fd8e030a8e276473289b91cc20dd42b48e57010201ec22385dd0b6e10ea733c30d05a539964dc8e031bd2218c3fd88210a8e27642b4808100f61124730c64b144d151e03e808100f637042a38545140a15d426a8375071a268c4dc8e5d88fe11126f4cde913461b8c28f919e9cb71fec416463f8c9a1e043d6863e9cb3051437f85089ca71bfc17c4de98dc637a47294e57810201fc322865b137228ac5138dbd1c663832729ce030dc6467c28d851513b227bc1c68e518946134a727c38d09ad39363be87df0c81392636985df0bba01641b283969c8b128c2684e438f5a1ec2701ce031c8627642b789b89c87380c09588bd0ae626e2720c6ff028a0be270ece1d117938e6197811d117938d65138e0d8cc618fa701c1071c0604944ec851b010201ec70688630f8a1fec40784bd0d8238d438a8447137138d603e807f064138360928e0d13b138ce3d687f89c5f38645028499095612f44f78e2d901e1614715c82d0b5d389e37f81450a4a140a711c38d2321380e701812513b1387e08f88bc8a8b16042a2454780fa020424c84a50a8e281270ec3291295386e434919e9c3301f40408da9093a208c70ac8110979380e083851b0dc6380c40791f1097a130435e89b90877020403f843b0c82289a190c3211295383628d8e098dc6467a701c863233d380639b87269bff20b4417880f1bf74ab425e86b9233d37e62418651088d37de2e285c3006536de2b68db69beb1eb43c04df1894a15526d4c5631b5137be95083429bd70c9c4a54de98a16467a6f3c2011bc704ac1684daf8c8a36ba6f0c29d04d1375e03e80810af215dc5028da913b1373e2af87269b9b0a943564dc982be06d26e3c52d237936f6040807b1b7936b6040807f1b5937062b589b89b7f08141354dbd8906111a6dbc07d00f60cb40f081a69b6b4ab48cf4daf810201fc32d8a19144e36b62dd86409b570adc1914da9893a151a6d3c08108b61fb26cfc36107e60efa6cdc053014136666b1900e82730184272884b230204e26cbc19d0121364601e83d10756363e5f280709b1b1a746c3c4690cf9360e2c784ab0aa935fe0e580fb031135ee08081889adb0534279816c9ad7085415e82cc956b0d8427d8ab49acf032c021843d0129358e0c491ff020615526b0c1d50b3517d62fa85fb0db1357e04181b89ab715e43934d5986da0dac36c4d5786ce0e5a6aac4650781354e2bc81b69aa312742a04bff81b62ffa6a7c2bb059535361578d4b8e6e0d3a6a4c06903a203026a3c03707c210f403892cf012535168d883409a87013c0514d41808e028269fc6a10d3e1c9a69ec28f24892ffe0288bfe9a3b013c0504c4383aa35ea5ffc27701452fe60ea917497e70d5c1d44bed81e605325f0c1d100d24a225e7c36707352cd62b7871895cf0bcc17586d8959311c427d83c495871dec3b24ab588e20efa099c13310ef21dc0844aa3887a024a54bc465077d29ee3e98340802704d48bf801294d711942484a6381660cda13dc27b0e4d280e93987809103) (ReplayFast.packedGroup 6 0x18f2452cd9922c640144528b5d11320adc36d91e90c5223228f4c55f23d2224c8fcd1e5118547ae92e872ca3d31c940418087054a0a028f2c3271f292d764528d99016e0cec5ae50a382ee28327eec6d505a13ee67dc8a370ca623d27dcc6470c9a23da5aecf650e462d727cfcf9f0c9e192451b4f9f943a191c50f48a5a2c602dc19988a51f3e2262452cd990abe1c9436d9163200a04bc0418087056e1ba47dc88a5064a0b6c3de87bf0f8a1e0c3ea913906820a4c12f828111253ee605b83331f3f020c7b281511f713d467a88f9e9f43021444c890502ee07847ed4d999b3205640a9850b22c604bc8518fa11f4e22627d0d0051b32054c0ac91e9004e02dc6cc814d0a164614802812f1fba24626ccc0b7004e05348c291631b323e8445a833b1ec93e9e37491e49ecb020c8f58f519ea23e9c0cc8f64a3d7020c0428f9e8e9b1d344424f9f9f3e3f6a8edc7cd251d3f7637482b723c93e8605b8027029a36647229163200a3f7444c916502ee3e827eec0b7004e0534722812f23b53e8604180851fba3e828f4c177010602147ec8f57033a3e728edc2b723b61ba4457851b23cb0b6c8cf875310d5478e3a18352a3b71ba415b832902ee0c743a687c69fbb3f740ce8f5c9b3302dc19d8d98a3631f3418e519b8ffe21a489e51998c9a24826ccc027016e05440a69163200a04946cc51918b02150a6ccd185010602146cc9179116a403481a81971f1d4616044808522f712ac2ad4d999b3205dc457851b21b1366604480ab017202dc042900d1fb616940c88d98906701c49678832a2f3146c4e851678a36276a880c4172201459628d890ea2c7020c042811d03654016802889f023a401444f8083010a06ca897c6f70e11428e15a82cca00b428c802912f22bb02e405b8089010a1c6c391873712aa064433f8559128a25442c0866321ed45064138884a25f02dc19d912ea26702bc1574e159c2a1d1273ece7d097544be851834f200944b637b852b0e6a1c22851c0b702a2020c042830d0666428c7a88f9f9f3e06747ac4f51832a065c7a850a3810602147b28fdb03323e9a82cc5811289401605b83331fd3020c7dccfb91f06065c8144fb9810a3ffa7c4cfb9200a06647c44faf83ea08927ccc05301453e5632682430f0249cc18d4f6783f607f436c4e978b3602cc2494e9181c6124a743c0f11b013a0e04084590fd939ee7f684351fd139d62d285ad1e9539b609082d29cd3036c13880a29ccb1bac3964e6188e60f1272ec6fb0b8e180a43fc87f10c11d9e03487669caf16ec2eb4da7a27a0cac9484d8f86560a748ad47af9b1e0ea23d0c91f0a851d9e0368500849f00dc219809282f31e843d740118f1a1d9c049400788b618dc14780cb0866024c3b087a70fba107420f80070022369c0bc824e9c7320543c34875808a21d271ac577037138be08091ce9b0301846c04e1f80b200ca70ec5c71c331bf436c4deb816a19fa6ebc45f0bd20eaa6e0c1cb01f605326dfc80b111220943ef86630c761adc3954daf81b6028a339c2430cc642822c6c58d0ce61caa518d13d228a1cba515c49b0a1a12f250cc71713df126c4f74a05902a22224f7c50d253612f44ecc811110926e618892a293471cd4478c30f0e1922f637c84818e661c1a222c4ab0aad10ee07a8188873f198c3964321888a0c841cf8dc1102a20043ff843b1462142c29885330a5623c44ec439f8f2a37041cf88bd087628c403e807b0352041c240897d8d9646ba478c9a313de161424d850f1b7e16ba190c3211cc226e2190cdc1088a1e1c3e5844500fa01fc35a8320888b38741cfc97d11e2281421d8a3100fa020403f85610a8a208c41288110f9e1f7c6eb89d9093a36bc6f58a19073e1ccc2228a2a873f10ec518839f05721c144f786c70a1a17741ba84ba9bd723c45028561010201f42a288250f9e375c4ec807b137219547324daf8c8a36bc7348a2a9baf020403e88f1140a15842a288250f9e25f42bc812b1bad37a626786d30bb9375e1cf808100f6135c7278375143226e432a84489b7f142c21d8a310dda139c1e58533134525f64788a050a1610ec518807d010215842c0854510462084408881b105a16bc29885330a5627644d189ef093a143c37683cb09cd23c608e88f09297129426748f1887628c4478856913b214c473748f18aee1c3c21d8a31129628ac39987270c8a197432d8daf11e228643ef8deb0dba1df24a5c5770e1e25f44a5872692fb1914734808100fe1fe43d68444929710ec518807d00fe1cd44be89b90ca236f43fc927312963626192831e944f11d434047fd88c603742494481887628c46db919b12f90e7e21d8a31010201fc240873314560e7c41691f1088b3834513439f887628c4240844513b215a41cf81071346146470c8a050e6628ac2428e2f0e6a25f4391807b0b6a16bc0f0857d0b0a22f42ab855513de06b437b8f9909fe118c1b483c0888b268c21d8a3109021ccc51584850e46111426784a5094638d450289ef104215842c085131c5512061cf8107134601f4040807b0902157c6eb89d90af215d44dc88bd140a11fc2a2882510521f3c3cb84470e2a06a2240c445087628c424089d9099e1b2438244818ffa23c422289a31c3e1464502870f0e4e197c32e89b9091e2864515837b0902445a3fece39088a36244ec84cf0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0xac018913b09a548ee8be83c0a47302d4341523786c60e8a919c0eb033205fa918c28b019249122a7c54f239d48be8e582228d570dc436c421f851a087a353c6a70e421aaa916c2d506763caa915c0d900ed20963ef8824a45305bc18e522380d2019c0b2521f8dfe1b626dfc3032385210632385811b7e1af435c88410c7536fe2c086471b7e20c24f7c56913dd486619792189a871c940db8d430369486e2e085dc9d13177c2ee80591d11486632c808f23f31df43e7844aa3631bfc27f5199857e046416848318ac216042a042fd8ad60bf4418516787120e4401951658cae0cac102829904d9457602980a6a1473bb483583d120d940e682d906f0c6e41da7dcc617146526a67dc826324260c348518a2d0c32186c52090391351428e3148fb9061a18ac30b8a33134a40e6299916e9f73098c909830d017202dc7dc86f5067640e43148a3b0cfe424e33190dca07302e4044808721aa425451b867f0c6e43727dcc26324260c3449a8fb91482188c6fa8a1e9f7318a4186893504c63df630f8df51449390e37a89358e6a1c1a34fc263242625546fa869e921f1cd429887088d3f187c4a4426384c6243c4ad869f0c522552480c38d08151a7e1868263121e256c36d890122ba235c8859005086202dc04489350d3e218c3c1832f113e188c4a4833b0cb6435449c89510e4e105c2bb89448d3f15a42b0893d114a2512131c263121e0c3434f88a5142e23f404180851c86354e6a988ce9c8727240418085011e05dc7ab49218ad21b7c48e469f84c6243c47e89211c8602e405784931476090c48489c913ca15a436f8327056e1a7c7be8fb9052645427dcc7370d4a196c512837f0b760c6c2eb881d0f8d3df639b830d016e1a747dc469f84c628ec13189c913ca23f418680830056005c04382432072196c34f8a25073a0dfc84982651ef940e6100903920af177c7f4c6d50595390e1868263121e23f448489e5064e021c7ae8fe914821cdc81c865b14761ab412182931c86099c117905a9c8715a436f914e8b6f17742f285b7040218f47218266a07327244f288fd0056005c0148a25073a08541bf820520ad3fa64e48087090628ec12190989f730cec1a64fa5811202142bb85589f3b1bd43834f8986b6480a7aec0290445372e05c80b701120214364859b0ab926fe36b82cc936338e42d8492184c624ac487c735121d24562b989b0921f0c3405b890b86760d3a469c6d5042a0b2a361c6c30ffe12ea461c65b0e4d098e4698083010a098c4858d5311a6098c461890b114a22d42b086db056e47e2485d163118622bc2b4851b0dd20c9c36d90391151230e19386db010602148cc88992422459448785690f0e1ffc0db81b30aee041c6e5426391a60c9c36d830d086215b413188c32332243c38c8781114a1e5c40f891902ee4b2c48a890b010602142928f9d1eb9242e2b6850b1216023c0d4810702cd230e18688c311a5247615b91e491871ba42b683270db624243c18863233e230c15b856d23c9230e0c98083010a459c45288c3137e3d5a484c6591fd1098e2b688d3064e1b6c18690050a36098c48486e9233e218c3c1864d0cae2872484c51b0ada1b6c04180852332246c3c18dfb10c6041c8cf8f890dce188448a85291211098e043851b0ada064c19386db0106021448e913d10c61e0c322864d1f721cdc39390a31fea098c7ab491d864e1b6c8cc89210e32090c3dc86290c32249448e865b0b82177c100826b1f3b023c48548d391a646c47ce4fa18a52140a7cec8e51f4248644494f4f9f4a3e740cb8f4ea4331ba447283290ae21b6c28d919f10c61e0c907d21911c13e86374851b0ad2467c431880f1f4146c6469830d0106021445288ed0ac246c490780b7010a05dc19d8ffea363229447682b70db615e444988e1065205dc90c91b10e31483e9078892a3b7476c38c4fa1810602140db81b30aee041c7d088eca433192c47a52158ae6159c4da4df58106021c32f8df4a427020c04382a52415484604180851aa5483e09581b8926b44f4316850b0a2a146c49a8619128224f44a684a3225b1bec3f0510b8c9a25424dfc08f137d428e2af83270db6248446186e90aea459c4df90398cb2403e6da87449f63020c0438f7703323ec2806c0b9016e022404291850b361562802c0b701120cec05548c3a146230a6fdc5690db6146c3c387450ffe37ea7f4c64d137d3f6e20b85409f43127425e4dcb897a127448c48a5811202142ba88a49b2b090c20b909e914b12942ad4431886202dc8b188a50676009c05b814d1b2a44b47f488ce9b2b0c4c90788ce886322948b19005004e02dc0a683331f4210c49078311119d10c67ed88cf1b2a10c42af8567230a285a218c98f119e0ca415b8089010a40343e6831d02ee285c2558dcb0aba272444188890afa07843c188150b6610c4818500d810a222c6e58a1702ee3ffa6e5c089010a12ac2ae857d2369365604180850dbe35f46e589e5033204946ca4fdb817202dc295912f0e461ccc8c285990cfe3f6c80688b51192230c2c08663221540360bb90389fb70214806900f0b4a3f6a81cc9731422283433181e120713e8601380b7029a2264495852b241e44bc39191851f422462907c1511ec9482e32e8280a4031f7c3e451fd8fbe18f28f4c281015e0aca6fac20f050536661218b5d9bea) (ReplayFast.packedGroup 6 0x69619481a48083010413249e787ba279a420c66310812a8e0658aa29b2f00fc6cb45458ac215126dec6511b79351e0658d46909701944254845806e21126e5c44f255537160e792a89b87073c9714bd1807e3a92515c7372511243e37b8dca90e7192472b47e58626243a3cec1d117a117ce2b48a2a885701843f2435f80fa1c3c0408dd32316374403f8dc525aa370c3ce8ddd0d9a1b142f942898e1e063c01791ff017e0e8c0e680aa8077008c12b802101764744913806900ce0f1c1af80f100da19bc012870f017a0e8c3478457259a01ac215828900761ce42ce84d9038a02ac93388730675153e0e7854ea62b04746df522b808e48aa13ac275262a028c00d8254a62b02d412a8031084917ce2f9860b0641367e23884ef1b3d4c4e8a78268a6231484267530f8f6609a2986c5290a014c2e0f68226a6131b5430353078dae0bea982cbed02d94c0e06e80a4a60311d497fc1d50b31087e0f4821e94eb0c941948a74a5f7158c97d52fd86fe395a697d2fd1a5e19443278cbe9a5f4bf4697865519954bf6323864b0c92330297dc5710ade2a4297bc6ff0dfa0f0a979c6650cc6324a978c6fd0b821802916c6290c2e325a8c4d18907ba48b2976c62b0c5232422a7c1030a9d45d603380d922e9350606c8d40a5d712942ab52e9839e10ea0d2c56703494b9e36c836725cb172401952bd86c22a5a354c7370d514aae1ac842d08354aa623692a8a5231ccc943c3110e0d272e03e80f1038a480a304c51b0a2a272a23dc47b07ba019c304806925564a4475e5269826a1dfc8f9810c9e97158c24e84ba9e8b20b42da4edb8e5645148cf460988f6182495e92e507aa3b6a71cce390b693b6e1e4926901d201ac0338f451dea3b6c22b835b03823d2c09a87850fd617b41d74f4b80ce136427292871e954b9601280bd08494b8e2a8818aa5c307040698d80a5bb203c25d52db80d201b428080bd017639bc2cc52d381760ce21a3c3470b6a20543ec52bd87ba11ea95bc06902d14a660e484e50269411e73783969f7b0f9c1f6910c9db302c400a80a2821712dc085447b9db24aac823847a9e7b15dc8e74ed987da11ea70dc4e71002386a753c10700d2019c0b1447b80ce01b476c83c924d23cf42d3847a9d4b067406380929d471bfc17f4ea1886a024a561c03f018e2b0a304c06d00ce18247508ea71f7a3a8c0af8ea49f7b3a9c750806d00ce3ef286fc9e71e660f7c79e4ea380ce0f3c0af8ea29f7b4af478d4fbb80da01ac37d860693cf0f5495b403b8afa02f405d806d00d2019c01280210d9e1b1438783c70be2474428484e50076279a753c3e71d4d099613280949d4f0f74750860900da437c0af8fba9d43182475083dd00ce0f240128015072e132c05e80b125323a9a750c06d25563a847de806d00ce0fb47524ea19d42057c30452d1848644e27dac06d00d21b4c36385089d430f240128015072e019c304806d09963a841ee8fb49e7f3cfc78d83e521bd3cfe1ed83cd1e3139d6373919e8c1318241e4806d24d239d41ee806d00ce462273ad22d0afa01b40338ed91cea3cfa967c65d0e4d4b360338539017a01ac03380250be202b6056868ea57b0f3c78c522d87da0fbc88e4609879202f4058806708f618249168ea789223a9a95cc7e7248245fc922800902694ade1e78f34a56b17042ef52758da61b1c282522d8c124aac916524b919607844c5522d88f63f2c05d806724963d2428f85190a2627844fd92750dfe48b4493524b80ce11ec0af8f1e909b01f442646098c12492c23d83dd02be0fbc1e480bd016201b4248911c8c130f7423d83c9017a02c403692b48c0b18243638604a56b12447de52af87a24382925c47b07920f7492552ab879249a2925c06d24d2439223dc06d00ce0f5423d8f1187da3c6a561c19d15853ae637d924a890f1b8c395447b87da11fc7e5847b0a3e271223dc3d500ce01b47a092ab08f6121c05e80bb1e7e057c7528ed91d7213642cd4eb980ce01b40348eb9038203a40358ef3017636041448f271e220d2419b52ab80ce01b405e80bb010201f479d8ecd255315442cc52a79c2e106a710c5791c414a861ad841a9d0f0714743529f8aea1c9a561c0931586042a94ed2831e354a66036806707aa3a9294ac80f105a4a4e2b485b0a52301b4034806707aa3ae2946c65b0bb94a2e01e8071070a1e243ac5289854a0d4a943c0bd0176166a942c56124c14a0e1eb83e121bd0c2637c830912694a0632f8726a4ff126c25d527785420d1a6c8c3571b2149c605e80bb00da01a42cd92710b3149d60368069094614128f0c9d7043a2432874c67f0c113f2e18891e124ea01a4036850100d643cc8748fcb20ea137c38586f50df227b410e8910a4eb02f405d806d00d2166c2cc86f724e312ac282526d80ce3c7a934c0bd01621242932c0671e4547861889265017602f4295859b23c20ce486d51e1a4ca478439a834ea4cb02ec035806905ea1be449a8336a4c746d492dc34124ab1f6c44552538af20e5a823c06d00d60f7411a90869dab3b4c1198ed4a03308d411e90189dc715dc3934231a08e08d4771422d846208b482852518cbe083c74082caa49f01ac03482bb05f5493632f85e4a49701b403592498b82181a1d2c6f110be0e920bac75d0fce0f5c0ba52478aee06ea91fc357079a0ea291ec01d004a)) (q (ReplayFast.packedGroup 6 0x519e671856f197551961be8c6699b7127424f8cdaa8c715e426854618b7e18f2a2fc3750815334e28a8cd2a2eb1b6c8ba545d8b021bbc8da888324c220843599148a8b71cdc8ca8352a7a715949e954598df61b64972c5c725c9515e9dc8032a8ab00c410a52a5a54a13a2a29c6fb25cd21fe371887ea6a74a6c9a98884a8a3145428d8b1aa8030caca00544f8a423912a26c3b90809512e3d987d2a89312b42e393aaa88f12b470e54458cae19245a254438ad216048c8891f236932fe36e8cbea8830dfc1be8c6483fb07f46e8538f8cc64e3aa1fc3b90c0950f6182916ca8771bb424f858b0f421cba8dec533237950e639991d98df24762a1bc6f70a4e46f2a1ac5270e1550ce1ba85d6a863047c29884d0a19f198c14e90cea85f16ec31e51fd8efa16ec8fe542d88da1652412c8250c7532fe65f8744a857041c2605377902e1e0259dd377167550a61028af2a84f35640f35113820e142c25e418d8a0606342824f9186f2445c88984331f21509605a859aa84704741685147a28e467aa10c4ad22b1507e23a8594a83b02fc249541b85422bb2a0cc10705a1215e416888310ad505e18692a2a82b12b436c54138b5e12146675411a3e61f8aa07c3052385503640f85429c5b049c10982d08a1f1464716850ea35b0de423f8519235a3d2a42bc6ed0b0a215aa05c53313454cde2c29336a813120c34a54078cc64d12a02c30b0e15500e1c885e0a8030a6493153ff83da181a9fec72106a536963c18da4a7f711b421253f98b824fca9fbc16f03694fd62e085e0a7e70ee49b2533f8dce4cfa9f8c4330d294fbe32d92b4a7db196c2f253e98ad24fa28c9d193233d2c8e9f686590c962c8a9f6cca70c9a2c2a8a5c49d22954fae00d8031072d4fa62b58561194138662e08e18a7cf15ac62c5191893a46429f2c6190c5a31b25c0c6e90dca2e029f1c51916dd4f7e14c8340a4cf147c6034c69a4ce31a49ef531f8ad24c7a9f0c3bf0c094f7e66d851318e54f7623693d0a7b71b6c80753d9882e4f229ebc06700da02c405e84930811449e06d82aea20f16043368417224d40de05a8594a06740cc88385ad206d40ce2d285a3206540d681a91050b4e44226afc0851abd4f5605a82aea7a71e0440f914aa7a30d8c2124841882e210255ec579157938ae2bf8e2b22692c5658a864b0c9a191c58b53cf890611fc6434d239a46193459b53cda79a192c3268b18a79b2d1432c8ccca797161428a9359090d4f2623f9124a78f15e408f852f09ad4f1632d8daca4b7496c39653c38c0e180c9e0c473077d2af62988abca52b198c31d86b70e59332e299916c9687143494a4b15962a332c32c8b42a77f0d8c2144b158ca2194c58a53bd89ce206c4114abd823e135a527cabd0cae293a9aac58126a94eee2b0856b19754ee637e85c90db14ede2b0856d15714ed623f85aea76746a463b510d87d20f8c1ec910c892f125c8cf53b1820e06a29d7c56d14f94eb632d921aa7571bec36c53a98c92193452553218ada15ac54d45a98a5e13422cfd3210b52167c9d3c34324aa46d2990d13d1bde21842d09320a74b15ac2b68a92a7470a648ad537f8cb64dfa354c65d0d514d2e9a584fea743195c3c1539f893a4e1e24d8d008f331e643f448578e564e1c2d745d18ba2215a9cec65506fe39f29cdc66d0dd61caa9ccc5330e194e5e00d8222a72b18142e48222a727161439553918ade1df29c7d25b26894e3637e82fa84a714ac12952938b0a4a4a73ec6df1cf94e2e37f81450a054e2637d83b909fd4e1e23c86610d454e1602880a6a7070a4c35353818cc24d12355c36f0d554dfe39986a2a6fb4ad430292f123b94dde3249376a6f7038c1555379811e09aa65fc81d1ba12cee59d86570caa2c5259dcb3b0cb232fa9bbc64d0c962c429bad14f04d54dce04787870fee1122547c5690ada15ac547537180a202829b7c1e110b54db6149827ea6d7192c3248cc2a6d30374050536788c6109294ac585252a17ca9b2c6fb0c014d8e1b4846b08494d86202804d08194d7e3769260a6bb05dc543535b8dda162c9305359940a16ba9abc0bf06714d562c28cf8a6a71b8c6da535188f626aa4aec47b12b945d63739174a68702fc9a14e2b904238aa9a7c0e100ed4d363368d14a6971b4c3005349895a00ca9a3c14526194d16377872c907b1bec27f41fd8ffe20f20f7c1fd03de177a9a1c25700620e8a9a0c4af00654cfe288900ea67b20542da533b8b824cc20d5c1e103554ce63ff84bea66f1bac332872aa65f4cbc67953358dee149c27f533381c60aca998c6f50c014cbe3328ceca65b14cc202532b8cc619b46774c698a2a147c6345329893a20c2993c4af0db14c963118a78a647160489b5321a28646d298fc51b09814c16982816aa63b008c12b486f90de0d1243fc87f233d190e2df866d0c854c6e2c2850d03c24a4e94d8a0525254c660f08def9bde44f2354c2a50d514c5e02c8284a5fb078471c52d58c9e1c62966c5190a363242955c1670802058a4cac47b1329489e36e9226a5530fdc302528983c2315a933c5190a36143463f5231a5761cb2913c6490b76393290cc6e3201d45d628a900e9d4b14348844e978ae64862518c6ef146135b60e98d6c9caf11bc212417581a205d26eec07b2461374e2338e968273072409c4dd18c924bf2132c08322e9) (q (ReplayFast.packedGroup 6 0x2c405980e1275a17046b6918d28a6473c29a81b3059242d2a7fcd930e46196c95a94fd88ee48e435254f9a47211daa4cc0590bb94f9628d93e49b2715dc6c9815123f653e4951811d057e5262a7ccd9323f653f42bb857926f61c8c0a8865b059206cc8e7918d275a53e435154fd82a2364c15580b3023a15dc0d98e2f05a153ee53182aaa9f348e415554f58cb6177a97ac0b5055547563d191d504ba10ba551c0431545364e39b81510cb63b64a7a87270e6e06dc0dd8d9325e953de1219150a9eb15dc39b8151282e047418682bf03660d3ca38c1cd239d47de68094711a2147361b180329db30c34a53488181d204d20f8c2a5050905460f8873702a2196c2bc812b0e4e1b4471682d1041e028c42e80db0d5905460f88151041e01444404e8d8da2505a440c73701063b6405180b3016a036ca2d888106a105460f881510362399a0a8c65b256a1cdc91587270d9a1dbc2f18e8d036a054436286cf02be1ca463491cd0a093a3674680ab231a47daa79c637049553c6018802d0e1e473c8fb80bf29df17c405554eb86de0e8aa73c5790256135426b86d30dae129425384a90bc60b348ac8dc90176473aa51c51f09855086a5194db2841539619593dea9431cbc8da94a0a9c704248f98806a06f02cc81b453b8f8a377c29d831ca8ef1bb4a3b54e1844a471aa64c471078142ee85d9483847a3cb20f8d4c900a2520c0f893ad10ba538c05154c983e2196c2f186d5284552ee1928342a9570c9494754a38576487aa4bc327251d520ea4186d5041e508a8a3c577228d520e32d81f129054e1e09f8164a28f12cc0c3914727f6156a8a3c5772926155c212818722f9336e66d938719c5403e0c2855689872d8c28d8b6e88ef1ab4a6486a483e311dc32d92b500a6020c807825903e252ac2614d6d8d960aeca68922f06c2181a261c053072e3a340f8900f04b2533c23b865b256a014c9158083004a00bc1b0836526fa3e6433c80b301b6298c35680ab0e46130c634859b2926473c0da82c921b1130e37d850528a613fc16282c7057635b20f8d00f04b2533c23b85c10cb64ad402980830a16539c2bc838b0996130c7cc80b1016602d406d86a70d5a198438d93d1036a05bc0f8803329a2061c36c8e190dc21bec8a393bb292e30f43d08c46a92f525c193872d2946220c12187c529c1403e23b865b256a014c04194bb29d6403ca55c38b1f3202c410594aaa9bb4564a6894e4a01f52eca7594cf00a648ac1cb836123122bb457f8b0515fa2c2457086df0a3615a432586e3064a403aa5dc4770b82196c95a80530106142ca7385790716132c26194eb299e3e6405880b3016a036c35386ad0cc21c6c9e881b502de07c401994d1030e1b6470c86e1228e2bec57593cd16724eec56e832528b907c601681f1239e514ca5d94dca9d753ac23b54ed8dfa531c36c54eb8cb653a610792b4a9cf11dc29a86fb0b823eec746865b256a014c041820b262a0cd405582230c0e0d8427694d10db1539608a82cca9c7036c91c86a6a9c34a3c5d454df8cb209b211bc36129a108b611b8ee1045a4102a6ec4a52925536617d80ff0db111de02984771b5e5362788c3d51e21536e37f9326a9b311dca6786a700a648e405154d78bbe1b542e185c505a2535608a8032a9a7146c57f54d1857a0afc01952198db64862a63c2c1298d523e035948ea99f014c42e54cd9612146459354cb83a605aa786c4ab292508de11b8f0ca977164c25294baa99311a424854c7858600caa62c467092111de1078476a9871b8c8a354bb8b2615dc2ad81850b3611d423386a69db71b8c76d447780a6020c23b8e8d06c64f4405e94baa97f43c42d3902ea95b15aca5654b7a1ae16b481454ad88fe16d2929c5851a0111de02992530136020c32d94bf04fe52dc2bc838b023e46a4a618d3f0bbe1b4c2e283c308ee11eca5644778066531ca628476a98f00cc0608183036953162c981870ab5530e05592c903695306192872f25760c7aa5fd31d00a6020ca5b94bd871652ee08f94b8a947528ca4b54b9a3320b4415e8032a96f014c32d83970b86177aa5ac47f183508de11b822b1dd952ce09582d2a96306140da52538cb652c413f869b0bbe1b342e192530e4d52c632d81ef04ad42d685a823d1e4152be0c181b2a95b268430c89aaa95715e489d8033022e1342751d3010b32164c0e98ea2a953083c14251c78dfe471aa53c11d05a5529672c8534a9470c94918831ea7c74f8c5c25267a4ce305428c8c30a4cf146c93354a18dd62e92a4fc31105a53c36831822d1e1952762c08c46a92f525c5f74f3d9e7a06caa4dc7bf110903de07b80f90db151ae371946aa917522c83182351e1952668e781b2a92f1e845f35495a45a325430c8c9ca92715dc2aa518f856e08748c754918542498aa42c47f2909523e03480bb066e0bd2a46c4b30aad522e1199489847a3bb2a43c485279e3172a42c3790a32445aa41c20f0bc552062588424a8ff0054012806700da0e742054cd799ae14742888c7a99af31bc28b8cd6a8fb301c28b8c24a8f7450c9a254798df6180a46ec47b11b951de3758d0ca8eb0d841e154738b7618eaa38c417196951be2b1856f16e551961bf9464a81b50343c0546d8dda4a94395546b8dda1bbc5c85469a4aa1cb23d0c6ed0b16127c3d0872aa8cf519c2b185651955) (ReplayFast.packedGroup 6 0x54c2adbd4ef06c602aa713c4a31c4d56d602b84ceab630adc18d4fd9893e3f6a7b1d5b11fb23d8aad9c57909a94c462519310ab6306747b155afa1a617b4834525d8c8e56bc3ef863b252a1ac492e55af910e1df4357872ca23711941e247558eaa44e2828d051047208bc8315051a0a208cc820508b8dbe15c43c15085a23642142f4908aa23717b42f5911aab5b2a5c00e80769ec73d8c0ca8f569fb306647ec55abab5634ae30c86230c5234aaad5d5ab1a66185c69655ab8c22187c69c55a98c4a34ca7aecf5d0181569e164835285cf08a411282e723955696186816aab4703c409a55a181e205faacfcf6704a956767a0853d1e75566e3bd810eab3311b491b52bd87e24af2acbc35b08ae0eaaacac03700e1564e07f814ca7a3118c9e8558d80325632ac8c07f00fa3d52ac6c02f0731458632f85dc950b1604542503583a64582819d033206907d60fa8222a86b339428d8d2ca6a71fbc955c2bb06020154166479986e2156c2ab93dd0bc10b763cc867680c7018403182dc962f197413f4b13828a05aa588d589298e471a586c44f09112b5637b943491c314549a948dfa9a22c34019441d91be2384589841d15aa2c6431186290c5a2c4458b8afd27de4eb410582130712459ca688b0d82220b3256ac41d16264aac37a916d0e0e1c843998b170c3e18ac5888afd0b82486c82b91dd07e6181a20ec41d162e18a41888b18883b2c4c56a86f50df62c6420e8b0c95ab2c4c95588df11c20c4458c86230c5a2c4457e93ef275a0e34105837522ce2c2c58c8ad50a3615a489e8863101e49fc25d8b0d09320ee4294813f0a092c4e58986190c36185c58c8afd162e562e18893998e664e62955d2ab16320c1437c958f162e353cac586171625562e37e958b161a563458b958f16321076311862d16222bf49d68375071a2c2c2b4841cab1f0c14240558d8dfa0aec46f88e10c52187c3158b1916222bf4182820b0e0e1c8438d921b1c32470c07c9166ab171bf49558b19060a1c2c38385270e662bf43158b16ab13171c1dd8606a55718643148b1325562c5aa8cc303057654643fa52ab8606237c47086230c5a2c4457e93ad27de0e248ac813d02224aaa9fdc1250a5e134a1b8c6d30aae156c1b893faa283450439755878e1e15dc6d65585865a0d0aac1c6d70d96140aac0c331069555fe2578504aaaf0c048e152df86521e0a963c3011a9d495e15291fd8e6e0d425fdc05923991fd618194e08e9b20b444185af0d161caa22dd1970a85107e36e91fc883b1444aab8e08849b01bca4540d78a7a3f9204bc6ef0e9a46d204acd310caa3332003c35b08ae019404081c50e824b6412d925722a6106c9638177012d001606b8bfa800718dc145845b0866001c12e80050006107412592df0fe9001e219825d0c6e0a2c06b845b000e02543b087a70fba09340bb841ea41b00e40758195019a05fc90680709103072426e8880a47f117491f557d88ae0d6c1d4557b81d606fc0bf557988060384a6252eb8aea4baaabbc7e722fe04d2abad255297555ce4c58fcb0dee55c62c2896caadf01b40348911261a241a914c2b72451128607484a109d155b623d8998a59705dc96545a98af2047c2d4556b8a5e39ba93dc0cd03c649ec038556988f6559e2c28998aacb0e3494644978ad2146c24b556380da01acab0d06d2abf139483a55538a5e554aaaec4e50001556e15b82d8aab3197439b82a50d49555e4319555901e49fa927c6fd249d554e1c6894aaaa3196c1c6921aaa9f1364304850d13c1548e2fe8224a8e71924a3954318af250c2a17c649285d09960ea8264808303240204d97818e365a6dec56b1b79487e2bb921ea573197ca91494b8aea252a2dbc64d0b6d213e03e884e9073018495c47af838222020bac3e1007a01c2000c17507ae45fc41c800f00021eba743c07d1d0d553602591b8a7431b749d0554b8b5e5526502872eaa8f0ee4294840caa8b0a848ad554380ae0e5aaa0c1e10ada16c2a9fc6830d4554f62c091b4aa7702fc33f553982920bea287c5690a1d54dea6394daaa6b05149c586d71ca554ce36486cb020954c606c80a2aa5f170c1c585dcaa5b06cc6e08162aa571bfc282520da41a1d628c2c577230951de3719476aa3f075419b53e78ad24f9aa51c46309214f8e37e860688ef528c9f1415182a211dc107951ea97b0e4ca5e55298ad645d2a93c4a50952473aa92c337039a06daa91c5c50412177a929c58124a546168c291470065548693580aaaa3f196c0f7c28303de546aa8ec4ad06e5505637f9414aa37095c14148558b0a2152a6ec21329b954660f691c6aa2f0aec70e55158a362652a89c24304cd544630c8c0ea8fb51f4288851d1811475629c91d50759543e11f816f063d38ae2b08e2aaa1b0e2c25384d4aa171aec39755098cb2193461053278df64c9a08dc5690ad632aa02dc11b00b511de08e815108ee06ea8e6c0892399541e08e81baaa0b1c3ca6391b0aa0745ec2ac950188ce166aa7fc57d088953f62b4856b182d523608e81b8a8a702bc15553e181620aaa90fc187291946c6255921ea16b51e49f04d93832215626b6d4a5236111dea7f82131b2615e438f87230cb611dc63494fd0cb64eb42e086fb1f760e5c72486d9005635b223bc65b1b2653fc10985790aee1c7c39181511c9211dc35694fd015e)))) (q (q (ReplayFast.packedGroup 6 0x7c057801700ee3d742998d9326623a6499887a513cd364e05c80b70112021448787050e46364a74cc0890d9202142ae86f513cf19ec4f34993843e264c50dc6f9015e005c03b85332809279e4f38a1b136e18344e14a1b8112286c51b91071421286e3068a1d108228024f3ca2d1452281c42089ba9327264c10f49a58cda42824c9ca25002e021c01486110c3e28cc52086fd14761fcc469898f24260c1c4ad821511fa0814121904e91a702dc19e83368fe736fc18182bb029e0be2171c215258d087e171821f0fe6286c51994390c3e28b23f9c2e3043e26942f68611016e00a45128309066e089477742e3843e0b8c4d247e981721a0a3a4c029044e02dc19d8eee85c700a411380b706760b8c51485ed1ddd0b8e05c80870d060b8c78086371e610b8e0448f28843f02dc469821f0dfa0cea10fc2e32662087c09788d30bce269405b80890e921fa430086d30a120cec16a87f313263d1c27289f90c3e27aa4c9c085132618dc7a6884b1d9d264e04380852b3a3b1a3f9ca1d0c3e28da3f4c74908351e9605c90e88e930b8c998821f025e234c4d280b70e921b4c284833b2b1e022450b8a3b13fe13947a3841713911d2630388d31e7612041719331142e160479142e391a602e405b8089010a0b8c2ae86c90da61804303833b0cfe577c19b42e391a60b8c452870f134a02e405b80af011202140c8859b0e461bec3a48ecd092619fc4f38605135a3cec3834749816e021c19d83370612484c51289e5139228ec4ad88fd06fe090c781441b817219fa171c8a50056005c1ce421f8bce269404480830056005c10f82e31d323aec9988537114a0ebc1ce8eb6875f0d6c22b83cf086a4a9c1d542e3817202dc17186fb09e6166405c80af0112020c0158017010a22948bd8723073a1c1420589e5139226b424885191f210b8e05c80b70b35087e4698089010e021410f8ec71e0e3abc784853d075d087e3f988d3016e087c19d808905c63c7210fc8d3075e269405c80b7004e087c20b841b029a1bf417182ef0c0a19fc2408a3a88371d241d7c0b7067602e404480850dfa0b8c177860527c619fc369855d0902285a10fc9a506b6115c46985e7016e009c3f487a508361fc4920927d075e0eac26c83cf029a0b54177821f1de11e961ad84570bce02dc01380850e92053474f87a50fd60eac1e78ecb0a7a3ce23a4c35b08ae179c05b808509b21d241d747e9934a0d6c22b88d30bce02dc04289931d520f241d587498fd21d2474f833a9d5300ac00b83989d3f0b54177821f1d8a14f477c499386b6115c05b802b004e005c20d87f1248249f41d783ab09b20f241ec814d07360b5417788a5043e3bdc2988a168fe7179c4d28089010600ac00b80851d523a647608ebb0a7a11740e3835b1d560a3c1438ec31d62264c20d87f10fe649043c683af075648cc26d83c9079e3a7c75f8eb709960e6a4c9cec101123aec0428ea90a7a020c74c802b002e10cc21a8ebd1d6e1a744c983991d9a285a755c0891d760d6c0428ea9038e117429e80831d32179c03c80cf1d7a3aac210841b086a264c7a08eb69d57071c22e806504b61d040638eaa93271bd40448ebb01063a6405c80af0056005c21a8eb707320e746e3849291a72694af288d30862264a067c0650196033a998c0b9016e16624c9c5e7011202147948ec913263ad44258f2e9327022479480831d3a02e401594ef016e02bc00b8085032216642cd8723114a0ae4248839d1e56279c21989929097071407884e52aee212a469c6f5017202bc0418017010e00a418483050e0e1c84399867f05664cc414088d2abcb3c5c1818a25017202dc00f80af12563d7430f860514821984ae6898f268a3bbc445895b04661f6c95f55df802e4b1c90987eeabbb1c84140559d81e204e47844f3391ee28dc12189549d9b02e4057802b002e2294249839d081126964d28ecd1e653cee05b82e106753b360428ecd010e3c140448f3b0cde02e405b86f50622577a4d2c9a52b3a1844aee8029044a3bcc10e8305123556763088a249e8300ac00b89c9073a105c4528a169e67289405c80b70056005c7a08599114a27241ce89e506fe3cca7a0c0851d9a02247a0959d0b0a285caf1c9ff2bc312ac2ae55dd810a3b340438f0501123cec33780b9016e5774aefc7070e461ccc33f81910ab23d0cace86371419577605c80290df21a0c11389f19e8617ac77949a5817202dc51989a506221c2c37b859b13e216147a049a59436189429989a4abb702e433f875b0d0550ce36582ca8d7b126435e94332b65576632e8dacabaf044c09f852502d1575632585730f054c761418e07a63a381a539c56d14e522862b688a0aba715a455355d18506036c0505469a8d252eaae7c32f0ada1e0a8f3c27123cd57369098262ab970ed42824be597ca55f2ae1d15317a105d620595c31b35034606881748c1318244fd55c9a59a31aaae3c65523f1571624686acab87037406c840cab830ef428055bf8dde0ca48f5536d864a44e41a0823f26d956f6192915a83ef07dc16555bb81ee00caa89c3272a25444620b8429222121ee00d887aab73013c0535537857a0b2aa75c2ad29d3197ca7450898cbe177a843d5370065419625594ea8007421c844906500063dc28ddc6ff23754a7e387929ea54b126c376929b0b0a14349525531808e) (q (ReplayFast.packedGroup 6 0x160424e89c9082e404c4ad8089010e455c20b8317214d106e00180b90056009c00b8029083648ec0f3859d86222b5220dc003017200ac37a84c5077e14ac20d44c58a66120637a841b86221c2a199c1772001093636586d50c0109263238a3a848f194c6c7421f811e112a00fc083010e482a003c3dd1f79000e0018007043e007c12386f9015e020c043958f060a0accaee8706848f007c37c821f017202bc00b802905560aecac783050596093410a8225048b19fc978401f8622007c05b80b9015e3d7410f8089004e021412282470e0e1bdc487814d0b3a1a0c11a90751f8641bc7f2906d20ee17a44254247815e1ccc159824c848b1bd424087a4843f0c244d440c9846a08f411d903e800f256c124800724263df45204007805203241128003046a28ec1248245000e08ec11e8017010e23f43268243064e4b1c18095570fde389409592f113ca15a410f40c9800608d451d8249048a021c064921311fa090c180905a8193032452086fd0c3e4924512424580be02e405b801f015e02240418087010a3d74218830d20de3db47f2906d20b63f0c062803708ae0d6c12382451395092651d8003046a017c05c80b7003e02bc044808300f2021c04282491eba256c218833320ba3f9c7b7907b1f8a41e41238245018a00dc0e280f108ae3e22170c24312b5092698a800682e302dc19b400792b6233c51d8003047608f411a80290652001c112822302e24bc4330824905c223f432682432a261ec493987ad0c7a1afc18d42e18172484c33f42499bea02bc0438085055623f4121904d211e3fcc1648fb0843f198451d821f14821df43a794091391087e90994f711f905c601482231476000c11e8a250dba187c3248a4102e2577c4c741718ada0ca4046c1e110dd001e467800300be02dc0418079010a001c10f824908ae0d6c1708245048e05c418683331ede3f9c062803701190b860418087010a3f847b4903d03320b247d442498112020c04290451ee63fb40cc8248843f020c0428f711fd6410c0cc82c91f5905c63198003000e020c04283dd02e23dac7a98d6f02ee3dbc50b8349114a263c4f285712b7905c61ad84570c6e091c121824500be01e404280c5006e02347f88fe31fbe20cc0448085086639ec7f78f410bb24f8c6c6408d82e205cc901400780be02240418079010e02148378f6d1fca41b482d80c5006e05c40b9845706b609141239202800702e40438029043e001c1708225000650e451d8a3312b637d447e82430d061312001c2e1011a001c0648a1b061202e433e8029044a02e40578493000628b44bf89bb0542120c78940038006106c77d45b7928a090c5064003810e13140449085010602142f585e900063faa262c4c50bd617a482f44c5a14a17b4830441b8bda3d0a046c2e1000e106ca1c821f015e0a4c00382e1083602341708a33043e28ec32d8029044a02e404387372426256c47e832704861c34a9f866d23a616da20dc0af05660c2406442e1800e087c05785c125e24f8c20d8749043e001c97885c127c6106c14982e1015e021c32d93ad27de1a6c1ba82010bae0aac1848301057628ec47e895b059a19341219513020e10bc3da87271c3220442af84c5093212fc4f2441b85c2106c6fa8087287228ec4ad88fd04863bf414c898f06023bfa170c0b905c219fc50d86fd275a474c4018737131e234c3f942e1943628ec0418087010a223c34d892b05c2234c4c7921312b623f498a8243119e3fd47bc8197204d24ae0578df5055622ce183834e911f02bc3a4cdf5055d02366fa82aa800f001c2eb808c8e1b3c142f68ee88baf37d410f42b9a426502c064cfb91481023605789a90555001e00380b70675001e10f8089010601e404380850572175c4478a3b0862256c7938ec91e023a747948f0f1d6a091412182470192115c1ad81c501e2001c33a9203082e1e34046817e8ce715b497e45d7843e0ae405c86730d06175c38687330cb61a922ebc0b90d0600a411385d713e11c3605c8683145a28a43318f308ce702e499d84370cb619fa2ebc5ed0e9110de2e086f50c0e477495a42b98bae10dc4958673200a02e405b801f015e020c00b808500ee3d7415c85331b261c1438695db26621bd40ad81b31eca3a6445988b50b1644da339d005017202dc0448083010e00a404287210e461ccc14081910cfe156499d8227132619cc479932311d9264e0438f33145a269451b4673810e0a7433990bd0b022832495c437200a02e405b80890106021c042895113261c8439187330502064433f895511ae156482c90ce886f24ac497892b1306241415b8df511b61934121832712ca022404180871c523dec84f831b086e280a4c9c0af002e3a7a495c083010e098c32f82808baf256c495801f016e02e40578f5d1476021c2eb8a33043a41741218df511f9175e057801f016e02e47ae86050cfe3aac9d6815b02ba474c29fd4b721b10ebe83385ed2189087e10f899313ce28943088a330dba24ac05c80b7003e02bc0448083010a3d74302861f0cc2290451d86ef0c9216ec19d95cd131e256c7559345064a0adc0ad888321aa434c8348fff1f0620dc117853f075e175a757c6cb26113aae05b8083010a0cec0d98f65119d279e057801713ce1ccc74fc0770a660c443864e99810602140d98f51117d279e80280b9016e) (ReplayFast.packedGroup 6 0x1ec43d281070b6e0ae400186db13b628a424e93ad0bae1e1c1ba93388c63090c0f3921304c64c5418382b90112021c04290971fea105c0bb88a88b6f186400141a583c2069229dc4a32755107e28580b9016e1664a9a890888370fc42ee42fd925e1b6c48e8904849314dc33e419b83360922171c6db22b509260f382b90a6e000c36d8083010a2874124897905c6246c37482fd0abe52343da42fd92920adc1928f9511de007c149915b06821d5493186310a761f4a171c9490a6e0c0c15d931511721ed40bb82e28493005c014824885c702dc19b8e41287627aa0f3c00303ce0ae46fa888f117e458c46442b9857222943a482b9114a000c311862d0c3228044ce9551140d0ae6041808705720b8c6fa865d0836007c1418633052608042db891505fa1fcc1928945113e15dc20f45b78abe1ec420fc11d1abd0bf600186db0e8a2074ade893d12a237444a442e3815e0b8c00185d7083e1e9415582fc883f1b6c08e9315121e246433e88ed22f2369c4b942fd85c6020c04382fd0e4640344da88ed116a16dc4b9808f03c23d8217ec5d705721ec400186db0e8a4ab417e88b511e622bc387913d1096226217ec2b905c61ec42eb800305fa080431d8083010e107c0f089651066023c11c8f76883f1eb423c88030d5a1a9c392866110de28342db841f14010bf615c87b105c6175c00186db0f0620b417e88f511ca107446d88930a3632fc0f085b511de11e440142fd85721ec417185d700061b6c3be83190e1a0bf43d6847910061ab4392886f13a226d45008cbf141921be36d8089010a15648bd857d121226c23d6c6db0f0620b404480850b6638e42be89092bc245e2386c2b90bae1ec400186db0e8a4ab445a88f3227a226400188f310dd0bf60f0896510664de2171c2b9061a1cdc1a989a9262a1e943d892c70402211c08385d70006005c0148293042a1c3447b82e311da239417e87ad11d123de98a893d128a0bf43d689408e1b4c5450689db05fa1eb44f942e380061b6ca7b42b980061c3400186db057237d417189930c52277c4e1898912aa249451b88f70ade0c9415b8f94932737d4041808706064c5444789c311923ccc47b808f1ef1223e314800285c70ae46fa8b15000626a442392c7262a041c17e82e30f4a1eb431489de8f5b1b6c24d85111c2a15c43d647a58fe6227c193889285fb0aec38784ab1c325462171c0030c5227e215cc0170052223c3d282b9049326a412482e2857315bc7cf80030db6022404282fd05721d143c1882d0a36264c2bb89a50afa157424c84ab1cfa36d41bf86e713d52696aa085af090623224c9c56f011202142ac855b0afa12642d78e7d09060dfc50f42b985fa0c9415c492b87e2180248ac6550c962872487c083010a38d2484c51b0a2a2732479c8a50a3622ba469c49b0a2212f245fc8f71e6620944e1488f8006277c30e89d490df2294457870f10970aec00186230c3222e445f865b1bea386490d849906ea175c73e4847aaae26a2419c92f106637d44c1824311b520ce497841b1066090c4c1441b8006484c20d48338006188c47748258112020c0438085011e3dfc7aa841702ee25423f9c32d065e0ca4497824911ad1ed690a88b50aca22a23d8c7b10ae224523d8c8af0f5b15bc45447a58006270c30e89b68e93000c386c62914211afe1c693108cfb15ac2b089b48c77000c311861911de4fbc47946338006188c4db45d79212483a20dc62312f10bf600189790c3a262215cc003129218744aa42498006484c6fa81e7833618a450f419b8c46000e20d80b9016e022404180850572229450b85611392079c2bc88cf1476192c20b800313fe16542bf91351d0a3e5c809880b03361e1a001c0030492106c51d82fd07e20ae418bc4a327f50bf615c82490a5e106c0f38579119e1c8c39289c9114a285c2b08089010602143258417062e175c1ba838d144a1b742dd86330c7619843518a4109060bf4808819b1f2518ce3258083010e210c423881d0fee21cc2248201011e0a0c47e45d7914a285c05c80b70112020c72889ff0b2a15fc88a9125087a3e5a18bc1250571092620d82b903ce15e446789c9114a285c00180b9015e0224041802b010a26b41df849108fe149451d84172022448c7c983e3033244442668fbe83cf106c4e482b9114a285c00180b90112020c0158085062e079c4d683bf08fe46a44678a3b082e40447c981972075079e20d82b9114a285c2c0841b0572000c18b89c90c66229450b8561017202dc04180850b32079c520824909063e6c80a8e8b2356065c6a941e7914a285c05c802b0bae28941c693ad2622079a319c083024a256c0dd8329119d175e32a86dd0f061e04441881f14763f649cd89ff077228ca18bc0af14d60fc41fb812509ad0c5620b864b104a150215cc41b0112021418b82b90afa1614af142b9883628ec0018317201a27243258577119e27942b486df0112021418a8499093615744ff84ef0c660ee4519939b11061e0cae7832d11fa0ae44c7431593ca15a436f83a1017202dc4e4864b0bae166c2778633077228cc37585bf0cda4e6c44191f11bbe1e0c31e831512b518ce4e489e5015e00ac00b89ad072e29aca4245d78ad21b7c04480850aba3e9425588cf13fe256c28686ed06524ddc27343179476279436f80b9016e02240428a170b32))) (q (ReplayFast.packedGroup 6 0x15444c14f4180aa46e279dc1c52b451ed61e787b49e731b249834f338cb619e41db937c9e634a7487241298252045c9724ebb8e6a3aea794c361242d3c4e092897e99cf188c6734f0f8ad619543c1434783c20d1a784c5852a953c1e32e8d5a9e0b1efc16c4f038b0a3b42502c58525362814aa04f018e6e0aa432d95c49dfb16149304ef98b02552a77bc4a50b513b460f08ed09ddf048c1c784d29c2b1b7c70a4eeb8dda4afc92a872e97db564c5f684d0899f0e1c2674ee58ace05dca064ee18df60ee49a54edf86ea50aa76ec3b90df6128c27f4ed586ea486a768d1b524aa56121a6c73706993b3e7678d390cda34ea767c6630cca34da45fc469117d3b3637d85049d97192432b8af69d930c0c46f812123851fce2c887f284db0cbc0478573229e09b2763c6dd0dbe31aa762c6592b9d3b0e03f91f49d8317049d548f591ea0bea71ac7331c693afe8ef82ae9d7b0c146a74ebb861e0b2c36587089d6f54c40b14eb585765082758c33521593aae08e816c9d3f0adc6ef4e9daa324b1a74cc45109113a0e28692929d0334442928cf49cf74864704887f10d616843ed94ba9c7319b4a304e358a5644ba3a5c0650e9538a628a8e749c4b074c2cd44bb8a1a12ea70fd19523f9375e20083949b9b5104638837b1951369e2b792609b2715ac9da4a5f94be541a000c4510001297e2bb9300948b1a6c34b87269487297c52283251485297e195832714bd363e197832915d508de036823690571b7c4154d818312063c0e785549ae335641df4d6f824e045497241b980aa01440dc4d5f81f24d226a9c63d24020c6a6a1c2bb2a2e515a586c65d253d28de6fb9160945b03d40c54a29809e4da24bcc20f0e4a25e474082d0943f5344a7786d88fc314a43f04a1d8cb219545984a1b9976196459c4a11a90e4f3c65c474b8f6a117c3a540118086031c0cb801102fd283632e8d428c630ca49ed45b7a69a345a2c6c6311df608ec82542318b1a16dc50685a70461283682482351dc916362c6823b045e3be42d38ef4940f14cc37c870a94031cdc32e8dcc93f3534416849f39fba17824f8c5c1280527ae95592c6859f0aec1818121059d279e106812705a1277e15d83031c81276e1818d4e93a30c0c4e889cc93ab171c1dd860093a301540258168939b00cc0888dbe93870aec18191c693770b7c11092212b6e536c44f49b7877249224dac2bb0b8250849f749a5a58e298a4cec37524a1264e196832514cd26262c28cfa9307073ca16434d854a0d3248cc06b123125fe2928e4492f30e2c1c984cd297125ce15f81150a8d25ae197865926e525961978659011e15cc9ba4955871a134c369928c8bc7197c2f149518d8e1b24711494d84860adc193831a929319849c18340928b15e426883fd2b6512ee24d837f0ade12ea4a0c115036904b6106812d05a124f62b695d291e7034c47949398a7a35c2497c723037524960e681b290bb217400e9366923b4774aab82aa9237014c8e6491983da227a48ac5150a363092487c361077d24160fa91dd050523de963822891eb472c11248f385164912438c451079621c2477c3dd1bad23b60e18e8291d311b42a883a28207040408188e58bf217fc36c48db8dfa088430148d7819a01c241cc28f29e50ea641c83a891930f2c5f948bf8d3a12523aac3250ea922e60e8814c896b01ac17686d906ce03fc89d84b4916b01d407248af80ce037c06048a988d2166a44fc3671c3d226605a8680912702d403b4677a72e01da0bcc28f049605e433b488f8ad6196419591f890df3d8c7a7484b89ea13b436c483395de146c57d483182961bfc28147f38aee403a3dac3571bad1ec600d80a08f5b01641ce47a5885a2c321a3c32d0ada0d1a339c32d0ce51d266c088390e1b003c1d4467d8cfa08d41178ee08cfb410411d8eec88a741c480d90751f8641b477684532ab915360e7854d23fd18ee80c8ed48c6308bc11a8ee68baf16342dbd017046a3b422c6c23b045e3b4a064c5b7019216342db80c91dbd16de11c823b045e3baa2c6c2331db9107e196832514c10bf632a8afc85cb0cac1968a46857327647a5424981be079e026807683370f7c88e417b8a965662001c17b0c62066c497832b00060ae436d910b053209248ad419b8c6205ec00181e7033616dc15c8537016e0c9c172898312fe19349d6862d06ea0cdc124895f0e1a0bf41c6849d1cfa0c0c20f42e582f6096400182b90db60a6412485d72b7905ee0cd817b1bea235a0bdc19b02f616343258df5083905ee0cd863105ca05ec2c6cdf511e90b961928df511b505ee31880b7066e0ae40f380030c5a092436d878124e6207c3c188830c6216dc0cd86e30b1a18ec33e849d02f6259420b883082f7000c15c81e7033616dc318862d049219f40bd86db0f06220c3e9808900f256f4a5d933f238a08cc14a92e10a7a3f3c86a907b05ca10c233ec6db0f06220c43187d30e1a52ec70485a5238918ee31d867d0e1b25fc4af955112d519f604480851b121cb431b90088c77452c6d489651b1218ce31b872c8c63079c15c80030db6484c1318847262a04943d2863111ea224c46b88e5083a05dc24e864b27a518c60f392130336098c98a8847024a1ec43d285b70572000c36d86330c9a18c44a6889f275a24e41ba841726e518ce0f392130336098c98a8847024a) (q (ReplayFast.packedGroup 6 0x376e8168f8b032e401a6ecc4690cfd359e331925c9273430c85f90cb218e43247fe842d12711dfe43887e32482454c4048d670f4a3e5a282c6ff0a0a49d436786d714510e163bf8789070936ee14c82a1168d36e636e86df19d536ce89d84d49b47188c61a4da18ade0dfcae34a29a82a421a354c6a909ca137487d46a9a1fa137c884401f83da403c0f6801f04490bc603f80f980ca117c921401f83da368400f81ed0096019c91091dd01f20ecc00188de81f3000c80c401f85e203e400f80750bfa1014234849285e307b4178401f83da007c178c15d1b7e088a00fc0f903da012c03386a907f20bc493a928d0fde007ca8c930a803f1db49b2869d003d0bc607c86a907f2122c0f6804b00ce214c9d687ef0cba368c91091dd05e20ba46b091c3254604945148db30d3a1a8420a90190c021c9c09b80850da615742bd4db38cba07b412b82809b4707b44298da18446273637e87628d5303e40f6804b00ce1014a91885323ba4eb42ff83b30fde1d8c4e686a902e1359609184d28ec70aec3b149d1829e36fa09bc089026e3b22259c70f09651dd689d93fa89671b6420cc4b308311db63f084ad268110662588032826f0dbca8b41038766040c01940f983da089403383f50006477480c85f70dfa0b542f3901300ea10048e983c903da36fc1638303262a274407c82f906aa0d8c1b2870f05124b5c5fc8d1d1d9a39543b68775026e36846dc8dbb1b4636cc6b2841909b6065c55447758f0a1fac1d58ded0b5a39da09bc775026e376426e8ddaa0331bf40f686010b8e3b2280bc30d06954056196885aa02707b4807c14f02aa470c11144c7898e45ca801c5851a0d092e0f4828d04953ffe2b5856d15313fce25981049fe345c4a3c4fef839a35ea24ac0b3017e12527f6d13d228a4d127b3cf6722e12c6e03380492b75147628b851d16353fae25585029f93012c6b54d4d816607446a691fa821f043c0d94fb7836606ec2bb94709f0f470c19a4d9787ba4392087d2471ef904367db825907923fac78f80391b2e043c086819301d203ac7e48d7f2005365e815877b0eca09641e48feb1e3e365c7c38277047a42ca7f5d22b1f0e40ac6cb819d007e566c3b240f98db20b3407c889e9fcf01fc14392449fc7038c24a4e179f3e385cabe4e818cbe3a0495c91668a9b153c974854d09a13f3626d84dd1f9917c60e7846d23a200bc2f84fe18d961b543014fdfa88a2cf43268d309ebb16047ae4fdd8dd616043974fd98dba193c96f4d459a8a463a360c7c510420c7436091489f9f073c8ff4fc5a32e15127dfc46909293ef611c92be9f7318645444673890a19ca6f8c82910161f344448df09f4b49548e24e819d0217727b3d4c924e93a066fb82110bc9116e2b88177093a116c9474e7180da10344ae4e1b8ada4dba6f8d50b1ea9377e0f095849057422c41686df06f211fc28c882b0b6a06748fc4d8183c252ea539c56914e53416317824a996730ac3368c2c995f0784a344cad8afa04bc04b4c878afa21fa642d2891599316e365850490830ff42cb9274903303f445c48018d961b4436b8f6704ad18e66c0855a8c6b321403685250a5e0efc05c812308e24f04298850b0c721b6c40088190dce0ad41d082570c6920662858801077e11c405a80b907864f0454b874700da160440c8c8718fa210462d4c87990e20be3118c769033189c9ec8cb3190e188c657480187860efc05a80b927822a5c0368d050742386a31cc50b096e0e8431c88011d0118e60368747152e0efc05c84710c72127c05a83c32782142c1d085610afe1bb465684e7103620bc40c8c872826319a40cc3a10afe32b440c86dd198520662bf849f056a0e8465684e71032377c2dd8cc28c7337c47384635893e15fc27388191042377c89a86350c7242aa682cc7b0c4e343c3108c871a09386e373849f0afe386a738d1f718fe32d492993c8900315fc24f86ed09ce20047384cad893e4ef47d24c859f7201b4292852f077e02e4091874708e237c405a83c327822a5c2988cad190a321c64086231911321e36a86cb275a4fbc0a8865b0726028430186a7298e241448e4c859be2321c6428663142244aa656c5250a5e1d1c1df84710a622a5c9e08fb91f7a37c428585251c1221844349143102a364c94d8cac9f7b37c46928fbf197611fc7de91249f7f44ac23f8cba9f7b18dc12b90a89f73149429783bf0e8e11c46f8853118ea18b492941238226048c01947e18df61f827d8c1bf241922a60ea88a89f5b1bb49c94fa98c9a544a7d2c5651fb1001622a80049ec300b47b04f9f88ae4a82777c52f1ddd22fe07188be961b1cdc5864a078616281a464c4511191275637d89d484e709cc8db467781be19da7cdd20923a9031606295949f2b0a9458b4f938df656227c8c4db247d3e260ca957a9f070c1cac041f18cba07c26f8c5751be13dfe03d95909efb072c8f64f7781ba366a20ac6cd0d8a180438e871b0d460fe438783b90b261ce420a83f70b4a1ca27b9c0672a993dc62b0945c8d871b7c3614f6ba38a52827b4c2c329b13d9632e951a9d4711d47514cbf8caa32fa7b1c6472529272e03089ca9ec300648a34f5d8ad246b27aac32506393d4e38791b09e9f15dca584df98ad637e27a6c56323210b0616093b89e8f196c9be4c758b0a31d22d1c5a321ad3d0e1f88a6a9307) (ReplayFast.packedGroup 6 0x205e3308fec892f12dc099896700d2019c40b889502ca041c1648311092e2444517851b121924469f7947e892f01b403388cb28be125a44ac6350a1614cc2948895227a21848a1890d253622c2486c635227a21ac3ed8dde912b232c50289fa902f15bc36f813312ce0c4440b850b0a52057c30c80150162028405e80bb00da01ac03489fb2496232c10e8fc1203a3d7c7d184e51362066481284391faa16542a8901e902f259c18884b700da01ac034806702ca041c164840b28fe53d41ba9275092e27ec925850d09d3087481144978a36466c98f41db8622259a099c635112a13644bd850b0a6614bc493890d1c521b9c2b4849b1222218c4308869101e205c40a927f008a161424b84e92a8212840ed813292f701a40338165020e2444486897580ce01a40928164922322544b3850d0be61ffc4348e7512e9225631a847b00d2019c488956f0a5215f40b28fcb020e249c092890d0ad2146c6ff9541023a22524bac311124d17462e88e7c92db01b403485292a5524c629781251261259ea47896691370cb4192889a92cf01ac03392d312c341a411a8f1692bb01a4033852902d5132608e8162892f132424b484780da01a40338eb309ca3c6a3f2c9d711c6183c10789d28ecf04ac4df95b28c6b25743f287670c6a14a44b647678ece18d44b6476780da01a43b3927524e2211cab948a18d523f42423cfbb0c2625ea3f2c847130a25744b0898b114223843f2896c92c350dcab88fca914325744b0856b08f21b8c45089670a36464c2be858512da1d9c7da83fd1f764a344bd860f12e92286371895d1142464c2be858512da14843b348a18a2a46a44b64847930a257431a896d286e262c37188a1108e11e46b587670afa464c28d89671ce3049496d4d6b8a522572423c95d0fcb14a40338e708c6b16147e588e11315132637386e912210d36193832914a504361a6884723420afc36b8f3d024a399c186810d09aa0164019950d1ad504361a687750a5e142c09291a1021a1b2c3f286d5061a470c79e8e670e4a157c2bc84c90bba085400e86351d6e2cec7b99219192f3e5c6968625192d3e5e30d861119213dce193832914a618645264f5b8e86058a1a6d1a1024a399c10787750a5e1b2c3f2834d2ab21cfa1a6c30d108e0d3405980b528b619fa1a6c125061a470c73391a10d961f943ba852f041e14943d4834d1032058a1a6c34d0e7d3ade36a86cb0da21b5c9178606908f04944234775824a0c348e1893113521dd2498c067256d1dd60928e6723421b5c2698059061a0afc36587e51e7a1dd4019838b12621cfa705c0591ad52f4e1938329148d24c602c8a2b042904368d086d7024a043426a87250daa17748d086d7021a4fec36587e51d6e18b4310469f8d3e2eec2418bc48d3f11fc2428bd2821b0c3409291c30d3e468436587e51cce0afc36886d71e7a0164705820f12620e1c0868eb797ee18945e3410d861a04947338f3d2386468436b86d10d960afc34f80591c1624c41c3820f021a18863118bc0821b0c340928e671e7a470c8d086d70da21b2c15f869f00b2382c4988387041e12dc3108bcd08fe0434515848e9c1704947338059061a470c34f91a10d960afc36886d71e7a382c75b8931806611ec4984eb786ea468436587e5070e0e2c5e68eb715ca2f045fb847f14d21b6c74b493180663dcc03489310a5e05a2705c1251cce3cf402c8e0a9d6f049418691c30af246a40da81bb1b823ada3baceef11be0e1c3ba4f3d857a46826f4c38d0a5a1c1439087231bd139de2bc84d69aef1b1c364852d1c452c6e351937b0d4924e62978954912717140f685de8eff012403b4771859e01da3a4c2050f723ea239fc73f0c464bb43168c8e8e7f1cfcad48c9c8e7f187c97646778b02346a2ffcf3d03750ea61b7804d07ea0d841d48077016a056c0b083c10e920efa1d4c36107ea013403383a90e7e17fc1108077015e04f401945ff809a0fd41b083a90e7e0e5c2ff83bf029e055c05f814d01fa564c268871f11c917fe1fa867707521cfc026836f00ce0ef42ff473f87ea51d427e84f9029e051411393eb23961c7c4bf43a987ea0d841d4873f28ea53241e0915f017e089c9f58525067640ca39fc3f5075219dc026836f00ce224c2ffc361072e17fc2fe83bf094614943a481130e7e472c00180328e7f1cfcadb4749872e391439292b507310ea602683f500ee0d841fa92f7009a019c05780b5298e0f041df82f9044217e48eb8a2886df012c0f6801f00ee088c429836f0dfa02bc0338dbf05760c0c0a789cd1d92475c6ac436f83da007c111885320260dbc7ad419b879e066a1b7c04b003e01dc03381ed0e86038405a87491aee02bc11188530bee0aec51486fd0966404c81b80b3262a1b643b8913b06060ea42f380c32456555c0ae8b1b22d60dbcad3945b0e4224e42ee87ef04b21dfc73b862b200637347c5d11707aa443a3bfcc752252448488c86930efd31d62c08c749eb7012c03b8a63139924e649c8fc69cef44841ea91288753007c3a1804b00ee038405a87491aee214c2fb81ed0752088a25ac2ed028a12cc25a43a98a161bf4057806705760c0c51486d922da0ea23a4c1ed0096007c111807710a602bc0339018875344ec634400b8e92002c1d44e5580f602047ad436f81121b641b78b1a9bdb02148a684b31459)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ee004945892eb00246b7496d80122c424b3c009143d25760048d4292af002470f493f801237f248dc0091235227e004889e927b00245fd4939801253b2498c0091bed237e00488de924f00248c249118012535a486c0092399241e004950492030024a6e48f980123ad2471c00929a1237600494bc91970024a5c48c58012531a45dc00928b522c600492e6915700248b348a7801236c244dc00917f122560048c42908f00248ca47e5801245da283c0090a0d1d460049158818300240604033801200ca361c00922751aa6004913e8c7719543278c648c6b1b9c2888db485cb0b94538832f15d9184e208855c8bff0c9c9ed45d3864a0ca453845d18ae215bc53f45cf8dce126c15b85d10b9e174c36144e9a62a2a1a24bc2bb1ae111ee37493da85fb195c17e4439a382444ca0743a3864e0c9457642b18ca2195464740a7814e457402784d484b7036c15840bd8a4a39ba05dc1251cdd02c612d842080db1d442da406b8012049ca6a401581c63812004c009002a0c3c00a83a30a6600248ce80152ad23f2a034c20f0cbe415a033c737100500ee36b8c5a802b00549a8803b002a0024034806700d61364aa785351c52265443185690936203c25e8107061a05a2035c0152ada00ec00a800900da01ac034847b2a2a02c448383071e72321c72c40b1aa2a0024186913d10c6203c4ca85691d4e12f424c8c8708f601b403485090df618644d0403b802a00ecab685251ce100ee26c80150a2a11ecab3887e802b00241868931002a14a401d9557249e041c31a80b113de18644eb40b18c3227b201dc0bb00120c3401d872312150056004830d1262125c01d855f017a02ec058806d00d2005430985ff261a13a42be863b124e278446586df24e2166437086fb0a9628bc05089c5043a02ec035833b12ae43541948f6f0872498231dc009061a24c430985ff09d201b4034930d0a3600241868497115602c4035801524e21b2c37d92b123c202844d78f6d011e1f9231ac9e113de27ea309c009061a01ac0339073046a3c82098c13105a1175e0958de30dae56ca264c12b1bc61b5c26844538e6e230a01dc009061a00ec26485d7017602f42cd823500d6406c066806d20da01a47e1806708a6558c83a83fd13f6117483586191b21182676b8f230b4e3c7a01dc4c9001202f405d80670b360c3476b8f230b4e00ea2ffd54f0c1100ee26480bd0176166c004806900ce00ec1868162807713242eb815f24ca211c4fd8847007601ac033926d291618a469f89f48baf002403480672b4913a6004806b00d20c1c79c896c89930024186895c896f0ca4772445b8652116a24bc06900ce13221d1c06900ce05aa19fc5751c05086e0b794aa826703c409941db8a6e0e8a099c53702fd04c636b84d480bb420c2f690fe804704ac73b400992ce0c0c4b3847b0012008c18889aa8047002401193e108f6188c30c899f29d22682011c47b0012241c31a80bb00da01ac0348067002a008c02e88dd0192085430c89a11d72181419c89990cc2530c7e6940080bb002423d806b00ce03241078623133d00264b3800902620cfc0ed86db0592083c10d813300b9086e31a8939135e238c32c832b053215ac8ad41db8012259c0ed821b067f04c4004896705920c4419f89e10a5e39bc96d89fb142602f405d806d00d216542bf8339081b1aa47e9433f801204cc31189d2843701b4033852f1201076e18889e0826318d40988009026622ac035806703c2175a099c52f12e904c601281db001201b403589e1023a0b4430c8eaf13ad017631489dc804b14bc010d1a70dae378a004c02100120a4c035806701910086206811d017602c40108015004a028c2ff402580ba04cc374851b233e21848a18009052612dc1078623004a14a494d89e880bb002420681db0ad218d4149806b00d2019c08e8165053218ec064850b092e23e419f820f093628849ce89c4804b01b40358067004a0054064840b041e0e72004c40d032604cc23d80bd017601ac034806700ba047427484d90de6059428585690672166c94d92a51e1216144f78e831e5e221409880d5210200e440d821b001113a60ed8133081a184c31a806d00d227ec986857d09d2498a309c6e90c6a0474034806702ca142c294919f10d61f6c1a08635064a24fc374850b233e21842c1d1432535002603887570eb247cc08480090942160c3f644e9864a255a24bc5330a5227ea206c13300da01a424b840d09d2225444d88c5116214a493a8fbb0c2622ea44dc89b0a16259c058806b00d2019c0b282c90566032244dc635065a44f443587db0681225620684970266144489e8863101e15a493f837527ad13a624b8635112a18d40f084e8912b0a8446244e9852601ac033863a881b125c4b380b100d6019c159840d05920322206c40d0a16488a206c06d00ce13a4206840b08f20dd44b3806900ce15a40b2810709820c44407924b1e8913a636f84b70c6a14cc4658a3d127a492c4e286512029125e24b81db138a13a4099889b0a36225244dc13309d2146c2b8889b227a218c407806d00ce488c76f840a913718d42858895065a244244ac895117513a624b8133114e243444d84e9122318d4285931889d318d4035851b03c213a2486c1db092e2712453c497114d226e31a832d114d125e31a889b092d2256036806b0c0a) (ReplayFast.packedGroup 6 0x17de0a58a370e1e164c2fb4a3785761bf451b8221148e171c6ac8600948f000c4d54a3785761bf400186050c0635642e489aa8bef1c0429a85f50e1e17dc7494a31800628be2e389aa93db17244f64a2983ce05924f6c6d30b8e048c26848318c4629a22fbc62d18e917d6316862318ee144463542ed865a290a0a5c14b09c2275400189c3044226aa0a5c41f0006142c4f682ed0cf2128c15d85f502963a8c2ba8e6f1ea6288408c89848beb128c37e84ff10620eec2fa80c114c653ba176c9ed0a16107c4ea800305760bb42fb8119130a236c01945f789460e6426942ed894604b451087250e462c6a0a5c5fd0bee3b340a582ed1ea64892510d5b509a127b6380862d145d25ae39287230d4913564da84d4906f19e41db86048f5711946b8474d83aa030235ec5290fc24d1c93a84ab0c024c044ef418f81ea063a348c4750181107e311841e8a0b052428246878cb209b2318c299257d18861c381228c2715c42b18ab08ba308849f145cf830e3fca20fd315083d130e2c286db0985141e2b585691945138633094c289871d342618782883f34bc20f862917ea0ca42b686db25be1f4c2708d8118991386aab8107243237ec285877519d1130e3488687279512b619880c088ef161428a8eda88c30aec6df83030a0e0b2a20fc629157d0bf6196908a84bf12b44bd424b8ad215b454041c995120cbc581417389063a5a09ac73f00c632445b78bc70dba04d40e48a8d065215b40b981e919122c3462d8b090cae1e020f4c3292a7a16040bb86c1110505ce39f806319222dbc5e3813503922a3463982b702e632242b683290dba1bbc0f48b0905fa3bf43c0926118fe49cc2be84ab251e5194633816f0c2625aa0f4c6dd18ce1954adf81dd8cc255620e4c73f026a018c6488b6f178e1cdc15b86dd039231cc64d81dd19122c345108b0883bb07246398c9b0b76192409582b70dba1bbc2b0953d0b0247944419141161220dc32e8d5b0d7a1b446f341c9856e05cc644870f0aee4b3c64d8921161105ce36e86ef0b0212748a085bb193504d60318bc7192230540b98a8d064a1b7409a8e1a82e7018c60a8bc719221b745b781c918e604d40958579182a2f1c1928b6f02e628a45fd85a1036a317c8da41c98dba15a409a8173864a1bbc6218efd0f0249846448c7f24e615f46af41358caa319a031c063021a077426181350b9e1884ae48c690ada0adc28586e90db6146c0b987bd11060b6c16c860f236a1cb4097821718da15f433091712b82397485a4173a5be195462c413583ba1ba403184c30e7e1a14704886310c21f143dd825f0c420adc518832929863e9c16c928f2b6205cc20f856d03d211840e486e90db618c45b38649049605e43d585b9246a3a7c2708134883f1f1419495b118d6422c3178c8c84bf38244318a8714c2530c330955915022f4c52385d12741077603184c316d2043452a8b630ae21b8c5a5847713d9018e261841f00c629cc12f850b150a0adc51b8c0d14e244c42b681dc946f188c54381e1146d2a1620f86db17822eb45308bbb1c35097e20f8e0910fe097c431886110d61f1462d87db251e2a140bb8d81181528de8e48bfb146d29ce20f86db16d229545aa8c871c35018e0318a2f8c4657222e7c51b150107760ee86551809077636d860f145e303a031c4c3083e35ac374919f10c6218443587c50f761f6ca61825f056e4a3cad88fa700c60b640e281e9051a07742e78d8115c1173e374919f10c61b6c5388a73180e18c49d085cf1a0a4acc79d425f883e2eb498c8a6083bb382443587db10fe530c230886318d62a1c606908b1bde0d04317825f03ba3b0a5ddc655177535ae5b48b4b14aa2d8c371857113db321c31844c393da043439f89ed0986142c6b2c11d061a399c5158fc902d9130e39f89ed0986188415b8fa7025e350e08e830d1cce28ac7e48162898727b4261873e96cf0c9c9d044c389861cdc43f858116ce1c3c2bb811d282e399c96781bb057a46924f6c9ed0c4623849d949ed9a86064c310862313d9357e2bb9229088927b663589ed181a4b34570c2b7227a28c45708fec9a872da45a58d4311c246a45b24d4396aa0c942618e7b190f19545b04c5f82de220c3e2928e98b7450c93991b50afa2fe49474c438b024a125fdd3a7239215f45fcc16f25d528a664491a90ac228a2588c195251d2b866f7886310d611847d387c50fb64a3cad88341051e034c4274a3d8402041c7334a37a6ba3202517c6ef0f0649843de88830afa0b6416d872d042e04bc3308ff0945332249ad8c7e93af275c54049d3ab1a274a510d1e50ad6319a50fc0590d85284e14c826c940b0c0c31d49fb8c32322a31dc1252385129e2b6856b14fd04c626a81310952129c10685d3840e00ca20fc41f0ba62eb2158c2b10c76317a4fcc579037527d610386c293db2f041928c0c93d3145463c43a387462eb41958ae093c30b1470549dd839a06d24ebca8d0a222a0a25ac0db0149002600484b493a700246d94505801214124e2c0091bd912ce00484b2820700240814419801210624dfc009145104de0048136937700246b2476d80121db2086c009021926d60048f408247002409149af80123a02094c009025126ae0048ec892f300244bc49a1801226d24cfc00913f126660048a36932b00244dd498b8012357a4c2c00925c9)) (q (ReplayFast.packedGroup 6 0x1c744ed809f027202d43d482bb0416084c18187392a2e3564361924918d214d415782ef02d50abe18190d8848b18a460941398dfa125c122409f829600244ed871d078d00260a585c10dfa039c00192b50bba016400480b5055e1ea415d93150e720d9c04f83631f3602aa004c14b256a17042ee80e70e0204e498a80088273000c09c867f13a904e602c88c5072e241c09c92ff1c4d26ae0a58c870b82039c001848f092637ac97888db076626aa643c46508d24bc263acdeb1f7d135600c839309aa291a635c61918c127a6649864d16051356a9780030bba1b4c36686c709a90a263c195d50c9a107208bc1172b65039e4f4814b0512039a62fc00318bd0a2632d8003060631ac109820b05124a341c488de98d70c0c2ef82cf0511317e45589310bb9316e1c693c69893186458f48699c124cf44344ae7871a14bc62d4a4d8a52572a144c003051204f449849e98296039c32d921b07124fbc001873893bf0fd41b7924882d303dc0b4468f8a362c8a16fce092432218c96e8b228313293432c8a9481cf039c380814b02a2196c0c482df2a5e27a457389df0dc61a3a573c4a3271653248dd49e98dc6142c292868fa33e18b44349511102a186463c868f1511277e316861913d10b7e18182de923b4dc414042df8296000c48e813d05be24c410982ce85bf470c0a5865b0e02039c72482df123a4f940a7872915ce436248ec7010296039c32d82df05124a342ef951902d61d0c8e986a70cc2247216fc65b0a6a0aec16f418981ce1c040a581511892062408689de98b754bc00185dd0da617144dd49df827a196c1838e9d0e6e000c7248c6913d6555c498814f0e522b9c1a74189821a0622144c6d513bd062632d83071d3a1cdc0018e4913d64b1caab82bb02220a2449888530d8a3a2417a8727066215ec0c4855d150a53143f24c4981ce3a743808a81821a14d2523c0030bca177c1c98930945f000c498889f2519282607982d093bf1b1c14449958ea2170c47c496d8c5a2a0248ec70118d2530a401c1110ea1019e8e9874300cd1ce610589aa85130a2417d468f8b0a5502337c5c5024517de2e18f6685bf538444991c68513224c11240e78e02052c0a8865b275a4fbc073800980b2170437e8003001254bc9e188c5044217dc01986c302460a24504400980b2170437e800327d60e5c724853518d20d84924836f0e5238648b5800905be05a2073c6fd029617041de93ad27de016432d8003028a039ca9784a30a4a389c48388c5031a075409c40e7828a1c040a580e7275a4fbc02c865b072e39241dd8ecd294a547c4ef43c78b82000c47c4139828a1bf4720899505fd039e9d693ef00b2170437e85e70cb60b540018803123a54bc9e188c504420dbc52385f70066164c9df92c12b6e1a3c0738739077e0bbc3378139078d24769d693ef00b21bf432d8003072e39248c6853518d20d84924836f0e522572401d3ad27de016437e865b00060c1c4b6822106de200ca9795d70065200e9f783070dfa000c9d6805912da0dbc2e083bd0e6e196c1cb8e4907763964517880314020aa448e876f22d528be97c8a2f0b320ba47a94bd986560cb45254b67a2ba54c42074b1f8ad215ac65246218a5e39bc310894a9577000c32e88a70d59107e36d87f30c46186462495bd17e1052e98a814b0c72107c3118b670dfe05142948b1f0c32312455d8bf11f4a36025b3c62317a638a443587db0c32312455d8d8117e12c7e2be85811fd6186468a4adf8c4616145e94a618c3250d2521c61918910bb652182ed06520cbc56f48bb8aba109416588b38062007410a46978c462f4c9d29174883f043418388bb0296107c00192c71d3a2d9c4598a6114021b8c10086610e6e188c3968883110a1ecc5e98b1f0d2e0d4a58fc6ad052618d458f4bd38c32340a58fcce717b23ea458f4b67829618e24fdd2eb08da156a45dc41f2ab222ec1988003029618e453087370d461a9c1a4884713d64b1c10a80312aae041c9a987250c8a047408695190fe610ec1ce862313f618646818a1919c927ee371814b0c721b6c4fd92610afa15642ab846b1e72053c20449fb8dc61b6c311935524c122ee20f88b38e6e22ca402c61919791fce31193a48c1f1c0430788048fdf12ac3f946398c4618b44fd414b8fde107c0a58307000618e4234869d1f0622ea31cc14b083e556418387ef0c720cc45b3860526a64b1a5ddc16702d601249a74b678006119445d4639883e052caac86fd0c7128be24880e306951fbe20f814b060e2d9c1988bbb0cf228044f592c70fde28ba5ddc7370006211c1a94b678dfa052c20f8a010c730aec18092c726a60bda2adc4a50aea18e407a855a877b19e41de860096970aa43564b1b80060302542c0b3284929861988a60829728140a549f5825a27d2539c6d90e3e1342532c32d14c9291e38784a50db128c600186030c0a1b4c2e485c7024628c2094c6d302522512518d2a907e2134a2fbc6c31271052e0a585f70d7a28c4523401f803e1022523c14b0bee1af42708a2f8dfa000c51786029463291c27082210dfa28c43004a4784420ecc5234a61891612340604a37aaaa220a0bac15b02e906f60de82f68d7b146c3118cd28bef1bf41dc81450d7917d600d820d05a2013c7b2414b8576052c09292c28297052c2fb86610bea530a517c5c9145d) (q (ReplayFast.packedGroup 6 0x181420d86a685bf005403193ef275a0e441c4830d14250a2636d921905be3824591849d0936218c67e82891551284e105800311bd27b63c187d3068616949304627a27a21ac3ed89491fd9005631386db002a284c52c932503922ef490c41c98c462f6200ac0150c4e07240318a9d024a2cec52a892b8a5e000c4b586a709a2135c4f686c912552a760e480631676293e527921924be198428586bd0afa3b82457c1252ad50726197832d0c462bd200ac62700120cd417691fb00c60054092852f1cde07248ff8f50802b47ec97a829300c61b8c00a891d115e1af490c8e0910d61f6c1a08ecb153929563308a4f8db61b8c8f54a4b8c462eca00ac06300061a7400a8b3b14a922be00188af2a8d24760338517013e193448e4627861a189a509d3a9149d189e08689b70012018c31380031426477441b88471a9a25b459f8831064e188c5254b3f8c4e296423dcb3b08f52966004862314b1189e0868627065e0ca4572c62315c9189e59d8627136d2b669ff86a894ab18141dc86bd27b526de186873706a5189e31386e900c600241868a1323ba000c41b88471a9a26da509c00900060b2c1698eb7076627a609088e2936f4f6c4b6c50b0d7a1bec1dc92750c0d189e08686268fff00243118b4e8c4f2cec03180670a2e234c197809f00121b6c3138cbf12ca090c5a74627865e1b6c3c387ff04020c34313491d8a364862469c0090c462dd2313c00905a60b2c0838eb711a60ee43118b88890f00243118b93090e4ca429e8f4c8bff1bec4db45178012188c56c439da6c23adca26836707390b1600184a307723bbc3f0824b9d6e04fc4bd41c9a6062d9a04fc0090c462dfa033c0090c462e72031c063013e018c38082c50c32018c31680670dd2145c6358fb9094e17fc00486db160607241258ec50fa60f1c28587752a220784962424b84962dac4f481c918da1ba44b645ff800618e410792b921124fb436a85c30a8e015c08880328bef19643258b3e8b9f00bc46f451780c6186464945118cc236621e3c6db233e0a2443142e5827e17da162c1510c71091648e827e82b315a49ed4067801218645b5406380121c04316806329d204d2031c62d00ce0024380800300c604d428b85ff048a15e409584c914aa54342858901058a1d4428881590b9e1ba431383a327b509163168063142618b403185ff0db6145c17285110f0249cc12283c72a8a44e45e24ad384161b0a52ac00311ba4fd2264c5790256543426484d109521d42509c62918ca15cc54540638c5a019c00487010db6018c32d815127de54bc1008c4b041617fc17283bd16b6284c1df870102a21b6c2538f470f021984a3d4a1395a62d5452a8a1316c131662ad8e6e9897312c57e864b1609312e326865918c52ef63c09143236a169442d4a99977a2a642b28ab6977b15cc2b38cb887b30f647934007800e437a5dbcf111b2e3c7a5b6c12312fd2d6e33c92f504461a9c232860495f32bd4625894d17652a7657a8c4b186a2ecc94d92bb129929e65ad936f14b117fe086806780c653a403385ff0c5a18a463845ff8c520024033862d16da1ba458385170a3615a42ff8bc492db146c9ed451d8a3a0c941958ae88a3b2be41938bb68a2f145c64c864d160d144600485108a2f191c3298b048a2318a45b6406780c653a4033806327de08049d683750e02054400486db0a2229e41de896d28fa2c8c28b8aff1426316228bc6db0a2e14741f48a9d1d2e327a53cc06300ce144438081510dc6467c43587db14f218b460393df15fd2d8e5be856516e11446033806300121c041de8c6900c6019c38081510a2229e631682e493af138421745118012018c03383bd0dc64eb41ba870102a2467c316886304963254407927f1602193463d43bda7de082c9d680590006170437d8c51077a0cd4adb86d9095e227a217d1dd15c1019e03193ef275a196c00486db0e6e18b44eb851116c6019c57f8c6f177a094415b824323ca10bc6e749d7a9d2018a288c62d0e6e018c9f793ad0e02054432d80090db6082c1118a790a2232a44eb8cd715c22d945808bbf0ae2198432695be9953002403193ef0416088c9d6805900063e4c651c30d11bd29e600480630cb64fbc39b820b04464eb453c84e115c31a8c95e860494f3018c9f793ad00b200241cb91dd1f2529a65348ae114f1325612593da8c0726143014c879cce4ac40908c5080c70024380862d00c531460018af79d6e0eec471415f82be0d3a4eac22105ed26ae028805503750b8e14c82e2883b542420e864b15ed2656314861918a1241e30c89071a6a192c66346278ad6158462e86271971130e2b684c2920f191c3288cc48e7315a42b58ca8878f18a43168c99178a090c583414b8cbe52a2073c6290c32146c677400981ce002404f814b00060f1c31ac38d092e082c10986c327f5125e00185e113e6170c33743c78012039c1e389db0c52186467783030dc61864314814b013e125c68586350b0a221439744978426082c15d80030dfe0bec0a489950e3a317a1e3c00910a6276a157c6290c3215a4677409f8c5a1c049168619192900260a58009013e0e2409cc0030e72276a04fc00901ce052c04f85c10bc21bf41b792490c060edc33f409f829617042f089ab0012000c20483b30e71007e00f85e08013052ca74814b0dfa039c38080030012) (ReplayFast.packedGroup 6 0x1db42c9446f8012000c4c2803307661aa41b991d307fa42ea0ebc01500c600240019423057a3adc7b283b3013a238a0c1c1830276075a1cec6fb0772295216fc3f906de181204fc063013e123400a82a7016a02cc55d871b0d4e1a0c08f828989c2142c00486bd0df60ee41ce409f802a018c04f811f80060b7a04fc009002a018c144847b12ae00540318289001211ec2458a0104da1b8c8cf886b0fb6027c14992bf0391027e245865d0dc6467c430914310c6208435686a70e46198423784771fda047c04f8d83090d11ee32e883704461ec44824289802a018c00182df051211ec470811e88f70a2400a84d50d7a002400a865d00c60cd423d82932986198428b81f50489145e14986a70c0a4aa41fc948288f7238423d8da314ea0cb441844d5861a28aa23dc6bd10fe1b8c8cf886b0fb60d042c28da285130054031800305120b7e4d7820f08360444168428980c6005400482df02ea255c704886b0fb609b40e48d81064a188c5348a5882eb14a432e80030df60ee40ba8289018105d675b86d30d52181c10381f505a20b2c0ba828285bf1974aac86830e6e14a458d82df051215ec3678726883f1fcc36d87190ea60724aad8233083d10be24682a91169047e3078bd2822f12345a5406780124f6c35c86e90dca2e04469939d173500560318067023e005432d80030af255941c684d50da6045c4984015823e019c32d8009002a018c001811d083638b4a0b82d1066a09441058c5f005e3d84214842f0c32146c6528bdb19be2c846ca8cec885f019c08f80630006106c716865b023a0b441058c5f005e3d8400480152616505c19a8619085e21fc294813f0afa41fc8b8930d046a4a341fa8f2c885f21fc20ec5811311106e36a82bd057e0626455928c823f019c0c4841b0a1615e4031811f0b5206d449380b32a4d106e0338189002a106c004833500c646a42978ef70b262b7c884441b80ce06240048063000624742cf43c78256513a176c49d1fb50726311861917e1062600a806700c6002439e895704da15640c4841b08f5062604f8569085d019e0c4801500c60bb428583c7021a09b40e4810d04da049459d87f30a16018c36d80030e8a1a5c5de881d094639447778375070e019c10088ca84db188c521406796761b6c033851714b2234c439826d0532290a1e3c0030cb65594a97866f12a90bb60c4806305da55941c686d327f50bb60c4801505da1b8c8cf88612286018c3ff94c310fe54f42db857d15be15d4290892a85db00543f986e3243218641e341898312173c00a82ed0dc61b6c547868f0f06220c39689ed0a3632ca0c4c5cf05da062454780150012486420e86270c3217dc5bb41898b9e005423c8a8f05da4864434841d03c218640c445cf92920054031800312ae196c18685ce92af188c3808a609293018c4a4830d12ad0f1e0c485f7078e33124abc65b0006173e82b82130416173c62f4949951e005439b86e300c62524392857b10fe530c56f86610d460c3429484ab000611e4246848b1a96205caa5857d11763524ac14949802a2a3c59d86e300c6467c90c88610ffe450c43f94c32a7a15f456f85b70a5224aa2dbc6230b6d24ae25584450aaa35fc9b18500902f3fbc0e682ab88760b3200ac009002a0aac8d48579102e142c09589f9124e54c40598bed02c9249e73b8f9913f1205e15580150af2018c095944f0dc62b448cf886b0fb621848a195510e5a205c330855906820a4c4954915871e0e1c471459f8af24f1c08f8f9903750aae2cf93ef00c64eb41c480150556000c9f48f610ea1167e2cf82ab0abe0054031800900061af437d83b91d6e4fa438784ab0db2171c2e48975124e26ac16848338ad615a45b8459f802a0aac38b89570b3e4fa44198e0910fe21ac3ed88170b420d0a419c70f00c6002437d83b909563adc36c85c710fe4d9c2be8f0c8b3f0aac4ab871700c6167ca618e0910d61f6c4a4881791c2368a2cfc009077213849ca9364877b35341a781d50a11049e16582d3024e238a035c06b05a10b8e03588e305990aae568806300120aac347859f077a2454a28832b05c5167e3808a4f0ab2292c19388328557002400a8ad100c6000c5678af5275a4fbc1de837507220e2410580331ec2284c004859f27de000c9d68389041601ac1de865b0556275c24688170d4d275e7998b1a85570aac06d892f13ad284e371919f10d61f6c431880f0db61e0c5098b23083a3d2ca728b28959f2b4400a8063000602cc57a93ad159e4fba57acb3b085e1ba48cf93db10c615643e2862315f12b960ea81d10a012b4600a80630012000c48e89571e664eb49f78b1b159f0e247cc820b0ea201aca574a9da3ba181252ac69d272a18023ffc517064e1ffa4abc009002a1cf4031491d816602d419d89568e7b1cdca0b830d1a8635941a785291031167e2cf832b064a2b3a2cfcb49064e2b422acc32b064a2b92217c5170ffe0c9c48e42898df60ee439e4015802a018c14495510fe5106e38b859e85bf1bec2c8852902863faa144ca8f002b0b7c176801505be00241de80632aa22a7400a82df083600241de80631e664eb41c4842527de0dd4aa8865b085e166c3918d630ab22954144441b80120ef403193ef041655448fd822308362a7633094c314ab514448a868f05c5284e407878324fe2c8a20dc65b0b82)))) (q (q (ReplayFast.packedGroup 6 0x5741a98fe324b2376c5db92f3297d057e35b8735061a1b6c36592b1059a05740af8353102e49bc7f19259078a376c5db858518f91b6e39a830d0e0d1b0e94183cb1e311ade39a830d0d6e1af60af82cd0d961c1a35bc1d506750e9652d8a8b155a2b145368aa5056e126c2df86df07491aa687585ed20ed1a9e3798efc8d1f1a3c29887748d1f467418689350d960b34083868f0c561a6e63d89ef18dd0f4679083d121cd1a5e24d8a191c291a3e68789ef19e519be78f83e721c118e61a98ebf069d184e3098cdd0ace2a82313ce1d130a24e2310d46f16c5086e10d81b489a715a4269460f810e020c8f4460b810e020c14145f7a4563bb2155cd7b0555133e10784ce8bc7087468a45cf935e0542096c125025916de28a8c9e8b533c7479286371dfd167e2b58bc88ab7083c6fa925105960e241c888e2855f081c4cf412d855e37d4107812d0a8e54341c988e28ab32ebc1938af08a77083c1c6812c89c31444270451f8b8214ea28ec2991659145e14d8af08a231d9c908838b04d91386a59812b1c161d9a269c56b194d133e6fa865f0bbe1b54264ce2d1221131e6fa8973135d0a9e2b08a90825b466415385e30daa04b224fc639192d000606680008307060c24cd2110931123690884c8890f2294310447b8b92236a1b2c365098d11de0178f60887701f472a440f8db636e2175c2eb1031033e03d80ce878f11d46b043158aca0c521dbc2bb0fe9075e0eb94cc873b15bc65f42af9bea25e2153cdf5133109b6480812683af147ca6941a594ea299453a8bae8307484446e409f8df61b5404f88e281cf156c21280bf087627ea04fc3bb0c1500560eb80e7002a018e1868068802b039c0eb809f002a018c31481830349039e0eb809f002a018c153865f000653a410789950bca0cb41c880e704d90a9e04f80150c5214720ebc0150e0256ac3118629002a027c031800917ea0c941948c4d055e2afa0d2c1a514da0c9c52841a586520cbc574409f8c52027a0bac579078d056611185fe81e72b9c29781250e4a393a073d2b912e622ac4cc409f802a039c0eb8009002a039c031809f02b2316c1538b790ad603ca0acc48d0349039e0738175002a34bc3748159235211dca94847a82b3103c0ac83b6855f047418694171cce3adc16883b900960144a9640e782ea1ba400a80630012000c24382af01ce11bc39c82d101e6508c66c82c5a3ba17fa073c01501cd0abe29784c881cf0abc07393da8307047418694171cce01a415e82bf0426317c390872506a6449c0dd41758dd2005403186db093e060c1ce88af153234bc3c188630012467c0ba8f130e3e0b120c1c183093f12340d286db090e0054136856d0f06218c37480e7233d126609585d72b66084c56940f3890e53a49ed801500c6002436d86b70dd203cc5d38adb16a214449fc449784ee36ba246c01500c60e3424b820b0426000c3618fff0012048c29080f30a16121c9ed4123871a134c71185c30245121e00a890729d22c5223dc623198111de3118d06883f127c2c58ee4882b148476e406782d6019c45c41a58c520692168c00305bd0696031841529d211bc00a8b15151e002436d8003083e1bec2ff8c51044600b41058893190e4fd438e837511620b4424c84ab020e1c643a28797102212fc5ee8aa5185e0694670446f842627c220fc009002a03cc66c841529d22c5454793da882b18a41ceca8f002a075c374840f073a4f6a207c51b076f188c674439d802a34ba16fceb70766238a136c62904d9072625581c8854f146c5c142899bb24fe2136c6191589027e004809e83af00243118b9e82eb188c0ba41c98a524e220c1c0151a5505d628a8d0681e71b9c3748b8e813f18645d1406782da03cc0b5401580c6000c00a8067013e04ee2bc812b02620e3c1c382891195027e033810d0012018c00a809f0dc61b6c08f826d0fe604ec0e483250c46107c53c41298a42394204fc067002a018c00181290306083410386c30b52002400a81291402018c03381d70cf2027c19a865d0d364a7c153852f02ea164c819409f80ce005403181290306083400182070d8619743568723013d060e0048003049a3adc1d9818311c5075e32e800900061054351872303ae04b41268289840e1b0c04f424d824a0b420c1c38f0a5e01cc207412980ce00540318003030615e4094812b026225141c7838707e21b2436786d70952232c48c860683070054031848d00ce197400481830d3a1a841ce841503ae17d4050890514622b8436493fa83af1b5c365922f1fc1060e246865d048a20042fa80a1240d027e29784d10a5e133c0914067802a1354031809f1892005408f895704da072419280670277188c402864b0c3234a204fc09f00c6002409d8679076e2a7412694228277018c04f801529d204ec50081d7040e19740018289114e2ed40c1811d125e13843514289802a04ec03194e90cba1ab4353871b051104ee00a94e9013e018c004873d00c60054a74809f032609641e48009066a075c103813b0d3a0e741118bb505be1af49548f8f108a3cb209dc063091a000c0608063013e0054a7481d7040e002419a813b03070024111850b0d7a25b437d83b903a61aa427f413b80120054103820d013e018c001813b05c60ecc75b92a282770054103820d00c6027c00182c91e9e109c237813b0306) (ReplayFast.packedGroup 6 0x1b2c36b8702800f0c34003806702324b1c111c36f13850466003811900961fca08cc7f5000f001c98a8118800f046418682231456001c10794a6800f019c8ce8119061a019c086811d0cf2058c27b848f000d049e0938207041a0b8a111c119061a088c1a583530e4604744ee833a8447098c08c830d044609b400e811d294e058c24b810e8447088c08c830d00ce04740b1834b02860cea111c119282e0aa411188b304c604641868737058e238c028827d24de0d3a13ec737108e24941a742238232505c15480670446467409a422384460b1c4f086cb04fa0aaa177c3271406525a155c30d126a0bba154ced902330c343b7811885231c3ca90428d869a363c537427d877a0a32111d3d51fc5046608c92c700ce54640338119057627acaab92c7288e270c08881ed000600ca08cc067233a046418682ab04460b344d482a9046e11eca4a422384fa0aac08c810d091e0c34033822300aa0b1c1548111078644cc148893110961a6ca4a43c3861a019c103923b1ab213d427e816a85530aa4a4a4223861a088a155c30d05560b3475b816d077b0c3403384f702c50aae13e811900ce0aac2e083bd00aa0b1c105820f2266097a1dec2ab021a0c3403382cb27ea0854aa142ab821a04d41ca8119091e2002148d3d511660f0213ec30d04fa0b4c155830d04fa0b34169810d0232019c148821318a10a462478395078509f608c827d061a0a44155d30b29150aa62478bb685230c3439f93fd20ad09f618680670222048413e82c70522021c057826327fa0912148c98504be07b4a45427d82420b2c15e829111be021c041827d04c50a461658067042b0eec75b411980ce467439b830d00ce26dc15282a905564b1caab89eb05761bfc08c8d57042a1bfc9638b131d3a26843ba4215805208549d683b682331bfc15d84a3023207cc14882150172196c28f84912a7d0aae39b830d069e49bc4db82a504c60aa418680c11a9a0aac7ad82d285570c346a583bd136e0aa4152826301820434155873700ce07540e693632bc215ec4618a45026a0e5414684f509da0484088922f0c06127a1dec9b705520a9413180c1021a0aac39b830d00ce352c0ea81cd077a57842bd88c3000f04d41ca8006877b0c340338737054a098c15480c120ca0ef436582cb00aa1b1c0ea81cd02221d9c935928d117508de3808236855726dc154830d00ce4be439e8491298a118c086857b055657823d5c4331c2d1d062a3820f0daa42222d4c6dd0b511cf669f848e8e530cbc393c08f29bd1bce1b091828d37462443e828d851a0fbc1f183e91e691a3e425860684bf4c9c12f8032819f03a49344067819e0c3437980671502047418680cf2aae0b4c1668743057e0d2c45c8166819f019c3478735019d1a3e540867900cd181630283951d5221ec0958021143e134233cc30d1d55143e1be850e851b0a341ef83e71e91182664e848318cd18162bc8394819f04740674067821a019a2fdd3bf015648248ef93708b530814343447b891e19ba058c0b10e810bc61788eec87a349641a943c38cde04d21b9c6c906e50e6e79f83d086af0d5c2f585ed21d50d5e83685e920ed0bc683683d720e10bbe0038134851b445c1f68f3682bf0c3ca19893480cf057c18680670ffe0c3439b91e280cf0c3403392c704470b2c15e822280cf057c0338737019f0c34393834e80cf0b1c0888055020e0c340af87371456569c1a780cf10b205ac033828d18d20bcc42c8729093e082c517428d85520bcc1778c690e520bc41ab8679051a35248c4873c86af181423d87b085e31a743d58604851b1d1c9e085fb015a3562067c15302be1cdc186834f2b4e49641548a2b04a2015408385351c86214c347873d0d3616a40678e611136182411a906d20363f0c83a907109ca0002067d37f0736085401883c3100a033c1468f1f1e363b5c7928eb31dfe3c6406a85ed06ae070417840cf9da63bcc7788efb1d363ab47748ef506ae11542f4828f0382033a402c23520da406c83b906b20e2033422a85e91b2116a634e94a3207208d42d4468f82be1cdc1868e4306120d3c515805506761a3c937868325f2001c9bf839a852301540f986d9136a170c10a428d851a0a447854261a0823db4130905a8d1f49bc1e2415f82be1a3c00a8d3b0c56326a111c2230cf90e6ea2a839a8d1f057c347441f8652107a400c30d0cdd1dd6186955705764d4c0a982fa82bf00540af406780ce1dd41a547ff9a9e1fd616980490fe701dc05980df0676405a3d8cd5922fa35c23bac16b1a9a4c123b3c93d06c6082c1cd46f38e6a478c379473d932e27bc4cd4727859a0bac0b1470180ae016416946f39d76057416946e98da61b2456c466f8cde0fb41ef8f188dcf34242c58d1a8d873cc436192af1e3d1b9687890ed0c6e42621e8c3d121c51af61218b268d6f15c42b18ab882bf0c340af8c690a6a1adc35e8c7f0cc6161487a90f30db754ec23a859a8d7b1adc29a8c690cc643d463a848521dd1ade29a8c69193a344c2c290f3150a45a487783a588fe333a0afc30d22de1cd48ec830d1c8619ec0af850b061a1adc84983a48d6f19ec0af850b0e6a0c3435b926f074a1af433190f721e212142c28a828d7b3f8c1a943a5955a16141d2415f861a390c39a830d02be1af435b867b0e6a0c3440b926f078a24d436592b1059a)) (q (ReplayFast.packedGroup 6 0x7842b6822b191e1b7480a865518c918ee19280071825160e188863a8457001c6098bc50456160c3e88d8114cb4c5454549558a5625522c1c31122864a6c5308364845729941b2822b0b061f42115c00718260cd45e28311257e18c4149822a94cb0c44530c6f70a561c2a115cb07041e197c95a88b90455296e37782d9293646d252cc5c10dea47749e14a03aaea4a6a417c00919210d961b28c79105e184463b482f94b2001c1b28c79105e280c45c8b65043a0cd4834482f800e30241b28c7916020cac14c882f16ca35145df482f86ca31e430b8c7d287220ba52cc36518f20c44417c61918fd0d961b28c77105e31fc52c899b8dea4a42417c82f06cb266c52d8007181253a4580829914d20aec37e85c128720c141568d4f1c7a1c1c10582131c321c8425985dd06ca503a52dd4e916ca296c3778c7b0cc22c045df92311299296e0038c0914c22d9452d8b0114ca1bd463d929118fa501c92a94e494d3002463f4a6198f62984532c01518fd29860038c09060a50e463e82a10cc642dc156861f29d231da52dc01518fe1bd4a748c772522296630f8c7c94ab1b5c8d74a5185322cda527c5851dd521a64348caa9497019404084572489268619593a290370ecc75b47038af239bca318e7709521c0a273c6230a0d10ae36f8da683e319541bf8dd104022804aac8f9503e211e4330823f011650bc719844a874f1e0c11c8a7a870b126c37585690b0a14347d689a128da220c4428889101e206c40a85f309ce16c4022842b074e0e12522c6df2721290e19a80aa8d9314c4a1886c90e151c361e58e9888bb487490284e508ba1c3494c4a37807a01c406880cd204128c651882a105362bba518cb25053230ba206cfcd0819147605982b284f309e415643d39e4e0f4c79545178a3a145c61d42678532099a098c57902611476150851c945f41b422e90749273514c043898f11fa24e4170c2e11475005e0a286ff1f4200ac0138017005248ec6b64a1fa386015410588f511f1007e6ec801e9433319c5468a13161124f66188aa719562c9c49e82990d0e35f4a7d8d7494270a643434a03841e353a4f8c9f1115527ee1c694e693f3197ca8d48f58da61b342e188f4890f160424348f58dfe231447a803293e308944e2c6ff138927be5a38acd0d0e333a282c5ff04420ee4a2693610a0a22aa2dfc5bf16b927b62c08c8093d7001c4f589991d3927a636e8f0e93c3222c94d49dd8a66001a17dc2bb05f5275e2c2935e8ce7193c33949c5858654e24ddc6ab085126dea3b872e935f15ac66443d78dba193c1eb49a1946e3eb21ebc6f10cca16146d243a587ae0e9464e45b78a3616da153c56d054d26660a287e10eda088479c42fb90a60bea160c70f0581265e0bb8f4c932b4ac44f48e66890f1614554404f809e546a160c4a50582121a4c4c3b91d5d0a9e2b582a6855f006c15742d185760b424bccd771bd125d636b89c489871bb42614103810a040a415c56f10551d2e36f8da0879f0f3c3a542e58b820b924b6c6ed1e1100460df801092af00bc08a899e928b001c73392b102420b4247ac14911e9016e04e805a809f013c4a2494b894614944dd40e798b239bc4a5836301cd0eee12f80330dae0eec2844955828a059a224c573089125260f08c0484574154834822b2159251612b849680d71b542e185c500d524f6655808f164d24e614c9090926b02cca0e492b85f6054c6df41ff926207fc25941f983f20892493c931096524962928e50923b0cb470d48dd9b76315c6dd88dc9223330c68d84171a61099e19582672896539228fc6df0a3e391a484c111024200ca483cc2318aa105c623490597be14345f34901a42204ac098838f070e0abc01946b78ad615a4585463d8c3e349a2ebd1f10f061b7c3588cf50d6e18f2051c0a31f32175a15fd417023a0c3473382bf06a60d3c5ff8fb68baf01442eb48e1864a472204ad36b0129237614d8afa91b708745f548d38ca2193c60e48bb964e143459742df88de0b7a0a5c2a50cba001c1078f010296366c2f248b9844e4c2ca9b48b5970a14345c848b1965e023c65a48938416062243fcac103c2313a0c4c931031121ae14d868690d3143465a44f5880a102c23184f48e0706ec38181b490cf15b45654819903229f41948bb890c733d42b88aca897f4e7c25f4861958e15cc66448478dba219a418cb271956023c5534819865a0c94537434789060d1a402d2c92a3e155a381c0530e05200632a87188acf287465b43bd877a2bec1de85668fff326c633841719111fd62bb8e2e8fe70c943c187190fa61f349b6477598aa0c9460047018ae6023c98946bd8e021af23b3c33521a11cf66ac917d284d11ee1ca847b21a11c0e0dd80a30166473a380c32706562ee235ecaeb064a2bea35bccf50d7a2f7a34dd32b265d19e62f585e920f10dce2e383730c0118263878ee289eb0384249434d869a13d469946038dde1cb478288848acf0cb4529419ba21a066c7c5451f99ee120c65544fd8cc633da27ac64f0caa333a24bd5d104fd11ee23d849719d513b635b8ce30ace2a9a24bc37906fa330a23dc37b06fa32aa170c2e111f90f5e2428608878714c426887230e110ef6197832b14f90d36328864f19850b8e2c28d0c8557441479683d721f50aa62c28d1084fb24244f2850d13fd04661d8840a80cf) (q (ReplayFast.packedGroup 6 0x38c0c0d071009b16b480d404181b23db480d8bd11f56030c059809307be064c0cb8537145a3f92008c6750d6e41b420b8f6d0302010483580e320e210f480d80df20c60f540089077098e0012008d0692602038c838843d07aa14dc0088fe50aa241bc70b84d9150900460719071087a406c00880eb083101060c0901b01be418c20b8f6d01c641c435b906d0cea030c05a804d08020104219906f06c623a41cb8fe5099606fc7d581990b3e41da020c18101be418c20b8f6d01c641c435b906d08a20f5406181e3208201043b4879f0d2612220f1c1810cea384c0f18a84898f201c8a984c683c7100402684f109d60d9c36c85d90731060633a86b720da105c80d80e59eda3bb401b80e320e2164438280e50eca1e2c3cd87f10526038c83880c31c2216ac81b853707be10cc21f906f0aa23f940cb81bf03c656f40c043df818602cc5e880931f3e0f7a20bc0d901b6105a382c4d909e600047e143e987d23db235bc67509de1ada22ac45514c91ade5428675a0ea038c83885a72035167e21e8e5706c641aa2c8c3d50ce90fa606d80d929150f56071907107aa0fa483943df9f5603d483743d581c641c41ea83df20d6367c80d85078b4e41d21eac0e320e20f5483644e7a5b20704269c1571f85131e5e8841982ba3eaa20bd48920c503d60c981971fca03d497143238b4a41d218dc8a920d1038e0708eed01c608f483142e38dba193c3c04211855a082618890ac83731ccc7ce411b8372005408d41b983720824a7e82990e2e0b8c1008ebd10660d043e987c504210b8e0dc820929fa0a6426983231f520c643eb92be84230824a7e81b909a64b44191420984221ce43148208842308249f4870f0abe114c273420982362a3c39a82be83d70c3c72141b983721adc2af93e90e1e07ac39a92810a0e576417141b983721adc0f5c11b151e188c267850683731adc9f481eb0e720b8c283865f0372486c30b8b1e837306e441982e30a0e4ae42af900d0e720824455862b27cd08265478717243e15f418d41b985c6141c2af8a8f201a0aec37c92b90372061c1048417124d08261048211124d06e637c8419041206e41b884b28833131c95c84190f31131e00d8417813a27e2191c5690b3d0c6ea4894fc85c7187c39c41eb8d6e2a3c2af95d90da226e20bcc6f50e0905d6107908880d701ac5fe4131882e359a035c17518a628cc098820102f22b1c0f58b41040a34b40c1806b19e253d436f8d390646091a0f5c131040205d4629832503d634b436e82e306361f4c44192bf171a0a4c69c8b170cba3ebc4d7929b0fe634344e18ba4863707ac69682e30dba05d46298325135e1e0a0f5c179099e2b1a0bcc19310c207ac3e9831b168205e469c84c71fb234b218dc1eb0fa61ecc664817518a60c9414c8659011e09a41218d3682f307ac3e89143026208040bc857d13b63daa0f5c1751b02314a098c17518a60c940988ac703d62d0431882990fa61ecc3938cc883d704c4563817518a60c94519878d0cba07846c08a030fa61f4468687c522861f1c69081790afa163c2c88f6b0e5e229c35d831b047e546413f417982ea314c12c868502f205bc1928d810fa61f1c69092eb199233c436f95d51a6d05e66c087d122861f4c3e28f551b121ad435d81eb123a32bc397862f0b0e05e23e3c58102ee1b023c6c131158e05d462983251a722e343e984c71a5a21847ec44c782ea314c1928d39171a1f4c0968cf1104e422a098c4c702ea314c19281311a722e343e984cf1a5a27a46644131898e28cc09889730b9d04c669682e31a5a131c0ba8c53064a28cc69b85bb0f1a33c4095813106ea26bc423478d9a5a05d46298325073a3322263c17518a62d0431882990fa61ecc7d48d3685c7195466441dd9c7e56f20bac17517f9052e00384c7029505d60ba81dd0f8e0b8c0a58d3885c705d40ee8685103a1f1c563856d06521e345d282e3104f1944664481d8dbe04b467847c782ea133c0ee463393f60542191c56f19910776ad581dd021a33c469b8d2d0f1a2e9415b81750e6e197440e87c7110a1bbc31983290e5e1cb456386370c120c8c29e8d208c671e345d286ef0c6656c20eec10d19e234b469b817510d634e440e884303ba51ca40ec1750cba1cdc2dd86dd0f1a2e9415b881d0dde209c24e8d210c12332443081f090d71a14ad543538dde310a0bac10d02ea2b1c2b68b41065e33c436f83531a72194c3be874f19920a6c32984831d9e1a521a9c00719e21b7c0ba8ac7168228cc39b830d19920d4c10082052562106c69642e38dde3b3c8f5417596821e345d280071a6e2ff4490894d19e21f340ba888b05c626da15cc2b92a791e3698a92c70f1a083cad5878d060228aa3c6d2c70402555c1808cc9158e2d04adc808f1af221ac69c873706a71a1c149835287a706a4047925716810c4e1898cca85570cd41558a7507a519d693c80c4881b1034450445f8b0a4d647d64199833203ac03e806508be0a2c33a878d03b7076c0bf4a8188ce1d3253dc6d30daa041253cc07f1a7929d61f583db21f129b61328a5e94d3226c0418a5e94cb1a2c2444a558a6e164a3b3c00706690f0e0928a55078518ee1158015193908ae1158c8f0ece0d9494d888318ca27a431d8bc48ecf29948ce8a69151646a41158c8f1b9a0e54188876694cb2994534c0071826) (ReplayFast.packedGroup 6 0x46008803702a641ca01bc011006e074c0804037800200440a7804d0a1600f420584652036169401b907480233f0c8378011008641ca008c001007a0f240ae83f71dda41b406d80112afa3db43f3948b0cfa45fc020925881b7000401e83f720da115c0ae8eed009a41ac26c84e520ea406c06cd06d019a364418d835680873f0c000803d0a16010c26f906d07f205aa021cfc320de01348358001007a0f2406c83f920da55f43f187e722a645fc79d8fe501b6064c0d6901b1eda010c0638ea081b700f41e4800107f241b4abe87e722fe3cec7f2804d20d6406c06d84351a823db206dc03d0792385c29b8a2d039e0c8a06cc50b02d50136000803d07fa0ffc026816a808306b4020404d800a00f4000800320360ff483985a520ea119c0e980c0800341c4000804d20e5030e0e69068806f13ec2cd4001a0e2406c000800320da001483485a720ea11c43a64001a036054c7e181c102ba3bb402f907101aa00f429483c9024a046c70884510002139427190750186015c00180d91fca01f407187650f16066483180db1eda00dc0cb8845012610fc93d95a1049e0cac8aa4199800a23cc0c0d0770243226c83440db82ba036a071ceed24f203147b6948b01b72ffc33e40d99dda017c01e83c91306073c83780d924f203147b6948b0cfa06b492c40d98006114400288091496030423a907708aa29e4145843320b6418c7348f6c818705741d08409007b406c06d815d1dda030c835803d01c60f9c06c40e3818641ac0028d1d1eda10f4090907081b300f4003894914fd00f606d815d1dda038c061906b03260604838803d1a8e3db201ec0d90326001470981ad03623f940eb807d037e18ec0ae80d5000a3bb402f803d01a249ec3ab833d08fa1fb414b82b320c5060607180db000a384c0ae8eed019a06040cc81b1091e075e5068dac8333030c83580db02ba3bb401e8193000a3db409080930eca49e40628a6b21450606061906b01b60574776803d032606b47b6812101261d940bfd27925dd0486002843525f224fc83740e381b6030c83581250a6a057480d8eed0242036c0ae80c320d6001406c80e32145048601e80cd09b200140388757240a04848388a6b298a41b45178bf282430f7c28340dba0e605fc061906b01b63bb41f28121026a04940bf9073138631a2090c125018605fc06d906b20e63bb41f2811b1c220484088800724a2499c0eb9069048e05c431d8931251905fe061906b000a04cc0c0817f20e21dfc2c985371dda03443ab87dd1b9641bc23694cb0b3506060999073000a44bc3999169030104ce8398101a0ea169480d40e394d641c2061c00500ae038c8368101026641cc0cc907509b6030a0ccc133020241cc0c0817faa02074c5dd413382ba3bb409281012036054c7e1853501c641b41ca813320e20bc400084e520ea05fc115868b20ee11d433f417f8cb64dfc39984751f3a54fa099c005298a41d427283dd06c90406071906d024a001426c810102ba3bb4aa1839506c641bc295815320363f0c0009071091e054468e8f6d07ba0042080d073000a406c2d290750b5a03d6a62907081870d941ed80c281c7015c092887c81bf136426e83bf08e241d206dc0050efd03661f0815d1dd9030e03b8eec80833cec7f2401197ca0312002c0050ce9002e2d39070800b00441ea80e30016406c07e804120d603647768a370eae05f40028fe50186036c1f44005808241ac1ea80e301b23bb451b87570fba00140089071016604040c58dc303c5036e020906b07aa038c06c8eed146e1d5c3ee80052036004483880b3032e03d47f2906f0202062c29b8dca81b3001480d8011016603647b681fb008241ac071907101b23db400280110016406c07e8aa30ec205f483482eb1fde40dc7e181331fc9030e81b90690a6e0bac0bf80f11f8500160c9804120d6038c83880051dda351c1f440058326010483583d501c641c406f80d920c63db421e8aa30ed21e7c002907714da41a2020c0110016406c07e80e320e2030c06d8eed01be03648318f6d00f606648398d9f20da0194228822d058e05747d581b3007e010404887610fda41a41458a5f20ed0b1e80d80db1dda03647b6819920e608b42008d9f00221b5436583d50c0e2a2491c8356845b0044059819303f7065c6bd8fe481fb070483482eb1f85036e03780fd01b605aa07ac19d01e903967d88fe481b7406c07e8fc3038201bc02f801101c641c40618d9f20da114407280db20c608b493c8fe720b607ec163808100fa41bc7f2810112350b1e037901b1b3e41b407280db20c6017c07e8fc30382038c8388451045a49e4005906911e60f1c83b422d80de00441ea80c300e208b401c82c681fb004400580b301fa0aec0a641e38a6e1062020c25904ba105a005c0e320e21364005906b00823bb40688757240a232483684ef03c510666e5906e8083038c8388041203641b427785ad20e50106005906b01b23db402180e320e210f426c88c90fc6383c8a98040882f4a5c82d400b81c641c4005845120da367c0f1400b89b2038c8389069033241cc27784f31f86002c77683df2035002e836801107aa038c06180b50166037c831901b0382002c145828720ee416c0fd8255066e280433f42c7858e3eaa1efc4ef0e0a41b21cbc5ad20e103d607a8faa802300440f1d0730333))))) (q (q (q (ReplayFast.packedGroup 6 0x360069068801f570c96c400d808e00040b680011f56011c839800d20d612e483a804120de0014007907704ca226c7b68085086a2b0c0758fe4801f00047d5800d20d6011483a81d5000a030c2338e0720b6011c020906f051e003c44a808501063f940d9886f1eda223421a884c801f418c82d828f008241bc31b866100023eac839906b09720f8c346800f20da0fe431d896b09ae31ba007c7b50bd20b72006c0c30022011c83983ef019a00047d5803920ea075400280c308ce381c46b875922a600347b6819d0122003c130400d8eb247cc3ab87a700023eac01c81d5000a119c703905b008241bc04194cf1eee226c12c819320ee20e400681088187011c1cb907281272ad40b34047a0ea011c06180cb01aa024c06882f081ab41d40618005298903469158f6c819741d40618005298a00047d5907501aa3bb401c80cd00e249e4065804720da024c7b6805301a23f0c0e0817d01b1034683a80cb01263db40298083018603441b2804720da0104837845706b600047d580d51dda00e406680710eae48141d586f124f201942858081000a384470981d301b206fc07e8fe520d203ec6e0889b05e641dc1b385ef0066079439d80ed01de217c25040d981060104837845700ca020400281990182418c23a907714f239a482d40d58196030c00281e6812700047d5819d0125032e00280cb08ce030c24840cb808241bc023906d08ae0d6c06180d120d6032c403875901b20eac032808120e228dc06a87a51dda139c34285e70cce289c83b40d981a2030c3f180cb808241bc00280f51c1e032a068c04720da0104837800101b23eaa061c04720da010483780011f560f2406880c301b31364279957d03623f0a068c3c9008241bc023906d06b6115c0008fab000a0ff420090711dda035401c807100061d5c90283ab02420d5a061c04120de011c836845720d6030c20180d91dd9030e02380c2819729546e540c3a0d601048379071085a03541e4906d01863f940e780cb0e1a202440392411c1e21c46e583570a6e507a065c003000a1a2c34890768187000c020906f20e210b406a80011f56001406184550301030e0ca80eb008a538a023c04120de00146cf906b06b2011c83880d5085a030c1e483fb1dda0344945875f0f3e187c3d240c389de11c41df801d0002001403b8e2502c5011e238810e8083032c0238f6d203600047d5819d0126030c02040cba036011c7b680011f56067406580928267018402f8fc301c7055c7764047a036038c838804708da141a023c0e320e2406c023906b008200047d5816b0266136427784f320da3f0c22883cb17e606c68c087ae826704cc7768d4102d600044c181b50aee16540bec1d520d104ce0719071026605ac80d80011f56260c3bc8fe482d7406c071850720e104ce023906b07920f2c3a3906c81c7406c020800501860fdc53540cb83620102026d29909ca1e143f58bf2808f00047d5816b1eda011c049819d2035011e0718041800201347b6810b008e08ac020906b07ea032a020c1fb032608ac1b4846b02663f940209075038e00047d580eb20e621d43bb817d03b508ae0268f6d0216011c00280a1008241d4839906d00023eac0998fe501d601347b68193007a05ac8354041a03641cc2d6804120e107ee0268f6d1a82042a099cdc50265078e01791ce809b406c0eb907500023eac0ce809320e6010602081d30099075e2d29072836311ac002810f87ee1242072c0011f56072c072901a821700040b6403f97ca01c2007c0930022024c0008fab007e031442287570eb248148f9810f20c601640008fab0f8641dc0d88f2920da23bc1aa800f02161eb20d8d0770bb24f4483781b120da0fc41b08465216a165a0d8c35b11dd043e12c825d04a2416a049c0011f56024c0748fc301d63f94045810f1afd032e1b190472315024e83880011f56406c049906f011241c42d3907508da00143a690688127032c01f843323de024a0b5c0051b3602241b181271f3104067e1816b0ef6036c0008fab01d206740c4906b10ea41cc2018100831313647e18001257a059c83695792abd04060028a6b020105ae06d80011f5600143b28bd1086a41ac1ff8f4302035314ab040db80023eac074819d007e21dc3d740c381b60014061893e81c7118c00283fd0921036e83680db1dda03340008fab00723f94285846308f21044002849107920ff40388fb120d61d5c7159205243a013479d8bf31f86074c51740db88c600142018490809b001449f40418002142c0b3403d9f22504443a403789b6139426990728023474c7764001823a001468e80010022118c044804d20d600f4092811b020e38447b680371dda05741fc814f20e641b47e184df2036010482085d501b64fb442c801519863424560844120a2419428081e1032e06843c3869d112a44b4627879506ae0f4a06dc463000a124a020c0050002004423180410925010e61b86111869010600080371dda0574839901b0086418c35080410645010e01b8eed029e3f0c80d81c11eda031c01e800107f241b40ae907300f60134835832300821a6483b828b079d010601b8eed000200f402480111c26022421393670a9600c401792cf031222ca01bc03d07923db40628757240a01bc000801108c60014a4584930022013483580010d3a41dc3da936320d9) (ReplayFast.packedGroup 6 0x3249f68391071214a408f9453126224249c3400f8cb6003c0438083016e0cec14195cd1271003ea7a93ed072224c436386d3027e3e82006c00d00160a24aa3400d801a1674002400d8016003433d800e801b003400582ad27aa1a0447b858c801f003c11e82391dcd003e78a823b20a5003600592b9249a422432f83910b820894006800f099e125a007c2710191003632f81ee8017000c005800d001e0e441c4815b133d003e005800d02b627ca006c00b001a3fa42f0400d8b3a005400785ff00d6000400683f50cf600fa007c00b00e614a400783ff07ea005c2828eb70595005e0058073001e07dc4f88226801f17849fa85c511ea089a006c00b27da53d41fa839108021b5493a8003141224c2005c36f0bfe002c3f4800f001a012c449400b801e00340258893001e196c1b785ff009616740428089016e02e4294803d07ea0fe494686a30da61b34363872306e206440c6800b0d7e005a01ec5290cb600f435191d3251a1b4c93a91bb086100f629480b9016e0224042871b0e46064428093470861003e1b7859d007a003c1c4800d0ea1003e2ce800f06de00f610789c313520cd400a8938801f14a4006804b1262003c1fc875109ea5472007c00d0a5210141d88750801b16741b785ff001a00f4022804708020fd41ff813f00ea4c34abf86cb008219ec842867b002a0dbc10782ad1f32003a020c13f005e009c016846d246e23a40204047802a01aa020c9091fe5003e767800f00820ebc21982331ee901160258037861a00da020d08d0bda447a01fc5eb0d5100f60178027005a012c651800d08020fd41c683ff095e0dbc2ff859d079204fc03a91bb261a55fc36586e10afa04fc2ed84af004e0dbc10084d927ba00f41648105041e073c7cc87e5125e0cd47e7803f1ede41ec83c85370f5641f201fc015077a4f34035821d127a10ac5bd400d801a00f60258037805e009c01688de80232424166400f8c2e333a006c529027e12bc00885030afa003c1fc83b5005e00b41b785ff009608042ce80370cb64a34a9f86d50e461cdc35f82c9002a046c2a3800d00d6063437584772a624f341de893d00731b7c9304037841e0dbc2ff867b095e009c016859d0592048c00a806b1d9e0c3415688dd219a43047d984b90c2e33da008c00f07f20dbc2ff859d0d8e254494685dd0e4a197c164953103760c34100801504f201ac46e851f0c2e27ba007c36f0bfe16740ad813f2afe49d4365928d0a8e19ec18682ad002a01ac46e8ecf075d002e1d884f9086204fc01981f30015003605b81cf14f600ca005c5c50bbd001600a8ece8003406c006800b001a070c020906f00023eac008906b008a001401b800f0792100c1fb8eed20da033403892791495003e002801120d60104837800d08b2070c040800f1eda00f401c8eed00be05fc922403d819a17da007c037000a0044835804120de003422c81c3010200047d580c7086a04cc0074039806e0104837922b1eda055c080403783ae0032002c00d000a00f426c80391dda00fc01b95ad20d900de01b800c807f0fe4201906d09b641ca01cc0a900023eac008906b008a0104837800d08b200e402683c900e21d5c01f804720d900fe1e480011f5600141fb846520e622040018fc3007e0302026c01120d60f9c008806f007a1364000906b001a0014026906d08ca2a5c01580c1007e058a026c0011f56011405480710eae010483784590742011e6c8845d0bce3f0c02690631b1a0d5a01fc04120de072c06b80e4807b02a40008fab002241ac022804120de011c7e1803d1dda0244085809320da428c01f409389ee0f9c1b2409180023eac008906b008a0104837800d08b20f240388757240a2fcc83683f703ad00f6006803d0806075a01ec0471f860134831801120d600342be804100023eac01e80eb1fca02140e5883b1efa35fc8368f0d06ca0f34049403d808e3f0c0269063007a416c14788bf20ed00f60238fc3009a418c008906b001a00047d5808720d2074441d906d012200f4049c15720e502460008fab032606748f38f6c809b0014143828b20d2416c83b808717c1011e008906b00023eac00687af00723bb406d8f6d245600047d580e9008241bc22c83c907f201348364039a2fe1d74054801125de41aa008c0010022474c0b140118022474c77683ef07ba41cc83684f725790046008907301223f9404280470396038c020906f001a11640008fab000a017c01c80cd00e21d5c90287dd11da0304234846520ee41b41ad957d2b2e15fc3388420808f00340008fab1f86024c7768039019a01c43ab921d08ba011a049c01120e60ff4020906f02023db47bb818906ca14942958dd702a2123a048c01120e60034020906f00023eac075853d1f623e24776878b246a055c7e19299008f1ebc83684d9257900462d2800d808241bc0008fab20ea011c839800d08ae113c836907100220244776803911ae1d5c90e809320d60fc455a83611f86037c3d74093a0ea011c020906f001a115c836801120e600047d580911dda00e446b87590f12113400284b906b20e0c21a84131eda3ec40418fe5039e0302048d075008e0104837800d08ae41b42279071002241cc0008fab07f2024c83584b90122074c27d8ac9152e45b4017923d18e600240a640918002059a008d07300020f2404983e320d5)) (q (ReplayFast.packedGroup 6 0xe1c2518eef0ba505f65d083531a35051e502810d066902b62908a0509461c7436286cd0da21c3c38f900514e64c445108387277e02ac93791df23522db40a38d1d092e0a1498e81f50159051e38793bf0156051c0f6833b015b02b41fa8ae482831cdc78341098ede475c03b40f9895e0b0c4e2876f11c903be28690f281bb1ffc5e383331911034671d915a818b18ec14d941a81630c9c077406583d653aa02fc3290ada161437680d10ca2498419480d10ca2120c0a0866b0cd2136437685850ada0424342805f0b26374c29b80c503be07640328d611cc5019623684711cfe39cc040806506b602c2062c0d109061bb42c2856d2a9216ca02fc32901a2194424181410cd619a433285850d0a3a2c6f9848f0792077c0ec805f08ca118c73c8e8506b6020407c405f891e0f242498e9101c203747258d5d1b16017c06292791bb90506342856d0b0a1bb426c8fad1b4a221c444874f102a1a542d981411d2a3a2c234849301c208f46ae41418326374c5428e8f08ea166c0e78dd5032a065c6ce8d1d1b09042634286631b4a04246e986db1d1d042674a8dd91d1503460a0810901a105060a083290ada16140be818d02fe06048da888302d60c4c65e418186262ddc29991be82ff1614376872f065215b4441888b02d61f6c6c08c1c82fb0ca42b6817f021205f20bfc19302fe07ac0a0417d983a301446986dd090a144c42a40d1828215b40c9817d03023014242851301a230820c0c1eb02fd05f60a0818d12f205f4652940b2636307a0bec141032225e494d888b0fb6502c6c08c1682830ca40a0818103120634035819102fa32aa0c8c3290ada1614376850d032220b444185af0e561a2401c4191901e422c93f86451da9062619481410ada1a1463383a50311060619481410ada16143428cc3069a1b741eb816b0d4e107c035882d16f632ec01c8cab0582319c1d2818082fb0ca42b681932aa605f40bb87a10cc60504666417d82fa002465d418d865215b41e48665266e0f5c44188890f8a203c4108815259605040c681911976330caa98caa83230f24332856d06520f5c99b88830f8a203c4448815031a2084965888b0fb61614a058191182e07842d98693068906464bc88af196d0636194856d0b0a143424d8385097a2c442d8417f8dda05fc0c68c610cca32bc0038c04831b05fc2b684850313144c4b6417f952a185453f417d8b0a0a9c5b98bcb152246d41948883111205ac40a817d031205040bf8cba83131a1462e8a110303144c2d7417f89b2164c4bc85332816328419a8ea482fb2a4c65b8b7503d22f320b5c6dd10d902a6103828480df19340544045860a01ba020c65b275a010402241678aca0bb20adc30b12a9009e0138956814b15e448040a381460292091c57302450486195812082b3158c6a841578b921742014c029055d05360e68e2e82931bec1dd41478e1e17ea0a0c515098504ce1928bfa8247196410f41218ca6378208fc2131125046629590d882171ccc783831109c1035e1888510808b196c9d680d707160112084c1e11405036e5e080db1922002409a40db81b6266c0848b691916463c3a9888b1cca19b46464109a872036e0848119105e04645e0810b1406036c1b2411997820c9431d8b69026a1bbc15b82b10232064c08f811b1d8e1d1438c95bd23d649843df87cd05460a5c33482db109e4a3a08fc52306ca18ec1508a4e82332da41588a87064a3b4448e81e113da2fec763410f8c2e18ea085c1e109d104260038c0c82030cd410440fd8d5e496a07dc65b0c6503d61c4921a81df194c3c340eda9ca0cac98787d2810b22e404240eb8cbe03a610784cf009f4ae4027874081cb1b7c8ad40e38e6a277447840df8622529a06dc30514c1036618883c281af296495a40d591622aba068c66308bd03362dd884681970a84ade40c983ea477413f40c79e5a08d483f40c3a932177a05cc61b00d502de7a8809115962ae48808a9a8153090c13340938d8e4a1a048c3ef07b102261dc86fb0a12019c36786d304bd021e007820b001622ac08c875080731bb42c28038810b0874000407582e224e2039c6f9280901c6399912e80df353c106820723860aec37c9439022201c4037853319961c24a8c82fb0e7a1c840a781410c1e227c20395011b0e1a6c87b902f0b4a43d2037c6f90e160aec37c91c302a60be46a782fb0a5601c40b8806e80e31c6c3b7815d238101be6a78207041a470c088898528720aec37c87b10df21c2c300815305f20136a9d8336809722e40004045a4364ad421b805910f901061f98436807f046c8ad403d8c9a090c15b8d52802f005c2ff800f00161dbc0018a1e802f000c00b85c1001e07b40ac800b0ede23e200bc853001f002c00694f527de003c0fc867c801f0034a7a85c527de002c00782250191003e2ce8015001a4fbc03594f50d9a1b4c00582e7001e02e451d86830cda1632007c00d27de53d436986cd05ce003c00593ed07221b1c36a89310292210417f8349066e0754118400f801a53d42e286c70daa1b4c9f683910cb64fbc00582270192005c7808737054a098c0078931017e122c1da87e514121422007c01700160034a7a85c527de089c06486d5054a098c12a87371e024fb432d83910d8e00542ce800f2a7e03044209035028e07fa00bc00b001a53d42e293ef044e) (q (ReplayFast.packedGroup 6 0x1f243ef8e6b0c8622dca74832082ab01e4089807d00fe22746c488a2829b143442b4121810201fc1968db70f261e5c3ef817e822b1f4c5c640bf80f22334089898d1b6e1e3c93989590226263403e807f1b1101e603c80bf262a24a205fc11300f2263403f80bf11f60a643aa8958817f01e4089898d017e28542bb86ef00fa01ec03f8959064a2384a6085850b4e27f42678f131446278c3a589c680f3044c03c40bf80fa02042a2891f2a7901e605f8305017e01e403e808100f63e140aa9000817f01e405f807d010201ec5218335022a048446a832b20123e3472f81af029a254c14e825b21710536040807f0e66230c4a38b3b126e253c2dd856b1c99048605f8079022a0cd4521807d010201ec03f8d890f9a402484f8f8d1cbe222c0d790310242440c397854f0dc2567a090c07d00fe36243e6888b0f96202c040857d0242151494d89171e1a244a090c57d00fa01fc6c487cd11161f2c40587c9063202040908545253623ac78688e682430adc192807b00fe04842d0871923ca19146d68a34822b01f404088d9125a240c193928f0f961f34405888b0a8a46d494d89710afa3c344b74079817e01f40a6857d00f2045446c892d12060c9c94792bb2369045603c8335030205346e2857d017e01f4040807b00fe04540b28d8929821f243e586b90dde3d6418c880b0a9209d409089172b0e248a08ac07d00fe05ec46a4079830205346e286f906be01e403e807b281e045418282bb1d7a3d5c355875104e506060a68dc500fa01fc0c083351fed060603e807f06163fd20bfc6410d621c620aac1ad281d05360a6817f035a0554a078311066a01fc84a417f82aa01ec03f8f7b030a0cd20aac0bf0f45053605f87a300fa01fc7fd807d00fe3dfc05f885d1ff2169c7eb40bf817e053403d808108764b247c6414d830202fc7bf807b00fe35cc0aa817f066a053437c89ba82ff02fc0bf418182aa062419b8181017e01f403d8f58831305549a1418580f601fc1858f7882ff01ec03f8f7a82ab15dc05f807d00f60554a928f5882ab02fc040807b030a055419b8f8c82ab1c3c2bb95d9031102fe05f865d2b0e05541af87331e0e046c0ca880d02fe26cc4b88943139e0c9436f87810c96282a0bfc73300fa02042a28581101622240bf8969236a127421c890282ff01f404085451016222441487cd0b0201fc6c491b5126e24ec47f8f5d0df246f449940bf832e05542bb818d017e261c04d807900fa01fc4a98d890f9a222c94d89f7088a163c3f780c0817f15dc03e808102fe062c808900b066e201405f9480831701f4040807f0906062a0c6c7fd126a540a0bfc07d00fe258c4968dbd0ff249cc98a8dab120505560bf8733032206640c68155130e254c0d6807d00fe36243e487cd0f9e222c94d818d1b7a27dc786857d236a056c491419982fe1ccc0cbc07d010201ec03f81950ff206646fc8963126e065c4d9419980fa020403f898712a6283c0cbcfc51b11065603e807f24e606544b88d891285065640f807d010215120c8c17f0e6606249358429017e078a0c4c18d26c6371403e807f0aa606440aa8189130e254c99a8d8913ee1f344f04191831a11fc2b5807d010201ec03f8155130e28d44a9864b1b12111c3fb87ca82ab01f4040807b00fe37e43fc927302aa253c6c48980831b01f4040807f12c627040c5c9bd1c1a21243e68d89126d06264c889a702aa18ea0bfc1ad035e05fc13d949e83034d0c3b5417f86be53c412b835f010201fc71882410be238da0bdc8d10dde53020b2c92d280223fa0a1c329063d044e0a1808100fa044c0718a15021a278c6d4880b1112208c4088079061a46d4494955713d6041c2f989fc8287044c07185811429044e07189c70ad6044c46685770e1e020403f8a3902aa28fc2298e0114461974913814311f50556040807b00fe37e47198e0c82870c9c4ac4113822623ec0a1800700fa020403d89c702ca28fc6fc87f924e60554511855b060225644948329251d0556040807b1bf21f3c2b686dd02a9059608988fb028615b4040807b161a052c4f18a23081e0dfc22487cf02ab1df419489588287271c3258a388227044c32c89c682270cbc2b6807d00f601fc08689e30dbe1c643cb87b9035228f413540c785f6054c8e140b7825614bc381409185764b1c1809353238d014e092805281072a6c0f08c2280a714940568a050946394404180530a02031c0b24053815a3944ac691a91cde128c50280530106050c0c58091018e05ec09a9357016a055415594a3002a02da063d35708ca40ca048c0ad1ca2128c50280530106050c43d8ea902fe055404883610732044c453873e812321ec41e8335026a089c04880c682ff394405684a30106050c0bdca050676436481485a521b5050e05f814302cb14043798502810739bc72880ad230e020c0e98a28810702b4737918709461344728817b0e4a21ecac68053235228140c5859926ae11c400a81352a361ea405b4053824a46a46a08083015a281429289252b1a21ec7bb805300660d848c48134828f02b400341138a4a128c00e8a2112961c9498b40ad89464fec78980ad070e128c7778725099a182c46540ad815a051c0018387071a128c7778521022607cc019813f225a29342e58966822746a4290817f027e044ca99854d261a0fd40b2417f8006) (ReplayFast.packedGroup 6 0x15e399809302e90156611883f187a014623f896c8037091412b801b014202a201fc4770b9d00260048d03007e0054035831100d1002600486551961002630f8d0b00122e2c02a91b500a230dc01f861f1a16197436e8623083a24740359587155501565c5803f0c3e342c32e8051186e1b7444587db0c46377c0358aab2b0e2f8c67d832506a50026004943900d500fe595803f1a06195c36e8051186e0cac14c915b0ad632c201fcb2b007e01ac37186291a16196c02a87d5255a18b48cf83650a362b9c66a405580a230dc3188be2807f2cac02a8aab00a230dc1958299262a2e2c01f865b24c6561c20e403f9656014468582ad0622194c0288c3705320154555832b1c761b2401f405580a230dc0f092c50fa6036466a86df1d8a32c2028c0e3008d01360268c07006618ac617404d806630bc02686631859013602a8c3100a2167461280570e4200cc6178fad110e1d3c0268c2b256a305c32884830d2a083c518405780aa30c42998033185e05e430b8c2a80ab00cc3148c2e80a300cc6178c2900a2187461840518a6601342408c2a809b00cc30b8c2e8067013461880330c3230aa026c033185650e40a38b568067266c00a8c3080571d0c12485e4803f0c1c4f5401380e2004a00ecd4f0b8200ac8b082510bba1c847ce87250e3a4a3400480030dfa0134110801f07664d8c2fe803300aa015c174801d0ea100ce1d98051270a00cc081894080af1c841a7401f8b824a3400f92f080ab237413c90af211e42c485b8f81086a18dc666404d8b8200ac2ee871d1a9e000c37e8f6924920ecc3a8402b80560e240018391118a1bf42e081571a9e277c3b785db003a317a015c6fd1a9e277c3b7838900060e444628e190b820fcc3a880ff02d1007607b82cc80230aec18182cb002201cc1009315003a001c5028009182a31cc36f8a19003a4c540048a8d140a31cc0038c15065a080410780db19360e746334011809a50e41818007003a00ac02c836f0ede07b402b931505760b3409b80550222054c17c8171002205ec4ae897500120374546404d8056013402cc303057624aa026c30306de1dbc02b81ed00560aec00382cd026e0154088815305f205c4484895d12320dac1b980070099015e0158303018d00ae18182bb059a1be437f81250a690076181802b003a015c1cd86c31a9e36fc0a9812500aa001c02c817114c62a0419b84952872529429a8f3903da262a02cc2f5139a214a02bc02b003a03848e1815d033500ae4ed8057060600ac15d805913a21dbc6df8125179e1be437e849e80af00ac18182bb04de0c0c15d876f00fa04e402b836680fb0aec37e8367027100ae01586fd00af1be400480b880571d8c18182bb000e298c03e81630ede049402b8d56803b001c00e836125ee02ac01580bf06061d8c0b8890902c502fe015801d01560d8497b82bb0606051409e876f0f620164167402b803a00ac1b092f70576001c1818145121e51d43e089d481570d8497b82bb000e01f41d48a63037900ae1b0802b06c24bdc00387c10ec500ae1e083bf0442270a00ec0bf06da007415d802b00620da407c80ab137e00bc1b58627078a02d403e911b060619ba07cc0bf06da0dac00e802f005600c415d8007060604244df86270f820f1205fc303031a03e497b8d55152e03843b780bf057617e43ce884b177503e697b8d55152e03843b780bf000e05c407c82bb271a13e40c889b5059506460038f8681c3038403e418da5ee19bc03e80b507820efc0c680bf0446269205fc2bb1ca602fc17b418d816a475c14840118daa171c008418b80d20ab20c4c0b325461fd4a834185841a39b20c0d3571ac105fe56081e917ed05ee0f680550965036606c812512f900de00c803682db2944622416583fa12ea046c08d188d056e14d82a115e5055637a91bc828f0874089c311009503b618781eb009502fe27c88e4808b0c245eb80450b3a3342022cc27008a2c7414c8a4e816314ec62d8635114a23f44678a1713920b8441240818dbe2cd203fc14700a501f63d4877080f7193471c40798c8e1e0a038c01501da044c05889030102236403e80710f1e49cca4b892c80e3044c07680bf062202c4481807901022364197807d00f601fc2b681a70352041c19a892d2b6207a43e6897111164a6c8da896f0afa16942d386f7095614ac27f910500e21dcc0b640b180f2044c04080ed11b20cbc05f807d00f60c2c2b680b10352041c0ad896f125a017c0aa40b181da044c05f858312d21b7c3ca80790ada0c2c04088d9125a02c40aac8bd130d03b603c808100fa01fc0768db70f1e49cc6c488d481db01e4196807d00f601fc14c815501da09a438981a70f2a1f64962415583c201e2076c3190fae4b1203cc11300f2228c040889100f601fc14c81550e2603b20aac0790226228c040889102aa22b436f82990656456c32688c082ab055429880be82ab02fc03c8155118e1ccc08988a30102224414c832b0eb6470419088971a8a22720aac0790226228c0408891053201ec03f865301d9050e36e880082431b7496a4081822601f403f81550102253c4c08d890f961e546db408182aa044c03e807f010204840a1892c824315b403e807f1b120484325893681030554040807f0f921f2c3ef87951cd6190c190811329d236dc4bb415580f2020403f88c102aa)))) (q (q (ReplayFast.packedGroup 6 0x2ce45f783270dbe1ac4671803d01422e62046cb39142e002c5f780fb19c6349449093151731011698a800b808a0234a05808d01b202ac06180c501a2023402280a90016031c36e80b915e650a40aa800d0d0e306a05cc11b017e2c740f08e8301722ca4a1b8b36818f033c5c940a98186002c05580d7018e2cc461f861319ba0a6436f80a922b5031e06380d7018a036c2b8861119bd036e06180bf0c222cca06bc0d9011903460468a0700890316046800b156229dc0628a572872187c55b40c58186292414c800b1562195c36e804501565004308915b0afa2acc24384150235030e04680450016030c5588cb7018a2e4c06781471a29033e0f58c3f1bbe3c0c76887d119f215f48a1852727023b82062c309287230fc68c82a1018a50f42858346818b50e468c86171a29030e06180c50c3e184468f40c78c223102062c08d018a0c3c51540c5811a011406280d90af5031632e94391b5a290c21393bf23164cb2061c08d008a07ac37a80c32872371c32e857b1b5a290c960926a8187023415381eb0156030c5488c1b1972078405c40c38156050c3ed808d0186187c6ef8ab6818707ac30f8c44811b002c00a80ab1a361b740468c47276e32ec32a877d0f6e030c0868ce30c7a07c469240c3802a32ec0058d1b0dba2ae459c820512ca2fbc1218d24811b00540058d1b1572349432486dd123901160328015008a002c3128d1a808b0194022851901b20194005862519b9011618880d9000e0044032800b008a33740268a9f011a1b740dc867319c102365be814719bd013e3128064808b019431280d9000e002c0558ab1187e184c0f08007187e00445c986df202a56143e987d10f8a450c9a28be9018656c2006c15b02d9002e005865f041e013a005c0150156002c0628045142e2ce455c8d270162194c14d84ed19c61b7c3a28617102201ac2378cbb0d0e080400693f506ea0e2425f88e32831011606289790016031ca058045140e0232022c0c5008a185c2628c40808b056c0628979018e02ac0678b0f1522194c02240cf82b603144bc80ab0ca2033c0728a9e819f1944022c9790b3a03940228cd11e062df2063d2fb194215cc54f40c5801603140078a98818b001c0088065001618ac046c2ad166e31145288d2313420cd471f400f8c560192005c015015600ac59c8ab9276e002c00880071732311c377940129ca3c0c2c487d30faa1f6c3df87b30f222ce414c8cbb1436023c76280810e5206ac35a8203019e0b6a005c01500564edc55c8b39015602c467186df1436002c39b8c4705320232005c01500562ae40588ce30dbe2ce465d8ec50fa6023c2bd93b70cb605345f78d010c62003c0058c47270a0eb470040c38c5e345a055c99301860ca45d880ab17de0c2407681eb11b62d32055c0c3065202ac3118be88187264c0558a771562030c3118ab881870c2407681eb14ae087455940ab932602ac00a820f01860ca453b815f1571030e5d8815f17dd02ae0558a4906522b8a055c327065e299a054c567143a195c58740a181620042049c47f06f21c542b480930982204c40787cf105a112c0d085b4812711fc38a819f034652b472d844a80fb308c03e8a7d0162313c36e809315f608144b2824318a9024e0588c4f00fa206432a93af0dba02b461e86a7140a2d7a03ec98f027602da039c47b00c901c61028a1280cb0044003806501b602840388093037201f2032c065015229c45aa895f014201c4039802b0b82030c31d8bad00be07a41b28c0b0e1e12ac57b8ec081530194055804d00ca2d5437780a1175a0adc06294e901b6304403980710b7602a4605958700f902a636f8581015103165d68aed1242304205cd2770fb60482032c0a100e20c440dc863b0542019419e8eb1014201c418881b9064a0cf4999851d06721a7c86b40658172028403880d90622046c0dc863b054203448ad80651d8d02e662580a129d201c437a80db0c9e4a4431d40a18156046c0508b6b000e303c05c80db0dba1bbc06380c5064a2f0a063c0a10caa3182062c0a100e601c48ad8c43123a0a846418a892b0e18ea05fc6dd0cae268205cc007014202e41b2858500e22dac607929b1da2220c544880f01ae0c44a00811b18da2c0c286899d24fd02e603880b901b202840388735181e00ac31d811b18da1b7c1508c610ca256f45e140b984a601c2054c49d22810286038861101b600ac0874093862201c2039c0730cbe036c038871d0e4a576403ec61f0c7501ce03e871d0126001c06d86dd07461914054877d01421edc055807301720a6457e8b050472374205ccaed180a30441028dd08157036403840a980e2129c085811a8143024c06d86dd000e0e8c322915b0e322bb46088749175901f6003807c8127001c392871d00e24f1403ec2ad018a0044003810100e101ce57f8299009901c600a8007182a01c41928bc680e301c431d8007182a00445b782a1271e326a038c0711612001c0088c1516de53943e987c5178e253464d407198ce19744d68007182a01c4546832d1bbe1f4c4f4804101b501c600884cf0269016611f85be80af16dc4344041a572083c3a085df0b862422015c0e32872016402b958b0cb61ccc129804123f60ce4015822906222582034c40d0012017633c805c80b31ccc32d86a523b2094c0208311273253e2020c0410eb5) (q (ReplayFast.packedGroup 6 0x30c7ef80b9021a218c67a830d168a30041938a3b13d600e4688406b802a030c00f861100d5030e00a8037061a001c51d80c300d600c430b8ba91a76047c96340c3802a043467a830d000e2d146008327003a33349e68ba90dde10ac4a282c5055102e600a800714764c541869417010a2ea4136881b0061017e00a8acb0652219c00f81210f2e1b7402f8d11017233d40568521168a3334073808f02e6002c1ba8177276204a205cc01510ce2b2c194801f05c6207c0b5888300be34444cb800b095621ac294801507724e248dd857d236a2ea2055d21f001502a6252800a805f00bc08f88b2813715f40e4800a81130c0400e4085857e505c76c871b0e461b5c36589ab10f101a60b795e10015011619f800a80773a340a040238aaa002a00fcbf70046313c5128007003e002c022830d0a5227ac5d082b700620ee433b817f012e505c097803a808b008c62780451742555c180801f0dce002c5fb93151582063c0bb8593200d011600f86e71a12002c0118c4f17ee0434675856308b62b0415f811d0e4606d40b7943a803f008c627801f1a120c345fb808915820ca40118c4f2536017c4418d33021a28ac6758fdf2115007e0118c4f144a011400f8ba0808b008c6278045061a00c2022cbf7056e008c6278007095614a49c48cad0fc100c616a808500d5008e0188ac1067a008c68493150dda4a6c5d088830f8a2fdc19280452b6100c619e8031167a01a45fb4031813619dc19e8ed117420c0c008819310fe28946df8461030a2814083803119d62d0c6848999076d00a6018802881370cf45fb8089158221fc6c087d3012a0bf40618cea81130224627857717ee008c05c8d088113026c0448bf68137026c2bb950681370c3404d82771db1026e0258d331986120c5128127069600c4258809b0ffa108c698867f0cc643c204dc09b1a66330c2418a25292629a4698825715021b92025c737009500b601689d281132cf40348cc30ad62cf47ef931501120434207408997421bbc19382ef02fa1a9c930816f0aee53fc6844023a62a2e845fb80232352103c08d8089001615dc25580a90afa155c0b7928f0f9a025438c40a9815646d2044d1a919d60adc01184d90b0254f4a219263012e220c14a829f10423a1c661841302b1008e1928bf6804304ac011802128c61c0c302891513e901166278d310112002c0228c4f01520c94560887f1b0232bc3e9862f0f06103c061c133140a2e82022c3250aee330c04a80b91a1246a467580810f9a011205cd29b0157220c3e28044815315ac6614089811215946614089811214dc62783250cee310c39786b311062084488854081134dac6984069989e539466187d122861f4c3e287db189e0cac32c856b01021e0c67586af0d6a1cbc7aa857d17f219da025c65d0c11011698a811d04362e8201ec045034a01a4021802b186a012c01e8c1880d301a461a861f187501a602281a50096010c10780de80971564022c043008a30ec02580451876010c034899b001101a610e85e705aa044c021404ba8722d62022c0450c3e30d2022c04301b2010c0158c3b1872198c323804d183229143a78617001253a428b94088087005461e403d809e188c61e865d2b0e010ca1c803c80871ccc32e8d5b0d8a371a01ec00b0c4630f42e6804d06fe010c5ac873302f2142c15c4025866a01a2006c8e30db1002e0058025008a00340158c45007a003a005c045001a00f403294b5008a003461f804b001600f401280d90729002e022800d1866009401e806500162af4287804c80970224022800d187e009401e8065009601341be852b062200f4032851921c5022601e839500970094291800a808b001c01ec0250b3a00340128593007a30cc2c280d9062214cc077804c807b502c012400d804a01142628065007a003402280250c56266c68c4045808a00f40128311009600342f18b92801b0094188800b067a011419a80df0056062c107800d215900f60059315007a2d340059315007a022456b820500de2e52044c00b262a0222052c1b72a1e0a02044c00b004a189403280a5007a2df419286dd16e6188432a80cb0f062e5c399865d286e05345c3403d867a0b540128335007a022400682108113187c01e8cb9001600f4012861f0c4a019404480a5825614b405284a928c502260128ce1017e167467f403d8016009401e86cb137100f69488025802a4eec0128b3917de0c9c01e8d1b040a32ec32a86dd0efa1edc18c8d250486489c439843504d500960058089008a02a467191a9004a340400380b881532fbc0448cbb007a346c32a86dd001615bc0548d2701963b6462340a9808a2e640448bef001632ec01e8d1b0caa1b7432e8ed90fe6311a044c00b262a2e6401e8d1b197602ac671837f0402022441a88731a49022665d803d1a362fbc0558ce3017e340415b86ef041a081c054806b142e450c3dd91b505b615f40978089009d02fe25d89d9253502ae50b800b2352340405580b90276001a05ccb9917de311c1928cbb007a346c32a86dd27761a9a055c00b142e04ec00840a9807a184468d403d8016133c01e408da9d2185c035403d807a2ce45f78d25048602346938663064e286c65d829b0152519c2eb863f262621449f840a996722fbc69282431436002c0588183000e08041338c46807b02346938d250cc6) (ReplayFast.packedGroup 6 0x8040018317122a093204bc5212366036400f80470b7202b40bc84a3012e0dd49fd409782e2211a029c5211c8a1c7c728838f140a128c1dc824b225900c62b08581064a014c36086b90061020e0098095099e05ca009c013010615e42af81230216025c0a981470dbe268204bc0830af2004c04b81170246042c07886df0d5e040439792550c61048e02686df06a6048698a8108822f025c00980830af203b406e86df01e1044e0a9813d0dbe032a085c0830af2004c267840f02260d4c08541138026020c2bc84cf081e025c078c55f24c21ae408940978b02020a009c0830b0215e4041801301da037401ad31501c254f4441882102ce00fa009c18b002600a6267801e80270c940a08579009a062c388808302220dfc05f803d009a12740af811d262a00a408482b70dde0ae404b944314b64504933812f038a03c410c85bd0eda00d40094113a2ae00fa088c611008d043e98a80d682174c540a640fb81a2463c072408f81ce023c07640f780fe008a077c0470c22007a075c1e11ad1033e054807f09a101961f0806481930fb403240c187ba019205ec3e500c902ee30d806481630fac03240a58a6e473a005c5570015024e2ae800a810715dc005407f8aea002a03ac4ab001501b6387800a8043123401040678aca04c2030d2110275017e9638944805700ac07d40279bea01d200cc019004d015e2b4869680ab26140a4401380c2004a01cc5690071014e6f885428067001c0198053003e03ac02b86590105014e01980070caa020a019c007019e0194019801f0dba014c2c285a50b4e00f4041837b1d2e015c03f804d012620aa029c033003e1b74003818d019e0194041847f06f63a5c02b805f00a6015202fc007019e0194933804d0126017a019c007001e05ec008806501d6065c02b8067019e01b4019882b010501b6003801101d6065c02b8067024a01b4045c1750b0a02f401e406d800e0044075819700ae019c0928065010611fc0368883236a0422036c0cf00ae020c047818d0ff6048c2238375067e067a033c1e1053202e493194e50b0a16042d087d30186002c3c186df2346023202bc13503c203e2025c47f00c900ee026891d0119006e003803f2ab21cdc32e82a500361ab424586828037052c00f85bb24260a9439b865d00da2804aac811708f2198400d803b00963a341a88be114d2015c1dc86fb00ce140428486d301921a3a02bc00b02360644a358195062a015c77c401b8e6e197408b82a5003501b639b865d022e484c500848b01820a9419891fc80bf05c43c388151362364c0414051830e002a01fc03f00a204b403640518286017c01f806d00a6042c094805102663c0c0454051807e01b4087813b0ad60194289805081172814088406d80da044c007808b003e02c401f408b80da044c02f812901ee0a7419583410fa627a40a1406d80da142c045813301ee00fc02f81290286029400881111da202ec0bb406d811604cc02f812901ee050c2b981e100da0194052c03f00be04a4058801f053216a2036c05f02520cac23f806c8117043c01f80fb02f203dc0778143021e00fc07d801f0dba15ac052403f807e05cc01f8645021e010404a403f82421b7c02f803f02522474099403f807e03dc09086df011603bc052c05f02520cac3c187d30c61022e0458120807f048401f808b8ade050a01fc12100be04a40778193034e002c2bb86df021e1e0c3c0915b10b6032c44192730526044c01f865d003e029404581430e964c542d391b50221069e09081a703524c54090853702ee069c24e86df026612dc07741a98dbe017c08886ef0326310a0d3c09502e6191408780408063220c3974015802a00c200fc015003d01ce00a807281430054050407d802a01f202ac01500a9069600a88ba8347005445a40b1802a02c20d0c0151061020e00a808281ab005406a4075802a01d204ac0150129067e00a8906833b00546dd419b802a24120ccc0151031065e00a83bc832b005466d4193802a1dd20c8c01524a5063e00a84fc831b00549d7418b802a1af20bfc015051905f600a88dc82f700546424179802a3f7a0bbc01510c905d600a949c82e700549e64171802a4c820b6c015119d05ae00a89fe82d300544f24163802a29020afc015131d056e00a8d1282b300545f34157802a2ee20aac01518ad054e00a8caa829b00545bd4147802a2c620a2c0151969050e00a8ccc82830054611413d802a333a09cc015153504de00a8acc826b00545294133802a2b2a094c01518a9048600a8cf48227005469d4111802a2ea2087c0151475042e00a8d10821300545af4103802a2e12080c015164d03fe00a8b4681f3005457d40f7802a2d12077c015180103b600a8bd481cf005457540e5802a300a070c01516a5037600a8bde81b700544ad40d7802a2b72068c0151755033e00a8a7c818f005453740c5802a2cba061c015155d02e600a8a5c811b0054553406b802a33da02fc06b09aa005460080b9021a218c67a86df002a023469d800700d6017c06194e91d9d023600a8d3b00d602341a640c3802a34ec0038acb00d6017cadf820f258e2ea205cc01500d6001c98a830d282e2ea4018818505a101ae00a80b91596001c5a28c01064e043467a88630dbe030c7ef806b018a2ea437786a72b7e498468886610afa14a477040c5802a))) (q (ReplayFast.packedGroup 6 0x3584000840f0046006c131802f0236045c042881704a205fc01f84250062090c4eb81588063426c7fa909d212e14f411a80931dfe0fec37440238026001c00d801704c600bc00a811b0346069401b8751081e066c15b91e5007d005e00a8013000e1cdc00d9557020e005c017931510060f4400f93531a9610bc25688370221005e08b816904fa015c0b540158026001c01b8529002a021c00b95cc802b004c0038529002a352c57283b901dd0056009801b0122025a002c005002a04dc19480e4802b004c002800700d6058c072832701fe3a3409e8019024e156c00f931501a202fc00a815b042a512200cc30d0025001609e803f00d6001400f839d0402004c02f95ab000b01ac36f8117027a15bc0098005004603fc00c870122a204dc1008ed88047045c03586df027a15bc38c8753002653a41078047258e03ea002c293007e045c03586df027a15bc3be87df0e321f340098007000a03fc01180e5129a02240684019803200fa011c0ff004600fa002c03f022e197ca74820f008e001402c827e8047011c03d801984860392009c117002600640b8802300d6055409b86df065a00c407282fd0e321f4c3e6915b027a00fc01a801f0cbe03c201ac239073900c608b8013003205c4011806b026e055419686df033a456a014c61f003d008e0148023028100a601180ed003205c408b80130225008e01f80230026063c0268019011a0cb40b8811701ba0a8407e80ca804700fc01186df003206640b880790229008e0ab803f022e006436f8171033201e40408a4511061f343ef80230cc60e7c7b180670e621aec37684110afa0c74034803c804700640b881170195006698a8013022e006401180dd01ca1b7c15080290316456c2b780ec8053004c00c802901c9008e0ab80198106004c08b801902aa013408486df004600a407c82ef02de04740da40298c3e00a2011c04d0ade050200cc013022e006406881030dbe032c2b7814c8033046c19a80130106045c00c811d022e008c267840e80470c949fb91da803305f415681dc802700e4020840f0032055c00981710332031c08b936e802700e400c80db01ba010400f803101da02fc0ac8075023a004c01a813f00a20412009c1170072010400c80dd023600c400980ed003e0dfc98a80bf02b201d407082b50daa1844023803b0ff2014c3018a5b0cc215f4011841108864fcc0254053842e2624027403b8072010400f801901ba00c4076931501c20ad430880470d9602fc0ac80750dde0cd406d91430f761cb439782d905b619842be8217025e50fc04f8503072a01cc106816100b500d603a806d13ce25ec088403181da160401a401980624c540188011003200e4020840f022e05c40cc8783110600ec0b6935b01863f741818047030a266201dc0390082103c00c8199022e05c401d8781103e265a018c039008200640188199081e045c0b88781103e103c08b803b132e0d4c05c403180720064020840f003e00c40268109093a160415b86ef008702b48a04031822e004c08e81b502de00c200cc0390082103c00f811702360064026832500761e040099273262a047410d810280831974020401980321b7c08d811700a60e041bb80430f0601543e981411b02042a02ac1410f0249cc3c188830f7a456c42d80d3029a0a5437782b72ab646d4a5582db0432161c4e5405380321b7c08d81170086014c1d3814080870c940a04019807e00e4036806f003e01c40af80190402081c1068dd1073a02ec41a819922861eec98a81090dde0adc30891b505b6011c2be812f0156015200cc03900e2057c037801f00da03bc0218dd1073a02ec41a819900ea450c3dd8019011e0aec2fa895c811f057c08494230dde0adc30882d90e5a0af402382170cc23d9404e809e808700e4038806f003e03bc027822f13b6042405f82b714b6026c0214071807201bc00f8117064a02043ed8fbd073901be32e80e88073045c0378171032e00e400f840f00e2023c0a080f906fe0814029408f8072103c037819702e2045c3c187d3011e04d431880c6811f045c037819702e200e420787830fa6007c038808f028e043c7de80e6821f045c1bf8052811f1c643dc87830fa618c4047916480e3054c080804d00e2023201cc06f032e045c01c8101009a02340d08299023e07846f284b51ad100e60378117024205c40cb86df0e321f340878109002200e41818017008504860b881970dbe1e0c3e9811f01ce360409a411f82e21e0c3e98631258a0784063406f822e004c0c5806f0242196c01381510836132408f8941024605bc7b84121881e045c03786ef0316046c3c187190f7a1f4c3e6810f29ca456c07382332ab5043e0ab80f9129a00fa037c10f0dbe103c0b4810101ba0134081865b0576132401f820100dd043e0c5811b021e4c54070410f822e1e0c3e9810f0c62048208bc11702e5048e0288940822f191407480948083009c020410ba62a04e2078c20f26da276c06840cd8b16002205dc04d007a05940a040ad8b7600fa029c0cd007d000e02980d900060036027801e800702b40018125124a17641c5839312fe1c7c02980d9094602ec02386fb001902b6092897f0e4a149402985df05ca291a04bc7371215014e07981250946148404b912d140a10c4029409781b214848d980ad012e04340cb4097812e) (q (ReplayFast.packedGroup 5 0xa007d3330a7d00360018ccb000b003c3b380030372123c002800c801f000c3b380051e2e0044869800f0026434405e81188027000c3b380051e2e0044869800f0b2e435c058811880231d9c00280c11e2d00062f38229002200143b38f17000256bc007d4752236003c868400180221d9c2f382290002005400185e72b5e11cc71a86808023000c56a80030bce00442998003134621643408d8726ae11d400940118006004429980030bce08a400089a3030200562f590dc8023179c1148001002200542f590f50b4a43da00ad02f0bce08a42f580008027436c2d190d8802314cc001400f80ca435a006cf170192435a005c33501c6000a003ca070021001600280032456001c06f811d0f5206240d9400780060044003833514c2003400986cb0daa4a44383872105a60dbc3d480af016602d45428d7b001608dc2ee90db001e013c801400b80061b2c38387230dae3abc33f800a802746bc001400b866a002c02e80cd21b500360018a61000e00440a7804902ba01dc42c916d016a2a1444c88b9078a0092002c31100070014006812d0026005c00281250006003400c8581008a0dd400a807f0152029c0798585028a0354061804b01d6223a009c019000a0494009808a8033005c0068015000a000c050946b01e61cbc44588890fb6205400c94e50065006600680150026065c0b8800501e6000c1a1883f0b61005e0068015000a0284001801700390056002800d0026009c2bc802b091a13840c1849902fa0ab40b085db0a720d72006c00d002a0064006c0950042003400f86dd00260014001802302e2066438c87db26b6056400d80c280470014030800c80430034002852f024a033a00ec013026a03e476880d6802b007400284e1000604ac9088579004237240dd80a301662a1404c9527005a3884052887b121a005200ec0b70009006e00980051b0201f200cc01902f2004c0cb8171003e1b7400280030f02450c00d929b0079006e0b88179003e1b744d0401982f2004c00f86dd01f2247409a4015815203da009c10d000b005400980070602001400e8019008d005600a80058052001200ac019008e004c00a80050d0a001c13182df061a00dc165875101ea1c8431c40198c2e001200bc58501890056002801529d200a200ac047002a007c3068004802b018c0094005800a006400a8013000e006c96382630596106c00f81111036265200ac0050032004c003801b002e098c01780150416084c46f4015800a006400a8d4b00250056009801723ba0004207801f002a51ac00d80230202031406b92a50936161416b80428047007c08880150026005c8ee8007106e) (ReplayFast.packedGroup 1 0x183110006001c0058003000a4e64001800d0002004400480050026036429990d9001e1434856804d054233ba009c00328160012008c00515aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37413 : (runProg 6 (evenMask 217) (s37413,get4 s37413 0) p37413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37413 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7356 u28 28),(R u1 Z5 1)⟩,⟨Z864,Z4628,Z864,Z864⟩,⟨Z1859,(R (R Z5582 u93 93) u117 117),Z1859,Z1859⟩,⟨(R Z2660 u116 116),(R Z6368 u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R Z7602 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),Z4992,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,Z5681,Z2042,Z2042⟩,⟨(R (R Z2876 u87 87) u127 127),Z6656,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),(R Z7783 u31 31),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),Z5249,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2237,Z5794,Z2237,Z2237⟩,⟨Z3071,(R Z6820 u31 31),Z3071,Z3071⟩⟩,⟨⟨Z623,(R Z4455 u117 117),Z623,Z623⟩,⟨Z1732,Z5468,Z1732,Z1732⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6076,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3425,(R Z6982 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7418 u80 80),(R u65 Z25 65)⟩,⟨Z958,Z4686,Z958,Z958⟩,⟨Z1897,(R (R Z5604 u102 102) u117 117),Z1897,Z1897⟩,⟨(R u52 Z2680 52),Z6448,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z295 u102 102),Z4070,(R Z7659 u31 31),(R Z295 u102 102)⟩,⟨(R u20 Z1200 20),Z5015,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u57 Z2099 57),(R Z5709 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2924,(R Z6738 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4356 u117 117),Z7827,(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1472 u61 61),Z5272,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2270,Z5830,Z2270,Z2270⟩,⟨(R u126 Z3201 126),(R Z6844 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z666,Z4494,Z666,Z666⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6172,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨Z1027,Z4724,Z1027,Z1027⟩,⟨Z1943,Z5627,Z1943,Z1943⟩,⟨(R Z2744 u61 61),(R Z6500 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4107 u117 117),Z7711,(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1276 121),Z5045,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,(R Z5740 u102 102),Z2162,Z2162⟩,⟨(R u57 Z2947 57),Z6761,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4388 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5305,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2316 u61 61),Z5956,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3321,Z6866,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4543 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,(R Z5526 u93 93),Z1814,Z1814⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R Z7189 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,Z7577,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4967 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5658 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,(R Z6580 u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R Z4212 u102 102),(R Z7743 u28 28),(R u71 Z367 71)⟩,⟨Z1372,(R Z5223 u93 93),Z1372,Z1372⟩,⟨Z2202,Z5765,Z2202,Z2202⟩,⟨Z3018,(R Z6796 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z592 76),(R Z4426 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1689 65),(R Z5443 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6028,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3372,(R Z6934 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u48 Z774 48),Z4582,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1831,(R Z5551 u93 93),Z1831,Z1831⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6300 u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3642,Z7320,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7364 u31 31),(R u1 Z12 1)⟩,⟨Z897,(R Z4633 u117 117),Z897,Z897⟩,⟨(R Z1867 u116 116),Z5589,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2664 u116 116),Z6392,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,Z7617,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z4997,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,Z5685,Z2053,Z2053⟩,⟨Z2881,Z6672,Z2881,Z2881⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4324,(R Z7791 u31 31),(R (R Z461 u12 12) u26 26)⟩,⟨Z1427,Z5256,Z1427,Z1427⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨(R Z3120 u122 122),Z6826,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z646 u93 93),Z4460,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1741,Z5475,Z1741,Z1741⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6088,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3443,(R Z6997 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R (R (R Z7444 u28 28) u31 31) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4696 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5611,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6457 u31 31),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4080 u102 102),Z7679,(R u7 Z305 7)⟩,⟨Z1228,Z5021,Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z5714 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2928,Z6748,Z2928,Z2928⟩⟩,⟨⟨Z484,Z4363,Z7843,Z484⟩,⟨(R u62 Z1510 62),Z5277,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2277 76),(R Z5853 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3228 63),(R Z6850 u31 31),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z677,Z4504,Z677,Z677⟩,⟨Z1787,(R Z5504 u117 117),Z1787,Z1787⟩,⟨(R u48 Z2467 48),Z6188,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3519,Z7095,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,Z7498,(R u65 Z63 65)⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1949,Z5638,Z1949,Z1949⟩,⟨(R u62 Z2777 62),Z6516,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4112,Z7723,(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R Z5051 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2173,(R Z5745 u102 102),Z2173,Z2173⟩,⟨(R u121 Z2956 121),(R Z6770 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,(R Z4400 u93 93),Z535,Z535⟩,⟨Z1637,(R Z5418 u93 93),Z1637,Z1637⟩,⟨(R Z2321 u61 61),Z5976,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3326,Z6874,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4548 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R (R Z5532 u93 93) u102 102),Z1818,Z1818⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z7252 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R (R Z7588 u28 28) u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1100,(R Z4973 u93 93),Z1100,Z1100⟩,⟨(R u71 Z2013 71),Z5663,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2833 63),(R Z6592 u31 31),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4220,(R Z7751 u28 28),(R u1 Z389 1)⟩,⟨Z1378,(R Z5232 u93 93),Z1378,Z1378⟩,⟨Z2212,Z5776,Z2212,Z2212⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4431,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1698 65),Z5448,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6041 u80 80),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),Z4598,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1835 52),(R Z5560 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2619 52),(R (R Z6312 u28 28) u80 80),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3649,Z7324,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7383,(R u1 Z17 1)⟩,⟨Z909,Z4640,Z909,Z909⟩,⟨Z1871,(R Z5594 u117 117),Z1871,Z1871⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6409 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z268,Z4055,(R Z7634 u31 31),Z268⟩,⟨(R u7 Z1148 7),(R Z5004 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5696,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u52 Z2890 52),Z6688,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4334,Z7803,(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5262 u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2245,(R Z5812 u117 117),Z2245,Z2245⟩,⟨(R u62 Z3190 62),Z6832,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4471 u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1754,Z5479,Z1754,Z1754⟩,⟨Z2440,Z6108,Z2440,Z2440⟩,⟨Z3452,Z7012,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R (R Z7455 u31 31) u80 80),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),Z4703,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1927,Z5615,Z1927,Z1927⟩,⟨Z2726,Z6472,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z319 71),Z4086,(R Z7691 u28 28),(R u71 Z319 71)⟩,⟨(R Z1232 u87 87),Z5030,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 Z2126 121),(R Z5720 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2935 57),Z6753,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z512,(R Z4374 u93 93),Z512,Z512⟩,⟨Z1585,Z5286,Z1585,Z1585⟩,⟨(R u76 Z2284 76),(R Z5858 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6855 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,(R Z4516 u102 102),Z696,Z696⟩,⟨Z1793,(R Z5513 u93 93),Z1793,Z1793⟩,⟨(R (R u48 Z2477 48) u64 64),Z6204,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3527,Z7107,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R Z7512 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4934,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1984 7),Z5644,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2786 62),(R Z6544 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4195,(R (R Z7733 u28 28) u31 31),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5209,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),Z5753,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2960 121),(R Z6779 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4408 u93 93) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5428 u93 93),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2336,(R Z5992 u28 28),Z2336,Z2336⟩,⟨Z3337,(R Z6892 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),Z4560,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1822,Z1822⟩,⟨(R u52 Z2563 52),Z6268,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3614,(R Z7261 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3873,(R Z7592 u28 28),(R Z163 u12 12)⟩,⟨Z1105,Z4979,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z5669,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,Z6632,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),Z4235,(R Z7762 u28 28),(R u1 Z398 1)⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨Z2221,Z5781,Z2221,Z2221⟩,⟨(R u57 Z3032 57),Z6810,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z602,Z4439,Z602,Z602⟩,⟨(R u65 Z1704 65),(R Z5454 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),Z6052,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z6964,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z5572 u93 93),Z1845,Z1845⟩,⟨Z2630,(R Z6332 u80 80),Z2630,Z2630⟩,⟨Z3665,Z7331,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7412 u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),Z4675,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1885,(R Z5599 u102 102),Z1885,Z1885⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6428,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z284,Z4064,(R Z7647 u28 28),Z284⟩,⟨(R u20 Z1193 20),(R Z5009 u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2083,(R Z5702 u117 117),Z2083,Z2083⟩,⟨Z2912,Z6714,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z476 90),Z4340,Z7812,(R u90 Z476 90)⟩,⟨Z1464,(R Z5266 u102 102),Z1464,Z1464⟩,⟨(R u48 Z2253 48),Z5825,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6840 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z657,Z4478,Z657,Z657⟩,⟨(R Z1761 u102 102),Z5486,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6144,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3469,Z7027,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R (R Z7460 u31 31) u80 80),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4715 u117 117),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1934,(R Z5621 u117 117),Z1934,Z1934⟩,⟨Z2738,Z6492,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R Z7699 u31 31),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),Z5034,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,(R Z5729 u102 102),Z2151,Z2151⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,(R (R Z4380 u93 93) u102 102),Z519,Z519⟩,⟨(R (R Z1604 u87 87) u127 127),Z5290,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2304,Z5866,Z2304,Z2304⟩,⟨(R (R Z3315 u112 112) u127 127),Z6860,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4535 u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1799,(R Z5519 u93 93),Z1799,Z1799⟩,⟨(R u57 Z2509 57),Z6220,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7133 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7553,(R u65 Z71 65)⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5653 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),(R Z6568 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R (R Z7737 u28 28) u31 31),(R u71 Z361 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5216,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6786 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4415 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),Z5434,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2345,Z6012,Z2345,Z2345⟩,⟨Z3352,(R Z6923 u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u48 Z762 48),Z4571,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u52 Z1826 52),(R Z5545 u93 93),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2596,Z6280,Z2596,Z2596⟩,⟨Z3618,(R (R Z7297 u28 28) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3877,(R Z7598 u31 31),Z194⟩,⟨Z1115,Z4985,Z1115,Z1115⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨Z2857,Z6641,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R Z7777 u31 31),(R u65 Z422 65)⟩,⟨Z1390,Z5244,Z1390,Z1390⟩,⟨Z2230,Z5790,Z2230,Z2230⟩,⟨(R u121 Z3048 121),Z6815,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z615,Z4448,Z615,Z615⟩,⟨Z1723,(R Z5461 u102 102),Z1723,Z1723⟩,⟨(R u126 Z2393 126),(R Z6061 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R Z6972 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),Z4612,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R (R Z5577 u93 93) u117 117),Z1851,Z1851⟩,⟨Z2655,Z6352,Z2655,Z2655⟩,⟨Z3671,Z7338,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R Z7357 u28 28),(R u1 Z6 1)⟩,⟨(R u20 Z876 20),Z4630,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1862,(R Z5584 u93 93),Z1862,Z1862⟩,⟨(R Z2661 u116 116),Z6372,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7604 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),Z4993,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 Z2044 48),Z5682,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6660,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,(R Z7784 u31 31),(R u65 Z431 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5253,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2238,Z5802,Z2238,Z2238⟩,⟨(R (R Z3094 u28 28) u64 64),Z6821,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z626,(R Z4456 u117 117),Z626,Z626⟩,⟨Z1734,Z5470,Z1734,Z1734⟩,⟨(R u48 Z2406 48),Z6080,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,(R (R Z6992 u28 28) u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7419 u80 80),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4687,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1908,(R Z5606 u102 102),Z1908,Z1908⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6452,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R Z296 u102 102),Z4071,Z7663,(R Z296 u102 102)⟩,⟨Z1202,(R Z5017 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R Z5711 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u116 116),Z6740,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u76 Z481 76),Z4359,Z7833,(R u76 Z481 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5273 u117 117),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2271,(R Z5832 u117 117),Z2271,Z2271⟩,⟨(R u126 Z3202 126),(R Z6845 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z669,Z4495,Z669,Z669⟩,⟨Z1770,Z5500,Z1770,Z1770⟩,⟨(R u48 Z2459 48),(R Z6176 u80 80),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3505,(R Z7069 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,Z7494,(R u1 Z42 1)⟩,⟨Z1032,(R Z4923 u93 93),Z1032,Z1032⟩,⟨Z1945,(R Z5628 u117 117),Z1945,Z1945⟩,⟨(R Z2745 u61 61),Z6508,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z334,(R Z4108 u117 117),Z7714,Z334⟩,⟨(R u121 Z1277 121),(R Z5047 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,(R Z5741 u102 102),Z2164,Z2164⟩,⟨(R (R u57 Z2948 57) u61 61),Z6763,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4391 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5307 u117 117),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2318 u61 61),Z5964,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3322,Z6868,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),(R Z4544 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1815,(R Z5527 u93 93),Z1815,Z1815⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7217 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,(R (R Z4968 u93 93) u102 102),Z1086,Z1086⟩,⟨(R u71 Z2007 71),(R (R Z5659 u102 102) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2827 63),(R Z6581 u31 31),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4214,(R Z7744 u28 28),(R u71 Z370 71)⟩,⟨Z1373,(R Z5227 u93 93),Z1373,Z1373⟩,⟨Z2204,Z5766,Z2204,Z2204⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6801,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4427 u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1692 65),Z5444,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2354 62),Z6032,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3373,(R (R Z6936 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z779 u12 12),Z4583,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1832 52),(R Z5554 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2611 u122 122),(R Z6304 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3644,Z7321,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7365 u31 31),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R Z4635 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1868 u116 116),Z5590,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2665,Z6400,Z2665,Z2665⟩⟩,⟨⟨Z247,Z3886,Z7622,Z247⟩,⟨(R u7 Z1139 7),Z4999,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,Z5693,Z2062,Z2062⟩,⟨(R u52 Z2884 52),Z6677,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4328 u102 102),(R Z7795 u31 31),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5258 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2242,Z5808,Z2242,Z2242⟩,⟨(R (R Z3121 u116 116) u122 122),Z6828,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z647,Z4462,Z647,Z647⟩,⟨Z1746,Z5476,Z1746,Z1746⟩,⟨(R u63 Z2413 63),Z6089,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,(R Z6998 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z7448 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),Z4699,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1923 u117 117),Z5612,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z6460 u31 31),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4082,Z7686,(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5024,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2121 121),(R Z5715 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2929 u116 116),(R Z6749 u80 80),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u90 Z485 90),Z4364,Z7847,(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),Z5280,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2278 76),Z5854,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6851 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z678,Z4506,Z678,Z678⟩,⟨Z1788,Z5506,Z1788,Z1788⟩,⟨(R u48 Z2469 48),Z6192,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7500,(R u65 Z64 65)⟩,⟨Z1046,Z4931,Z1046,Z1046⟩,⟨Z1950,(R Z5639 u117 117),Z1950,Z1950⟩,⟨(R u62 Z2780 62),Z6521,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,Z7727,(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5052 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2177,(R (R Z5747 u102 102) u117 117),Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z6771,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z538,(R Z4403 u93 93),Z538,Z538⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5419 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2323,Z5980,Z2323,Z2323⟩,⟨Z3328,Z6875,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R (R Z5534 u93 93) u102 102),Z1819,Z1819⟩,⟨(R Z2556 u117 117),(R Z6257 u31 31),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,(R Z7254 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1101,(R (R Z4975 u93 93) u117 117),Z1101,Z1101⟩,⟨(R u71 Z2016 71),Z5666,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2834 63),(R Z6600 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨Z1379,(R Z5233 u93 93),Z1379,Z1379⟩,⟨Z2216,Z5777,Z2216,Z2216⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6807,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4432,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1700 65),Z5449,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6044 u80 80),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3382,Z6960,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z828 1),Z4600,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R Z5561 u93 93),Z1836,Z1836⟩,⟨(R u52 Z2620 52),(R (R Z6316 u31 31) u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3651,Z7325,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z7385,(R u1 Z18 1)⟩,⟨(R u90 Z910 90),Z4642,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1873,Z5595,Z1873,Z1873⟩,⟨(R u52 Z2671 52),(R Z6412 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z269,Z4056,Z7635,Z269⟩,⟨Z1182,(R Z5006 u102 102),Z1182,Z1182⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5698 u117 117),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u52 Z2897 52),Z6692,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z470 76),Z4335,Z7804,(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R Z5263 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2247 48),Z5814,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u62 Z3191 62),Z6834,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z652,(R Z4472 u102 102),Z652,Z652⟩,⟨Z1758,Z5482,Z1758,Z1758⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6112 u80 80),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3455,Z7022,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7456 u31 31) u80 80),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4704,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1928,Z5617,Z1928,Z1928⟩,⟨Z2729,Z6476,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z320 71),Z4088,(R Z7692 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5031,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),(R Z5722 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2936 57),(R Z6754 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4375 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5287,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u76 Z2288 76),Z5860,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3301 126),Z6856,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4523 u102 102),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1794,(R Z5515 u93 93),Z1794,Z1794⟩,⟨(R (R u48 Z2478 48) u64 64),Z6208,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3528,Z7127,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,Z7521,(R u65 Z68 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4935,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2787 62),(R Z6548 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4196,(R (R Z7734 u28 28) u31 31),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5755,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2961 121),(R Z6780 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4411 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5429 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2339,(R Z5996 u31 31),Z2339,Z2339⟩,⟨Z3339,Z6919,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),Z4566,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,(R (R Z5539 u93 93) u102 102),Z1823,Z1823⟩,⟨(R u52 Z2572 52),Z6272,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3615,(R Z7262 u31 31),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3874,(R Z7593 u28 28),(R u76 Z182 76)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z5670,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2839 63),Z6633,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R Z7763 u28 28),(R u65 Z415 65)⟩,⟨Z1386,Z5239,Z1386,Z1386⟩,⟨Z2222,(R Z5783 u117 117),Z2222,Z2222⟩,⟨(R u57 Z3034 57),Z6811,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z605,Z4440,Z605,Z605⟩,⟨Z1706,(R Z5456 u102 102),Z1706,Z1706⟩,⟨(R u62 Z2368 62),Z6056,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),(R Z4608 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R (R Z5573 u93 93) u117 117),Z1846,Z1846⟩,⟨Z2632,(R Z6337 u80 80),Z2632,Z2632⟩,⟨Z3666,Z7332,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7413 u28 28) u80 80),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),Z4676,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1893,(R Z5600 u102 102),Z1893,Z1893⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6432,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z287,(R Z4066 u93 93),(R Z7648 u28 28),Z287⟩,⟨(R u20 Z1195 20),(R Z5010 u102 102),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2086 57),(R Z5703 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2913,Z6718,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z477 76),Z4348,Z7822,(R u76 Z477 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5268,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u48 Z2254 48),Z5826,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 Z3195 126),(R Z6841 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z660,Z4480,Z660,Z660⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨(R (R Z2452 u112 112) u127 127),Z6148,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3471,Z7028,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7474 u80 80),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4716 u117 117),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1936,Z5622,Z1936,Z1936⟩,⟨(R Z2740 u61 61),(R Z6493 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4102,(R Z7701 u31 31),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5042,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2157,(R Z5730 u102 102),Z2157,Z2157⟩,⟨(R u57 Z2941 57),Z6758,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4383 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5299 u117 117),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2308,(R Z5869 u117 117),Z2308,Z2308⟩,⟨Z3317,Z6863,Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4536 u102 102),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1805,(R (R Z5521 u93 93) u102 102),Z1805,Z1805⟩,⟨(R u57 Z2512 57),Z6224,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7145,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3837,(R Z7568 u28 28),Z87⟩,⟨Z1077,Z4963,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z5654 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),(R Z6572 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4204,(R (R Z7738 u28 28) u31 31),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5219,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2194,Z5759,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6788 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4416 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1672 1),Z5437,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2346,Z6016,Z2346,Z2346⟩,⟨Z3353,Z6926,Z3353,Z3353⟩⟩,⟨⟨(R u48 Z768 48),(R Z4576 u117 117),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1827,(R Z5546 u93 93),Z1827,Z1827⟩,⟨Z2605,Z6284,Z2605,Z2605⟩,⟨Z3619,(R (R Z7298 u31 31) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R Z7599 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z4987 u117 117),Z1121,Z1121⟩,⟨(R u48 Z2035 48),(R Z5676 u117 117),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6644,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,(R Z7778 u31 31),(R u65 Z424 65)⟩,⟨Z1391,Z5245,Z1391,Z1391⟩,⟨Z2233,Z5791,Z2233,Z2233⟩,⟨(R u121 Z3058 121),Z6817,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z618,Z4450,Z618,Z618⟩,⟨Z1724,(R Z5462 u102 102),Z1724,Z1724⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6064 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3415,(R Z6973 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),Z4614,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,(R Z5578 u93 93),Z1853,Z1853⟩,⟨Z2656,Z6356,Z2656,Z2656⟩,⟨Z3672,Z7340,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R Z7358 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),Z4631,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1865 u116 116),(R Z5587 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2662 u116 116),Z6376,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,Z7612,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z4994,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2047 48),(R Z5683 u117 117),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2878,Z6661,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4320,(R Z7787 u31 31),Z436⟩,⟨(R u90 Z1424 90),(R Z5254 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2239,(R Z5803 u117 117),Z2239,Z2239⟩,⟨(R (R Z3118 u116 116) u122 122),Z6822,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z629,Z4458,Z629,Z629⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6081,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3430,(R Z6995 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7420 u80 80),(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4688,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5608,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6453 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R Z297 u102 102),Z4072,Z7672,(R Z297 u102 102)⟩,⟨Z1223,Z5018,Z1223,Z1223⟩,⟨(R u121 Z2115 121),(R Z5712 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2926 u116 116),Z6741,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4360,Z7834,(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1504 62),Z5274,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2272 76),(R Z5833 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3207 126),(R Z6847 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z675,Z4496,Z675,Z675⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨(R u48 Z2461 48),Z6180,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,(R (R Z7072 u28 28) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,Z7495,(R u1 Z44 1)⟩,⟨Z1038,Z4924,Z1038,Z1038⟩,⟨Z1946,Z5629,Z1946,Z1946⟩,⟨Z2772,Z6512,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),Z4110,Z7717,(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),Z5048,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2169,(R (R Z5743 u102 102) u117 117),Z2169,Z2169⟩,⟨(R u121 Z2954 121),Z6766,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4392 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5308 u117 117),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2319 u61 61),Z5968,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R Z4546 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1816,(R Z5529 u93 93),Z1816,Z1816⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R Z7218 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z4970 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R Z5660 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2830 63),(R Z6584 u31 31),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z386 u80 80),Z4216,(R Z7749 u28 28),(R Z386 u80 80)⟩,⟨Z1375,(R Z5229 u93 93),Z1375,Z1375⟩,⟨Z2207,Z5774,Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z6803,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4428 u102 102),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1694 65),Z5445,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2356 62),Z6036,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3375,(R (R Z6937 u31 31) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z811,Z4584,Z811,Z811⟩,⟨Z1833,(R (R Z5555 u93 93) u117 117),Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6305 u80 80),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3645,(R Z7322 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7366 u31 31),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),(R Z4636 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1869 u116 116),Z5592,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2667 52),Z6404,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z265,Z3898,Z7626,Z265⟩,⟨(R u7 Z1141 7),Z5000,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2075,(R Z5694 u117 117),Z2075,Z2075⟩,⟨(R u52 Z2885 52),Z6680,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4330,Z7798,(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5259 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u48 Z2243 48),Z5809,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6829 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z649 u93 93),Z4463,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1752,(R Z5477 u117 117),Z1752,Z1752⟩,⟨(R u63 Z2415 63),Z6092,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3446,(R Z7003 u31 31),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z7450 u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z973 20),Z4700,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,(R Z5613 u117 117),Z1925,Z1925⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6464,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4083,(R (R Z7688 u28 28) u31 31),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5026,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u121 Z2123 121),(R Z5717 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2930 u116 116),Z6751,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4371 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1516 62),Z5282,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,Z5855,Z2282,Z2282⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6852 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,Z4508,Z683,Z683⟩,⟨Z1790,(R Z5509 u93 93),Z1790,Z1790⟩,⟨(R u48 Z2472 48),(R Z6196 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7501,(R u65 Z65 65)⟩,⟨Z1047,Z4932,Z1047,Z1047⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R u62 Z2781 62),Z6524,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4115,Z7729,(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5054,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2180,(R (R Z5748 u102 102) u117 117),Z2180,Z2180⟩,⟨(R u121 Z2958 121),Z6772,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z545,(R Z4404 u93 93),Z545,Z545⟩,⟨(R Z1654 u94 94),(R Z5423 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2325,Z5984,Z2325,Z2325⟩,⟨Z3333,Z6882,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4556,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R (R Z5536 u93 93) u102 102),Z1820,Z1820⟩,⟨Z2560,(R Z6260 u31 31),Z2560,Z2560⟩,⟨Z3596,(R Z7258 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1102,(R Z4976 u93 93),Z1102,Z1102⟩,⟨(R u71 Z2018 71),Z5667,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2836 63),Z6616,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z395 1),Z4224,(R Z7754 u28 28),(R u1 Z395 1)⟩,⟨Z1381,Z5235,Z1381,Z1381⟩,⟨Z2217,(R Z5779 u117 117),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4434,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1701 65),Z5451,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6048,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),Z4602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1837 52),(R (R Z5562 u93 93) u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2623 52),(R Z6324 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3661,Z7326,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,Z7389,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z4643,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,Z5596,Z1876,Z1876⟩,⟨(R u52 Z2672 52),(R Z6416 u31 31),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z270,Z4062,(R (R Z7643 u28 28) u31 31),Z270⟩,⟨(R u20 Z1187 20),(R Z5007 u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2081 u112 112),Z5699,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R Z2902 u64 64),Z6705,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4336,Z7805,(R u90 Z472 90)⟩,⟨Z1452,(R (R Z5264 u102 102) u117 117),Z1452,Z1452⟩,⟨(R u48 Z2248 48),Z5823,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u62 Z3192 62),Z6838,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z653,Z4474,Z653,Z653⟩,⟨(R Z1759 u102 102),(R Z5484 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2449 u112 112),(R Z6133 u31 31),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3456,Z7023,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7457 u31 31) u80 80),Z35⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4711 u117 117),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1931,Z5619,Z1931,Z1931⟩,⟨Z2731,Z6480,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),Z4092,(R Z7693 u28 28),(R u71 Z322 71)⟩,⟨Z1235,(R Z5032 u117 117),Z1235,Z1235⟩,⟨Z2131,(R Z5723 u102 102),Z2131,Z2131⟩,⟨(R u57 Z2937 57),(R Z6755 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4376 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5288 u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2289 u112 112),(R Z5863 u117 117),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u126 Z3303 126),Z6858,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4524 u102 102),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1796,(R (R Z5517 u93 93) u117 117),Z1796,Z1796⟩,⟨(R (R u48 Z2480 48) u64 64),Z6212,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3530,(R Z7130 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R (R Z7522 u28 28) u31 31),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4954,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5648 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2789 62),(R Z6552 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4199 u93 93),(R (R Z7735 u28 28) u31 31),(R u7 Z343 7)⟩,⟨Z1341,(R Z5211 u102 102),Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z5756,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2962 121),(R Z6782 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4412 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨Z2342,Z6004,Z2342,Z2342⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),Z4568,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1824 52),(R (R Z5540 u93 93) u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2576 52),Z6273,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3616,(R Z7294 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3875,(R Z7594 u28 28),(R u76 Z185 76)⟩,⟨Z1112,Z4982,Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z5672,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2840 63),Z6636,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4240 u117 117),(R Z7765 u28 28),(R u65 Z418 65)⟩,⟨Z1388,Z5241,Z1388,Z1388⟩,⟨Z2223,(R Z5784 u117 117),Z2223,Z2223⟩,⟨(R u121 Z3046 121),Z6813,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,Z4446,Z606,Z606⟩,⟨Z1712,(R Z5458 u102 102),Z1712,Z1712⟩,⟨(R u126 Z2380 126),Z6057,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z6970,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z4610,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5574 u93 93),Z1848,Z1848⟩,⟨Z2651,(R Z6340 u80 80),Z2651,Z2651⟩,⟨Z3668,(R Z7333 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7416 u80 80),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z4680 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1894,(R Z5602 u102 102),Z1894,Z1894⟩,⟨(R u52 Z2677 52),Z6436,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z290,(R Z4067 u93 93),(R Z7649 u28 28),Z290⟩,⟨Z1197,Z5012,Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z5705,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,(R Z6722 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4352,Z7823,(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5269,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2256,(R Z5828 u117 117),Z2256,Z2256⟩,⟨(R u126 Z3197 126),(R Z6842 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z663,Z4484,Z663,Z663⟩,⟨(R Z1763 u102 102),(R Z5495 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2453 u127 127),Z6149,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3472,(R Z7058 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z7489,(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4722,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1937,Z5623,Z1937,Z1937⟩,⟨(R Z2741 u61 61),(R Z6496 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R Z7702 u31 31),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5043 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2159,(R Z5738 u102 102),Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z6759,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4384 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2310,Z5886,Z2310,Z2310⟩,⟨Z3319,Z6864,Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R Z4539 u102 102) u117 117),Z705,Z705⟩,⟨Z1808,(R Z5522 u93 93),Z1808,Z1808⟩,⟨(R u57 Z2515 57),Z6232,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z7153,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3840,(R Z7569 u31 31),Z88⟩,⟨Z1079,Z4964,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5655 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z6576 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R (R Z7740 u28 28) u31 31),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z5220,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z5762,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6793,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z587 76),Z4422,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1677 1),(R Z5439 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2347,Z6017,Z2347,Z2347⟩,⟨Z3355,Z6928,Z3355,Z3355⟩⟩,⟨⟨Z772,Z4578,Z772,Z772⟩,⟨(R u52 Z1828 52),(R Z5548 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6292,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3620,(R Z7303 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R Z7600 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),Z4989,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2038 48),Z5677,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6652,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R Z7779 u31 31),(R u65 Z427 65)⟩,⟨Z1392,(R Z5247 u102 102),Z1392,Z1392⟩,⟨Z2235,(R Z5792 u117 117),Z2235,Z2235⟩,⟨(R u121 Z3059 121),Z6818,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z620,Z4451,Z620,Z620⟩,⟨Z1726,Z5465,Z1726,Z1726⟩,⟨Z2401,(R Z6065 u31 31),Z2401,Z2401⟩,⟨Z3422,Z6974,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z856 65),Z4615,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,(R Z5579 u93 93),Z1855,Z1855⟩,⟨Z2658,Z6360,Z2658,Z2658⟩,⟨Z3674,Z7349,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R Z7359 u28 28),(R u1 Z11 1)⟩,⟨(R u90 Z895 90),Z4632,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1866,Z5588,Z1866,Z1866⟩,⟨(R Z2663 u116 116),Z6380,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,Z7613,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z4996,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2048 48),Z5684,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u52 Z2879 52),Z6664,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z440,Z4322,(R Z7788 u31 31),Z440⟩,⟨(R u76 Z1426 76),Z5255,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2240,Z5804,Z2240,Z2240⟩,⟨(R (R Z3119 u116 116) u122 122),Z6823,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z632,Z4459,Z632,Z632⟩,⟨Z1740,Z5473,Z1740,Z1740⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6084,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3441,(R Z6996 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7424 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4695 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5609,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u52 Z2683 52),(R Z6456 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4078 u102 102),Z7675,(R Z298 u102 102)⟩,⟨Z1224,Z5019,Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R (R Z5713 u102 102) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2927 u116 116),Z6743,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u90 Z483 90),Z4362,Z7841,(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),Z5275,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2276,Z5835,Z2276,Z2276⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6849 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z676,(R Z4499 u117 117),Z676,Z676⟩,⟨Z1779,(R Z5503 u117 117),Z1779,Z1779⟩,⟨(R u48 Z2463 48),Z6184,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3517,(R (R Z7073 u31 31) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,Z7496,(R u65 Z62 65)⟩,⟨Z1041,Z4925,Z1041,Z1041⟩,⟨Z1948,Z5630,Z1948,Z1948⟩,⟨(R u62 Z2774 62),Z6513,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4111,Z7719,(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),Z5049,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2171,(R Z5744 u102 102),Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z6767,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z532,(R Z4399 u93 93),Z532,Z532⟩,⟨(R (R Z1632 u28 28) u64 64),Z5310,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),(R Z5972 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),(R Z4547 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R Z5530 u93 93),Z1817,Z1817⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7244,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,Z7587,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,(R Z4971 u93 93),Z1098,Z1098⟩,⟨(R u71 Z2012 71),(R Z5661 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2832,(R Z6588 u31 31),Z2832,Z2832⟩⟩,⟨⟨Z387,Z4219,(R Z7750 u28 28),Z387⟩,⟨Z1376,(R (R Z5231 u93 93) u117 117),Z1376,Z1376⟩,⟨Z2210,(R Z5775 u117 117),Z2210,Z2210⟩,⟨(R u57 Z3021 57),Z6805,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4430,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1695 65),Z5446,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2358 62),Z6040,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3376,Z6955,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4590,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1834 52),(R Z5557 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2613,(R Z6308 u80 80),Z2613,Z2613⟩,⟨Z3647,(R Z7323 u31 31),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7367 u31 31),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),Z4639,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1870 u116 116),Z5593,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2668 52),Z6408,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z267,Z3966,(R Z7633 u28 28),Z267⟩,⟨(R u7 Z1145 7),(R Z5002 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2077 u102 102) u112 112),Z5695,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2888,Z6685,Z2888,Z2888⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4332,Z7799,(R (R Z466 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),(R Z5260 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2244,(R Z5811 u117 117),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6830 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4464,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1753,Z5478,Z1753,Z1753⟩,⟨Z2438,Z6104,Z2438,Z2438⟩,⟨Z3451,(R Z7005 u31 31),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z7452 u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4702,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1926,Z5614,Z1926,Z1926⟩,⟨Z2723,Z6468,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z318 71),Z4084,(R Z7689 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5027,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5719 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2933 57),Z6752,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,(R Z4372 u93 93),Z493,Z493⟩,⟨(R u62 Z1520 62),Z5283,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2283 76),(R Z5857 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6853 u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,(R Z4514 u102 102),Z687,Z687⟩,⟨Z1791,(R Z5512 u93 93),Z1791,Z1791⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6200 u31 31),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3525,Z7101,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R Z7502 u28 28),(R u65 Z66 65)⟩,⟨Z1049,(R Z4933 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2783 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4116,Z7731,(R u7 Z340 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5208 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2183 u122 122),(R Z5750 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2959 121),Z6778,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4407 u93 93) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5425 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2334,Z5988,Z2334,Z2334⟩,⟨Z3335,(R Z6891 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),Z4559,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1821 52),(R (R Z5537 u93 93) u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2561 52),Z6264,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3613,(R Z7259 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7591 u28 28),Z141⟩,⟨Z1103,(R Z4977 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5668 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,Z6620,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z396 1),Z4232,(R Z7759 u28 28),(R u1 Z396 1)⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨Z2220,Z5780,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6809 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z599,Z4435,Z599,Z599⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z6049,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,(R Z6962 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),Z4603,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1838 52),(R Z5564 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2625,(R Z6328 u80 80),Z2625,Z2625⟩,⟨Z3663,Z7327,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7398 u80 80),(R u65 Z20 65)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨Z1879,(R Z5598 u102 102),Z1879,Z1879⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6424,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z271,Z4063,(R Z7646 u28 28),Z271⟩,⟨Z1191,(R (R Z5008 u102 102) u117 117),Z1191,Z1191⟩,⟨(R (R Z2082 u102 102) u112 112),Z5700,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2908,Z6708,Z2908,Z2908⟩⟩,⟨⟨Z473,Z4339,Z7808,Z473⟩,⟨Z1455,(R Z5265 u102 102),Z1455,Z1455⟩,⟨Z2250,(R Z5824 u117 117),Z2250,Z2250⟩,⟨(R u62 Z3193 62),(R (R Z6839 u28 28) u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z654,Z4476,Z654,Z654⟩,⟨(R Z1760 u102 102),Z5485,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6136 u31 31),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3458,Z7024,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R (R Z7458 u31 31) u80 80),(R u1 Z36 1)⟩,⟨(R u20 Z982 20),(R Z4712 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1933,Z5620,Z1933,Z1933⟩,⟨Z2735,Z6484,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),Z4099,(R Z7696 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z5033,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z5726 u102 102),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4379 u93 93) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5289,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3305 126),Z6859,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4532 u102 102),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1797,(R Z5518 u93 93),Z1797,Z1797⟩,⟨Z2507,Z6216,Z2507,Z2507⟩,⟨Z3531,(R Z7132 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R Z7523 u28 28),(R u65 Z70 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4958,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),(R Z6560 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4200 u93 93),(R (R Z7736 u28 28) u31 31),(R u7 Z344 7)⟩,⟨Z1355,Z5214,Z1355,Z1355⟩,⟨(R Z2188 u122 122),(R Z5757 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2963 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4414 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1663 1),Z5433,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z754 u80 80),Z4570,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1825,(R Z5543 u93 93),Z1825,Z1825⟩,⟨Z2585,Z6276,Z2585,Z2585⟩,⟨Z3617,(R Z7295 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3876,(R Z7596 u28 28),(R Z190 u84 84)⟩,⟨Z1114,Z4983,Z1114,Z1114⟩,⟨Z2024,Z5674,Z2024,Z2024⟩,⟨Z2848,Z6640,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4244,(R Z7767 u28 28),(R u65 Z421 65)⟩,⟨Z1389,(R Z5243 u117 117),Z1389,Z1389⟩,⟨Z2224,Z5786,Z2224,Z2224⟩,⟨(R u121 Z3047 121),Z6814,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,Z4447,Z609,Z609⟩,⟨Z1720,(R Z5459 u102 102),Z1720,Z1720⟩,⟨(R u126 Z2384 126),Z6060,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z6971,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),Z4611,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R Z5575 u93 93),Z1849,Z1849⟩,⟨Z2652,(R Z6348 u80 80),Z2652,Z2652⟩,⟨Z3670,(R Z7334 u31 31),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7417 u80 80),(R u65 Z24 65)⟩,⟨Z943,Z4684,Z943,Z943⟩,⟨Z1895,(R Z5603 u102 102),Z1895,Z1895⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6440,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z294,(R Z4068 u93 93),(R Z7654 u31 31),Z294⟩,⟨(R u20 Z1199 20),Z5013,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2095 57),(R Z5708 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2920,Z6731,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z479 76),(R Z4355 u117 117),Z7826,(R u76 Z479 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5271,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u48 Z2259 48),Z5829,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 Z3198 126),(R Z6843 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z664,Z4490,Z664,Z664⟩,⟨(R Z1764 u102 102),Z5496,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u48 Z2455 48),Z6160,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3501,(R Z7059 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,Z7490,(R u1 Z40 1)⟩,⟨Z1023,Z4723,Z1023,Z1023⟩,⟨Z1940,Z5626,Z1940,Z1940⟩,⟨(R Z2743 u61 61),(R Z6497 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4104,Z7708,(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5044,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2161,(R (R Z5739 u102 102) u117 117),Z2161,Z2161⟩,⟨(R u57 Z2946 57),Z6760,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4386 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1620,(R Z5303 u117 117),Z1620,Z1620⟩,⟨Z2313,(R Z5918 u31 31),Z2313,Z2313⟩,⟨Z3320,Z6865,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4540 u102 102) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1813,(R Z5523 u93 93),Z1813,Z1813⟩,⟨(R u57 Z2518 57),(R Z6236 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,Z7158,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,Z7571,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,(R Z4966 u93 93),Z1080,Z1080⟩,⟨(R u7 Z1996 7),(R Z5657 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),(R Z6577 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4210 u102 102),(R Z7741 u28 28),(R u71 Z366 71)⟩,⟨Z1369,(R Z5222 u93 93),Z1369,Z1369⟩,⟨Z2198,Z5763,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6795,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4424,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1678 1),Z5441,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2348,Z6020,Z2348,Z2348⟩,⟨Z3359,(R Z6933 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u48 Z773 48),Z4580,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u52 Z1830 52),(R Z5549 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6296 u80 80),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3633,Z7307,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R Z7601 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4991 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2041 48),Z5678,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6653,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u93 93),(R Z7781 u31 31),(R u65 Z428 65)⟩,⟨Z1393,Z5248,Z1393,Z1393⟩,⟨Z2236,Z5793,Z2236,Z2236⟩,⟨(R u121 Z3060 121),(R Z6819 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z621,Z4452,Z621,Z621⟩,⟨Z1729,Z5467,Z1729,Z1729⟩,⟨(R u48 Z2402 48),(R Z6068 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨Z859,Z4616,Z859,Z859⟩,⟨Z1857,(R (R Z5581 u93 93) u117 117),Z1857,Z1857⟩,⟨Z2659,(R Z6364 u28 28),Z2659,Z2659⟩,⟨Z3675,(R (R Z7353 u28 28) u31 31),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37413 ok37413)
