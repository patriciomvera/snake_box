import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126450682773515) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 8043744285419708792884) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362699776136) (lf 1035945570495938646) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007251) (lf 828744804740546580) (lf 2007251) (lf 2007251))) (node (node (lf 9887797105876965343236) (lf 136347898544139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 8412724203990356328502) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 1130514566540247052) (lf 14027448525) (lf 14027448525)) (node (lf 3187075) (lf 111062083518506) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 8412724187497681911832) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 1117018059967332410) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305051) (lf 16442982432) (lf 15101305051) (lf 15101305051)) (lf 3391803)) (node (node (lf 10805747853) (lf 918828890439909420) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620096901296) (lf 8412670170690432434248) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 16443277380) (lf 6778560549) (lf 6778560549)) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 1116998270033264704) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10846928735012479320070) (lf 1035926878798266420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 1035953265735155812) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 6494019608349008805910) (lf 2007221) (lf 2007221))) (node (node (lf 1433739) (lf 7822230218754297856024) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 963875879145439290) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1103478675661520916) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 14899675230) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546404981246148614) (lf 810742498040643628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 7822338327135587500096) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1130525563267301412) (lf 69825364451415) (lf 69825364451415)) (lf 3178833)) (node (node (lf 253979) (lf 8486529189186280128556) (lf 253979) (lf 253979)) (node (lf 46734143692867) (lf 1035937873914544200) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365720846502) (lf 16443490398) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918828891312324652))) (node (node (node (lf 11074117765) (lf 112159515197516) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 7379562420672666271798) (lf 12416589989) (lf 12416589989)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577650871) (lf 101165405372442) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 1026904284635545624) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 981896874993221690) (lf 1450159) (lf 1450159)) (node (lf 186922681647124) (lf 1130496975025029142) (lf 186922681647124) (lf 186922681647124)) (lf 3195163)) (node (node (lf 1261025489527685140) (lf 954857684640153644) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9150449853405433594008) (lf 954868682575216704) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1585320401457250336) (lf 1103478677137915946) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277151)) (node (node (lf 15100813465) (lf 900818886352912436) (lf 15100813465) (lf 15100813465)) (node (lf 117111478853765) (lf 1008918475173527628) (lf 117111478853765) (lf 117111478853765)) (node (lf 827469) (lf 6494019600652427411464) (lf 827469) (lf 827469)) (lf 864790088797028363))) (node (node (node (lf 13490004101) (lf 1117015860944044043) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 7822338321638029361206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 134699302060040) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 111061680865316) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 900803495471939608) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1026938369496236090) (lf 12148170915) (lf 12148170915)) (node (lf 16577650839) (lf 1130511268944838682) (lf 16577650839) (lf 16577650839)) (lf 3309863)) (node (node (lf 828750302635278472) (lf 864785693569187884) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959873583) (lf 9150593972437638709312) (lf 3959873583) (lf 3959873583)) (node (lf 6913024067) (lf 16845766704) (lf 6913024067) (lf 6913024067)) (lf 3482023)) (node (node (lf 12013854883) (lf 9150449850652492824628) (lf 12013854883) (lf 12013854883)) (node (lf 15503909065) (lf 8412724220483030745172) (lf 15503909065) (lf 15503909065)) (node (lf 16040730801) (lf 828755799320117260) (lf 16040730801) (lf 16040730801)) (lf 1035927976698888203)))) (node (node (node (node (lf 548899) (lf 136347495383051) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 963869284760207412) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 8486529214475047567450) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 90169885884436) (lf 2023635) (lf 2023635))) (node (node (lf 11610988677) (lf 7084324427007554584600) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 8486529194683838267446) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556937) (lf 1130525561656688652) (lf 123709085556937) (lf 123709085556937)) (node (lf 3318163) (lf 130853293113386) (lf 3318163) (lf 3318163))) (node (node (lf 12147957909) (lf 1026904285038542872) (lf 12147957909) (lf 12147957909)) (node (lf 11437512780695877238806) (lf 126452293746746) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 137999447556128) (lf 15101305045) (lf 15101305045)) (lf 3277119)) (node (node (lf 12684796045) (lf 954857686116761644) (lf 12684796045) (lf 12684796045)) (node (lf 9445602263833815416992) (lf 8265105225299742343240) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134155788370084) (lf 1130517869235929162) (lf 134155788370084) (lf 134155788370084)) (lf 774702708119928856))) (node (node (node (lf 2483101701) (lf 1035937872303685643) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 864791188308705334) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 125352782151780) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 12349259798) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 8486313005409049673752) (lf 1187857) (lf 1187857)) (node (lf 1071953480082866342) (lf 1035933474257109050) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430150867) (lf 1103489670777962516) (lf 14430150867) (lf 14430150867)) (node (lf 3244303) (lf 13154189380) (lf 3244303) (lf 3244303))) (node (node (lf 118209782161559) (lf 7084369473998944649260) (lf 118209782161559) (lf 118209782161559)) (node (lf 136902151184567) (lf 8412634137495366893632) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658223678075989245982) (lf 1130496976098770982) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829)) (node (node (lf 778271) (lf 1035922479409578028) (lf 778271) (lf 778271)) (node (lf 55531042086981) (lf 954875278302806092) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 16443621486) (lf 66527500738633) (lf 66527500738633)) (lf 1008900883859898412))) (node (node (node (lf 13221798021) (lf 116556688949255) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 8043645207327418089526) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990904631520952460) (lf 1130496974085505032) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 93469226123296) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14026940553) (lf 83571339903000) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 112157300195386) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 1130514567211335702) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326235)) (node (node (lf 84122774184073) (lf 1026915279751823404) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 8486466149786613104704) (lf 12953559221) (lf 12953559221)) (node (lf 123709890896033) (lf 1130517867088445482) (lf 123709890896033) (lf 123709890896033)) (lf 3408225)) (node (node (lf 123708011454617) (lf 1035926877187293236) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311429) (lf 1026932873683042380) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324327) (lf 122054918258696) (lf 69826438324327) (lf 69826438324327)) (lf 1116991671687872523))) (node (node (node (lf 900803498022609028) (lf 125353654567012) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 94569476931722) (lf 918834386655871030) (lf 94569476931722) (lf 94569476931722)) (node (lf 1827023) (lf 1130485979237498892) (lf 1827023) (lf 1827023)) (node (lf 2007229) (lf 6494019617145101828134) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 9150503878454858579992) (lf 12013756563) (lf 12013756563)) (node (lf 819754100241744018) (lf 1008926169741606970) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275530) (lf 1130525562596212762) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 10404224882845061103626) (lf 7896107278036934131756) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8523276335) (lf 9150611986836148224064) (lf 8523276335) (lf 8523276335)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 8412616116499787612212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663258818) (lf 9150611997831264501844) (lf 126457663258818) (lf 126457663258818)) (node (lf 15973613744) (lf 8781415867995595816972) (lf 15973613744) (lf 15973613744)) (lf 100064014286859)))) (node (node (node (node (lf 1335429) (lf 918839886428602432) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 981883683269722164) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1035947769519194202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 111060607123476) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 8412490000317058220056) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 1035927976967716918) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 1103464382010146836) (lf 15101206729) (lf 15101206729)) (node (lf 3178761) (lf 114361021104176) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 1116976278525526040) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 7822320312737077985344) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 1130496975964553252) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 990895282853200020) (lf 963864885371519020) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161584323) (lf 981894678385999944) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 138002266128458) (lf 61029942616103) (lf 61029942616103)) (lf 1116976279800709144))) (node (node (node (lf 2483200005) (lf 1008918476045942860) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 963870381587251254) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996941) (lf 1117019159881777254) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 10067181590) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 819738698957897752) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 954873077803057210) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 1130525562193559572) (lf 14698602707) (lf 14698602707)) (node (lf 3227925) (lf 13556842570) (lf 3227925) (lf 3227925))) (node (node (lf 963870386017198226) (lf 8043600165833586163756) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526453) (lf 918839885556187200) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373654) (lf 1103496269055787046) (lf 123160269373654) (lf 123160269373654)) (lf 3359063)) (node (node (lf 53328528744465) (lf 94566456573996) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571876035) (lf 8486466156383682871372) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960523) (lf 1130534363252768862) (lf 7449960523) (lf 7449960523)) (lf 94567328989228))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 101166882275464) (lf 864791191127326774) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 1103489669972656136) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410315284664) (lf 122056528871456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7674638256168252833928) (lf 8043645190834743672856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450129) (lf 1008922871206674490) (lf 1450129) (lf 1450129)) (node (lf 1098999269653250196) (lf 1130525562327777302) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277089)) (node (node (lf 101715094462601) (lf 94566456180780) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548469) (lf 8265123235300205346880) (lf 1548469) (lf 1548469)) (node (lf 1153045214564941984) (lf 134701583761450) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391845)) (node (node (lf 6644080675) (lf 7527136372163099492404) (lf 6644080675) (lf 6644080675)) (node (lf 8412634141899923931268) (lf 1117004865827848268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438291535) (lf 6272568601973985820684) (lf 69826438291535) (lf 69826438291535)) (lf 100059450884107))) (node (node (node (lf 352267) (lf 125352782102539) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 954863183674900534) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 1130493675819008012) (lf 44535523156041) (lf 44535523156041)) (node (lf 1720444884563640414) (lf 130853024677926) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 29138736029715) (lf 954846692342661144) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347742228) (lf 119855223881786) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 1130494776672829472) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 14698111123) (lf 7822338316140471222316) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1035933475868033088) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 138002669437008) (lf 15504007331) (lf 15504007331)) (lf 3449251)) (node (node (lf 55528894275589) (lf 7896125296833490157620) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 1117009264277127252) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 12349177868) (lf 974899) (lf 974899)) (lf 105562444922938)))) (node (node (node (node (lf 1597579) (lf 1035933474257109003) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1008905281033994292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 8486529217773582450784) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 8191048005539336503318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 6715425574329711493144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 385063) (lf 1116992771602710582) (lf 385063) (lf 385063)) (node (lf 8265082710607389065360) (lf 1103472078591655956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326217) (lf 13154844740) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8412616123096857378880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 138001058660388) (lf 69825498701915) (lf 69825498701915)) (lf 3293515)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 1026930673317609544) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 1130525566220091472) (lf 16040911075) (lf 16040911075)) (lf 94561892663303))) (node (node (node (lf 10000343173) (lf 112159515033676) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 1035927976698921014) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 1130485978969063432) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130775) (lf 6494019610548032061466) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 864774695634288664) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430800) (lf 1026930672914726970) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 1130488178931875862) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 15972810856) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 819749698637578284) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 8412670166292385923136) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 10625756967207516225552) (lf 8412535051706494795828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747322053) (lf 9150566957436944203852) (lf 117111747322053) (lf 117111747322053)) (node (lf 13355938164155175485482) (lf 81372987424776) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94566456066059))) (node (node (node (lf 9740205143286557491204) (lf 119855223881735) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 8265042165009354391606) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1130517864806744072) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 93469494558756) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 864774698452910104) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1117009263874179130) (lf 3959857203) (lf 3959857203)) (node (lf 1540295949585891350) (lf 1130494776270176282) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3162407)) (node (node (lf 101715631349897) (lf 8043645201829859950636) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523358267) (lf 981890280339488832) (lf 8523358267) (lf 8523358267)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683)) (lf 3342697)) (node (node (lf 11476967587) (lf 8265006135112823734324) (lf 11476967587) (lf 11476967587)) (node (lf 14430052547) (lf 8265105231896812109908) (lf 14430052547) (lf 14430052547)) (node (lf 16040911023) (lf 828752500785184780) (lf 16040911023) (lf 16040911023)) (lf 918834388870463542))) (node (node (node (lf 1400971) (lf 136347495776267) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 963870382929657910) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 1103478675124649996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105569) (lf 8781442906086034505770) (lf 2105569) (lf 2105569))) (node (node (lf 46732801122309) (lf 963853890255241240) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759972) (lf 1117015860944044090) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 138001058627616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506485)) (node (node (lf 12684894363) (lf 8412634126500250615852) (lf 12684894363) (lf 12684894363)) (node (lf 106115288670369) (lf 8412634141893413404744) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139264549) (lf 16443179112) (lf 57731139264549) (lf 57731139264549)) (lf 3187075)) (node (node (lf 11611185315) (lf 918833287144243252) (lf 11611185315) (lf 11611185315)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 1666396739890462770) (lf 114358605185036) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 119856096297018))))) (node (node (node (node (node (lf 286725) (lf 7114014727) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 8265105214304626065460) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 117656200757334) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 82473304375316) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 136348771008632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580123812) (lf 8486511180285328752694) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573321) (lf 1130517865075179532) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 909820590197129258) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 8486511163792654336024) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 125352782102586) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 16845635616) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 12684894357) (lf 7896161321232462676012) (lf 12684894357) (lf 12684894357)) (node (lf 1153027620096901280) (lf 954873079279550536) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 13134550210374361710628) (lf 16845930564) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408255))) (node (node (node (lf 1089541) (lf 105561572507659) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1116991671688314932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 9150621013826612281444) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 93468555034646) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 7896017195049270280216) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 981890277923356730) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 1130500273425743892) (lf 5839151171) (lf 5839151171)) (node (lf 3293453) (lf 1507432) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 9150395803058917769260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 7896125303430559924288) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451407) (lf 134701181108260) (lf 69825364451407) (lf 69825364451407)) (lf 3293521)) (node (node (lf 6375596059) (lf 1026915280154820652) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1117002666804592712) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 16846143582) (lf 66527500755045) (lf 66527500755045)) (lf 954857688331354156))) (node (node (node (lf 13221601413) (lf 1026937269984591879) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 7527136373262611120182) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989769924) (lf 1103473177297993736) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117028512710705334) (lf 114359544709146) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14026940557) (lf 1035911484024504344) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 1008918473160097850) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244315)) (node (node (lf 1261025489527685128) (lf 963864884029112364) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959840811) (lf 8043744292016778559552) (lf 3959840811) (lf 3959840811)) (node (lf 193520556703776) (lf 1130500274902138922) (lf 193520556703776) (lf 193520556703776)) (lf 3318163)) (node (node (lf 12953329809) (lf 918833285130829876) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 8486529206778466173004) (lf 125907571875973) (lf 125907571875973)) (node (lf 827437) (lf 12349145096) (lf 827437) (lf 827437)) (lf 1026919677798285323))) (node (node (node (lf 10268844169) (lf 1117015862219309152) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 7896125297933001785398) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 137997836943368) (lf 1695947) (lf 1695947)) (node (lf 2105565) (lf 114360215797796) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 900803496814116888) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 1035945568885194810) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 1130514567479771162) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162411)) (node (node (lf 828750302635262088) (lf 9150449846254446313516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523309111) (lf 1008911878103760960) (lf 8523309111) (lf 8523309111)) (node (lf 6913024035) (lf 1103503966308384816) (lf 6913024035) (lf 6913024035)) (lf 3359091)) (node (node (lf 15235080355) (lf 864790092957876276) (lf 15235080355) (lf 15235080355)) (node (lf 15503909059) (lf 1008922871877861460) (lf 15503909059) (lf 15503909059)) (node (lf 17248690353) (lf 7453250294686092181516) (lf 17248690353) (lf 17248690353)) (lf 100062672109579)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959418) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 8265123228703135580212) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1026940568922259546) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 93468420816916) (lf 2023603) (lf 2023603))) (node (node (lf 13758472325) (lf 7379472332187444281368) (lf 13758472325) (lf 13758472325)) (node (lf 846773498580074636) (lf 1026920777712959542) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 134699570495500) (lf 14027432137) (lf 14027432137)) (node (lf 3416479) (lf 12349472816) (lf 3416479) (lf 3416479))) (node (node (lf 14295441557) (lf 9150611964845915668504) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957911) (lf 136347495776314) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 1130534359092019232) (lf 15101305037) (lf 15101305037)) (lf 3309887)) (node (node (lf 14832279693) (lf 9150539918246993887276) (lf 14832279693) (lf 14832279693)) (node (lf 5033730115) (lf 8412679177889687191624) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 16443326538) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 83572212318232))) (node (node (node (lf 4630585349) (lf 109958276907015) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 900819985864540214) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 1117018060370149476) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 111060741341206) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 810731502924365848) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 105560230330426) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1130514567077117972) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 130855037943876) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 7379517379178834346028) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 8486421113790339317824) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 1130500274633703462) (lf 123710025195735) (lf 123710025195735)) (lf 3424597)) (node (node (lf 1318945) (lf 9150620983040286703660) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 9150539935839179931724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 16846274670) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1026915282369413164))) (node (node (node (lf 73735) (lf 116557561708628) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 8265006136212335362102) (lf 101166882275492) (lf 101166882275492)) (node (lf 990906280989720716) (lf 1130500272620437512) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 25233924214) (lf 12349341728) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879587985) (lf 7379562404179991855128) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 1117004865827602490) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364884) (lf 1130517865746268182) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178785)) (node (node (lf 101715094462613) (lf 1035922479140782124) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 963875880487796800) (lf 12953559213) (lf 12953559213)) (node (lf 141302345375905) (lf 16443064362) (lf 141302345375905) (lf 141302345375905)) (lf 3440993)) (node (node (lf 1008911880453030032) (lf 98963160514612) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377182341) (lf 1035940071595622476) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076833839) (lf 9127657480) (lf 61030076833839) (lf 61030076833839)) (lf 1116991672963498036))) (node (node (node (lf 1138699) (lf 1117018059967332363) (lf 1138699) (lf 1138699)) (node (lf 95668988559498) (lf 918834387998048310) (lf 95668988559498) (lf 95668988559498)) (node (lf 1958095) (lf 1130488178260787212) (lf 1958095) (lf 1958095)) (node (lf 1810621) (lf 12349390886) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 918817895323631640) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1026940568519524410) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 137999044902938) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 10404368998033136959498) (lf 8412616112101741101100) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523276319) (lf 1026926276613275712) (lf 8523276319) (lf 8523276319)) (node (lf 15369789635) (lf 134703329247300) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 1351717) (lf 900818888634728500) (lf 1351717) (lf 1351717)) (node (lf 126458200129730) (lf 1026937271729553492) (lf 126458200129730) (lf 126458200129730)) (node (lf 140753461969072) (lf 828759097855049740) (lf 140753461969072) (lf 140753461969072)) (lf 100064887291958)))) (node (node (node (node (lf 1597573) (lf 1026926274868150279) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 8412724202890844700724) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1117012562409242714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 114359142055956) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 774702705905336344) (lf 647185) (lf 647185)) (node (lf 401455) (lf 1035927978309894198) (lf 401455) (lf 401455)) (node (lf 123709085524113) (lf 1130485979774369812) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 122057602613296) (lf 3211529) (lf 3211529))) (node (node (lf 14295670933) (lf 83571340296216) (lf 14295670933) (lf 14295670933)) (node (lf 828762948696850582) (lf 7896107289032050409536) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810637) (lf 1103478676735262756) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 990895282853200012) (lf 963864886713696300) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15235326147) (lf 1008916274808094792) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012188368994) (lf 1130534361910591562) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 83572212875288))) (node (node (node (lf 4630683653) (lf 1026932871938015239) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 981884780365168694) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436448837) (lf 136347898544234) (lf 5436448837) (lf 5436448837)) (node (lf 7986798647) (lf 130851950936086) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 7084369463003828371480) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430828) (lf 963880277192015930) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134467) (lf 134700107366420) (lf 14430134467) (lf 14430134467)) (node (lf 3162391) (lf 130855440597066) (lf 3162391) (lf 3162391))) (node (node (lf 117659959230615) (lf 8412535047308448284716) (lf 117659959230615) (lf 117659959230615)) (node (lf 106115288703129) (lf 7896161332227578953792) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160269373646) (lf 1130517866820010022) (lf 123160269373646) (lf 123160269373646)) (lf 3408215)) (node (node (lf 53330676293657) (lf 1116987274044571692) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289283) (lf 963882477557563468) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960491) (lf 134706147213416) (lf 7449960491) (lf 7449960491)) (lf 1116987273641295883))) (node (node (node (lf 9739988966106397196292) (lf 119856096428122) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882259080) (lf 9150449851752004452406) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 10738270240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 8265006119719660945432) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 1026937269984591930) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 88520954912905) (lf 7527136367765052981292) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548461) (lf 8412697187890150195264) (lf 1548461) (lf 1548461)) (node (lf 9445746397716005126304) (lf 138000118644778) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457383)) (node (node (lf 2886000675) (lf 7822284277342989189172) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 112158642618444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 82472767504396) (lf 69826438291503) (lf 69826438291503)) (lf 100064886734902))) (node (node (node (lf 614411) (lf 126450951569419) (lf 614411) (lf 614411)) (node (lf 3288703019) (lf 954863185017077814) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412361) (lf 1130494775330652172) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105593) (lf 828759099868315690) (lf 2105593) (lf 2105593))) (node (node (lf 46732801122323) (lf 8043744270026546003992) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740197) (lf 1026943867054456890) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 1130496975696117792) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 119857170497674) (lf 7896125292435443646508) (lf 119857170497674) (lf 119857170497674)) (node (lf 4362477601) (lf 1116998268758081600) (lf 4362477601) (lf 4362477601)) (node (lf 1035953273856082082) (lf 2007224) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473785)) (node (node (lf 10773132750418740527108) (lf 8043699249423435006004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 8412697199984778100822) (lf 57729796874309) (lf 57729796874309)) (node (lf 811091) (lf 107761535320076) (lf 811091) (lf 811091)) (lf 112159514787898)))) (node (node (node (node (lf 1335443) (lf 105560230330375) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8486529193584326639668) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1026943867457142880) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 828750302432985110) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 810731499703140376) (lf 1187979) (lf 1187979)) (node (lf 909359) (lf 900825483422728250) (lf 909359) (lf 909359)) (node (lf 1728595) (lf 1130493676355878932) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 13557497930) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 8043591158634331406380) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685179542) (lf 8486403099391829803072) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825498701911) (lf 1103492970386636836) (lf 69825498701911) (lf 69825498701911)) (lf 3342667)) (node (node (lf 2214846487) (lf 981879285223211052) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 9150611991234194735176) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 134704133898320) (lf 16577847527) (lf 16577847527)) (lf 94567328596012))) (node (node (node (lf 11074084997) (lf 1117004865827602443) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 100062672142390) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301387) (lf 1130488177992351752) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130743) (lf 93468823470106) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 918817891968040984) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 1035937872303685690) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1130491477466808342) (lf 1744981) (lf 1744981)) (lf 3408153)) (node (node (lf 13745439023113) (lf 864785690750566444) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 8486457142587358347328) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 134701315325990) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 87046201075363972919787536) (lf 819754095341912116) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840344261) (lf 981896877409255500) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 82472499068936) (lf 876645) (lf 876645)) (lf 94567329153068))) (node (node (node (lf 9740205143287027277830) (lf 119856096591962) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 8412616117599299239990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 16442785800) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 828759099465662500) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 864774699795087384) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 116556688949306) (lf 3959873587) (lf 3959873587)) (node (lf 1540295950055694358) (lf 1130496975293464602) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3211559)) (node (node (lf 720660063086346376) (lf 8265006130714777223212) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523358263) (lf 8412724209487914467392) (lf 8523358263) (lf 8523358263)) (node (lf 6913040483) (lf 1130514568956166192) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 12013838499) (lf 8412580087702768582708) (lf 12013838499) (lf 12013838499)) (node (lf 15503794371) (lf 8412679184486756958292) (lf 15503794371) (lf 15503794371)) (node (lf 131407076245678) (lf 90169349013516) (lf 131407076245678) (lf 131407076245678)) (lf 963870385144250422))) (node (node (node (lf 1663115) (lf 136348770959466) (lf 1663115) (lf 1663115)) (node (lf 3288703013) (lf 963870384271835190) (lf 3288703013) (lf 3288703013)) (node (lf 12396576851988690042896) (lf 1130500272888872972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105537) (lf 12349423658) (lf 2105537) (lf 2105537))) (node (node (lf 10182836929063844724740) (lf 963853891597418520) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 123153758814266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 1130511269347491872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522869)) (node (node (lf 10403094669) (lf 8486421102795223040044) (lf 10403094669) (lf 10403094669)) (node (lf 141300197695649) (lf 918844282260521032) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258181) (lf 16845832296) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 12148056227) (lf 8412670159695316156468) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 1026938369899003990) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 122055186694156) (lf 2023669) (lf 2023669)) (lf 123154631229498))))) (node (node (node (node (node (lf 286739) (lf 7114014731) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 8412679166894570913844) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 8412724223781565628506) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 828750302298767380) (lf 2056439) (lf 2056439))) (node (node (lf 9887797121270128132100) (lf 6641602569237720039448) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 792728653582860428) (lf 1008906379203444790) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448521) (lf 16442818572) (lf 14027448521) (lf 14027448521)) (node (lf 3260675) (lf 114360618450986) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283283) (lf 1008889887871205400) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 126450951569466) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853197) (lf 1103503965234642976) (lf 14832853197) (lf 14832853197)) (lf 3211583)) (node (node (lf 12684894349) (lf 8265096202707324796972) (lf 12684894349) (lf 12684894349)) (node (lf 1153027620096835744) (lf 9150539933640156676168) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 125909316706469) (lf 1103503967650562116) (lf 125909316706469) (lf 125909316706469)) (lf 3441023))) (node (node (node (lf 872488965) (lf 1026930672914726919) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 98964503085108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981896882577490058) (lf 1035953267077333092) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 8191120063133374562326) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 8264952076524132401176) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1008911876090232890) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 134702523645972) (lf 5839151123) (lf 5839151123)) (node (lf 3162383) (lf 15973417070) (lf 3162383) (lf 3162383))) (node (node (lf 100615582834835) (lf 810742499382820908) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297269) (lf 8043699256020504772672) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451359) (lf 1103512761596231716) (lf 69825364451359) (lf 69825364451359)) (lf 3342673)) (node (node (lf 253975) (lf 9150611975841031946284) (lf 253975) (lf 253975)) (node (lf 55530505183301) (lf 109959619362888) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 2007144) (lf 57731273498697) (lf 57731273498697)) (lf 963864887586111532))) (node (node (node (lf 11074183301) (lf 1035944469373550603) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 7822284278442500816950) (lf 12416491657) (lf 12416491657)) (node (lf 936861435992506508) (lf 1130494775062216712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 122056126218266) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 83569997725720) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 1026932871938015290) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 134702523662358) (lf 186922681532436) (lf 186922681532436)) (lf 3277083)) (node (node (lf 1261025489527668744) (lf 981879282807029804) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959775259) (lf 8265105220901695832128) (lf 3959775259) (lf 3959775259)) (node (lf 123710025113761) (lf 138001058709546) (lf 123710025113761) (lf 123710025113761)) (lf 3342687)) (node (node (lf 15100813457) (lf 1008905279020417076) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 1026932872340865100) (lf 125908377247941) (lf 125908377247941)) (node (lf 630829) (lf 107761266884616) (lf 630829) (lf 630829)) (lf 1035926877187244043))) (node (node (node (lf 13490069641) (lf 123154631475296) (lf 13490069641) (lf 13490069641)) (node (lf 783720904639398026) (lf 8412634131997808754742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1103512759717183496) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 11006705700) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 8412634115505134338072) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 117654858416186) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1130517866014703642) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 1269787) (lf 864785694911365164) (lf 1269787) (lf 1269787)) (node (lf 8523309103) (lf 8486529200181396406336) (lf 8523309103) (lf 8523309103)) (node (lf 7181459523) (lf 1130525564072607792) (lf 7181459523) (lf 7181459523)) (lf 3391859)) (node (node (lf 12013887651) (lf 7896107282434980642868) (lf 12013887651) (lf 12013887651)) (node (lf 15503909071) (lf 8486529211176512684116) (lf 15503909071) (lf 15503909071)) (node (lf 17181819088) (lf 93467883945996) (lf 17181819088) (lf 17181819088)) (lf 100064887128118)))) (node (node (node (node (lf 1138821) (lf 8456192011) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 8412697181293080428596) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 9150612001129799385178) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 96766955749396) (lf 2056419) (lf 2056419))) (node (node (lf 13758734477) (lf 7527046284777389129752) (lf 13758734477) (lf 13758734477)) (node (lf 1433647) (lf 9150611981338590085174) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 137998105378828) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 107763951239216) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235077) (lf 1026904286380720152) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 8456585274) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 1103473179177041956) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 846764701211852940) (lf 954857687458938924) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1614019) (lf 963880278534307912) (lf 1614019) (lf 1614019)) (node (lf 134155788124324) (lf 16845979722) (lf 134155788124324) (lf 134155788124324)) (lf 954846693215076376))) (node (node (node (lf 1409392645) (lf 109960491778120) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 918834384642457654) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 1117019159479009382) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 114359276273686) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 9150395792063801491480) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 1116998268757737530) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1130517865612050452) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 114362765934666) (lf 3293455) (lf 3293455))) (node (node (lf 100065759912082) (lf 7527091331768779194412) (lf 100065759912082) (lf 100065759912082)) (node (lf 16711622839) (lf 918839884214009920) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 138001058676774) (lf 123710025195727) (lf 123710025195727)) (lf 3490133)) (node (node (lf 53328528793625) (lf 1035922480751755308) (lf 53328528793625) (lf 53328528793625)) (node (lf 112713432342723) (lf 954875279644983372) (lf 112713432342723) (lf 112713432342723)) (node (lf 1621361843598311496) (lf 134705073422430) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 1035922479140667403))) (node (node (node (lf 188423) (lf 1035945568885194763) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 8412580088802280210486) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 134702523547656) (lf 1695823) (lf 1695823)) (node (lf 25233924200) (lf 111061412429856) (lf 25233924200) (lf 25233924200))) (node (node (lf 14027071633) (lf 7822284261949826400280) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 112158642372666) (lf 11879686289) (lf 11879686289)) (node (lf 1098995421161226388) (lf 16442900502) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211553)) (node (node (lf 88520954929289) (lf 94565114003500) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581245) (lf 9150548936441364922432) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942032) (lf 16845717546) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490145)) (node (node (lf 1335331) (lf 98964502691892) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 9150621000632472748108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324303) (lf 130851011411976) (lf 69826438324303) (lf 69826438324303)) (lf 98964502642699))) (node (node (node (lf 106507) (lf 1117018061242564708) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8412670160794827784246) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1130491476795719692) (lf 16040845519) (lf 16040845519)) (node (lf 1153058959936684220) (lf 114360350015526) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 7748434236364146507923) (lf 8412670144302153367576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 119853881704506) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224209946) (lf 1130534358689366042) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178801)) (node (node (lf 10404369013426501148682) (lf 900814490588217388) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11732417493144888000542) (lf 1035933474525855808) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 55528894275619) (lf 900818889976905780) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200178888) (lf 1035944470984310868) (lf 126458200178888) (lf 126458200178888)) (node (lf 17181573296) (lf 96766418878476) (lf 17181573296) (lf 17181573296)) (lf 105557411708935)))) (node (node (node (node (lf 1204363) (lf 1026926274868150283) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 8486511179185817124916) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 119855224012890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 130851816718356) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 9150359763266782461976) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1116992771199942710) (lf 3154468903) (lf 3154468903)) (node (lf 14027399313) (lf 1130488178797658132) (lf 14027399313) (lf 14027399313)) (node (lf 3227913) (lf 11812012080) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 810742494819418156) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986675685277862) (lf 8043681241621995257920) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 990895282450497676) (lf 8412697176895033917484) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1663171) (lf 1008916276150272072) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 16443375696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 810742500255236140))) (node (node (node (lf 4630814725) (lf 1026932871938015243) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1008906378532044854) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 1130480481410842632) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 6272631660065350516762) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 819738702179123224) (lf 5435957257) (lf 5435957257)) (node (lf 1369121227842879504) (lf 981894675969933370) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 137998642249748) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 130855843250256) (lf 3227927) (lf 3227927))) (node (node (lf 117659959222418) (lf 8486322023603420708908) (lf 117659959222418) (lf 117659959222418)) (node (lf 12416622745) (lf 8043735284817523802176) (lf 12416622745) (lf 12416622745)) (node (lf 123160269340878) (lf 16443031590) (lf 123160269340878) (lf 123160269340878)) (lf 3424599)) (node (node (lf 53330676293649) (lf 819754092120686644) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311491) (lf 8412697194487219961932) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181262891) (lf 6272523563778688778248) (lf 7181262891) (lf 7181262891)) (lf 1116987274916986924))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111563) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 7896107283534492270646) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130514566271811592) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 130852622024736) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1543675923) (lf 8412580072309605793816) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1035944469373550650) (lf 1466419) (lf 1466419)) (node (lf 1540295950055694418) (lf 1130491477735243802) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3227941)) (node (node (lf 101715631349909) (lf 7822284272944942678060) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362559543) (lf 981890278997311552) (lf 4362559543) (lf 4362559543)) (node (lf 1153045214564843680) (lf 1130534359763107882) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178857)) (node (node (lf 3422871587) (lf 7896071253637961613364) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 1117004866230616140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538181550126) (lf 6272586616372495335436) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 864791188308672523))) (node (node (node (lf 1155211) (lf 1117019159478976523) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 8412679167994082541622) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1103475376589717516) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 7453277332776530870314) (lf 17249018081) (lf 17249018081))) (node (node (lf 29138736029701) (lf 8265105198911463276568) (lf 29138736029701) (lf 29138736029701)) (node (lf 101716973740181) (lf 1035951066443415610) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 1130500274231050272) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 10805797013) (lf 8043699245025388494892) (lf 10805797013) (lf 10805797013)) (node (lf 175926222913568) (lf 105561572851776) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 2056376) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 10773348927599370608674) (lf 8265060178308352278580) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729259970569) (lf 981902374967394390) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 111060070252556) (lf 811059) (lf 811059)) (lf 116557561364538)))) (node (node (node (node (lf 1597587) (lf 105560230330379) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1026919678201331764) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 1026943868799320160) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 87970996813846) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 7084360455804573614104) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 918839882200645690) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 111063023288394) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 8264952087519248678956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107986125593821334) (lf 900825485704495168) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701903) (lf 1130514568150859812) (lf 69825498701903) (lf 69825498701903)) (lf 3391821)) (node (node (lf 270367) (lf 1008900881645305900) (lf 270367) (lf 270367)) (node (lf 15235375299) (lf 1026930674659786824) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1103512764549021776) (lf 135805726941351) (lf 135805726941351)) (lf 918828887084204039))) (node (node (node (lf 13221568645) (lf 1117004867103031372) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1116992771199549494) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 1130491476527284232) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781975) (lf 12349292570) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 963853888912834584) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 109958276907066) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1130493676490096662) (lf 46734814781461) (lf 46734814781461)) (lf 3490073)) (node (node (lf 18143619768329) (lf 900814488306401324) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184537) (lf 954868681233039424) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556818512) (lf 137999850209318) (lf 193520556818512) (lf 193520556818512)) (lf 3473755)) (node (node (lf 10805780625) (lf 819754096684089396) (lf 10805780625) (lf 10805780625)) (node (lf 112713432342661) (lf 8412724216084984234060) (lf 112713432342661) (lf 112713432342661)) (node (lf 876621) (lf 87970057289736) (lf 876621) (lf 876621)) (lf 819754091852234763))) (node (node (node (lf 9731907717) (lf 1035951066443415563) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 900819988146356278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712335) (lf 16845438984) (lf 1712335) (lf 1712335)) (node (lf 2056413) (lf 96768029491236) (lf 2056413) (lf 2056413))) (node (node (lf 10403094675) (lf 7527172385566955733016) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 981902372551442490) (lf 3959840803) (lf 3959840803)) (node (lf 14430134423) (lf 1130500273828397082) (lf 14430134423) (lf 14430134423)) (lf 3227943)) (node (node (lf 828750302635278484) (lf 8412580083304722071596) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8523358255) (lf 8486511185782886891584) (lf 8523358255) (lf 8523358255)) (node (lf 7181475939) (lf 1130517867491098672) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 15235063971) (lf 8486367063997741006900) (lf 15235063971) (lf 15235063971)) (node (lf 14430101705) (lf 8265123246295321624660) (lf 14430101705) (lf 14430101705)) (node (lf 17248936145) (lf 6272640659568023879692) (lf 17248936145) (lf 17248936145)) (lf 981884783653765174))) (node (node (node (lf 1155085) (lf 8456585227) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 981884781439172662) (lf 3288702989) (lf 3288702989)) (node (lf 12396644407632502292496) (lf 138001058463756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17248821441) (lf 101166479114282) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268876947) (lf 8265123213309972791320) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 1035953265466703930) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 1130514567882424352) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359031)) (node (node (lf 12684845205) (lf 918828889097732140) (lf 12684845205) (lf 12684845205)) (node (lf 141300197630113) (lf 9150503904843137646664) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258149) (lf 134706147819630) (lf 7047258149) (lf 7047258149)) (lf 3416479)) (node (node (lf 15369281699) (lf 954862084163272756) (lf 15369281699) (lf 15369281699)) (node (lf 14027399305) (lf 1026938371241181270) (lf 14027399305) (lf 14027399305)) (node (lf 2056437) (lf 9396092940) (lf 2056437) (lf 2056437)) (lf 125351036928011))))) (node (node (node (node (node (lf 548883) (lf 9329000506) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 963869283418030132) (lf 11611185285) (lf 11611185285)) (node (lf 58829174317131) (lf 1008926171754922074) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023651) (lf 87970862596116) (lf 2023651) (lf 2023651))) (node (node (lf 13758505101) (lf 774702702684110872) (lf 13758505101) (lf 13758505101)) (node (lf 846773498580123788) (lf 1008906380545622070) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206735) (lf 16845471756) (lf 15101206735) (lf 15101206735)) (node (lf 3293443) (lf 122057199960106) (lf 3293443) (lf 3293443))) (node (node (lf 10268876933) (lf 8486529178191163850776) (lf 10268876933) (lf 10268876933)) (node (lf 3691307031) (lf 1117019159478976570) (lf 3691307031) (lf 3691307031)) (node (lf 1810651) (lf 1130525562998865952) (lf 1810651) (lf 1810651)) (lf 3244351)) (node (node (lf 14832377997) (lf 8412670155297269645356) (lf 14832377997) (lf 14832377997)) (node (lf 1153027619828400288) (lf 954873080621727816) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 134155788370116) (lf 1130525565414785092) (lf 134155788370116) (lf 134155788370116)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 1026930672914726923) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1116991672091082804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982089117834) (lf 1117018059967381604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 96767089967126) (lf 8121147495) (lf 8121147495))) (node (node (lf 113261375783050) (lf 8412526029114077249560) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040452263) (lf 1026926274868150330) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 138001058529300) (lf 6107586627) (lf 6107586627)) (node (lf 3211535) (lf 122058944790596) (lf 3211535) (lf 3211535))) (node (node (lf 118207768879251) (lf 819749694074175532) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 8265060184905422045248) (lf 12953526455) (lf 12953526455)) (node (lf 105785658228184424664121374) (lf 1130534359360454692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375445)) (node (node (lf 6375596055) (lf 1026915281496997932) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 8265096220299510841420) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 2056296) (lf 66527500755017) (lf 66527500755017)) (lf 981879286095626284))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 7896071254737473241142) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989769868) (lf 1103475376321282056) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 206716307161192) (lf 10335617050) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879456905) (lf 1116976278525132824) (lf 11879456905) (lf 11879456905)) (node (lf 1450157) (lf 1035940071326974010) (lf 1450157) (lf 1450157)) (node (lf 117112149942421) (lf 138001058545686) (lf 117112149942421) (lf 117112149942421)) (lf 3293467)) (node (node (lf 88520954929301) (lf 1008900880973905964) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414162721943142426) (lf 8412679173491640680512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490593) (lf 1130514568553513002) (lf 141302345490593) (lf 141302345490593)) (lf 3375457)) (node (node (lf 15101075617) (lf 1026919677798334516) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 9150611993433217990732) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 111059801817096) (lf 1957999) (lf 1957999)) (lf 98965375500340))) (node (node (node (lf 13490135177) (lf 1035953265466703883) (lf 13490135177) (lf 13490135177)) (node (lf 95669055742090) (lf 8486421108292781178934) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 1130534357481406472) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 130852890460196) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 8486421091800106762264) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 117656200593466) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 16845586458) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 50031738740763) (lf 7527172396562072010796) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523309087) (lf 1026926275271098432) (lf 8523309087) (lf 8523309087)) (node (lf 7181459491) (lf 138000521297968) (lf 7181459491) (lf 7181459491)) (lf 3506547)) (node (node (lf 15235113123) (lf 8265042163909842763828) (lf 15235113123) (lf 15235113123)) (node (lf 117661570236610) (lf 1026937270387376212) (lf 117661570236610) (lf 117661570236610)) (node (lf 17181819056) (lf 765688909446594572) (lf 17181819056) (lf 17181819056)) (lf 1116992772475125814)))) (node (node (node (node (lf 1204357) (lf 9329164346) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 981883681927544884) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1026940570264436826) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 12349243412) (lf 2056403) (lf 2056403))) (node (node (lf 7527046280383705464964) (lf 8043555118842196099096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1026920779055136822) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1130534357749841932) (lf 14027432081) (lf 14027432081)) (node (lf 3383707) (lf 111062486171696) (lf 3383707) (lf 3383707))) (node (node (lf 12147925125) (lf 1035911485635477528) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 136347898544186) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1103475378200330276) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 990879889287708812) (lf 8486466138791496826924) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13624713411) (lf 963880279876485192) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (lf 1035911484024225803))) (node (node (node (lf 2483134469) (lf 981896878281670732) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 954863182198292534) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 126452293779558) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 122055857782806) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 810731504266543128) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 105561572507706) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 16442884116) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 122059347443786) (lf 3326223) (lf 3326223))) (node (node (lf 117657945956498) (lf 7822239236948668891180) (lf 117657945956498) (lf 117657945956498)) (node (lf 136901614297241) (lf 9150503900445091135552) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245099727) (lf 1130514568285077542) (lf 122610245099727) (lf 122610245099727)) (lf 3539285)) (node (node (lf 35736342700049) (lf 1116987273641803820) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853827) (lf 8412679180088710447180) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621361843598295112) (lf 138003608305758) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 1035922481624170540))) (node (node (node (lf 319495) (lf 1008926172627337306) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 8486367065097252634678) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 138001058430984) (lf 5436465227) (lf 5436465227)) (node (lf 140754200477940) (lf 114359947362336) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14027202705) (lf 7896071238244798824472) (lf 14027202705) (lf 14027202705)) (node (lf 1581233) (lf 963886874261880890) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 16845553686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244321)) (node (node (lf 101715631349911) (lf 1116987273641410604) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685058221) (lf 963875881829974080) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976714698912) (lf 1130525563669954602) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3514795)) (node (node (lf 2617548835) (lf 7379562419573154644020) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1035940072937799756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324271) (lf 81373255860236) (lf 69826438324271) (lf 69826438324271)) (lf 100059450884103))) (node (node (node (lf 221195) (lf 125352782102535) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 8486457137089800208438) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1103472078054785036) (lf 1712209) (lf 1712209)) (node (lf 8523735135) (lf 11140923430) (lf 8523735135) (lf 8523735135))) (node (node (lf 1220629) (lf 954846691000483864) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 1117012562409111610) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558295504352788506) (lf 1130493677161185312) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211569)) (node (node (lf 85232590957989897410068490) (lf 900814491930394668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696716321784971294) (lf 9150620994035402981440) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 15504007363) (lf 134704134553680) (lf 15504007363) (lf 15504007363)) (lf 3424633)) (node (node (lf 55528894341157) (lf 7822338320538517733428) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178882) (lf 116556689129556) (lf 126458200178882) (lf 126458200178882)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931)) (lf 105557411708939)))) (node (node (node (node (lf 1335435) (lf 1026926277485690944) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 1008905279691817012) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 1117012562812010586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 6272586621870053474326) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 774702707247513624) (lf 647215) (lf 647215)) (node (lf 385067) (lf 100064014712886) (lf 385067) (lf 385067)) (node (lf 15101206673) (lf 1130491477332590612) (lf 15101206673) (lf 15101206673)) (node (lf 3293449) (lf 130853695766576) (lf 3293449) (lf 3293449))) (node (node (lf 7822230218758660702340) (lf 7084360466799689891884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986675685277846) (lf 8265042170506912530496) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332690034775) (lf 134702523777060) (lf 53332690034775) (lf 53332690034775)) (lf 3195211)) (node (node (lf 990895282853150860) (lf 981879283881033772) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1728707) (lf 8486529204579442917448) (lf 1728707) (lf 1728707)) (node (lf 13208400238713586335782) (lf 16846028880) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 819749699509993516))) (node (node (node (lf 9463472261) (lf 1035940071326973963) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 1026920777309962294) (lf 12416508069) (lf 12416508069)) (node (lf 12248998395249496195084) (lf 1130484879457419272) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130791) (lf 6272640667264605274138) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 819738703521300504) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 1008916274136809530) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 1130534358286712852) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 14899019870) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 819749697295401004) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 8265096213702441074752) (lf 16711622837) (lf 16711622837)) (node (lf 122610177982670) (lf 16845684774) (lf 122610177982670) (lf 122610177982670)) (lf 3490135)) (node (node (lf 10625612834976808763408) (lf 7084369478396991160372) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377182403) (lf 981896876067078220) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 76974940848136) (lf 61030076604459) (lf 61030076604459)) (lf 94566456066055))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 8043681236124437119030) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1103496267042521096) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461496) (lf 828755800930730020) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1812111379) (lf 8486367048604578218008) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 116555346772026) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 1130493676758532122) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309861)) (node (node (lf 101715094446217) (lf 7896071249239915102252) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362559519) (lf 9150566950839874437184) (lf 4362559519) (lf 4362559519)) (node (lf 1153045214430625952) (lf 138001058758704) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309929)) (node (node (lf 11208532131) (lf 8043645206227906461748) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 8043744303011894837332) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911055) (lf 6493947545257412608012) (lf 16040911055) (lf 16040911055)) (lf 864791193341919286))) (node (node (node (lf 1269899) (lf 126452293746699) (lf 1269899) (lf 1269899)) (node (lf 3020251149) (lf 8486466144289054965814) (lf 3020251149) (lf 3020251149)) (node (lf 53331750363153) (lf 1130496974353940492) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 96768432144426) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801155093) (lf 8412679151501408124952) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 123152416636986) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 134702523744288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391797)) (node (node (lf 10805797005) (lf 8265060173910305767468) (lf 10805797005) (lf 10805797005)) (node (lf 106115557105825) (lf 1116998269160849472) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258211) (lf 138003608961118) (lf 7047258211) (lf 7047258211)) (lf 3539321)) (node (node (lf 10773348923200854310916) (lf 8412634130898297126964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 8412724221582542372950) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 909804097522712588) (lf 679987) (lf 679987)) (lf 119852807700491)))) (node (node (node (node (lf 1597603) (lf 105562445267008) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1026919679543509044) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 1035951068054077536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 90170020102166) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 7527082313574408159256) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 954868679756480570) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1130496974890811412) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 13960151120) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 8412526040109193527340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719541) (lf 900825487046672448) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701855) (lf 16443015204) (lf 69825498701855) (lf 69825498701855)) (lf 3457357)) (node (node (lf 2080595991) (lf 1008900882987483180) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1035937872572366920) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130534362313244752) (lf 16040911015) (lf 16040911015)) (lf 918828887084204043))) (node (node (node (lf 10000375941) (lf 112158642372619) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 100064014319670) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 1103472077786349576) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 999900282681540634) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 1008889885857628184) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 109959619084346) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647172) (lf 1130494776001740822) (lf 186922681647172) (lf 186922681647172)) (lf 3162395)) (node (node (lf 18143619751945) (lf 918828887084318764) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 9150539929242110165056) (lf 16711622809) (lf 16711622809)) (node (lf 193520556818464) (lf 1130534359494672422) (lf 193520556818464) (lf 193520556818464)) (lf 3539291)) (node (node (lf 12953329817) (lf 864790088797077556) (lf 12953329817) (lf 12953329817)) (node (lf 125908377215173) (lf 1008918473831350348) (lf 125908377215173) (lf 125908377215173)) (node (lf 876589) (lf 828753600028393480) (lf 876589) (lf 876589)) (lf 98965375107124))) (node (node (node (lf 10268778629) (lf 123154631311456) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267570048622602) (lf 900819989488533558) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 1130525561388253192) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 12349374500) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 7896107267041817853976) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1008923970718318650) (lf 12282405043) (lf 12282405043)) (node (lf 14967038103) (lf 138001058578458) (lf 14967038103) (lf 14967038103)) (lf 3260711)) (node (node (lf 828746454143238280) (lf 8486367059599694495788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358239) (lf 1008911876761583680) (lf 8523358239) (lf 8523358239)) (node (lf 7181492323) (lf 16443113520) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 11476983971) (lf 864790091615698996) (lf 11476983971) (lf 11476983971)) (node (lf 15503843529) (lf 981901275455766612) (lf 15503843529) (lf 15503843529)) (node (lf 17248936113) (lf 6494019602851450667020) (lf 17248936113) (lf 17248936113)) (lf 1026920777309929483))) (node (node (node (lf 9887652990688889487364) (lf 9329164394) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 981884782781349942) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1130511268005314572) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162371) (lf 107763548586026) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235091) (lf 981868290106933272) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 125351439925306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 1130517866417356832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359035)) (node (node (lf 12684845197) (lf 9150503889449974857772) (lf 12684845197) (lf 12684845197)) (node (lf 869298094524989600) (lf 7896161336625625464904) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731139018789) (lf 1130514570298343492) (lf 57731139018789) (lf 57731139018789)) (lf 3359103)) (node (node (lf 99517413499043) (lf 954862085505450036) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 1035945569153761366) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007267) (lf 130851279847436) (lf 2007267) (lf 2007267)) (lf 126450682773511))))))
set_option maxRecDepth 524288 in
private def p27092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x406666b8cdf0bfa18342c4901714a22a2c0f78ffca02f0c9c19089df03de2d9a807c5fd0c1a2a5c80b8cd720320c8480750198cbe17f4308860d05f2403a80bccdf10fe09b432d8241064e0cac66e8b7504e20dcc6358cd5017e01042f6808f091a072a809c34304da197c2fe860d0cb60c0c1b1835510fe2dd48098cdf046e0904198833919b233741c28a2512260c1c1388cb918d604b405f80410302006c0478c95043203dc2c383c517dd404e2fe86110c1a335c781900f944a2a560f7858918510d0e1a18a9506c60d545ba900d2026403a80ac2cf0709404e19c89130c223c0c5128f7300ee17f432c860d02e603748088589185207bc64d8ceea02309541bc81771faa31ec13a8d14a01f197c32d838302ee31f413a8d18a01b197c32d900903d60cec1988c33144a402e17690018df61c4c3bb8ebe952b3dcc1a186110c0a3ffc1ac900103d6402c11b831d14a23ff419d8a9505da1894801500b9ee6197c30886050cb6402a800cf730cbe1844302865b2002402e18b8a5120130b3c1c050018c2240041908f0314a140067b98fff0bfa183480089bb14a20cec54a8625200a401e0f785891515401617690038df61c4c3bb864aa00317f430683270b12170c5b34fff8bfa18443068605152e0c5c18e82370b12170c6144479848e091466e826f19ad06b605c8099035a11e27fec327066226ea7fdccdb0b6e338a76fcedf18751496226846708c211b42928f71017636646c484e719c914960b3852519d13fe632d8ff79daa17b27fac461014d3f8e22a8fe29fd303747b34c9b993604e465e4fd59fd23f5463b4ff38cb23c146a34ff18ed21b727f7ccc1193e31247f6c13b02393fae05980af18693fa613c82711a213f9e36786958ed21a5237bc04f0ded3f9632c84571fc73c146974fe1809a026437981228d031a0437682b89fbf02ec04c4fdd8cb23c127edc0b7016630f27ecc2ed1faf3d443244fa7805a01fc34e8fa705693f561378c7082a700e40a946f7804e014a345c68b03d61bdc1764fd38ef61a727e8c3031ee93f3e7da8d989f9b0ff40a44fcb80e2013c0e98fbb1f93097436d877b0dc93f1e0278fba9f6b11a47da4fc58d4a1de434d4fc3815e09e415a41498cbe19747e18069029a05240c84fc38cbe197401b803903293df622d8f7c9f831a2415a4fbf88ca14da7dec1cd04d53eee0e982229efb01d432c8f7c9f6b19647da4fb9803609aa7dbc17719e93ed626f85369f6716446b34fb18cb2115c7828d5a9ee701dc7b94faf81321a9434086ed05693eb6029800102393eae05d84531ee13ea634e8fa78ef61bba7d2c07b08b6029a7d1c7690d691bce35a87690d511a2634486f29f433b542f54f9f80de01c466d4f9d9a3209bc6a24f6f80a602647b786909f371d743624f998cb6179a7cbc1df04d53e067c086d89f2b1de436c4f938ef61b027c8c28b1f1f07641354f8d8d821dec3534f8b8d021a440294f8981b604b27c3c2211f0b1adc3ae86de9f07047402986b31f031de43484f7f859e0e227bec43d08453bce03d8ef29ef705dc6474f798d72074c11086890dc13dde37080990d121ab27b9c6591ee53dd60e982209ee7038c0b94f71856202643768f6f8ef21a927b6c65908aa3dae7828d929d8f3b1c3234f698c1a181411785a09ecf19647b2c07702e53d8e307860507d20fac23484e29ec3179c7afc5ed08c2176a7aec61f0772143c2644f259e4a1bfa7adc1e103c61862043c34d0a26021a7acc4c10eff1cb4325868d8d1a1dd2347c68f0efd3d5e167867b0bd93d5609483189ea7189c2d386469ea31db47a7c77d0ded3d363b6864a9e8b18847a24f4b892a029a790cf210a791a3e347876b0c953d26340872108f53d1e31884d49e8b0b7c17d4f438ce63d0631d8f1a9e7f1a343a6853e9e7b18ec30d86770652194a328c61b0ce6194279dc61b0ce6193a79cc5f705dd3cde312864a9e6b07740104f338c3e03bc2654f318e561302796c61b09523cb2797c49f09d53cb608984ca8dfb1e0437e4f2b8a7a1ca43be87489e53187c25485110216132a793c77f1e4b1e0437a4f238a2219b2790c46f0bc93c7e16b82ee9e3b18e433b861b0676194a395c7710e551af634686bc9e37186c32747318f021cc2169c2d305870b0c0534f1983ce0a9413240878386021c0c94f178236135a765c60d0bfe3b2a78ac34d0cd93c4e15182649e23181c2ff86750c9d3c3e29e8f0d8ede1dc43a54f0b8c3a161a784c49d097d3c1e007801d079d3c1603d8463072a109a781c62106620d2417c46578cea195a780c2b50db23bfe3bc86ec9dfb0fa431e83e682a703140a980689df71d7435b4ef9814600820eec1db03ba186277bc63d08c60fa277ac46307cd3bce23284269de317942f682a108da029a777c50b088d3bb6303861309c53bae33b86568cab18dc32a4ee9889e11f2773c4e51daa3b7a772c50b08953b8e30d86569dc3152c2a4866c9dbf31542738c5e9dbb1884106858c9db7138c31e8ed988ba0fe476bc38d07d13b562a2845f0a653b4e22e83fd07d13b460648ecf87fe01a2766c51306a619b2765c34d1d93144c336426383be098a3a8c77d0ea1124e285866c8907120c24980a69d8f1dac762c7810efd3b0e314864a9d8318243008675065e194a75fc62b0c953af625684af00413aee0ef82a30465) (q (ReplayFast.packedGroup 6 0x3d661a280991f1a05a2781c2a10bc93c0603c82a28e1f1c3c1ba427f80f209fc134469f9fce06da34ac6950d3d3bfe06c811c9a070d1412d4ceb8a2e307266ec07104b532567b380dd032d2a5614e826a8e031df4380487f8dd61d0c351470f89061c3a151c1df054609aa40ec7430d0d1f8e01b81968edf333c681813d18b91ce624f8f588d1b1a3439647299e1a14fa37fc6250c911bbe3be873889071dc43b744798d5a0262204c7370e9e1e1a15fc77d0e51095e09c82ee81eb0b6417740f184ae0afc07a80f08437196c05380c30bd903d67b984090cbe196432d8479090603d410d838502e605dc00d828704d6149615285e68907102432f86110c0a0c7418b822d1f2e08dc19382830e3111e6204865f0c2218141b8871904ba0c7418b822d1f2e2a52078c48301e209761b886ef08f22c32078c257090603d415f8cdd0526197c32d821b070203c466d8f9f0a4a0a0c66c824503a630ec12e80b30dc63bfc15840f18cb6197c15f848304360e141c08339066203c466e82570cba17f430782a3054a3364676804f19d61bfc5128913152e0c1c65c812d01b621fc64a46ff852619641b183670cde1f8c6748fab1daa3392241c0f1057e337414982570c221814181822d19b20c5418e804f064e0c84195848304aa0a9467686ff19aa0dcc5ba866f1ec11bfe6768cdd0526196467586ff16ea0d9c3378ce91daa339440e8faa99d733b432c865b161a19bc7d08ce88dff19742fe860f06b2289448982d9068e1bfc3c086f505de03bc43fc0f709962fba38cc94d13620d644b04483809e336c7cf81d31f923dd2078c2bf04ae120c0788cd88907102432f865b1f2e1494241894d13620d644b083270701120e32f84828a4b197c07a8483850608dc66f421b8dde2aaa07ac719129903c612b82bf0812197c32d821b01e20dc41c08385064e0cec19c80f48813197c03c8075050e1ec207ac04f057e337414982570cb203d42048a970fc629f47de86d90ef21bb415880a90176029c67285251daa33b43378ce8881303d415f8cdd0526095c32f8363060e26c46198cb9025a006c1358cdb05063f2c1048ceb0b4630a207ac2bf19ba0a4c12b865f129a28ec5858307197204b400d826b19b60a0c7e5820919d6168c57f40f199b2013c15f8cdd0526095c32f86591ffa33542418b0d15da2534403880515560d6c51d8fbd19be1b8436e832106561d0c3b489cb118a1a1c373825f19b609ac00f81cd03b20a2c0c0808d192a109456480f501e2338c204800a89073ff466a8f0319b20afc66e82570c2218143778315065621fc05480b3017602bc0e58c3b19ca31ac0a48075090521fe377830305263ffc1ac887f1e023ef60278fbc9fff013c40f82b10de21da436e8fbd9eea08847de8cda9ffb3c0c66c804f057e337414982570cb206741b980b7103a2d545ba8f710a463d867da8ce89e073364308860519720c741838cd78dde28ea54ac23705050afe12b82c7057e26c41ac82cf12c11bbe54a83550ddd2a5654b835914a11c664d88363126d1bbe1b18b74857f0b1c4a64257857e095c58685fd0c22183438c8cdf0482335c2c48aff03de272c78183210ddd1c6658686110c0a3dcc54a83170e312a567b98b0d0c22181411d831d0e3328ec1ad82cf15550afe12b8b0d0bfa18443068605057e3dcc38c8a951ec22aac1ad8a3b063a0c8411b89cb1a2a16240f78afe9ec309b416e8d431ee6330c38c865f0cb60c9c1c28a3b20220c1c11b8d2a952b1c6413682dd0cbe196c54a8aab064e0cec198838514762c2c4e582d702ee3f540f5900a99c33d441764a959ee62c3430886050cb60d6c51d831d045e08b47b047199ee62c3432f86110c0a196c1c083170ddf2aac23cc35b14750afe66f8cdd04ae201c586826d0cb211e404e80a5057e335c137827919b631ac13482a5002233b4047866f19d214cc32d848d0bd50afe12b8cdd100e09b411b8245187602cc15f8cd919ba0a4c4028803161a1bbc66d44798526095c402880710062c34136826719b609bc23c8cd7187608dc0598cd90ddf074c340c2610dce1b943b4877b0dba1bbc7ba835b05710e2e16c82ec85bb01dc1c542bf83b209a212bc26d0cbe196c12b82bf06060b6c1b1835510fe2dd416e8cdb04d2099c00d81df053a33641c08307067204b465c42dd90fe09b4308900d1e06289416e838b84d20d0e00d8f6685bb17f43068a951a210afe12b86810dfe1e0437a826d0cbe1844302865b05ba33841ac838b068601dc7b9831714a20e0415f82671a890d0e1368cdb068601e438c4ce184ae09b443f8fff1ee6336c1a18719839a09a21c5c5fd0c1a0e2c193832113be0bb40f58589202d0e2e2fe860d14a23ff417681eb200d0b7612b86110c0a0b741c546818c22181412b834705ba0b6c1c5c2d906863dcc7ff835907161a0411b8ffd063a2942340cf7300ee197c2fe86590c22181418b89bb05f603740b9438b8c2218141c58ffd1e060c5c4dd438b8cbe17f430889df14a20c8417c434384da196432d8cdb00f209a41338011003e07640ef809d014a0a3414e82a5084e335c66c8cdd19da338c13c804f044201cc22b8c6b0dc2023c3a184290e32104c1c58ce1088217aa12bc2570686404c80783592032337c23c8237048230ec66c8cdd009602cc7ba86810db1406e1fa802b00ad) (ReplayFast.packedGroup 6 0x11b46cf429b8cb23c140d080910cb241a480b829b08a6115c8238fb51b1201e4151904b1daa3f941838cfd202241c46ad429b8536406e7808d4c8537405c0488fe120e602440d0806f1a6e01e414d804b01321a943bc86ed1f6a358480d902b04d1406e35487690dba1a943bc86910096007c0e681d9044608842c783071ec632f41f8901aa0e701e40489071853a41be32e86590cb611a429980a7019e032c2ab4fe1853601bc0d086591a523ed42348fe1198141b622f8536a02f02448348daa9fc314dc06c830709a63f82693c6a90ed21b7435287790d22355403c82a31a7e40bc0258d27053a073c80b826b044204dc00d8303060e04b4669506988da41a4835c2a7201d41a6236868120b3404c6a65057860e3e0a81dc293053234aa809c65b054a415c2f646818cb211b429b84d30a660684037865d0cb60aac15085e11f6a155c06580a700f2351c694903b19820a64227816781b20c1c7f040918cb23c140b386811b6201bc6c79013015202cc05580b51aca32246cc80751f2e353c2db834501220a7c828c45d014d02460598d65015632247cb8d4f012236c469c81d304c21b9c3b486dd20a216446d750518122012c7dd4f97853a3e5a809c6811b1e059c3408db108ae01bc02581a105360264353877b0d821b9438b90131e0241446a7501382ce1a046d8845700de0684025829b01321a9c3bd86e51a72404c6a785b7068a074c13050138d02059c6d8845700de0684025829b0132404c6b2807905363ebc136826903b209ec690501380f21a943bc869b0d0201bc14e8f9704ce404c644501b8052015a3afc07b0ebd361e1c780c108951d7e22d80cf014d1a0632c8f050d011b8e01280828d03139c6c645d581321ab43a1875f0ba90ad61bc8d6c84e7362432e865b0aa633f429d8afa82cf196478281668437119c82c41678436059c037804b1b1e09cc15a828d05420a9c1528d651a72353c05981d303421b8c206868116191b8e02580991eee1a942c787791db21a446c3901b1b5d0ad613984610436363c0b3806f0bc2359482b8d4f03420a3c05985db0b1e012c8078d3903a63eec7bb86dd081a1da4373826084e7086c6c7806f0096366405a844f056a0a3415082a51aca353c0d082731f5d0ad610d8d9908d60ad46a781a10436363c2ed858f089e02d4037804b052e026435487690dba403c7dd8d38856b196c03c8267014e0b342f6421b856a086c273816700de196478286e2a0bf02cc0558c7a8dc70a9415382a1051a012c6a38d5b1a5e02cc0e985d91b223b646bf802b07ea015c34887790dc609cc12d42b584360a9c150828d09ce068c0b3806f0cb2417c782804b1b12356c69780b508a2074c04c86a50d4e1de43bd86ed0dca0ad42df8260a0bf086c152905ea0cf14ec3fd505d8cb617b282dc4610bc2415c82d80a71ab6197c82e505f89ce3fca10dc4e702ce197c10d84610bc2415c82c8d471ab6416c053905d80ea320414382710f35416e6ad8d470cbe196c06680c319fa0e1481bcc81050e09c481b50598cb201ec8308422a0af197c03c826704d6029c0ec905a8437197432c9057052e416403d84670436108a82cc4e7034601bc0258d89016a114404c86a90ed21b7423585db0b1e403c7dd8d2ea0af139c0d1806f20ae41647f950579a8e01e4151826b039a415a0b3c16720be417210dc427071e112c05380c104354176037865f068a353c03c82a3054a099c82c826b1a72363c0e681d90532419c82e8d98a0cf012c05a844f1eee41962c7906388d6176a830c48f014d417e273816700de197c1a2904500f20a8c152826704d607340ec905920ae417622e80a70bc2416e061828aa0b301e4152826b003e19642338426a0af012c6c48d2f08d602d4228829920ab176c829c58f1eed3df66a78c771a92139c7be8d46a077350c2f08d48882f332481d8416a01b19bc80646af8d5e0262828c34504bf16dc81d825ea09f33442738cc8a09b36c42738f6aa097334c22b8cc8a0933c048079006a08f3fcc22b8d549ed719647b550459fe6139c6a750438cb61792820c0990d4a1de43488056a07f03c47fd8cec882f16dc20b5007852e401a81ec65f0cba064a12fc25f0b8a104a81dc297068a001c004816f081e098281cc6a5013140de1b98345127540d67cf8cdb03a63dda819c6a70ef61b040b55031868a2ba2817c29b053234fa816cf051b1d40ae13682b48b6719bc1a285b3161940a62db8aeca04f138c1f74f779eee088a812c5c914753f2632c84571f911d963be87650bf1408e0ec828a9f9719647e5835506b62bc2810c659203f29245ac83631545407636781b6a02f012c80b436d868a0db280cc267202709b4809405b8096016a80bc02900a5404e012807ea02304f405882911f05349e6aa827f1a4d3e2e0258f8aa01f167c2ed500d8b6e363a805c025004e31cc0bd8c9c9fc719647f15007853635527ffc65b0b3e179a7fec37305713e0e0258fad0e861b84110800500063e0a7d6c04b0d2e1ae47d64f6d88b23db27e5c65914fe0d645194fc99e0a33f2384c75d0e113e2e7c586a49dff0c1c661419f81b2067c0388345060e05a477f8fa30d853f16356825b0dd71d0c3754f8f80f23e3a7dec2a10bb53eae7d58cec84ff076413f4fab868a35527cbc0750502099a7c6cfc501313d863bd86a70131))) (q (q (ReplayFast.packedGroup 6 0x323c7d98c10991f001c059876f080e417c03a8d430546183430285a08edf001c05580b1016a41dc2038c8f012202a432c876f203219bc42d88538582029a3b7c091000e02cc05580b5080e1174293c6591aba367c83a834515da16dc8064407800e02cc20385e11ac1101e00380b5015602cc0548d5d19060a8403a816d88d6029a003c853000e024432f86590cb6365c0b68f6d1f62149c1a28aed15e217346d88ed5070a342c10dc373154505b66cb88530ede05b4153844d0436024432c834520b62bb43fc8407014e123c560416d8ede001c048865f0cb21844302865b204205b2824cfcb1f6a0c720b6cda31b2e0d14048865915e2214c28e8ae91fc6001c32f865b02da3f2c823c1c7070905b60488095012e01bc02583031eea1b843a186c702d940c61388944a0433b547da8385063a3f2e7e590209b2f214c00380910cbe196430886050cb6365c7b68fb10a4e36ac22b904700f20a8c8148ed5070a3f247da831d205b0dcc81050298cb240b2807c32b0629149e42985270cb2367c22b900d9e0a36227d8cfb11ad13f96226901290a7214c0038f9890a706844298d9788d6001c82c4853852e0244037804b01321a9c3bd86c120fd20be1a2830714651dbe003905c8a4f41c4003c0910cb2001c14f8527089a1dbc8078f6d1b56115c41780cf014e216c2e68852905f19646cc8d891b2e14ca3b7c44d08a6113c8358f6a8a4f149c003829f1e0202447f0900f0ede3f9432c882e9fcb19646aa8d490cde033c42d80a69fc311a42358a7d1a4e1c5c7d5c659068a19bc5784d2788d611746cf4a7d88ba3522417c34515e21fe433780a7019e367a293c1a12102001c293906b0edf0a7c78080910cb21c5c6a683450ff241ba38bc6591a9e36c478283452052363a293c06f00964204003829f20920264293908120d6001a293d081000e0a7c780809102ca196429380cb014e1fe442d866f1f55149e355875d0e8214540038f0101221964818866f15e2149c1a2853b19e51a06216882e882f0a547ba4007800e024432c86110c0a105c38b86811e0a3ed418e904b1b563f941838a7f0b9a29f238bc6590e2e3db46d8845720591c5e32c8f050bc2366422a8d88882f34dc20b800708d20684037804b01221a0481780990d4a1de436586590a6614e429b84d30a2a0144308860502ce41cc76a8fb5063a32ec3b78fcb0375105e0d0806f000e105c38b902f012219647828d271fc20d14576900d15e13f867f090199b32353c067908c9fc3024432c866f10b63f84053829d1a993f860b2865f0cba030406581929a4f0684037804b01321a9c3bd86c10122349a38bc2a10bc242146998d490532074c82a44178342001c048806f0096196405180a508d640bc04c86a50ef21a6c22e8d991b3e19bc57883451a92406483a4007800e024420b8453089e1a047b544178342001c237809100de012c32e86590cb6421c29b853309a61a0481780990d4e1dec36086e50e2e36ac69b8f051f6a059c20b85571fc2032c846c079053a029a845c07b08451a0632c82a11e0a41bc3409089868a1fe2843c469000f001c69ec65908a2113c8164007a102001c8178d3ca067032c0534d3d80de068402580990d4e1dec36081a1012201bc83f8d4d08230a74842400783420244037804b0cb20a842ed8f050b1e421400384111a7234f469483f7052e0d1404c8af1156a1a941f0877915ba1c8428d847e88230684048806f0096196414c80990d4e1dec38b800907ee36446a98411085a0d1464687f90182029a004c04b01321a943bc869100ae000c7bb4007834201bc0258007001234a481982970131421603c826721070b340535033812201bc819400980120684037804b05323dda840c46b208711bc8214d279a4e41fe1a2816ca06311bc32d865d0aa6024432c8db11a16349c29d90309fbb029c03a81929f9f17842ab4c6d8cb20a6e03d84268123024432c86110c0a0a6c05480b1016602ac05a907920ee0d14636807508d241ec7ee8fcf1daa33f46788fb520560c7465d8d0b20fb0c1c2db8a3a9f9f145430886051b123f3c8398d33063a0c1c8158a3b0b6e367a83dc29f014d31b632c8c831daa31b283cc65919ea3b546ae50778cb241d476a8cf31f2e31b283acc831f2e3522647cd551f2e323a12fc6c10dca1c5c12f429b8cb23c1414d50718cb611bc2f64fff8b7e096a6cbc07b0cb2109c1c78423053e1d7c05380c11dc90a6e14d8d8c880b1ad43b486c302d10a6e048829b1ffe19642268533068a115c2278405081a2b246cb906b091a367a6cbc8070c2218146cb902b20e234fc7da8307063a28ea6cbc65f0cb21844302865b1f6a0c7412e8aab070a3b546cb5069891a17b2815c2a120dd3ffe14d8297034201bc02580990d4e1dec36086e50e2e40ac14d829701221964234853709a636ac7ff8d3720d2059c7da8cc89fff0a9c2ed8fff053e403a834c659012211a429985390a6e134c14d829700de068402580990d521da436e86a70ef61b9435287790e420d1428a865f0cb634dc0e982610816059c83890691dd241cc76a848d070a2b3454e835b1ee941ce7e78ccaa0a7012c8295069854241a2838cfb519a5059e0d0806f02cd41a623486110c0a41547da906f063a334c18387d2a0ab012c82a502b9b1a097e1a28297034201bc12f501788be) (ReplayFast.packedGroup 6 0x29c7da80750d02154c6748447081614ec41845cd8bc20a8421388411f3e11ac2ed8fb50b1e173469c8d8f1a0e366402781d3089e02e47bb45cd8bc2196c32e8fb50aa60a8400385cd1dbe139c06383451b1233f483380a68b9b0d1415080070cb21fe405380c718b9149e0038c3d01723162213c0071892091c6a240c1818e0522004c25b000a074c0b78d2f09ce34e2003c6591e0a001c07880c1084e3c0453e8f7319b203042138f0114fa196403b817301ba002437b8f73000e03c435990070096014432f865b0a4e3dac6648cab1a8e009c09d80711f1602648388f6d0b9a36246c78ed5070a3f241b9815b11b5149e06084271e0229f432c807702e6037400486f71ee6001c07886b3200e012c028865f0cb601cc38b85270132115422b840d089e32dc6d88d9f02763b541c28d0b02b60dcc4684527800e03c4780871700961a943bc86910a4e16dc3b78c9e8a4f1a943bc869100961dbc65b44278182002400386590cb6149c7b98427034a06742038fa11975109e00480c1205e149c32c807702e6037437b8f731822030481780090a4e1d7c21384571b55109e16e80730cb201dc0b980dd01a61bdc7b9804b01321aa43b486b518d601cc2134c6b8096330c6518c6b1a551d7e32c807702e603740698f731a4e34f238bcc8f19a51ace6ad8d430b6e35a2213c26d00963eba060c42720d6109c0048ced1ee603040d28cce818300242138ced00ee3dcc37b865902e6037466582a501a640ec025875f0a6e134c38b8d29197e327469780710276047c35986b70ef21d7434886ab0182026238bc4270cb21d7c299800919da01dc0b9801d0cb61c5c1f48cb1892217b238bc4270cb21d7c29b84d3001233b403b8f730dee05cc06e8ccb054a034c81d804b0b1e1c5c7dd807103a61b8482987430d2e1ae40608cc9060e048a060c6110c0a0c74004800701e2197c32c865b089e10340608fcb1daa0e123afc009084e33b403b8f730dee19640b980dd19960a9481d804b0ebe34a48058cbf193a34e4038813b1fc63dba3afc009084e33b403b8f730dee19640b980dd19960a9400e903b0e2e3344658875e99a3181430790269963074c038804b0b1e414c7dd84550dc233446588743060e04ec7d64ccb8cb6029c2f6865f0cba332a38bcc9f0e2e3302676c00719c6001c8098cdb99b616d40784ccb819a030c0cb4c119a5e1d7e6648cab0e2f0c1c09d8f828def02c40598fb720bd149e0038ce6884f0024211c46120b9048614b82931a8503066088d33199632b409d86f68013002432e86590a4e0484780829f01821d7c53e846f00f6108c2138d8720f5048632c8f05001240bc293800701e2012c32c86110c0a33b403b8f7302e6030418e80d301ba0a7438b853709a634f46a485b71a5e332465581d3060e04ec09086b70eba1b7c11485911b2135267b98d47198206946934d3d8096334c6aa8d3f034a0c1c7bc8d3c8e2f0a747b9800701e2101c38b8d271fe640a46978cc90cde0c1c51f8259057a24e2693c65900ee05cc06e80d31ee6001c078804b00e6115c2db8d29193e330409d8307023a1adc3ae86ab013202c40558cf302ee31da38bc007080e196403b817301ba034c7b9804b1aaa36c469e80711eda1adc3ae86ab0e2e0262676c41114f91c5e05880ab0e2d030632f865d0cb2030253ec007207d149e00380f10cb2354c2938f011a4e29f42db8f0508ba36223afc00701e23394676875f1ff5149e0038d531a92101c05280a3001219648178d971ee605cc00d80d301ba09ac782852708ba30426cbc45d19c9352605280a3000e03c432c845f202e11946728d8902e616dc00d826b1a91354e00490428a4f113400380f10096149c03880990d521da435a8d3d0b6e34bc6648c6b195534f60258cd3196e31ac69f4527889a0294051804b00a2149c6948cc100e60c1c04c86f31fdd33660d28cd31992323e2db8cc098d70c1c7f647179ef6342a004c5e10542001c32f865d0cb211ac38b846b0012178415080070d02323c635906f1a7931ae150846b0bb6163c00485e11822001c02586110c0a41bc84282d3080e3f2c18e8f7319b20a6481a46818cba196403b807500f631ac223868119c5323e168907a90830a5c14c8d288013178415080070cbe197432c846b00121c5e67280c180ee05cc06e80c1014d0026235906b05421784608846b0bb6163c38b829704aa001c078804b0cba1964782800900ee01d466c8ce3088e113c20587f310820d9c81a40098cb21784608846b1e0a0a842ed858f0e2e0a5c0388007009640ac05384071a7a032c04c86a50ef21c846478d2f1b220fdc0044c8f8bc2304400380f108163ba423d83f71b5e14ec6844c11800e02c405580b519fe320c0bb8ce48edf009c09d80528e2f1784003865f0cba196438b8f0119b601dc0b980dd08d641ec060c0c10196065a38bc7170542001c23585db0b1e42147f98d4919b634a46a98073089e01dc14c83f720de101c0044717815602d483a4527800e19646718d471f7205ca203c1a5035233447b98ce8812302647a486a4800f1dbc12a8091000e02cc05580b5080e149c0588659068a2bb47828c111f5616dc38b8ed519f9304632c8f0501221dbc1a2840715da16d46c9476f8122001c05980b5080e02c432c876f20be41e46b48d4300ea3594151866f1a56)) (q (ReplayFast.packedGroup 6 0x5be0038c45187a3f6c02783731ee1059e003865d0cb2196c6258cf51aca02f427380a708c2154c6ae853b16a22ba41ac8c068013030481d81a100de19640048d2f1a8e013c0e9834502ce05bc7fc800718aa00dc1a28d2f009e356c81d81a100de363c0cf877b0d4e06e46c481bb04ba05646b6425d818a01a412dc491039506ee0038c55018a197c32d838102b21d7a0dcc0bb08a202620cfc06f0d8206042d98caa82df351c6ad800718aa197c32e8659050e320413880af128a096c4a886e50ef61a9c04c85231b1e3b546c48447127e11c421a893d07f635fa0b3cd47068a34bc0e9800718aa356c81d81a100de197c32e86590cb60e1467e8373016e2aac0b380bd006e05bc23685330a72155c2488069026e06ec368875d0dd23ffa0b7c65915462abc32e865b1b1e14642a88aa482cf351c6ad865f206d0026060865f0cb21bdc0048ed5019a059c6b081b900ea05bc01b825d0d0205640cf425d89ce196476a8da282df033432c8ed5018240ec0378007188a09cc76f804f03a61a04130814f0ef61b6c382816f1fa23f2a0b7c075068a068403780070bfa18341b8836d060604b400d800f01a605bc362875d0dd2096c136826f011e310422083310b0e08620dcc345018240ec0d0806f0cbe196414381b90d6609c405789450f322534273840d1a7202640e98fc48373001c32c8edf206230d20b3c0cd0cb23b5481d81a1000e197c6248d431a52353c027845509ce1a040ac816700ea00dc0cfc069048a0a0c245808e82cf001c624806f18ee02bc04c86a50d4e1de43bd869b0d8202bc037816b048a00047ea807e80131bdc23080c120760684037865f0cb2196c1c280091a5234ac678834506e602dc3f68aab1546103427380991a721a9429987790a721b2c0dc40098cb6197c06083850dee118481d806f0cb2013c00485330a6e134c6a6834503a6067c3e7876f0fba09740b387d9055e33e412d86e70ed21b74110835b12a20914141416782ce3ed465d47dd86e61f623e7c00718b9067e06086f7009e002481d865b0cbe0e1423086590a6e14cc81e8d4d068a030c03a84d3000e312c67a80370ede09743e787d9035e355c0cf8cc302a201a412284890506023a3eccaab0816123454e425d8c2218142068aab1f6a0c7412e47cf82ce3ed4661476f8c221814824421b8d560262004c04f0cb6197c060838520760684037821b207a1dbc1a287d90f9e139c6838373016e2aac20680990d4e1dec36086e5001209bc69082451aed1f3e01b865b0cbe0e142fe86590c22183430286811f962a8c18e837302a23b44122858b19f633bc3e78d088fb300dc2fe86590c2218343028d6509ce1a047e5831d02a23b441228d590b1634546b387cf8afe2baa3b7c03700fa032432d865f070a11bc30886051a8633cc7be902d0d020c740a8875f87fa01a210dc0070cb231246258c3d1dbe0d1410d46f78182417236fc44f1fbd1ace32f82870cb231ec64484e7128a3f5412286818cbe1844302865b062a0e047e545cd889e026405d80b919e916ce06b8168884f013c0cf4149800e197c32e8c671dbe317c7d581491891104632d865d0aa6001c32c8edf18be316461e853b15d1101632c8a3b1466102c51641499f2e064a060c149018201e414e865b0bca033e06790508587033c15ac45f014d0526060846b082103667c68082818303040d081a5080e3ed465c40c19f3e03040a4903f056a1844302831d108219641a282c31a5e33246c9804f03a603641838a3f147619bc2e48d8f045211a429b86e109a61d0c35c812285871844302831d068a0b0c2028d37060e091c6634405868a19643e78a331476139c38b85b701b236c4234853709a6101409142c3800e311461c907d18cd0ad60a4903f0c221814060831d1082001c32c8c491a5233046aa804f01b20c1c15a84690a6e134c09186b70eba1b7c1218d11039e088215ac6591a9e41143378a7e8293052466d8ce28293178415086110c0a030418e865d0cb2196c0a4846b058641bc2998075088e155c32c83450fa6203c3fc88070fe60d6c20582b50fe10b0e2f082a10c22181418e865d04e6031c0538075088e19641a287d30ff2201c3f9904f08160c1c69742738c22181418e80070cb2311461c8edf105d05262f082a10c22181418e80070cba19646248d471a523304063830708d6029c03a87e50fba111c20587d88183197432d84270b9a40fc3598149018e3ed4060814d0586072c7e6854c8183109c2e6903f0d6621047da903f1f3e09cc06085b3205103061a28fb50232196422b85b710062bb4273825f1a0e1dec3538099017241cc1fe80c084e73ed4063904d1f9a36c432e865b04e50b0e0a680c70c2218141bc8315025a005416142738aa61bdc6cf4149813e173421386b304e61a041ee814884e7109c2e68f9f1f6a11743af8d8f1b260d1433782728ebf196c32e8553089a21043af8d391b62341c6cc804f01723d8412f475f89ce3f8437bc659068a3eac574853b1a151ace003865918aa319c1a285b715da3ed476f45cd884e001c15085cd019611ac2ed80a71f6a003437b86b318751bde065814d0d020f8403446b3800e196476f90888d03053430886050266091c18a42618dca001c62281d3068a16d413045cd8bc20a84003865d0cb617340788ce31876339466a80c708d6) (ReplayFast.packedGroup 6 0x11f208fc5330a6a12c427e40f18e861c2a06cc299009e06841b68f750dba1da438340c1870e19941bf40998e1a1c6a042c48b088500c63bc86be801302146b6811f001205d40bb807302ca18443028f73010a0c5c078865b0182197c1c083431f96103420580991e020484663804d034a052411c8fd51a32329c63e8031015e03620a4c0c1010a355a04cc00902ca18443028f73010a0c5c078865b0182197c1c08fcb081a047c1a1865900ee05cc069817700e619740a481cd2076088c22384491daa06ec2038137198e047435b875d0d5602646b080af18f9047e00480c1010a08a403981650c2218147b9831701e2196c32f83811f96103408f8f01047204840d681211aae33e40d2804d016e0dcc7ce8f70835b01cc7b98cbb19860a8c1b9825c823f002430886051ee6021418b865b0182197c1c0822904c23dcc0b280f1035a40ec0e681491f96103412f80770cbe19742fe86590c2218340b9801b01a603740cb82fb017a023410c858708820eec0348137198e069408e86f30619021606080091ee6001c0428c551ab6332411f8245207601346978d1d060e073c11086e10e861a8c08f8177190201b40578279005e01fa08fc009018202140038c55047e34bc1228d1d039e40ec7b98cc9009a0c1c11086d90ef21bb43088605063a356c0b280f10cbe196c1c28cfd016e0dcc51482b104b209b416e8d46810b05940788f730cbe17f4308860500e6047c11f8245063a0524130817702b20a2c0ba82dd05fe21041d680851faa10141b881c700e619640d2840f1ee2113422a840d0a6634e41838930881f18342fe8589017602bc6398c83191a31c418381bb126615fc63f44058bfa181432d864f06810216420865f051605243088605063a01cc32c8d2b194631ec68a8d431dfe00c413a81cf044224c4370840b0e861a8c04243ad998631a46498fd5015e3e9a130c65b0cbe0e147b986110c0a0c74039816501e23f2c206840f1ee6052481d82a300ee19640b980d301ba09846788cef192e0c1c0e780310442002c40e86e084c3196403b817301ba069481d8f730292098405b837301323dc4352826d0ef20b7436581b70272326c1378c9e84c305246958ca31a2a3bfc0e78f8704c10a8e7b98cbb198632f40ce80b706e63dc4136826f05ba330208fc07302ca03c47b98077000e197c30886050cb6312c61c8343052601340d283851fb630f408f837305ba0a8c136831d1ee21034816434380e605d40bb8f73000e19646258c391fd630d461b8293009a0694016834300fe1a743bd86a70dbe026462c84551daa317a1a1c00704da09c416e8c4884bb3c0440d825d0e2d047e7b9800718963f6c61c8c3d034a0dcc1a18c3701aa04e40038f73187201340398659036e1b3c36887690eba1ad4355811f0132134c22684550a6e317a1a1c0071892312c32f817b186a0a1c13885b50e310c3603985cd0132357405b8cfe84c3035409c811c8183001c060823b047a313a0e9c01d07a9067e03b82c2818300247b986110c0a0c7406080770cb205cc00d8a95003a032c0bb816501e23dcc3068605033e08a416782610b423b4c32e844703a5067e1bc8247033d098603b82a102d9088e1118fca839b07346634229800e313a0cfcfcb000e19746228c5518723124183840b0b6e067c63385e1088d030600480c1058e0b720d6c2291f9503060048f730182091c12180c7035a3fa40ae875f04bf00e412f41d383a635b212fc65f0cba1f8a0e9cfcb0e2e102c0cf83071a5216dc69f41ad8cbe196c1c180091ee61844302831d108235b4306861103d23f2c7b9814902ca03c403b865d00e61034207840b1a8a331c0d281cd033e111c221817b006e34b40e98f750dc21d0c35686870e46097c09b806907e20eb401080d3001606b464b803119dd06b60d68d7084bf1ab435c8099023a035464b80b9195908a62058cc7039a067a111c40b033d07361838d2c833f067c5214149809a013c65f40c182ca03c47b98077000e311462a8c3d18720a640ce83070182319c2db8c49053a0d0c13540c180e6013c00382a10bc23164293844f01321aa43b486dd018208a40e681d304d63122060c2a120c900260038009018230ec11f8cde818305240048f010cbe196432d822304be030411f8239050635b47fb83450cb2355c6bb84e7128a09bc68c40c184be0d14111814900123c040038261018208dc62740c1800e312c32f865918820a0c0604273861a04b2130c0071dce417212fd01b0011088e004823d000e08ec62741498cb60524004825d0bcd05260048007044609840a480091e023e7c11e81a11e02401c14f800718ce312422b85b7068a201c401825f0ef61a9c04c82c30a4d098612e8008844708f462a41498012088c11e81488447002478085e1047a088a12ec46b20d5088e0038c49068a1042004c00919cd06ee01e8ed083730a942ed419f880a0d6453540c184de2512004c0c100123e620b7c04f0445059e03c865f1f22099a004c0c10cbe002403c82a504ce09ac0ec828b02ce02fc0cf416780120a9403c826704da030481d81a100de059c6978d5b19fa013c1b980b71fca3dc20b3c0c10012197c03c82a504ce09ac0ec828b04da40ec0d0806f000e3f940b3846d014e02f40b78c4a82cf196c32f838520760684037816702de02f40cfc423014d)))) (q (q (ReplayFast.packedGroup 6 0x10dc3b7835318c60e8c41b834710ea186c036808d18bd318e414833d108a1dbc1a98437068e21d430d8d830fd9317e64387ec909b0d1c43a861b00e636343f6c6730cd91f16061808e8f1f010c21f877d871e0f3a39ecf1b0c0e1092342c34710ea1a142d9c49f0e761cac25f4437886e143442e44378efa01cc036873d0b661e3c4288505106e11d41d184368f1f1cec3958663068e21d424f84bf0d0b0e7c1d388671e16181c78d433d867a143c3c0433d98b2214443b807300da0dfc208849b09521fb4426873b0dde18bc29086850e92135c19e885d0a6214f47578dfb08ea10fc41b433d8c120d1c43a867505ba0d1c43a833d0f1e046c19687e0867b0d1c43a88771d820cf43e287e098bb146429f4c598a0612ac2084a3f838231021a3c3470ef524c624e8683857e12fa1a3c9310eda1c04341834710b924f6255830c8ecf084c17f46838f021dbc03989310eda1bbc0378a3f0d063164422875710a214143ba85fd057e1c040388767011a24f44174c5990ee01bc039806d0fda13b44288503061a0e7c1df83c5105220dc23a843698ab0f141864c4f8c820c5a625c67b059e179a624c4a906d9311628d853e988319e42488556987b184c2128f0b00920e441e74c3b8a1230e62548410986b0d243364819878a0e1a400c6790cd91f161ad8818868f200443b806f00e20d1c1b182d90fc20d643e28819063e0d4433e81c7070528fe0778c35147e211261bc6410252138a61ac0ef10ee189408987c50c961db47a780f5100130461df8f0a980f15b40104b518cca1792557c511068513b628c84ec8fdb01bc039849b09561fb254ac067080129f603780730eae127c798873a947f01bc03889310eda1c0415f84c1127b17dc1a3880092633cdc43b48d18cf63dfa439c1b30a852106088830c906315b42b58020905f130425f80ef073e065c225881d835611bc2a1481b89561012407c61d0cd91d9e0378071069e1d9a401c48d0bc91fc615e90828fdb13bc42841c5838a029a3f1c48d0a991f663ec866c8fbb044c17f47d9869a20641aa88008f33042c208477d80de01cc28885070ef91e0641b85bd10e51df6428875710891dee43387798b7621ca3b8c3530edf1eb43b4c5bf10e51d9e40087c50ec70b641a34761854a0764132475f8a0e19b23aec4830c951d6622f8497014d1d5e24f84ee810f144c043834d1fb91d4e28284068d9b06dc366807e8e9f422c14d838f1dc91d360d281a10352386215ac0cd05691d1601580b307ea015a2aac50d032d14be29784b10809153e2aa86630a9d1d0e0a5812c8e8318640ee80210ad6086239bc373033a073239ac1a5060e0472396c4b10a0214ac20246e5871a137c37247258b32166c30c47238ae618621ccc399072e186214bc071052e3d62390c35105f11c7e28584428d83053c3604417860e035420b8f8502391c761c983ce86ef0df41bb866c8e3711741f44719822e14440c9471789520d0a389cef10a991c4630382dc8e1b0b7c17c470b8a8a072a383c6990b1211fa382c5df0cd91c0e22980908df7178c33646f78156009402946f38a1e19b2374c345034205a2373c353051101662548f5c8047008c02c46cd9fa61b32372c46907cd1b8e75984591d5d1b8622e83e68dbf117424c46dd871a0f3a36cc01f07a11b5e08081fb00411b561c683ee8da7015c368cf81082d1b3e310861b06811b2e27d86f48243195c09046c588ba0fba360c1cb030a3b8235fc48b0bd91ae61dd8ecb1e1506660cc802703991ade0618441011d1ad61c683d28d673f0434b439387260e4430c46b18ce63b8a356c5fd0a791aae06684988d533f4c03f431b8c820c52189c3130c160c6a353c04f1eed1a9677b84e28d4701c4681469d85263ff234dc19b20211a1e03686e280af012c02b40538096014a02cc04b00b10156025805482d301bc0b44221809e0882041c06d010505ae037816a80ff01b403f441380e6104a112c04f0449089e027822682470134091411d809a047220ac07308290206036808082e7186c0b94273829e09ca342c7710e691a0e3be871c8d031da436a467f8ed21ac232bc779207113463bc84d08cab1c4c38846538e261c0a327c7130df517f63a7874c8bf31d3c39b45cd8e9e1cb22dac7610ea516ce3b0871e89f71e0427d458d8e1a1d622c5c70d0e89162638687248b0f1d0c3ab45278e861b5a291c75d0e8113de3bd84f689ff1dec36944fd8ece17e227dc7630bf1002e343800a89f31a1400544f78d06002a268c67f00150736058804b0399105e0278416831f06640c744cf8a223cb2266c0791e31132e03c8f128993186c32b447d8c361952238c61b1dd5107e03d841e811f01d404744258c3a162217ec62105f90bfe31082fe884301ec210442380f61092135c07904d5099603c826484cf01e4133426380f2098a134c07904d1104630f84ca881f196427c440d8cb213ea203c65909f9101632c84f6875b18742c643878c3a162a1bfc61f09a10db630f84cc8687187c264430d8c3e133a17dc62105f50c06310830085f3188417c42dd8c36194a15bc65909fd0ac62018008854718dc79d4261872a3bd212fc00718a909760038c628447053c09641cd8d3e014a0a3c1471f11063e03785b2831b063c335818c835b0dec33641738c72193a0a4c293016e0dcc15b41218e42) (q (ReplayFast.packedGroup 6 0x3d2665c76d1e9e3c7a664c4fb0ed5330e3468646998317841264cbf8ad2109265ec29920ad32ee7a782f09973143c61c4cb7827a380a62ac4a90a1e3152656c6250ce132ae33d8f14994702342254c9b8e52193264bcf4f05d910c6218864c992703dc2624c8f867e1ac2646cc8d027a04fc7004c8d9c0a04ec70d4c73869a072a356c6ad0f0d1f661a987d890cf3d3c17747479e5612fa375c49d1e8e14f439887468d8f03dc3d646a3806e02f403446a19df20fa2278c46b07d1107e1c7841e851f035c0b5400389e23d92000c34504e2000c0b48001000a0a3a001c6c71f361bac35086a3000601fa147c28f10cd12ce2598281873a1862131c29f0502098a091c1a5024514be282841b0a5d21961a981930aaa03747b2485f88ce0e74210484f89521f4e32086188d8b1b1420047a98c82138a2f7c5ef0be232323d3c50d0aa50c8e19187e08f4715a4785477d884a3c2c024877c8f370b8c08282fe8f2f008475e810308211e561a9808d050d17561d883c30041074e00781d288af01d403c82130511021e033825280d701ac22b879a80d71754043806b0f6a16fc43d442b84f23782035c06b0cee31ac33b842b069a186c64b87a50f273b243c4442b885614541c4879180f601dc283840c885731fc1a684d300d619dc0a380a30a6a0e0c0df807900ee38fc1b183450f26046c71243898712213c28d885a8713145c2908864835b142c64d408780d606b4043842a839307241c444898912155a27ec4fd0b9a12fa215c5d500f2217c12c8e7a810f06b404381ab00f601d421585fd0a8611bc2e28c8f0f17144c22340878146028403b80870f131714647442b8eea3afc63941ad80d61e5c0d6842a886b0834212442b8f4618ac1a685d50f5210ac24f8c930a0e1e9a215c07b00ea01dc325876d0eea0afc2fe87d3098212fc0d580ef0a86065428987a1086a10ac6f741ad8f2e06b403a8077069a065407781131d7e1e54218c76d1e9e03d20d6c50f10a101ae64b833b0f2201ac3c58c7b0f2e0ce419881ad0a221e543c482db0f4603dc21841ad86621e5419c878905b618ac0d687a3193b03dc3fa41ad86620ce430f834d035a1c62649c07b00ee126c24f84070f4d1fd680182ee8fa701d403b8193031a141c0778c830f4d1efe2de87b08f1701ac63d879a86c30824142406b86761e4403583610fa517561a6807500ee324a22bc5bf100d0d8619c83310f7e0b5c3c5807500ee0d3475f876d1e9e0bbc07780f7032a14443fa406b86761e440a3807500f201dc19c8331069a1c641bc8c9d18e6328c19c8331069a1c641bc8c9d014201ec03a806b00f2005c655836108ae09e46e883071bb9115e71083071cd10d86119823f0b1e06841b083630baa378c6e88ddf1b6a0134059859f08ae37a22eac58f04f238846e08e75009a02ac2cf8e7908af115c2ea4cab866216fc6554c9d868a096464e87e519571f1c800838a9947375470b8e39060e09e471b82371c69327e3b68f4f0715327603a807704ea09bc6eb4c9b80f601d42468446992f01ec0044c938a1a071c0c94c8f8b7e20e2641c49f09811f9e03d80770a06320a3c8c80b0fce0b6c1a6807b00ea0054006807706720cc43c887cb0e320dec0048c8f032a045c30f866c991f1444283884710ae127c07b8c8d89823226177864f0e5d1c6603a8015001a01dc38c818c990f01d403c8286990712ac2034c8180ea01e41444c77869e31da63dc34b00ea01e463d4c7f98e61e5a63ec7950b7e1f1a63dc2c5050d31de1028288986b188461a4c738b7e1f92638c07b00ee09de2588406828f051c00a812d04ee01e403b8e3d068a39ea13bc07500ee053c0a5818c828f0054096813500ea01dc13b814b028e31c44058c6b0cc619940c94c71802a04b413b81090f7e1f4c16b80ef086340041774277802a01d403c8077031a088c21883530f3637c413b8e7a886301d403b81950a2610c43f94c6b8c720b72218c07b00ea37c42188e9a8ef70d2c3bd4c698086023a0f2c1e503ce1862633c3530f89318e210829b0a0a1caa62fc4dd072e0fba53ec46b07d921fe01d806890ef3aec126486784e2219a43ac045022d219e03f887f19b9217604e81ca90a31ec42de87a08d53014c3548692909b18e4422c6751e3520de2b788298c7e18623f6c0e302690f5e23183d68fc30b7c1a882fa8fb3144c04681968f5b127426047818a1a15423bdc2c5071111c619d84708ef3081417c47578a120d0a39dc63b0ca11cae258840e868f0eec785433d867a2174286834710ea19d430d8f1b0c0a18ec3ec87e0867b1d5c428834710ea21dc037807309da1cec395833d108a127c3bc88670ce60d1c43a8f1b0c0e1dc6785839f097d0cf6288877b067a0efc3b7c3430c263c2a3b4c4ab1eb91d5e3b885070cb20d1c43a84378c361fb219ec34710ea19cc19e43d7872a0fa219ec829067a10dc2888844867b1da43d6835310520d1c43a861b067a21141eb88510cb219b219ec7690f5a0d4c19e834710ea186c1a1860f0cd90cf63c0833d108a0f143bd4685811a0a2a19ec7690f5a0cf40778829068e21d430d843706a629f442886590fd90f5e03780730d0a1d5a1e6c3cd00260f5a19ec83710520cf4422876f06a610dc1a388750c3601b4426878f18bd2136414833d108a1dbc1a98437109920de414833d108a) (ReplayFast.packedGroup 6 0x108271fc3a31e111c562588fc089a30cac7aa43ab89a21c541d54e398b7e24b25d4cf0f0c9526265d485c50b7a26225d4cba90b7e25c2699ce3f1c7102fe0c88195017e023a4b7c96f0b4e26b266ac03d0499265e66a8996905318742b48828932f265c2de85bf12e926767e2899c9987083c1d645f18bee17c4661408b8a26022c6994fe58a26004c04583c9089526664cc8c129fc718943158627152528065008a110a2e2822500c51b0a3228027f0c09b03961c627efc07700ea06527eec62b0c52291a7edc1cb03253f560c88195017e072a225c44b08913f4614e82649f9b0e3c2104eaf9d5e16f42df89809d5f26c42e28bd297a33abc5e84bbf8a222efa7e5c1c307093f2631f822f0ad216824cbc9970b8a2eda5a1c51b16853f1e2b685690d413f162df85bd12ed3f062d08fbd88d60f9a7ddc51b19e93ee61df87a29f6f07ac7ec44ef82ca13ba7dac39d1e153ece1c784229f6318943158a969b6b36d41784faf95163eb62e08a6897f72fec2e18990977f042c1bf499d977e17144ce4fab8b8625827d3c56d1e152fce28c8bf29f4318fc2b886189f3f11d429e4ce38216338a79fc1b31e7d3e7628783c50edd3e662908bf69f2f1ca43254f918a0612ac1a18c59071e3e3602383d09f1715b40fe84249f0f12ac28183429a9f192c0f58d4e9f0b116c7c1c4670bd13dfe2de8a6499f718fc67d4f7d8092011418649838942260a7bdcf0f0dfd3b561558ed4898303dc2604f798a1a1532764c6711d9214f27bbc3a7097d3d8622d8f609eeb0b1c6584f7380920f4a48dc5bf12353dc62e4862d0ce13dbe16b87651e9926662df899893e716f44f94bb58b7a2ed27b6c48b19453dae07b85ee9ec312348454f598b8228727a8c5c117a53d262df89a6991332242624f478a3619c2497c5bf125d3bae2dd8eea9e730b442f64f318b7e2fba603cb3d12ab16fc4aa4bc5875a10941e48c06930f261c5e285c317cd261e4c38f2d8b7626226c3cd8717dd3c0e78185ec9e4b3ef42f645f98bf218bc24e8f198a36135278acc330b7e26ca397c72f0f593c4e2df8b729e1b18e479d4eff924a16fc5124ddd9bba3afa77bc2d720093bd616880a69dd716fc4ae4ee999121b1a2a9c48d0aa53b9e76889211dbf170c50e4ed583560dd2429c2d110a53b4e24585e49da316ec2df891e9d9311bc2e385e49d8f11bc2e385ea9d8307bc1cdc2d705d90a061cd82809d5f16f42df897e9cf319cc2f24e7583d632fa71fc5bf0b7a2462340c68103e52f162dd85bf130d268e71f89a30b8617044be49a3934617145e24bd1935e17145e84e6988ce179271fc5bd0b7616fc4bc4e39924217144fc4e2185ae3882681c5bd164117be2f78d029bbf0b1c6ef4e379bde309a71ac5bd0b762f1a594c5bd0b762ca2712c5cd098938860f582ec9c3735942104e1988b6119c2f54e1788b61082702c9f70b7a2872261cf390985380e2e08b2c9c030b1c2f64def8b822f426f4c5bd1651356e6ad8a249bc717044fc4de1872a118c2104ddf84120a0a6eec2d719c1375e75e83429bab0d2c69c4dd19a9e192a6e0c07b1d7a0d0c208838f020600826dacf510c99367e2878d9e9b630b1c2f44daf81fe0082225c29b0902112a6d5c53f1e1a191a5f9c51b17e5368e28783c71081367e1e283429b3303bc07a476382ca1d8a6cbc49f1b2702341a98d91905e19326c7cf65032936361dd8ca28e1f1c3c3254d8981ee1ce26c3c5bb17d5360e2fb82ec9aff0b1c1454d778c5619226b8c39d053520be289876d0eea0afc2fe882e9adb12346b4c6790bc933262af862719911f8e28586790fc5359e07a8f510dfd35961ce838f1e15079e0f381d9084935861dd87a29abb0e7c7854d5b86b626ea681c64b0eda3d3c15f8d029ab333843264d578b76287a5ebc5190a362f5a6aace931aa719bc74b4d4f99761db26a6c4b50c31352605d80909a8f16ec59c4d458b762d6a6a1c7631e4a0e2a2dcc55f0b9216e269fc359160134f61d38f089a730b141454d378232135a661ccc3097d332e6658ebe8e5f1cbc3278f1e9a670f242254d2f84120eb2696c209084934ae59c8d298b762cf2693c5bb171934862f085a09a3b019c0ad4d1997c216ec5f14d039e721302432c50d10c9000614980008daf082c36b429783420a5a20bc46718c506960d28416810718a4681402f805e020a427c61f109d32c633c8cb0833304fc0cc469d816e1a72040c02d0101328e2898ca28e87038c3a1468781561a1a22bc34f08ad345633a8c6a8f7f17143df432382120c8a688cd090ff9342e12385e89a1301bc03887629973036c007801d07a632e41e84d0785da17dc25f4737827e009c39b4d03893a1362646cc8d1b8533fe28484108c6318c4314862f18611aa601286a8800703ac0014cfd8956103a67dc619072633e62b8802099eb1894763867089970e3437041df83be132a354c0ab0d5133ce23284f30a6533c62868353100133be0eb823299db13fc36d4cc999921922674c50f0619339e24f84be99ab127c341468f8d1e19c2366c0ad0d99149e24f8cd483ef149c0fb4cbd834a32f2040c0ad010133962888c3899c73c2c66fc61306191a9e22a86a6810709e40414cdd8cf2154a66dc1cf04413366346864c99ab1a3425f4cd38bba19b2668c2951f8d0ac67eb8f1e84bf0ac412f4ccfa006))) (q (q (ReplayFast.packedGroup 6 0x18c06850778c961db415f90771bba42ca5ebc3cb17ad432e2888fdf02163f82100c56d04021092864cf01218a16820f3c1e704d5431e30a8607062943162ec826aa10341ac3559080a187011c08b506189024182860cc7116ef429c0104b0f961e2dda85fcc95100128ce1ac8a3284ff09fc135809d014a0a9479550bd8cf20704216504fa1160022795c4990bd12a8e2b68424939f273c79b876d1e9e0e2c5528aa30a323caa318c631209d42ee144828b057a09aa85cc10b038215440c6800308210e46023817d079e0e4420350b78a5642d40bc8550a16b14ac395505d8b7a254a829c10b18b13f6e2e285bf15913c9e1ac8e73929a16f449f4e578b8a16fc5964d4d8c7a3532556c665032d03864f080e1155a3c9c583442b9ce610ac72b4f8595b216ce1ac85b29f0739ec74582711be139de04d8fda9c0f01ec7034e5d9bca35947878e59987a416c7c28e1a9bcb3594211829b1bb712047c14bef97de39dc6f682751cb92fbe5f7826f04f237925f7cddb04e23962493c35b06b2249a13bc277081a117e22f853494532bc46738ada937f3d3c2f88363071626da2f8c9bf1bba28a2293cbef0a4e17c44c64ea79d4e19bc75549bd86aa26f238ac6090e290a760b8905284cf0a7413347d389621f4a29dd04b07cd10b664a866c884f421c84785e6852b370c71e8e6b1cf6383c714813b084d04867258dc31c7a39ac6f88e9b1cf63a8474f80b9009601bc14a84550a7610b4090412d81c604b270ec8c7122222b444a8d4384b2350a64acc950325381e1c780209b7b144c2838425075a15ac78383cf008e417265bcdbd1c0e32dc6dc4dbd9b7a36ec09f8e1c9b7b04e409d8dbca16729fc6738a7298db31b400450b1825e0c62857c49f09f9394e24687c49b9711a41f449438a36250a34dce531b963a54718869b1cdd426e55485a7153526ce84d89b2961f2c3c1aa8a989e5f2a9428c8aa294670d6c3378a331e5e28ba793cf2707153c4e78989629ca339441b98e929493292428c8a4aa15b02941f450ab8e3613c42f450a78a0e429a854cea10cde3a92853c4b902e242947878406a14b141c82d840f084205c477c50878bda421c2f34b7d974616f45be4a538c7e421430c4a3d947a294a851c17702b528ae1ac8a2aa1431894325868f0ed61454762908915dd427e2df8ba497df427c5f78bf1093e305a5f7c64d0eda16fc15f8bef19ce305283bc9ff19ce28427b8cf7120ed2b6659f835915b1427e84f85bf1865427e326876d057e12fc79840e781ce186284ece8b1cbe09bc73d509b9866096458750998c8235324b7c96f1365425e21286150ad615b417f909582020082849c2e105c600825ebc351076e2f5a842c2e521091ade02186b6a1230b6427e508f813a027c2ed50898962416a4c9c99f1336145c4c9508788c21262842c2e70041420e22f8498a103176c2f4507f801220025b7c76d0ed63d3c15f8ec515de273c5ab838b19ce2a8a583c6710c5a2c1c1ac8b6e8d1f18943474bd7822641f2529caad06c6294a47acbd711e941f63cd82ff05c2008283bccf520f20d8c83b507994a217245275077955617245544f718dfe1dac1ac835b1d8a28ec7b88a38a0eb044c1805073876218741f785d50c8212d41738618968719c41b18b4295df2bbc3384f558a221e5a400c50d10012bbe1ad8359146a146451945b395f22bbc28c85b29ddf19047aa474f961e350c51345278c9a1d3c2938eee8f1702343c5507182520c4a354cdc30d5237c2837c109060128c61ac835b14613d4e53f835515e12f765bb8b71163e2d045ac85271ea52f6674583731c9523f61aa88c891eb2f642908bdc91e723cc47e852111e92d8647f851711f528f61ad835914792d5e5228a9f86c62a7a070cb570a322d8206fc0df01c21862835c09f0395419e1738314a0cb06f4053505f8a26112282ecf650319416e2838404a0b30b6416b8a349e572a6c5518a9d1e562a7a82bc1cb03192d0e5a18aa4a0ab327c37f49cf93b2273c4eb89d113a6146479550538972103a827c627180141364db8363137d3bbe6ac89fe8e9f356450844199dde1d3c20c8ef2a07f005481f504b8c7a16827a0c6751e8141261c683eaa08b094443f824aa06318bc8185043848a056a78bc5211e2d234619888d08f4f06ac28a87a69e2f128478b503b875240ea81fc00d022e3f7a7f7c1c71fdd211631b8844a07b027c29b503b874e2df24c1c49f130540e62888410a06f160467350358b52273a67cc63d0c3215be2b78cf8810b0ee404250318e62128429084d702320c72817c0b9012140b62458f56a01319ec80446cb83de0b5c365502b83f6082c010502986722342268c64109a1409e2df8b66a043077c126501b934a16fc613501981de1eb24d7c5c30b7626ba7b7c62b1edd405e16884950bd13cb62e18f2c8d9718d4365839aa0270b5c07b82eea0233d24614500d8a221c5a805c33f0ca123ce28c851b11e52d0e28c8b4285bb0cbc16e5007874e339a802c3b9177d16ce2d98f2ea00703bc26250018a2e14fa7ffc4e308d214ca7fec191032600fc08b4ffb81ce04c2764c7490f063b227fcc45b21153fde0d9853e9fe7043c10b82fe9e570e8c23a8f2b19cd3b26317851b1d913fbe19d88d09fdb010c0ca4feb8a0e10da7f4c5d51e153ba607b8ee89f8b144c21b4f0f88ca) (ReplayFast.packedGroup 6 0x187402f81210a2207a40eb87a3076e07f433c85e70bda171c2eb8e531c36099c83f83910306154428a8f550b3a1a3c75743918f460edc33c85ed0a2230e43704267869a071c85f41fd83ae017c3d183b703d214440908f8b0c3a10b47aa809b2196199484341d780be07a428881211f16075c33c85e70bda121c0fe8f0b0c2615ac18685db0206028401041fd83ae048433c85ed090e179c02f81e91f160edc2ed80a11ea9075e0908f8b03ae199421341d78c3a017c288812103ae432c213865b03d23af40fe83ad1e160c3430a860702061d020fec61d00be144409081d7072107a61e58cc283af0d3433d90470859048602f851105a2075c3d18cbf0ad20edc1e58c6903fa090c11a824103d2199409082671f821824208810303063be42ab85e10a75099e33285111876412c0c18fce824314440908fc10c1210440818ef907cd048611482670a2230e48258dc1030605f42f085d7023e3a840d48120852b1a3c8508a4906c617c20f4c1d7197e090c120822903fa1e8c02f83cb076e0b3c30e880121963d520ebc26703ae0a542b681fd04560b940f4429583ae155402f83cb076e0a5424c459d9106202c1ac88208933075c2aa849900be33fc30486130c2e109411a8241062915561d68f0b046a0904863449983ae099c16082d100be155424c859c8aab0f2c1db80a3210a15541db83cb01463d5234dc313046a109430a8607062d16761e583b704ce0b3c8659085072215562b681fd045607a21c8c5110796432c1db879683af017c288876f0722017c1db8243048208a430e855510020b44107823503fa07ac13382cf03ae0a5608186a083af023c2888679217230ec0eb817902660a522aac39103fa083c16082d1059e017c28885551e16184c2b5830d0206042c77c859d004115561c882cf03fa083c16082d100be0edc2aa8f55014616767f084998bb612645a8455580be0edc1c88241048607f4107810b1eaa051c0af439185820b44167805f075a10941e586130ada08cc06b81bd868201a412740d78a221e6202fc05f0f463c2c2b580d7215506ee7ed8e728343049418b4169a086057206bc05f1e16181c30a83ad046a090418a805f1e16183430e8c3d1f4e330c3d183ad03d615ac16781bb100219e428681bd05a2023c120824304d2035c0c1871b0aad035e0eb81791d32370c7518e7b1be2383c71e80ab004a0fd402b834501ae06840b48f930d25075e0c6812d119106f602f83ad048208d478586070c2a0c5402f8cc3075a090412182c1059e3c2c2b581eb1f4e1e8c61e81bb0a1a19e40e081bd01fa3be42ed85e502c215440a382c2837b07040b141bb939e429c852819f1df214d20cfc5072181017e30e8f07037a143433c819f1cba179c2f6848700be36f42ed822d001220040dd8047022e060c1c8832b0aa241c429b41bb833e06f430e8e5d00122004286839f187a06ec0bc8407132d06ee0cf805f037a19e42f684870bce36f42ed822d0b8e1adc0dc81d7037609340f583031e0e06340b28f651cb214ac28a812f0d3632dc70e868f121e169c47141d7826e0cac0e081d6892f26cc3a741d79be22f647258e0f1f0600b40ce86cc80bf06f433c819f0bda1adc24385e71cba3c1c61e861d00be430c0dd849706820024128825303ae0a9c2c282e90bb6167430c4497869a071c2aa405f837a19e40cf85ed0d6e125c24385e70b8e14347838c3d0c3a42f40e0865f0aa2145402f80ef008e0f3c00f856b05d2109430c81eb0c463abc33887831e9e0bc4699405f838219e428685510c3a42f432f8f07031a01dc7b280a70a56176402f452d8a2a154202fc643026a05740ad824500be109430a871c833f06f478382d118d21df4296865f21860b0416886790a1a18740cf8e5f084a1854303871d001a26fa296c2c105a23c1c29683cf00321d62296c1c1001a011c0c6852d1ec91df633c850d0c3a19b4306877d001126fe0e284870e25067e28685570aa2067c0c647598cf214340e085570eb21542464c18d191a059470e89bf1192244c44b8d43115d26fe79b876d137e0d6c458c3591161265e4cb8eae8a5b143405384870a5a33724cbcbd11e6e1b7e3b68997131106f66de86df037a423c76c85e8837b06f436f8b6f18d2397c6de84270cca196c30e842d084a1854303871d007a011c129824d032e0cac11690809b7b397c65f41bd96de1b7c72f861d085a32fc212860d0c2a181c2b6871d084e010c01e80470cca094c1268197068208cc0de80a5054e3caa216c34d0cf6421c2f681c3018610b236fce5f0dbd273e7578bd11e6e273c793876d1fb63d3c1c58d328dbf2dbc1688c691e0e30f430e8cbf084a183430a86070ad61c7402384f10dbe0f5c6e5905a8dbf363c36f8b5096df30f4331865d16de36f48438427013632fc414820f071a42126decdbd1cbf083c36e4dbd85a231a41608b6f1f96197430e8cbf084a1854303856b0ada1c74132803d09e2198c2f28dbd093241ac09b832b1be21aa473d82751cbd2dbe7e585070cba198c30e90830bce109c2e38cbf03d6083c5b78eaea1073f2c283865d0cc6187416890cd079e15ac21281eb04823abc5b785c721052dbe78383cf003e0ba438e8623073e2f445b78f36a107179484190a91d5d43361688013041e32fc27886630dbe17927e5c66b0cc60b3c7e5908681a3)) (q (ReplayFast.packedGroup 6 0x12663148cce843f02ec1ba40d581aa129426b41b7843e165202dc69f00b5015605881b71fce015224bc50f0685112e33d82cb0bd910d60d58f96885b181c18e442785b213ea20ac5030cd90fa633d82cb0bcd0f3e498876c8723023482f438986a241ba16ec34911a102162878084815f0d447f9402f815e00ba164c50121690a76283829c852f18ec33a82dc852b0b2415d80a684ef0d3c3bc42379e163e2c2ea41fd819a3fd20dec2a12065068e79285e482ff15a421a416980ce04a40af41659c1e370c09d8e28800300041a8820d084a18542b58ff305fe04047e3415580ee01d473b400180be0004075c353011a08246bf400180be144c000848d035a19e42f682d10cf21c4a000c05f04ce144c7c58001078a060c7858613061a040c01080d180ea01ec224400180be144c00087a31e1615ac06840d380ee01ec20340d187ae1c6c22140018002017c0fe82671f160ed406985690b0a181c30980d107d642b407581238256372c27140eb868208cc0de82d10495034e00080d300be144c7c5826703fa0ed406884b902e2101c20d8439053a18746e5826101c205c432c80150c7a037c07540e982560c62069cf8b04d203a4212805f04ce07f400083b501a2034c30e81230b1e055429881d7068238f473d8ea10dd21b0c7f88cd11cd608d411c8de51d16370c74d804b01660a5a0aac4b50c7a05fc09580e5068208da091c05f076a0fac7c580e900be099c0fe8001076a034430e84b50246036c07281550012138430c412389a6109406980150c3a048c8428f632131048e7c58269068238f473d8e290dd21b0c7d18123060e39ac11a90aa81d73f5405386651e7103a67c5805f04ce07f400083b501a2037407580e901c610940f58015073e068c0b2842503d618740b484970a4e09dc0eb8341072235d4311861884ef25bc84f85bf0b4e30ba0b4c53102d2075c1a08fbd215105a62988f8b04d20594212861d04ee0e2414a8168871307ac2e3908f10fe072c65b88f30d1e38720b4c5e902d2418214ac2410d3509de1a08643046f35d430c41a381d6038c0b28fff0c46190431e83410722372c27890a881a30084861807700ea026c82b400180be144c00083c519c5000602f82670a263e2c0008f0b0c26183430a856b01a2068c0108ef9034b01dc03d811f0f2103460008f0b0ad618543098f8b00be099c289844b00ea008407e80d101da049c785856b0f460faa0b4d0a9046e0aa2068c0fd1e1615ac289844b075a038c0bb81688003017c1338f8b076a0004309861501a2068c703802100ee1d4a0d1c51301fa0a740b880ed080e049c20d853481a3000402f83b504ce034400a8fc682f3049418c40d180be00042c283b5178a03f42b486150c260344076812707d50556289878f079e0652068c05f000216141da8bc50ad2181c30a8559073e07f40b280e31e0a0344195831681a30fac06881551532305c5f88c31144e18cc16b90ae82ab3e1478940d19fc6192c3b682bf0dde03448598bdd06aa28a2068c0d114664282068c0d11ee210b434740d194920d8c797400180be0ed47c5826903fa144c30e842501a201dc03a807b088e09dc0aa86650001051e0948c370c2e313a000c1eb073e167400080ef18fa374417886250df238944254001814614cc03d807700020cac73d8ea11d3638f41a284e70ff10006051853300f607ac1cf814702f2189479b876b1d8a068c00082430482057a000c077014614cc0a3874d00ea179c00085c707122bbc5a187da83473b6c14a860907d2171c2d085e7047642a20bcc7eb0c5641da0aac07700f609dc0048075002a04dc6c781930df6054c0aa80751f061aa20b5c2390631038616085d90bd1034602f82671f160ed4010842504d207f430e81a50cca038425c81710ea61e3c21c841b1e060342070c66501a610a41e780e10a6205e42138e7b1d423a6c71e84550346139c0b586c9013210542db8fbd1d49109e12086e10bd905e607e80e302f205a2070c3cf03d60e7c07080fd024e14ec0bfc4b51ffd038625a865f0cca144c0b2817f01d2111c84c86190902123c311863d014e0b042f383910b8e0a5456c85b301c10f3e21c829b08ce2d420d2c05f04ce3e2c1da802101fa144c0d284b902e21d4c3c78194834b017c1338f8b076a008421282690a26187421384990a6203f40698513001219b41e78195032211040d2814f029a370c73d8ea11d3638f474f804b016a0a5e22a8296834b04dc2aa815f1cf638a47078239034a39aa2aac2411f7a17a229dc6090c1603b21e7c0fd01c614ec0af815d0472090c0bb83ce8a77090411b824521460f3a24cc0fd0f1e37940ca82430482038c0af442780be099c7c583b5084a18747828021024e12d421384810a663b6a216d07906c6426a213c269084e144c223842d024e03f40ae44278a26002433680fd048208dc12283cf084e10b609384b501fa05dc076860b1ffd109e09380fd02b50f3e2898447032e12042ee82a920c90e4683b849684cf0f2466140d180f6029c83282d101a107f6289861d069a19ec1678ecb0cda17b478584390011017e7c5861d00be0d4c10482c71bbe0eb4212828b00f2183430a86070ad6010c7aa871c83af18fc1178fc0817b02f404741838ad60edc78540019bf63a1c7498e45015e0002090c3ad084a15ac1e7405f9f16) (ReplayFast.packedGroup 6 0xffc68544078a02101a050c0a10146176a3f5c87b0b7621b23edc0a301420a8c2ed47cb8cca3802142c22f058e092c126832b0d460a2c14286650bda179c06490c5002201a2161c20507110aee28783c519be206214ac353011a05c4010829520461e5214ac2bb052a106c20282c3088d1a561a7820505051a1e34a86868f43031443f479f80ee029a035cc7b00d51e7633085ec8f331d443cbcc970bea160a3c8d07b0b4107560e781d505d908960e782248f1f18ac7eb839a8f07160c2fa82ec8efb0b1c35f477988820f323acc6610bcd1d4e1958d7882db19842f28f0302d91ad630e861f0d6905a619581688e9f0b041168250837b06f42f2474d8bb207f23a0c5d90bcd1c9e4798b6112091c7e31f831c8e3b0cc4804471b8c3e0d4c79140df81be008236cc1e504c9105600886d8837b11b40de40ad8496093403383408103187c32c841480ff1464656402d805a02b403f85c5010102f62888dd6806f00dc05e471380821f12388cc6d071e0022386cc3b0a121ba60238342807f10f401f87c48dc30c8438646cd891a1c7a364c079054a07f2113c299044d1b0e5b88aa906c6293a055c0ab00ad1aa60ce80b90d5d1176152826a87db11741f646a1864e08bc125469b8a1e0dfa346c33b1dc5190e43687b503de1f2a311c3f90995116e22d8fcc894b007c00e82e90725128e45288a30a3622ba231c0e3025d045e01c8116886b03140e5430988c60e541f742fd871e3c3a027c45908a614f2026c04d009e0c22124c34b058a0a0a0f6c6a30491068607b886682c304a40b041278d3625fc09389730c520bf448c81a112ce16a42d3897912f61e8c2b48cbf03d63bdc49681d7030636f20d0c69b12fe049c4b981ed12a63b0c3bb8655034225dc21a82ab06ea06ac2868c40886b06846588976834310d40d081ed09461a6c4bf812712e622344a98ec30eee19543ba85fd0d7a1db415f82fd12320fc40d986c706ea25c414984a5200225d4281830d01de051401484f781661acc02b44a5834210d425186131e1615f44bc44a38d3625fc0938973111a0bf448c86291ba203bc07b897103e314441bf41ed85fa246434d897f086a049c4b981ed12f20eb40f58ec30eda3d3c32141ed859e0bf448c869b12fe0684446812712e6168c4bd8ec30eda3d3c0f6892d064e08bc346824a83db1a6c4bf85a305fa246431181f103da15e4093897302360bf448c82d70d3625fc314879f0f3a3b0c3b586fd06120a640b786db1ede128c25284f68c470bf448c869b1bba25fa0d0c4350d3625fc17e89190f42019c0d08953059e0ce4128825303d6188c4bc85a30d4225ea311c2cf00ce0ce412982510f46312c31182a719dd06860d0869f1259068617e8919024e25cc34d897f086a019c761876d1e9e1e8419581a112f2168c4bd822f049e1a360f58643871624fa0d0c32b1e16330c7c586150c0e15ac0d080208c47019c19582cf0cf6312c2f68251054e16162428f4a886b1a6c4bf843512f6168c4bc83bf12e20e7c093897308f73c24227c68d1d8510d617e8919086a1a6c4bf844f125a0efc4bc857d1bb9113e21a83af07821e8431f822f210a113c4ba8981024e25cc34d897f20621dac761444f875e0f043d090850c7e187c32c84ab0a0633ec30c85f101ba316221ac39f12e2049c4b9869b12fe14ec4c0419f837e0d3481441278d3625fc093863d12f6168c4bc8607084a07ac320892d0c460bf477b8918824f049c17e869b12fe259c2d4805f12f1049e34d897f0f420f844bd85a30c4e25e47c583dd07b2067c033847b12ee113c21a85d5096a049a21ac0671e16330c3098021024f049c271815b0a2a10d2227c19f07b21a6c4bf83e112f6168c4bc8f8b0f42113c4b881e91b5d11ee33c849119623c0c77a444f833e0f6434d897f07c225ec2d189791f161e842278cc301fa0082227c19f0d3625fc1f0897b0b4625e40778f8b0f420e7c2ea84b5024e138c28a897d098a1c9c76286431301067e1ec83dd0d3625fc1f0897b0c4e168c4bc861d1f160bf448c87a1111a1aa44b880f70d860e7c1e185d507f61f3c22780df0ab2067c4ba893f093e4242227c3fb0f9e3b647c58e0f1b72384c2278e090b0a090483985ed0cf60d02227c0b507e200a402b8e1b0d3238442c4844f08f51b0e17e8919111a1aa44b880f70d3625fc6a783ac8d530bf448c869b12fe12a41df83ad06da07ac0778dd08d4308bc6ee892c8d3f0d6c4c0469b8d6226047a1892d06760d6c4a942fd85fa25fc33982fd12fe0cdc77143cf866e08341e782f90cca1c4421243cf8c2a109217ec2fd125a1a6c4bd85a30b4e25e44b38edd1f160e7c1e183b1077e25c41e789731d7e1db415f8ce7033e25d21e7c3cf1d7d0c962488d6885fb0bf44bf863b06490bf616f83210d360bf44bd469b82fe268a192c3250ca10bf63d086270b46169c4bc8967041a0be417e8425075a3e2c33580ef0baa0efc06e89710be21ce44ba46438c4e172433845f18c26103c203839d1e1d177632c8fea8b672bcc1b18a808b2b0d242ca459d859e19ec65f85ed0bce0eb423085db211e0a9c125824d067200f4767431f863e3d122cac31f0e1915561a582cb0cf60e121dec48b0fe21e54651808d06a60ef414581d9004114ee1e78f368a6738d471b404b80964102293c50319f913c61a6861f1e45))))) (q (q (q (ReplayFast.packedGroup 6 0x28764168abe942f16f44fb4a0f91722ce24e6c9cd1e15281e58a85a916a527f62dd805e939b20c410a83ac937b07e410380208eaf12a43ab49b586b60d644da48ef937a2732476c8ed0b7623ba4fcc32d18d527ae2dd8bd293bf25bc5f549cf96d616ec5ba49cb9a8a2d7a4a8c95112e126ee30586030c22185c4e7497b8c2a182c308861703ca4322250c4a10a421352490c62b0c4a29ea086c5bb172503fe07f810d004122ae3178f468f8f006c3e3473590c6432a38ac6130e2910d6286873487ef0fdc4bd42c38cf62d3a055c3350585009601280aa829b053421a46318c8a18c240dc50310351c36254870c84ff0d4484b41d983b209fa3e9ccad160d1f1e00790a68e2b12dc38a47718cbe325239dc50d21711cd633290b68e5318bc78b467f8cb21f4a318c6250c61122628584888bbb0b947d044cb8ce63b4a223c2610996111a022c0451e690c461888398800b3e8c7f880050e6910fe021838f087e0f42279c4f31de513a608881030add135e1dd8442883b24242e18892877b14f4274846f080623ca194c49b0c261dc214ac49d105d03ee7ae86091e75017e4e5805f19ba277a02fc05f142e03ec14a8a070a36289214ac0fb0a2a0d3433d805f142e1f1c5128519141e196425890890a0e0a74207880f143a0ca449082cb169e38644fe85c113f202343ca841d052a34e41de8011009227ac22e83a71d4d0ca64078ede81f703ec67e8a068337191400040fb869a19ec80a805f142e06ac07d89cb033604e4511419b8e76289207dc1ab00be285c09c80fb144504e63948ec281f706fc45584d3069a017c19485dd137604cc298811b1c5d03560ec845c80671274314864b1f2e1db43b58775057e1cc42fe87ad1e12135c06a853d0066066c09c80fb017219fc80e4d37892a33a636a8400862f126c69b83168e771cec6744081869a19ec0404d3f86a610da685c3c106d933fe1dd8a9499fb19ec512805f142e3c745118f370d1e1dd42e385fd1e4133ee0978297026933a61b189ba99c70eec697405f939633744ef805f14460d347f74cdd86b2289202fc64519ba017c00081c7143a154c6f14cdd8922017c346c6791ef1154e33c850b0aa5017e66e8491091a27e4346805f1eb1337628686790f8e337266fc3c50f451a3633c8f1b0c761a346ad89de99bb06f42ab4cd18b763eaa174c0e505d1330e1048cbf0372377a64fc34b201106f60de85ec992f032c0e5475f8cb21d7a646c639201531f62dd896c98ef12a461c8343008e0e341e84c6985b61d92627cc9f1e6d30de1978c6a9863185417382e51fd1234633988d088e711cc28e8f7a985f0eec1d64bf18b46189c7ec4bdd80fa09c421543e787320f9a5ecc2f710e92f16098817306812ede1aa8363163d2dbe022804103292d861158eee96a317042de8c28969f0d2c0404b439462291a1c4c3350711124e33c8492961f17042dd8bb695cf081c6bf4adb895212b40eb4237846e3e2c41885d519852b661e38ce8955b303c54cc5bb18290d1673e83451c811d9e1a7876694970d3c10286e0862f182430b83168cdf37243378dcc82030d3c17181010ecd1a6e1dc869a9493181c60847dd86a21f7251fc5c1158528f62e08af294730c1c7184a338b762bda515cd61000123f61d9836c9173082465f486990d223f41ad8363117128a61a68384944f198c556497f887a1f140098e16863f0d2418f4979871a0f9a187c70712f10896112802912fd07860f0830f0465141614d84210a0a103a4e7c1e504d526fe1fb8451009526ce05a804a932f167c4c0c46b07dd039e07280e692ff3e0402b497d818e029a32bc19d0526195a4bdc02912f10016002822092f302d402b445b8872116a34ac2c70d2925de69f8b6892df2ce41ac8ad2925324a44b785c312e11b0e3618b0906aa2a4a4b8ca8f16d60d54581496f8b8625464a88a4d12a70d8c553495186b60d6451b493f8d860d6c1ac8a389253249c494893b06c62592493c92712720d544a848fd90d223f446d486990d222da498ca3d161d24b675f8a8e9233292c1b18aa491e7144c22148c980920f52458c7eb05111ad602186b4911b0e3c1e94869916222ca423c35906b628d2416c35b14551efe5398adb06aa2d023a3cae714f60d545a74361905a1d1c3228001105a111442383610f7d211e4168445108d20b6434882d10d9220e2868a3e90db16ec2e187b090c7044c431482d8e8e21a42d4886d0b7620b2436c869111a122c41cc5c10b7620e2434c86d0f5616fc4344867845e0942431c3510a223f7a42bc1091fbd201e006801704321fac43347f980ea01e463b4445891611123f9c50f078a0342205c7f90fe6102c40346e780ea01e437347eb801a005c3f54847858e1efe3c487bf024d1d1e48c874711911fae16382188e8f1d1c42389190146006442b83e70952367c3f548578a1e0fe406848478a1e20f603d8075088d111603d8075077611123a3c91910f623cc3a381a50a0a20f20d2c659014606923a3c87b10c6220c42b883d108e127c28c807b00ea144c22380d108de0e7c3a34919814600641518f0d07dd2416331866502a923ce051801911e6213442283ee91e706b446448d1858e179a41ec5bd1079232641e85bd10f5223616387cb190d21b6163886786a6321a425c0250b5e02ac2c6869886c301d403c83609043) (q (ReplayFast.packedGroup 6 0x2f842a88511082203bc24c8af289773cdc3b587311d8a189425d4a2580c229645128ab397fa16a45c74a59983a16a45ca4a2580c6018476187750d7a18a401188e30eaa1fd60d985510c3e0d84288841101de13a43fa814503ae0b54003883691c72e1c2d48bea8eab24342d488e280c3018c3aa8060917b0d64519475580461d54293835915bd149e1178f370ed63b141ed8361117a2acc26a85c70e3e1a3c03f846306b214542938adc917b0d645674755845e18fc79b876b0e623b1431283db06c21d5445e8ab309aa171c38f90310d1e118c1ac85150a4e2ba245ec35915a11d5611784bb9156146c2e38abf0e3e046426d417986b22b82030c4bb07b6018c117836109aa2acc38f85d708c631b403081790b76300a0bcc5110c3e18fc1b086291d861dac39881790c3213a41868fd507720d4c5124061983a24345fe8b0300c23b0c16c81eb19c112ee0118d8688132c7c2d48b6a8627334452b4023845e18fc0318023064e0b3c64f86a110ce00ec11385610431089e00d82e52161008e18980230642017c2dd8a1f14260c445024023804608bc31f822705be0c52113c4090b52089a189c063025e1894189875509760c4452c47559202372457943119e6e17e43ba412f86223dac48640238046018c0978321062627f2188cf6b062223ea204c9e713da10244f24063865608bc31f8361201e2afc23585d9014e214c031886686273dac18888fb0afa22f2097c755045e18fc833812f06251d5619580670e9e219c16883610b1b0f7c05340238ac2008c7b58a13140a276c0d981390a36287a011c023120223dc7618629093a1dac3988f191219008e2c783f10b56163434c87551f2a0d840114227943e284c2048a048047019c19583db07e208bc31f858f0606089c8078dbf00464212583c3af004115f62be8c4e956b1274761876d0af33d3c16c838b0af21d92188cec30eda0afc42041e186c208b411581e106220082204c49d0a361022420c57b1e1113562888617210a0f044204409a18e189431f85a10b8e13542048cac8aef0b6424e857695671444117863f06c2168439cc61309d2104236bcf4f0afa0e2a2eecd890e72286c07787e0820b04140104563943e2fac4868dc9160505e631f849b0c2e0c7408c84d882e30b9c0bc40ed82e203b22b0c63f06460d4416f83610fc2350c19086e1045e1b5c18c83e3025d13e630f8659095617741b683c107720ebc5bb41a78c4e1a3c5d48f970a76174c2e88367086640ba08ec49d0c4e158c2b0808309aa13e40d38efb0239297e0818cdc80c33b0c3ba86bd0c520f6c117836103661c3c155824d00a201840a1908502321c7a52cc8f71ed62f6a52bd02712b916562e88090863f0b7c18f859501b60c62520c51b0d1d16568158594911b1234342878b1946012444641c986720722514c1c10a1524ae352872b97462e6a38ec3490e39142e33c848d0a16155a352c72b14820d8c4168b070e56290431586a50cf60b3c51446a5956e3cdc3ba85fd035606fc7cb8c5d0a2a146c55a86a515651cae583882d14be296c2e1892b0aaa06ac0df8f370eea17f43128a591f2e317428a851b14ae2954352c5070e5612c43529088960f20b416781c69537218c58346a5825a1a941f183d694832e7450ec5bb174919f643181130a2235fa1bfc37f011a31620e3c67d038e28a20e4c67d0391100e2898402905b20b4520882d176e2a6a416ca1d06aa20b452f4dbd83ca09a26c7c339193d35fe5838410842312a467c41ff869e0c346de84af095a08440ff802098b3144462c8411095e363a1bfc51118b210441bf84af095a3d946bf4dfb87363c7c0f58adb81de2b6a6bfcd4f07a1206e7c8881a95b71f6476a868485130d4c144473b82261f822a8c61315b5000e288873b01ae042c0e081f10aae15440218441000635fa227c44f0d8d37960f58daa970b17046f24b79970a2de22bbc5770af613f26eac1eb1ba913be7a18a5a88070d4c0468391032a100c2774df192d631f62e18c7c851302341444b9997322de46f2c5bb16f52e8e2dd8ba2973317045c2c5bd173112065c2903b1735106e1d98496859b043c84a42bd811a1a1415e82cd0a2606543cf84810f16106c85d801b1ec9378e06d812e81cf039c0974dd983d6313a6ebc1eb1bb9372607b8cce9b8712746344dbd9b7a0bfa6e0c1130fba185c1b6493d82260db2281c503127936f630b830c9b7308143ee4daf85ae3ba26d5c2c70d0935fe0c88c6703191a161a986849ad317cc2c145098a1215326adc5091881353e0238fec9a93146c6d5496b973216fc4b541af835e1c3c05981448edf0efc78d86630edd3516339873c9a8700743f086d70dc1282e1a9828294033c041414521940214845054d398cf6179a67ec26f1bb12486314892099bb3af41864c958cb2186425bc4b9096e0082279c5171d4105261c784f2800b0c1c0a48293000a1bc2635c6131bc21012501c467084103b625c80ec8d6702cc35987448a4328642908a0296bf3e6460e46f38c3e1bca06fcdcb1dd900e601c80de969f12c42714b159b9e382c1388e0c88a7114c6a44053804e02c409f8052939b273410085d48fc30c843f04b078c2e12b4257902b0fb92afe30586150b4126be4d7901a944b170c2e081269447019c0b0402f805e3ea47e140ff895230e407f838d0685) (ReplayFast.packedGroup 6 0x123c26a81b306b23cdc3fe8ad3138e1db43ba8f970fc20afc35e85fd0a3e147407784c5028a150c015835d136513564538a4b097722442df8908891f0d645698f6b1181114e313822711aa2a9c59c8dc913b6292c52b41618812169c0f0822702c22e7455c83591631058619580670e9e0582204c1e100462bf40f08023044e102461244118b8a2f0a204c35916c907862d182270046078457a8b5d06b2307a0f0c1e1063a168c01184bb08122c2420886310c961db436b848e8823168c01180590961102620486250046168c19e85a90e7610442be84d51e6e1ffc4618429091601641dc877503662b8c65185fd0e1e146c520894b0a820ab41af845289ab168c2be85c1158d10262d1822700462aa42be8408897707842d180230976243c5f68f6b091d12ee2d18023097613541ac8ad489ab168c01184d50822292c1ac85c3129513562d18f6b0afa230a25dc6250b46089c01188d715522cec6e48408896317045e744998b762ffa0f0c32b063a019c3a785a3004605840f0863118022c241918a21156a3b0c5f6876d01ae126c2bc448f9442292c18bc5c31359078618e832b00ce1d3c0b080230b460784247831706b22bd218bcf370ed61cc43b682bf0c4a168c2be8ae30a36210418b8ad4891f07842d18023064610461ac89c8862f0c5c06b41e18c4a089c18e832b00ce1d3c0b085a3004607845a444098b862774525895e83c32aa4033832b064627742bb8b3b0c3e042c5df80d70f9e057c1e086090c2e12bc0f0831482c3019c195836102c20f74832431d8046168c2d4822705a72c6c5d08359157509a6280866c844f0c9c1a6900883ab2e742d38c2482832d7c60241158cf60d841698741014d043601d8020820b0e7c78440a996a22f22031c66f1d4e1acc6aa4061822a041202ec5110e7100ee3748410807319e41b0805c804718fc1b0822f00460f8c01c8327059e092c433803b210a0c5201cc063007213e4113831e80bb12343f181bd0a1500e6011806100c608bc1f1863f00721024312814100ba043455f83e503aa0c743968a071b1202a4134431d8cf2200c210410d80720174011806100c60504204862507c618fc1b085c70bae1a3c28a8c6d021a281c6c482690c3e12a43868757210a33e465c84e284d32c442d48b38821b17642eb867905921cb4210906905a21e7a02ec063081218fc117802300c6017455f81d507ca412c2b88613021a0d84271812b10a615bc2f4846f055209a450342a98c4a14645d44269863a17a43098c6b080a10f42478fa50bce0aa43328ae704d10c7633185e6828323542d488ca80bb018c08680231e6e1dac76285c70d1e01fc28a8a070962175c1f18c6d0bb218fc1b084e310a6029c26a90850616017201cc1410072008c1f2867906c2214c2f341438e1a0f443ab41418046018c31f822f00722afc18e81d501520d84011822f07ca412c309806110a617a4237863f09c604ac2b7849902323a9c2938f370eea1af41ac84bb0282050c07b83f51561149e79b87750bfa0d6425d8543156e16a448044bb83560dcc6a98e50863b008c1178039157e0184031863f0eaa3dac47180a903ab137c18e40a9845e0f9482586130c7e0d84271812b10a615bc24c8111189100e6011822f07c60d842e385d70bb200e43478f3706be0d743b68c6d1e9e12ec38f80a710a6137405485150bae0f8c2c7872509aa0a6c69a8d8b03aa01cc35344d589621c9433086670bda10142478e168977008c2e3868f0a2a0f8c1b08617210a017418587a88073008c1f185d700c601843aa8c6d1ed6238c01c84a90c3e1c92142c045061900e6011806300c21d547b588e3095208bc1f1863f06c2184430a82e705ca4214288861f06c20a1424c830d008a00e4126449980923352142c2c71b46268a02ec5d90bae0d84053885300ba219a031c3e100450186117832b20e1008e0308063004613e4142831fa06a276a142c02300c613e4113c17106b227042d489c6804701840118679044e175c24385e4844f0184011850d00c619e41b082270b8e17640e2831f00c62acc031828507cf16a450e42859d861db47a78c2916060e2c0f582851e910c7e296868e844f08bc31f8f69157e16842ff83e680c70f7c0308023092203841b0850d038a3102030c22f0c7e0d8419382cf193e1a84433803b00c2018c11387a105ba0862030c03b064e08bc31f83db00ce0c7c1138218804708bc31f80610046158426a84990976149a2b0c56102e1149e4f385a9142512664f285a9140905c64f685a9143d008e030802302e213e424c89d889f308bc31f84d585be0c8418a4499845e12ec4ea4171804601842b089e28047018426a80230ac222f45094023804613540b88527093213520b8c3db00c218fc1178361065605c40338867049e0b1c8158ee689ab018427c84d50ac2282227cc5611431135603088f700463b0c3ba85fd07b618fc1b0856113fe22bc30f84d5036640045088659095613e4274861891ef0f6c31f822f06c20cac0b88067049e40ac6ab805e821b2d6c2d48b1680c3018408688df968e1fd62dd8b4a821b043403089cb093308bc25d410d939e0186031802300c22894086849917ee16a45c444999e6e1dd435e8625093216a446f87f516fd126679b87750d7a18945ed87f511ed043611784bb093216a408644998046))) (q (q (ReplayFast.packedGroup 6 0x107c4d343e7853a06ba1c2c64b0eda0afc7a785691e1632fc1cf81eb1a0d0d9e4ff8ddd14e5095e1b385f704ad0abe490864b0eda0afc78482af14f50d9e79b8ce11a650abe1578ddd093a28221aec5bf00bd05c60cd817083fb0d3c0fe431f86ba2a3a0b8c31f02e20d9c074c353040a0b1c34a828b0d4603a218fc36706a605c40fec621040a0cd434a897b05f106c631582d7193905c61b381b102e2008c1f38a8f058e37740f58685015106c61c2836703fa06c41ad8367058e0e140fe81b1063e2d9c6ee81eb076b1a146f441b186a6008c52689b914da2a2c79b876d0ed63d3c76285bd0bde299407782bd036202340f58a811b0620ba0fec35303f90e162d480230d4907f61b083e908960b2c33d85d903fa0e121b3c3b506ce40421afc5a900460d7a1dac0230d4a16a41da8411083f0d8c4a4441180461a942d485bf08130d8c57f43b580461a942d4835e86cf16a463e43658bae312a1afc9330b7e2a2a1aeca3706b2293218ec74d0181060e0f481831f163d52093c3531bbd049672b81270b7a2582076c12501fa03b2188c5591ab908b625b8404841f083437041af9f16083c0104023804606bc6588491064a0d8433c8f03045a0a1633c81a308da3de2116c2d10b1907561a8880082cb11b42a6415d801e0f2c0b2815c806f00dc0b5cbcb0b8a26a20b2c1830c3a0d8478586130c1a181c14240378b7a16fc093402380460d840d78f8b046e003c01b83bf1d7a0536081836c806f06bc0118f8b006e34bc163835304120a0c07483ff08ba17a2074cf01049900de01181af044e07541b08237003a003c074831106ca059423180db02d60c7401b814d031905ae24a87c520ad059601181af06c230c411b801d03aa0d94188816b073e089c00780e90f8e0d740778165045a0c74122823f085a109218ecce9013e41ac4c0835e845b008c0d78361186208dc00e81d506ca05ac1ff848508de03a47c583670c621614429822d049a07ac18e416581de14c4750872707f605921b3c2cd0fc10d9601181af06c208dc00e80e90c8204ac25a87c71ffd0d7e2f2808f144d0d76169876d1e6e3aba188c023035e0d8411b80670656049407e815e82d70eb4362824502d5097e0f5831082d73c2c1d686c50c0e05aa0eac1af00460d8411b800f1f1603a4618861d0f4618fc2b483df1f9222e41f0839f192a0fec20f85c704be20a424d81d51d5d0c461888d331312313c07b8fdb110d0d5e1df8bbe863b34cc4ce8eaf189e2ea47ed8942862318946e88d3285a70afc2628988855f1dfc25f42318c7e176411885a084af3cdc3b686831311075679b868f0eda1a0c47a40e986c230c41dd8d61068e30bc2458607046e23cc2008245047203a418441af8336008a091c641024505761b083ad084a0f2c418411d804220c4048c3b51e1500e62b580de8047024433c8361023a095c048811d0c3e008c33c82c719e20d4c32c85ed1ec241fa011c023044e02440ae81d5007206bc15785a706b22ae2157c41113410576048811d0cf2089c011836102ba095e2488509037a356a0aec5a30b520b4a001c6790005047608e815d01223dd44d141e18b8a247a0aec03901210476011831d02ba18c40f085a717022e2c08e8a4b12d5047624e85a7104a209c18189e91d861dac3988f6b0bde03e4079811d084e2ae20f0c15d0046089c18e81af012230945cb8be517f23b0c3b6876b057e3b1471f81b11785057618e815d0b4e024401c8b7882bb1904011831d01220d846128be50c4a0574310832105be0c8c1a88d430e42241c81585dd18121964259872c82bb286c7b585ef120e03bc1958129038205720d8c6250cf235b4834848d0b8e0aac33887a70e1d06be5b285a71631069e2de8bc282f316fc61041398b8216ec5e5412f8b8616ec4d44091844e07840b080910812189c0f08227025e2dac09c890d0366192c3b687751e9e17f4288873b143e05e45fe9001181e12ac5818f3301e905e62888c391b322c0a09cc1e1025e02441958f2917fa414c29884f3181d04be09781e10272069c0bc851b1d860d643ba8f3f1181069e09c812f0122102431381e10a2230e408982af06b2192c3fe88c10eea30e40d986bd0bfa03bc0a281af1ba20d741af853f0a8600a44df4139825e0244204862703c2089c55381a7168e04e439d89da8273146c46a862705b23cdc3b6876b02723d3c398825709b5069e2888c3901de044c66789da825f0244794832b03c2414c2988bf31d4102460f0822702c202440f081a703622fac0978bfd1d86287c3b687e1057e40620d8c1e1081202440d381b10c4e05e428d875d0e963fdc156c359118106c631385a7044e008c32288d5102a204c59c8b47089e146c4ed8a4b12ba2a9c3ae874b0f0a14fc29e87d30b8a0d9c1b281b10b29069e09b81e10122102418181a706220ab41918a1e86230c0c0f08409012204dc0d382ad03c20c8c157c359138d0ab631382ad160621c44378beb17fa0b642f7849d1d8603e4079876d0ed61d94398811c855b0d64569831115c1069e04884090b4e0784113881516d62a9c4098b39168e146c0d3409183c2089c048816195e630741ac8b5a8123102431385a703c2089c0b08453121a2c0c5b5887110de158c0d98f971496192c38789a70eea171415782ad0bfa150c22883570121114e31385a708a6) (ReplayFast.packedGroup 6 0x2d921cbc3eb072e0d0a01cc56900710af61a982bc880718bc25044018c0625ea17ac61305e905fe0bf81c990c607221ffc48d1dc90f6e066870a86cf00743e3434f8cba1dc2048c56b01210c1e32f90ba85f70d4c66142ab85562f7205bc0b70cad0bd61ce85048533033482842859516095e2e1893683ff39d46ee41fd81d207ce32281b9868200dc751417f90c62f5a074c17f03fa03a2030c61705ea0182074c17f037205fc07481d3840a36aa074c0e907c2074c0bf820504da0bac2c780370d2a3c040f941d382fe292c0ff88b903a604c434a8f01050907ce7378e651d52073c14c803503e633b40b740e981d205fa0ffc17f069e08140ff8256850b00dc7188e6f060e25442dd8cd684af0b1c1a386a3051507fe0bf8205069e1fe40ff417f82fe13e438e8928842f0d4483a406191fa0b840308ad92125080e1cf840283ff36e46e0879b05c20f04583417582ea153a0e4c1131b820db410b820283730cc41a48621040a0b1413b897b0505045654f8b4081170d2c16281c880c70efc6974037806e0d840458063022a0d3c288811303fe0f041d7820520f9060e1df83ac822b00dc045811506c219140118063058e06e422587cb030506e601b808b00c6122c14282c30cf63fe400484f0830702240dc831e822b022c031861f022a1a544bd8db8822b022c01b81150f960b1c2258063004619141b0825681c303847aa4115811600dc24a8183022a0a120c1c34f03050a1601b808b0c8a0b1c031802306c20d4c12bc08906ca06e60fc8ebd2072040c4de80e1875e02f2031c08b006e018c070812589161e2c16387950bd2376c0dc40e180c600dc045848b011a0d4c16382fb0bd1018e07080630116008c163820501121a540928ebb04960cc401189510b460a12070c08b006e038424285d71b610386045825700c60d4c01b8361058e0814070834700ca029a0a0cbf30281095e031808b06a600dc0c1c2c7040a0ff41a3406381160d4c01b80230c8a022409c8063092a019480b8367211d04e616388b9041234bc6ef831f1d76112c1ff824c80c7022c01b82c706a6008c3228063089604e404582c700c617a41b080e10bae029a031c08b006e3dd4011846f090a018c1f483db1fc606e432582490aaa1db43ba81eb03563d3c2fe854303060e2c12b43db822a018e0458645004600dc1a982c700c604e618f81eb07b6017c09c8a1687b7008c09c83db0c9e1ddc325862b0c4e2a221edc38b073628da1eac55f1b850c7e0568ebb0505018e01b83e100c50abe2dd831e80c71914011803701160b1c1a9836503d63dd4242826d06c2029c29a828d0bb20ff43118063055d02261a9808915cd0d9e20083db07a90d9650080ac855f0abc2bd80a8868f280412642fb858e0a2c14381f9218904e62d18138855f0abc1b34285927e1b0a12bca130b4628520c1caf30b462bd20aec6270305022e01b82fb02ba022c12b8eae824b0d840924257806e0bec0ae808b04ae008c2458c2f077607ac54a820d1fc60d9c77f8dd11bba03dc45b415d86c2144460883bf02ba0536309814d1061022e12b803701161244142832481170bec01b836101160a76171825f815e0496106827e81170a7404582fb024a097c2ce42e38c2a0b841718fe8853b0a74092c2fb0116008c12b8fe3006e0d8411b801d0f8e192c3b5812502d63b14577835b06b2409214ec257006e008c1b2408b85f600dc1b0848b068e022c418848b185e0eec28984d70802090c78285e9053a171c28a868e85f7095c204825705f6008c4a885a3127d102620485a3202110260978c2486cb019c19c825085f700dc81689a284a30b3c129825119de0a9c69c4257806e095c7dc835e859b37744ec420b8c3a32aa0fdcb3106aa2b32087c10f041607ec166425788120bec3d18cbf073e07ac10682571d5d0bee20489a2821f0d443908301021e424a166c351059a424c17d411586ca0452169c0ef05a5113e5198af28813102401b8d61004624a2204d02d006d0d7e0b889a2866b0cd449985bb126d0cd62df85c3151505c604287691e0900de011844f006e0d840b881e9841a05e613f84250c2a02ba0b8c171006e05e401181a7869e1a5410282c71d760a2c126824b066a1a8a0c1c6290c5629da01bc45306be05c41b085a90b4e00dc0c18a1a806f169c2d481710c8a00dc0008c210b4e16a4011864500022a24315864b0eda3d3c0d385a70b52008c54482c71c421a120b5c40902d616f45958355158d00de1af817902e2169c0f48f8b06c23af401b8d9f06bd05e62d385a902e205e2247c35309650d7e229835f0b4e16a40b88353096e123c25a8a1a896f0d4c2d385a917ca12d6163820909671a1414580890241123e322800106a6169c2d4817100462a24610862b0c961db47a785ef073616f407781eb057a2f0a1afc35f08a7008c227c64500021a92216cb6d0b7e257a204ca910b7e24d20bcc179134105c60b88409004622e4352420384063af20b8c42d081205c466f844f12ce16f44b6444f8b7e17145bd442d881237c21c4c20d071110261af88b90811084630f8210883f1a8c126441186821a8c129440988120d7c0b8844b0cf6104438d860f0c462aba208c35f07d205c42eb867b05860f8c14d80090e350d7e322800106bd10262d4802312a10d7e1af85a9082216fc2048c288823)) (q (ReplayFast.packedGroup 6 0x3c01b86490eee19543b68f4f0b7e07f42de8dfb03a5000e0078035000607d41a9810b06fd000e01a810b0c8a1a6c4d180d7095e2efc1d7800306a60b1c39a89bd06c9027e04f8d368067122c67f400f806a02bc1c48033006a02bc01b800f0335045615f849d1e120c443b2400f822a18ac007864901de1db47a782bf1e3e057208ac389033618ac1ab800f025e274a057c5bb12a62daa007c50d038234743f68191031a1994244855718ce003c09a40338066066c0bf403382fe00dc31580af0c8e1db40198b37168a12742de8b271ac22d742af8c69154900ce0bf80370c5602bc32387750bfa1db415f8035006635840bc811503aa16fc216895707aa24ea0eacd8d103a1f62019c17f006e18ac05786470eda0afc01a81791a0616f40f68b231022273424e8367036e04042908032836f18ac16b8385036d07261c480348203115c10981010ece185417085d5070d06de6648b2a82ff272c01b862b015e191c3b68035165205fc0db83510b762ce45a3849d1dd602346c841b7806e18ac323876d1e9e16ec4ed839b1dd607ac15e417f857e05e607781091996274c0aec7ad13a902be01a815d021605e405783c5057607240f582cc82f300dc31586470eea17f43b686ef021602bc1e282bb155e072428181eb093637744eb89d50a2e0ef2057c6450b7a07b440880ae82bb16ec4a8412f81de0ac2092c5bb1efd044e2dd88a6820b338c00040e98222040c41840af8a2200040c189cd077e080410a8a5e80c3328c703878a806b00d466b803503e60184074820d084a185463f80ae81d300d41574061806a07cc07481b7055d00d60bc815d01d2041401b862b00c2191c3b68751006a19141a88113025e08342128edd0c2a0e7c00082ff024a0b4a097c061020a05e409785c3124d044e01b84a902fe044c097c35515fd044e25a839f10c6044c0bf83511346368c1d9907d03d6160c2ad812e82f305740308105103e07a4189415d820a00dc31580610c8e1db47a7803500be3c7c077815d19ca0d54462901315ad057602f8f1f01de23644b090131d822cf45b38c551cad041608282c700c219140bc81f3040a1a141aa81d4820b018401a80370c56191c3b68645020a03a402f82d706a60f84345815c820b0184322817916ce0b1c1a98b6d020a08143428e02820b191402f810505ae085e0f58bf083db16fc82e406180c207b475f876d057e07cc1a8820d1dba10941cf861520060bfa0f6c0610c8a05e40f9817f000204944c44179841222e40bc83530209018603085bb03da0c4a0fec35b134d01860f982050b76018416386850b7a074e1ad8bc880c301842dd81d3040a0b1c1da41d3806e18ac323876d1e9e235480989da820b0d04163831f020901860308d470b760d6c5f5406183e6074c03081f58b7607b61aa81b883a70c4c030c5bb00c20d541ad8b0280c316ec40b8205042e1f740308de8837316fc4a4415d858e10441454105858e07b201ac645006a07cc082815d000208343f282d482bb07cc08280351516170453481d304ad041632281f5000200d4082815d132207d40f981250b8a2eca082c1f303ea083401a81b9020a11ec1cf83ac820b041459e41b7836e069a0fac03502ba107401b81fd17f505760f980e902b9075657f85c11591057601b86951d7639bc0998a38820b0d5456b4035820a07cc07481f5006e07cc074815d0c8e1db401a81b9020a0cd410282bf058e08840ea85bb14ea38fc3428a64844316ec52d41d58b7629b2041c49d0c56020a0bcc45702f100d63228105000207cc07481d5006a3afc3b587310ee616d431580370b760a0c15984b683ab07cc074810503aa07d68248edc83ab06e44c381f301d2069c082c03703aa07cc07481f5020a0cd4092c20d185d04160ea81050b7a298a082c03703aa07cc074812503ea0574323876d057e041419a41f585d609b410282c70d2a3aec7328e6f1d2a073c14882210db613fc2dd81f4824b07cc07481d50372097c092892e84bf16f45304233853e08ca0eac1f30c42097c1a8829d036e083476e84250786183413f81d50f4a24143c9429d84be00d42dd84b684bf06e40f980e904be3afc3b682bf006e0a74082849d1d7e1db431582e305b631a4664855d120d0b8e2dd88c0853b1e3414e88ec85ab0b8c0574105820a3b7210ec5bf110900d601a821d0b76066c526421d8c8a00dc10e80e9094108760dc803505aa2ccc10e81a709650b560dc8fdd006e191c3b587310ee616d412f88cd11ae0ace24e80838abe33242cb83050105097e01b81fd823604cc71840359fba00dc323876d057e06e401a8a451166291c0fe80e90d8e26da0fec037006a291c0dc8a45093a293c66482d50fae07cc2dd825f149902be057827e806b07f401a421d919e06c44ea41d58c42075201acfdd006e191c3b682bf037219147518341006a3b741cf81b7026638c4259811b1e1223320dbc4570202273201ac03703723f74323876d057e0fac01a839f0b762d1c7848b38806b191401b8ea91d460d047ee86470ee616d40db831305d609b410282c70d2a399474a8ebb006a0acc73786f1043a1a0225bc35515c112d654d893c836f157c2e581b68373191433e81b8896716fc4ab417f841a05fa141c35515f907b6141828b1d7607b2250c3411d45114e2de8e388813171449b43eb8b76) (ReplayFast.packedGroup 6 0x1dba056c0ab015908b603f8ec70551085603b807b0819079e1a6875e834b32fc0b241a39c0e08b20b2c19b02ca0eb41a98233058e049c1a381e704a60a9441041658336060c1d6816503360f0c1cf8037084a2a8c30a8607034618741b38507034a08520d1c6df0c99059628686450002124433c85e502ca068a12bc32b1d4503a630980e906d9048e25483b7024604061e583b70201094e78090c70849090e29a845f08da17aa11cc5070cb2082a0ccc1991c8508ce2ce800284431a1c37b415f826a057a0b5c67902d502fe7b280be83fb0e4c0fe421590623252109c6630be1083e00b80190ae507f60ee8722817f2dbc05f4043808642ea055c1fd1e8602aa0fec1fd06a202ac525820f135d083611c8314840b11a4674417f82fe1202101c977185507f6101802303fa3a8a101c71d000507f638e8321000502ae38e80ab066e07ca0f4c1e9108e24620face351bdd075671a8c26834f1fc4126412f94fa0fb42f240ab86a202aa087c10f06c60d6c54e410f945a0d6452140ab834e188433c81f5025e124c0d6816b0012043c1c780aa825f04bc0ea41f58e3a069c0018d15126107560d3862105f2184440041a78e3a069c08781f50a2607f20d3c1a7040a0b1c34a8f010495069e0d3821303aa080c106421387623b72106c71d02e9080e26589a2834f080c13b86950802069a101c71d0d6200040ba41fd8ff206da0fac85702a907560ea81f51f8a181432841f58e3a07ce001893083db16ec60941d583aa0f3c328860b04ee268a0f4cafb16c60d5454341d583aa09dc10282e1058e1a548628ebb0495075638e800317a106360c6874683a7004c00f807b192a422a0c6cb4306c628c4550417f82fe06345f441c98f7e2d5c1ac835b145d070e1298233049d06de3c48850831b0e8c1d38bc682ff0e941d38baa82f31ed412c880a82eb000c4d7410b881e0adc0858e690a0905ae32c826882bb16fc488414d818e0a2a09ccceb181d04be102820d1345045619882dd02720d240a9812f022a0c020a4cdcb1f12138a097c7a1025d04e633d81390f9e30d209cc50d0a2619ec16e82cf0386421a097c1530601049602383d2822b0ccc33d834904860e02085c43b1c2d042632c8507101d04064189085109d035e3f983c5029902ae3f18fbf0d99020e61d87570e5a0b24295845b02e900d624684190fc500ce163822f083e0a2a001c645006a00cc04180d70066143401a81c1000602ac1428353011a12342a983ff032605243c540d78156000c01980350c8a035c0418a8a81af02ac0018fac8067000c0558a850c8a035c0808a690066297400080ab000600d47948a71006e2a2c08583a702122a5c37f876d0ea20afc2e18f77126e17cc15e81eb0b0500ce0558003020229a401a80330156000c0808a6909162a1401a80d71e5229c401b8a8b021604241a88a970dfe1db43a88115011a328c15e882f073e07ac6b4410b800602ac01a8f2914e200dc02f82850bde364c0778fb10bee3edc15e4101800602ac32285c11516000400180ab006a1704545810b02120404204410b800602ac2e08a8b0c8a04bc20440d78156000c53c8629006e2a14323877501ae29c42fc8a9681af02ac0018a7901ae29745428035021604945348139126e170c7ce8a8a827318a401b87d9152e06ac6a441258c5200dc32387750bfa3e7c28d8a9681af000c055803501ae29c41ab90051f5d035e3148003015600dc323876d057e00d4784839f01ae122c6518115926e170c0198a8a81af000c0558629006e191c3b682bf1e120e7c24e876b14d217045458f0b075a156406b805f084e28ea06bc003015629a42e08a8b04261022055c0ab00060aba055c0ab022a00d2055c035000602ac06b86450272114a06bc64508a604bc00040ab824a000e00180ab06aa0d6c58640ab80062dd41b18aaa801f320c67380ef0405000e3228035001e035c00181f5001e000c01b80350c5619243bb86550eda3d3c6fd85bb01560d544e3400382ba0724001415d862600d40558003806a003c00181158c8a035a001c313001e00d432280d7006e00d4001800f1e5228a408a85bb16b62d4c6cb8b38822b0d4c057862b0a5e1fc434281eb0c921db47a785bb0736276a057c07900ea22c4143400f801e04542de85bf0d3d003e01a80ab006a000c0078f290c8a04bc057400f822a0d54007411583da2ca401a8645022a04e608481010001045601b803500063ca45948645022a16f459089d1164a127c0db411586ce141c63889cd0001003e2dd81208007000c01a8389001e16ec08a41218b7a2b1208ac35b12e1020e44180008007000c01a86450106035e0198000815f082409040838006020c057862b006e19243b685bd13de27c408a82db1385020e00180af006e1e3c0f58cbf01ae19ac28385bf0b7a04e404181218112048209cc1eb0c8a10942ac8f6f027205aa06bc003015e00dc3c781eb1546066c21285591ede035c2df85bd02ba05ae4c1897482bb1914097c3530271035e1b380d6810718ac01b86490ed61cc43b985b50b7e16f44c4816b010625ca06bc425075a184c06985d4815f000c01a83570335000e06b80030c5600dc324876d057e00d405785bb140a3b444fd888313d238fc4fb82c71119035e2dd8003006e02bc5098a0513f612742de8ed11b2627da057c5bb0c56)))) (q (q (ReplayFast.packedGroup 6 0x7c61ac80e883d308246a241338266017c2dd85bd142603ac4fa413386ba2472070c4a901c103a622780e90156271482c813303e22be40f4821c83e304cc0f88165041208da0f8c0e903fe28d20c1c327193d03a60f880ab138a008c0c18af30b860aec4a3876d0ea23d3c07481eb05da17d412f418385a604cc6b0818285a708dc0118af50c4e19243b68f4f0ea202ac4e280e903d60bb42fa825f15e603ac0c1cac30b7a2bda074c0ab138a03a416e81330306122c15f8f4f057a328c077839f0985060e56181a5147903a605589c51e862be4074818315e60aec3b68cbb0b86251c16381eb0d0a28fa15dc0230dfe2bea0c1c1331e862be401180ab138a3ee40c18af503d6189c15d40e982661fec16980e915e50b4e07781330d3628fa12fc1330b0617041cf8f6d158504ce0998001089d08de4a385bf15ed07fe05581ff138904ce33981730266087664788be83d3096478682dd1dd22b7a099cf4301562714099833b03d104ce09b81e90cee22fc51a8adf1b5e0b7408d861b0a220d3409983810706331c1bb41f19e862be20dec895124603dc4c5417d903206920b5c3631181056e2dd88c4828f170c089c5bb1125034e2528f8c816322bc05889fd114e028c0be816a816322bc089889f0162034c0ad88ad13fa229c0518fb90946051a0adc89f04b2056a089c05f1f3a044a058c429115e02c4453800111360d641b1889d1e7a22620bec8af01a73c340694147915200dc0a38cf482d7228445184a3114a17e43ba816b1e6e22b20b5c5f90f0e22ac2e382a311521bac2378e7882b7170445340d3843a22b2051c15b01463d0400040a381a6028c0f88367046d034e051850103e206f43f380d3188230f20adc0a30a0206f433c85570c3a028c0b5834d03e20d9c33c81bd0922121c0008e1b109a097c2038cfb02fa1cf4264824502b632dc434425f895630f2109c30b0261028e0518679037a1e02051c67904260c94658846d0542176c1f080a28427097c33c80a38426028c29b425f909a0002109d03d20da3bc20f8c50b037b084c33c81f10a8a06f42f6836104823a8a0f8c68d03e219e4335854d0922000412f8f11109a188c785425f8cf239e43ed81bd0d19084e33c873d04260eb465f82c700020b340b28bd083e318740b58679091a121c2a481f0821b097c086421f85a6099202ec6a300b906d60da821f0a850b8e0758220843b017c10e80370dfe1dcc2da862500be0b8c2dd88a7117222a42e4859285c715742af88a7117222a2007c49f001d0b867b58bea832b144c1a9808d032a0a2200fc01f0026086216ec2dd130a2f8c68c85bd01d62e9a16ec5bf17c50096368802485b7052c5ec42d9813a0a843c840b78d3a02dc37642d5816a1c1a164c44d10a500b63498fd30059095665a8cb30cd906560ca82550ec50a1616c864d086235641428776844308240d240d58d0a03543ca413b8276088215bd085063504162898353086e0412142c1eb0caa2b6a109ccb1000107c6827866c83b703a400041d78cf6079a0d7c3270ef506b661685bd0b7e16ec5e689ab020a308a0c9c51b0d5a22aa0b3c0ab00bd02c62e0889e80b702c402d41498a1a1964396852b086a0b242a64117895218e48069039076e0522085cf4f057e045a084c1091626349c5c5800101ba042c4b44141858a082415b410982122e3a08bc2ef0bee1302085c5bf171904261ad8a551a4e2e2c7a1800081bb0cec64f40bf82ce1e52042cd650846359404280bf140617a205fc10901ba02fc6798d6500f60f9a084c085084a217c6b28e790ada037427a80bf19e600041d683c32149037608584251aca01ec08486650cd6037408b410b9aca184c7878213021504260a085df021105066b2808500f61794210866308ca045e20784b9035d037604285e510be0bf478540bf810a01ec33c85ed0bca119c429409b83b60ba2042ce1708b63ed202ec1970326037408b4049853e18fc02e40438092010a02ec05d015607c407785bb00be0a146da405d82820a7c117808500ba16841c6809b0c1e12ac2578551098e0f041fd8f55035a144430f8705049a07e405f41ad8aea0d4c4d1409b8aea187c14f805d01360e341e88a5307f609720a0c08510710176055857500ba201c37389a2813702244d140858aea0a7c042814100ba06b439a835310d9021611785110c3e02142d083b9078e0ecc23581d70aa23ca404d871114a5026e055809b107a201c0348cc082830c9c33d8d7b09e1021624b84ab0aa23c140424139827205045fe42d39fa21492166c3bb000104e60a08138859310ec3364165985e059215dcfd705e105e60bc887a81d30efc0748f0a856f1a140d242978cf61ae208ecf8b04ce04720a3c5c900bd047e14b80a300f601dc61b865b0cc6047c0a340e185620382159c5110222353c1b642b18222342a083c261088e112207ec16901fa041c1ec8020855f0b945b040d1801a00641e980d0853f085c001429d861223ca148c1f9040e297c4de42858b023aa210bc0ab006e085a141c25f1ea909fe33d8eca842f085c33d8513069a369c6d2866c8493036c7fe421784fe112c1f482170b763d4210bc575069a02bc2dd855500be3ebc364874d06c60b5c12482171609071e16581c684ff15d44d141f58aea07d213bc32b144509a623382f484bf12b420d42599492) (q (ReplayFast.packedGroup 6 0x11c7ab804305c602bc625806d00e201bc38987611bcd01be0238c4b1eae11847c580430cf60b8c037807300e2024414d821f1d0502be021807300da00dc0d283ad08721adc6fb406f80b2011c021806f046e02bc11c8870815f170c1938c9f0f7101be02c80470086085c11c87df0c5600dc324804280b3011c0378058813b16f441a40598eda02ac380809d0b76016204ecd110f8501be3b682270c3a1bbc380806f00e60274406867b014603a427681e70fed02760558d090f7a0d8c3e6405980be3424402404780b21db438080ab008d016602180370c99011e3e08d090fdd010e02188790086011c02c87b2808f010c02340598b7621ac07585bd1075010e021805880cb03dc16e405980ca3d0c02c87ef06c61f5202cc05900cb3d0c411880d06aa1fa2030c43d0f8901661ac835b1e861f42021c47110f2010c2dd886a8087028c02140478b7e21e2021c043008e11c442a806f00e602ac3e4888109da1cfc3298d091011011e23886590a0e21e42dd820b10d5010e23888608077127c1de4039859e00e433d81370bda032401d83fd208900ee17f803980720b3c33d886700d6312c18e85ec80730b3c33d85e700720944167874f0cf63d7a01cc039026e0b3c33d85ed007601942488c73201100ee16780c080730b3c33d81370072027443f4039859e0bfc125402181060084004803303e50086010865b02e500868068f290a2230e400484a90c720e340818471099e0d4c01c82b3002a187c0108675120a0c7c02281e50512034c65f8116807333940818039001200ec33981f280773d9c38d403985863d92010c3530de600544078c76802b00540238032802b3c3400a900d077e00240018b69151a0d6c61540159e1a01640fa8003001300e40108009015607e440380e080133ca40108009002a00ce33d871a802b196c19381af0f4208a2004c015004200e403086410952187c05e803303fa0d3c21f80088067010c010803b0072005412080bf0cb600cc01181ad0bce035405740bf8a22190403080211e5202f41a980ab0e3203fc14840bd80860054010803900c21904254861f017a07f432d82410bda116c00440bd8086144400a8f290042018432083530952187c3ab836d0e6a217483581810522090405e8281073a02fc0e940bd87221aac2ed82f08087008401c84a90a223df430f864100c2010c0ee801503fa213c10780bc815f07542d28b7c813b03242f64043841a08a2019cd7b048a097200ac021040e00cc30f8641004212a40ee8043013a0054141409d80660d4c021850f00c2187c108883d0df6321a021c4a900c2187c01988370c820084794803906a6050c1e88511061a040c0228c7b02a900ce1f183e518d90086794803900c21904254861f0086008400b8075041e0c1c30c4021806640341d784a9056233940818021045600cc80683dd07f6069a023c0590952196432e83431f660022021c3e1006700cc254804315b20d4c0574043806612a41b6803906a6105402180ae80670404030809d109e0d4c01c8033008e018404e884f020215c406f4033806615ca080c061013a190407fc61f07310276023809d095219741a1409d86a6320403084a90f520e342348dcb18da13a4427404786a6320401c80610c8212a430f812b201a011c041839307a200840f282888107196478280088073020c1048353190200e40958101075900e60308083109e018c01c40838c1a34b201dc0610c8212a430f8511007604a461b811f065e0c6432d8f5b01fd00ee320803b0cb63c6a01dc511065a0184320861f06360e4c4278c39095200ec1a980ab020611c468a831f02aa078c15b40619e520274041806105ca0b7c1a98719022202f2057c2c7029a0d1a04ecc490107027417282e7010601d41c6802081070184057808310c902be172835321760824172835321760b7c173810d015e26f416383af03b104361a984a90a1e04343f990bb0fd6321a04ec2e506a6010a030c0610952144401d40618c221c6c17382e5095202743ab80830a96151c3d4838d061642140308310813b0d4c04e9085190e0df439a409d8cf6198c172801901fe0d4c143818101390a1e33182e5003203fc1a98fd502ee02760e58c97013a0c520ecc1d9050d0536351814d00d10c7e7f0802086371c5c33189f8862b26ec143431186c201ec03c8077068a102c74e430580461932180cca5194e19b217fc34d047e4022109cffb0426186217ec3a319250bee11180e51a990be646486c485eb17045d642f1848217a2177c6731c010ba665884910992211412382050d19056e0ad82e911810bae26180ef057a07ac3c142e985d203ac44385bf11890ba646388bb034a1714104888685a70b4c7a785bf0b760ba4055864501620bac4488887059a37641d642eb816203ac04688c106b20e2c6ea88d485d316f42dd803711ca22ec05581a5016207ac82a42d38c4a3d32091c8e1024616ec10e41238b7e16f444580eb11b9045e12c900d0246045a15dc6290c8e1dd42fe8c451f76146c0ce85d30ba240bc29e411f865e047a109c0e50425059665f8164855f0cac1574123877e048a10ac0eb1119068e10a81a2813f019404f425f8146087211bc0230dfd087655c821d09de0d8c5ce421d9256087458c81831be108761ac8b9c83ff112c1f4846105f5003e15f86ef001d) (ReplayFast.packedGroup 6 0x2ec228805680fb301c03e8d2904122ce203ec08505ba2d0403e8519166a19640498b3f1a522ce408281a480fb024c1638b3f00fa2cec5a0862d010a0b743478ba90b8e11bc2f440939a522ce459e81e912a902160518d2a80fb2cf44aa85bb141d010e021870280e3010c15d406f808602da036c0430d51012e021804a80c3010c357405b8086086a02bc04308f1002e021800a80ab287402a8327007101562dd8abd06b22c72029c5bf1815010610481648037015460b80531722006c12c8c0f01f6010200dc055182e014c5c88bdf0156284402b8a7f00b623fc6468bf50e5e03bc07980f900c20e6c0f5801a80c3010c24e805714fe18d40298a990156284416b88590dea1be42e68f09182a13ec2b285670b7a0eaa02dc055182e2f7c0558a1100ae29fc16b8ee91e1a2fd202bc0551e86305a02ac055133616fc60a40559532303c0758a990442303a029c05300aa323c60b40558c8a0fc40008aac80a7016c5ac805500a6305c03081eb00ae303c2e1899b058a1a14020406180a6305c0558a111bba29fc011864d0eda3d3c1c58af080b7014c02a885b00b6076c607405b80a6305c2d48041015628442e1899b0b760a145864057834a3f9406b817c80ab014c60b80ab11fe28447b58bde80a701540298b5880ab23fc19d803880a73d0c7a9404581ee042a020c5c1177500fe01f827504f2350201fcd0f04e2344a018c42b055609d472d4027804e010402285e1000e11540188e9b1b163a3c01f8df500a6384439b8e4d029e06140c381771dc219b41bd8fd480a700fc6fa8d8b000e062c0c48cd2807f09b413c82711cc21d847404031812a00fc6d28d5f1ae617fc1368f0512fe116c642827900621d8468f403f80a6167c01f405380da378201fc26d12fe001c2cd80530c2e00fc7c18bef06160bcc04d40539bc216642cd8f05000e18642458714808b116401380410a2a1154371826d12fe01147448dff04ea09c47338e9704823a92022c51508b211543718da9089a09b40ef800700aa014c0228dbc80ab09b40038c5f061213846de40538c1218f431f87ed0a0a007409a40458c261682020c4591c661154715802700a209b42f0807d1c4d00fe15286d8804f00fc2288e2d000e1154228845904da145474f8eb51d5a36541ca804109ba138402980451c26009c1f883d70e4a0c2c057812d0332393a022c07b1b2a036c0228e6300aa18641858743082d015613684cd04d23a1413a817b1bf1009e2288d9508aa3ab422c8eb5000e024c28a802700aa393c0578619099a09a474280e3025a09cc18186d31cd901560138095027e0152029c4511d3e04dc0a7814b1c9e11447098027012a0732020c45108aa3ab41ca84591d6a3a7c049809504c20c244cb83f10b1e166c2cc8e6d008204dc0a7805b1c9d01066ca800708c6084c721830301b2089474287611cc500fe228845900c23ad40308371000e115422c8097089a09b428a80711b523acc752839500ae098477e84dd007e385402980411bfe00b472a80cd029e02bc0e586190a9635c40a48de080a7001c1ca83d71dfa098426e803f1c2a399c037805301c6318a037c26d1d1209d44bf8dfe80a7014c139823b1caa0dcc74b40539cce163c0288e71039e05bc7ca869100a63954066908d049900fe03d8da904da036c01f80451bfe399c13c82751d2e3a240f28fd080af116475284551d660dc4049809704da0fc41fc8eab0056015c3488f9500de036c0a5803f1bfe021473382791d2e02ac11d8e710bc6336c1818bc4810b0bdc43a8f871e0901be22c84551d663a941b8826d1c2a01bc0208dff005a3954066814f04b501be22c809307e20fe4755802b00ae1a5c2c38eb900a2399c2bf806f1d2e09bc2d585af1d12163c011887680df116422a806f1d6501c603084591c650186028845504da01c404280611c4e38ac03ec09d1c4609c41378dd30082387a030c08500e2014422a807d04da3a6c04e8f83213a0106020806080fb0214038800708aa113403e8e8f017a3a0403c82a5014e03341b98e4c817b362c1b882711bea030c1b986c11c9901f6136897f00fa37b474a845b006e3a341fa85c3109501f6136827d12fe116c6f08dfd1be600dc1fa87450d2e161c2d6858f00db122c1eb403180fa2fbc1388e7f1f0e1d14348803100da2c5406d82da80db13946a5828f1c7601b40a7802d1c9102763b09020810b01c422a8451089a1454716809d000e317c756830909c23a7c74880851b2a09b40578619099a09a4742817704e237e2057c30b01ca088a04ec0071d3e3a446ca859b0b3202741b98e4f029e039a04ec5991b2a1374392830b05f602161b98e4e80e7163c01b85ac80e311442f084551d5a01be226807b10a500b6016805280db04b4231830b0cfd006e19f8067191a11f40af801b0385016603689110b7616f402c890a80db057444a405981d623a2023c0ef0329010e02185bb10fa01640234043808e010c43e805986b22012021c043006e01643ad84830c99016602c833d00da0274021804706e2000c2b48cbf0462010c01b807300e23e3c0428e8280db010c02c833d0c8a28ac438804706b21ff202cc07300e216e443885bf0b7a1ee4075883e808f010c02c806d006e011c0378d770fbd011e0218059008e085c2dd823710f901be0218059046e21c4036c043006e))) (q (q (ReplayFast.packedGroup 6 0x6c055802b007a2834575803f009700bc01b8c0b0dfe359c82a876d01de07ac3808195176900fe015803d132a00ac029803d805e170c01e819f042e0c9c01c888e807b02b401782170046006c01e81eb20aa16ec576403d858a1a14587402b805e006c01b81410056167400081eb052e41540dd402b805e0504055802a805f00bc5dc85bd182500be0f68c0d01d62662016c3a7009100ae48d805e805301143a440278b7a2b02012cb5113d62f2200fc0ab143d00160028026802300440a24005800a007c1fe80548023011435d4005805a35cc00f802b004a00a411f826d02a204dc0088d011abe33340028d348057091400f402980920304012861d0c36187c01e8029134a262c1d38d8100561e72014c0111ae600b419c80c11a3e00bc014403d803e35cc01681570022199c3348196805b00b4008c0c11ae6007c01286690c36187c31080c502b209140a980690d46004401e828b009606f401f82a504c9012e01286690516199c30e86610c36095464c8ca11952373c2bf8279134900be0128d5f06e63402016c01f0cce19a430f862100b900ae30e861f0ef1007e62d802b005a01541fc80250cc2179c00f8d811abe33346d2874501660d8434b868905261a7415c8d0106e20ad41ed82a7026e32f469a402d804a1e7400f84df005600943308491048500ae62d801f004a187430f802b1abe36041e686b5071a1b942148c85024a3dcc6668caf00b2347a015c0a10091007e00f804918b602bc015801f18b60154333861d0c3e0f34220838d085203440928f731a3e3214657802f005a0a3414c8d00805700946af4027804a1d6200fc05507f236046d280251abe316c0158055004e36840d485fb0c02138c245849107e2199c30e861f0c4202cc14987450d66012c34b826d08aa161c039801f0612346c202857f0271009e012805507f2124424a8d7318b6009c6b18d851b5a02cc14987450d2e1a2415c869d06e234140a781ca804f015462d802502320fc40d480710056357c059829309ee009c025407187f2360202cc27902750156012879c8053187430d862100522da201fc025007e31e4637826f18e900a60f789e0804b01540128049016a02dc014846b12f201c462885e100b101c603882471ade009402a80b7048e11ac4bc8029017e0122014c0b5005102de05b802500aa198409740b78bfe17ec2d08055004a02d4333861d0c36187c11e823518ca318461f8037016e041c1e6817f18a102de01b80b500aa00941308c530c3a186c35a826318a2311c2bf85b7184d02d6012866700aa02dc08386b504c202d422140b78c3a0b1c4d140b5804a01543118049015f3604050c3f51b4901c611e802500aa17fc2fd8d2107d901661fa83f318ad00a663082471af10096012802906c235e2012c02900f219a41b0807507e2187430d823b048e090469d8c611aa2322c6918c8102f209d401287ab06060a7a014c071048e316c0148d01015e00a4038805900aa199c334813d027e02840c8846319210286057802900e2016409e8055199a199c334861f0c42118c12440599b4a186c02c8023059e1b3a038c61b015e35e40148055016a02dc050823d1cd602f40d6807110a502f601b8d78816f02bc30d80b6816b00a430d80af1af2015405a80a1016f00dc02c40b5817a0f7c4be40a199ee199c3348661189a028409f8de3060100a642983df019600a4057861b1af200dc429844d014a0fc40d680711cd608d411e8d17189a0b3c2c281cb1ade14e416a83f680e316442358d7c805302bc1bc8c97005202f41ef81c48053186c06081ad047614e4123824107e200a424880c7016a01c46218591016e214a05acd0d0b22030c6924071816a0fdc34c858900e1031e69885911b3a030e150906280e30b2423f402987e201c4630802910a60b042c2844d1b3602d418740af859e02bc00180370ea5030601b8da48143028466240bf87e635aa02ac2cf0c3a186c02a82c702e902f62ff85fb014a0b6202ac0550cce180c334861f0c4208bc1f284d1207e214a050cc4d027a33da02ac61d0c420b1c02a807900ea0d843f58d231aa2322c13a80a10f621eec3d785c91b65015602a80c70179015602a80af815e0b4405ec2c1019e05b205bc46b18c9015602a803700e3348c1208d7880ab015403882cf03d6093c36780231b4901c61678071058e186c30e8174815f0b1c30e861b0c420d843f586431a4501c602a860309a1015611d8d72806b023432c80348093015403880dd009102b62dd816680e320b47a1804880ab012404a8df0809302b4024825f0aea0a7c02a8b9880930124000821c809302b45c28c7d0b762e4c14f80ab00be10a4182876d057e3d3c3a88037011a0d4c0248b830bde02bc6c84049974a20ac14f8037001201240848071173d02be25e82ea80ab087402a8a29024502b6000872a814f37a45b3409d930e3dac0a384ba801707dc005401f803e0be2018c42b006233f46f5409b9d623adc2738e46812f28dc4e38aeb15a623043158d88812b0254339873d04823b8a04ac6730bda0a8c78d86071db23c2a049c2010146024c29a80a504d6049a049c1e90412024c0ff8127058e3c040568021091d024e10483ad06a608040048127058e0d1c129845d1042123a042c09309322fe40758085131d024e5d885bd17fd02162df8bfe80af) (ReplayFast.packedGroup 6 0xac1958019058a0d2c04582dd0046003c8144023801200ac011804917d611cc18287750bfa210c5ed8c4500de3a2a017c0191b1e00647ba80190082002459c8beb0c4a210c1f882dd005e0c1402b877517b62f9c2de85fd1482146c62285cf17520674021402f80120064020802f17d5006600c801f00f60c0c6eb8232803300dc00f809b060a1db47a782bf013a00ec0f5804f00320e7c683404f860a1db47a7803b03d6027400f838b0c8a3dac0ad401981360c143b68f4f003e00ec0f5838b00f6027432287a3033e00040dd80190916016c14e403b80f60eb404e803b060a1db415f801f073e324c29d804f04ae0b4c47c404f80f606940b2809d073e013c00d83c9197e014a01dc093013a0c143ba85fd0eda1bbc03d801f0c8a3abc7b582670122028c2df899f0f76225c2f7811d210a03bc0768001059a05a400d89930075028e00f809d1ed6095c489409d813a3cc44c6409d813a16fc113807d06b22b5a04ec22700fa0d644a0409b813624e42df8a968137007c03d823303d6191482a8001000640b40dd4093814601ee004801f013a404403f819f007b0d6418940278bde007e0558009003e028c01382c71eea08547024027803e028c0558ee6803f02ac03d867b033e0b3c0588039064e012c35f801f05c634ca00fc67b059e067c05580b100720c9c02586bf0266002400f803d13ee1dac762802703c101ee055800900f6271c05582e300be16fc48a407b8156002403d801f05c63bfa03dc0ab00120d644ed82e306ba245a03bc00912dd0066322800100060c143b682bf006e01dc00b800d003201ec22281b70652024c852809b003502860b8804a813331145d7409781520d640534025806e0024702802520aa02060908afe80ff06e457f4033810600ca004c29f0b82002403f85bb15922cb41ac8bd280ff060c03f400981320124056829f060a1db43808f4f004601fc00485bb008e2b940108de515ae0e9c3cc4009853e0c143b682bf0132012469e8009015a1c047a7802300fe020407785bb008e2b5c6f28503073e1e62040c29f060a1db4056809700fd0026056829f060a1db47a780090e02011c03f400980fe0a7c18280810012006c2dd8ae500e62c32040c29f060a1db415f80990092006c8038080813302b414f83050eda1d44011807f01320af40f5848b19460e7c3cb409980fe02b414f83050eda03bc04bcde51975010e02180b91f2d01fe03f82170b76170c1938039033e224a03fc5c319a216ec4d88359129901ce3b5873108050186181810f03f5015e13b800f837e000c007805680b70abc07e40578646070409980e9060a1db43808f4f037e015c2e185c100e6011c59383591781015e0e0800f037e0582007c1ab03823ca40df832300ae0c143bb86550eea17f43b682bf0e023d3c011830309a6150c64d8451001e01fc50f886f16d617bc1ba80ef01760a4c0d4806100b6162c384852906de339c1c5843303d609ec5e48195134d01fe0d583050eea17f40118c9b0a2a04a4320807e801f0c143ba85fd0356008c64d851502521904007807f98ba2d3c00d400f837e008c19183050eda06ac64d85c30eea17f42a184510eee195415f8f4f0606134c00789250f6e25941ba81b5052606a402d87090a460dbc29490370715003e01181ab193614540948641169e0c143b685c10036003c4f5405780fa0b7403f89df0046326c18287750bfa150c3bb865506060dd414981a9012e27fc424805701e20dbc14282f4812f0d64040c5bb15ad01fe79689de80e7267c0f8895a80e301c45b48b0118560d8c1138a8c80e30dc4101406d91be025403687f500022d1a036c06d11bd011e1c580f503d6011a036cb4d0082255c2df8b4a80d319140ed405d908a0212002c00503cd01660028cf080ab001476640538dba14bc76b404f99b2339a025c19b005500fe5d888e70236299a015c02b000500be1ad8a6c80570454015802f033e00fc10b804b009b2a3c48681b117d5012e10b84bb0c4a012c00d8d89042e29b41b18096809700140eb403f842e00bc01f89a7042e014a01fc03f0102006c10b819f005e00ac79b876b0e620cd466580ef1876012c394816a80970d8c570403f805e0cd40248217005600bc040801b007e00f43ba85fd0ed61bf4762876d0dde18ac16b804d009e012c80840538b7e30a2025c3630095013e60e836301d1012e28c807f055231747cf836b06d2013c23b806d00b602647cd818f09da13ac2d884a7082500fe10b803d0eda3d3c07a8ccb042e28da01ecf37125900be01581c7058a00bc34281eb007a313c0748f370ed63b14013403d842e3774547402f809200ac0e38217005e2a3c60e8bc90c5611d43258ba90eda0afc0cf85151792012448682fd17d6008440d8138805f001401581c7042e189433d819f03ce006c325876b1d8a1cc40138a811202362439482dd00422fda015c115042e287c4dc8363138d009e002834d0cf60b2c116875f003700ac00d901f08e2009a00dc02f003600fc2dd803c807f006c1ac8aea805f0254013402b9e86009e00d802b005e000c01f85bf007e014c02a804b15d603ac013404b80aa014c01783050eda3d3c02c838b01ea07ac07782bd034a012a02cc0550156014c01f8a0d01d627ca02ac5bb007d014e4a2802b06b2256201fc02b16aa00f61ac8aec8057)) (q (ReplayFast.packedGroup 6 0x3ba4441890e8003009c000802b0156001401d890e800300440008002800b001c0028023001e00c2001c01900160024055800300762a22005c35b0021001e028803b0026009c003800d003e021400b800b0037002403180011831002e28d80ab0046002c0024017802e00a2006c009004e001c015804d0002241a003c027003a00340038317003612c200ec0091849004e00a803b092200cc346400186b60002008c0ab0009003600a8011090a00342e3807500de00ec00f809f0056009c036806706120fbc36a8dc7003a004c6e28131011e36ec6db842f007d004600685c70059003600a802700da019c00f803b1b9a003400a80ab004600ac00f808508de12440088025152636bc48740118156008c0158193005e240c54180110e5d009e0558002802b02ac004803b002a000c0128005002f00641ad8026802b00640028003002a005c1ad8a88802f0054000800506b600560158023000630945498017121d00460088014806700cc020402f80220b72016c0330bc900a60088058804f0044537402580222fb2002c03b0006010c00c804706c6012a001c031004e00140128023002e009c0028025005a170c2ad86330056044c01182d709fa127c001401781ee0b5c00b40058022009c012802b004600a4002805906b623c2002c011005e00cc03b855b0c660b5c015803500a6013c0028f750dea3b040244035805e156c319835b093a0b5c019802b0d9613f444b83a90efa23aa017c03300ee00ac01788fa805300cc03b80250032008c018802900f900c600c801100e100be1ad805a805318cc16b849d0236068439984d8804f002400c8072804b00640048073003216ec0008a968047006401a402180d201dc0114003805e000a008c019004205c40084021806601ac0328026802301e400885c100e5003e0d9800e801706cc014853e800300c401080010aea0cd2000c0310072008405585bb0b8201d400585c708de22d402f8a6900ba0094542819310e629e43a48001008a00da00dc03300a9000e00d8002809f156c019805b00ae016424e87651d9100d601a88ef009d0046008807b14d50046008806080fb00440c6407b8022043a001cd3f000501e612c800280ef05cc001407591a2000a039c01112a101c600881c880df132c001406d9e76000a035cf1b000501a633a800280cf18ec00140658c6e000a031c01116b901760088a5080b700440364059802201f202bc01111a5014e00888da809f00444f1404d8022235a025c011149d01260088888808f00445b8404380222aa2020c00302e6081201ec003109a017201dc2a3000500e619f8002806f000c04a8a6d0b7629c201ac011136a4132019c673000500c635880028057323c00140278a220004824839680470ba40014021865a000a00fcf0d000500667a18002802f00b4644401580ca04ca008c4710005003e07b8010801b11ac674400b85de000a004c0950005001624e862f09f5000e002800900060014006800b002d0036002800d0016007a006c00506b2002c0134005801a0014166827f1e150016007800506b203ac015400f81d60064011400581d6006400740019e1a00040108004800300547868000802b3c340b880150011002e2de800a8037141c00d402f8cb2006a012c03500b100662df800a8007002c0ff8002801b002c001c5bb0005002e00c800d00160d640124003800601c2015c0031e29009e0018b2e804b000c5b940238006258a00fc00317a900660018b0a802f000c565400f8006253a006c0031865002e001800b0cf607fc04180550a65002e00189af000619ec00086b917a100260018bd0800b26bc001c00d0016000c2888005004202340834005801e0014004807f007a4042007c00d000619143f981da801b003c0068367000612ac32c800b0a2202ac00b8021058e022402c8aaf082a068c29a80a504d6282c0f58024802f268c007c00d00061f9c034400d80161914000801b0006002c002800913460084054800d0b7a2d9c1ac8afe801b012c182800900e62eba005c0050012000c005806302e2025c040400b80160d7c001400b800605c40db800c800b00140078327001200e40cf800a800b0014006c069000500160078327000a000c0558009002e01e40068075036e1fcc10c87ab059e00c2007c003001e01ac034400f800a000c05089a2800b00cc001c00305c60062001c003000a002400788d5055a2432007c00f003e0024170400f800a007c7b58076801724341698908800b0024001800b0032007c33d80050036327c225832708de013415485b28017071c00c400380320b8c0118019003e00241a98003060a1db47a787010056009c077800b011a1f6402381bf001e058414a8ae08017008c00183050eda0afc7a7832b0032007c005802f097e17dc01b82ec805f000c00580670046009c077832b005e058a01bc2c703d6021a017c0030016015c01583050eea17f40d5802f060a1dd42fe80090b7a10cc2a18c1a805f00245e480991779002e0118003009200bc01383050ed60cac00480370746002c3128bc8806f0f3474c400b80120e8c562801f01f203cc00c826d00120e841d184bd1066109c0e8800a805f0c143b682bf1e9e007c00482ed071617dc25f83a3158900ae001832b003235d402c4003833e000a011c01905c600245f5896f005e) (ReplayFast.packedGroup 0 0xec01380150042000400d8001002a009460f80ab0046006401e8a9305ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27092 : (runProg 6 (evenMask 217) (s27092,get4 s27092 0) p27092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h64 h78 h79 h84 h93 h99 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4403 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z5382,Z897,Z897⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5810 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2952 121),(R Z7043 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4731 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1105,Z5488,Z1105,Z1105⟩,⟨(R u120 Z2059 120),Z6080,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3318,(R (R Z7674 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z472 78),Z4883,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1340,(R Z5575 u93 93),Z1340,Z1340⟩,⟨(R u126 Z2377 126),(R (R Z6334 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3591⟩,⟨⟨(R u78 Z689 78),(R Z5267 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1654 u95 95),Z5666,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u54 Z2579 54),(R (R Z6614 u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4464,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z938 u20 20),(R Z5411 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5853 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7227,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4789,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5512 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z517,(R Z5204 u117 117),Z517,Z517⟩,⟨(R u84 Z1422 84),Z5598,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,Z6392,Z2413,Z2413⟩,Z3689⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5298,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1714,(R Z5701 u127 127),Z1714,Z1714⟩,⟨(R Z2661 u116 116),(R (R Z6690 u44 44) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4552 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z5431,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨(R u121 Z3060 121),(R (R Z7360 u28 28) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4820 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5534 u93 93),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6188,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5225 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1443,(R Z5616 u127 127),Z1443,Z1443⟩,⟨(R (R Z2479 u44 44) u64 64),Z6450,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3754⟩,⟨⟨(R u78 Z797 78),(R Z5328 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1753,(R Z5737 u127 127),Z1753,Z1753⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6818,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4263⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4667,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1049,Z5454,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z6022 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R (R Z7553 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4845 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5553 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u99 Z2235 99),Z6264,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3505⟩,⟨⟨(R Z597 u108 108),(R Z5243 u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u31 Z1564 31),Z5636,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u57 Z2521 57),(R (R Z6520 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3830⟩,⟨⟨(R u65 Z851 65),Z5350,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1799 99),Z5768,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u120 Z2914 120),(R Z6972 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4415 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R Z5389 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,Z5823,Z1876,Z1876⟩,⟨(R u121 Z2956 121),(R (R Z7091 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4771,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1127 u118 118),Z5494,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2067,Z6092,Z2067,Z2067⟩,⟨Z3326,(R (R Z7684 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z478 78),(R Z4890 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1365 u28 28),(R (R Z5580 u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6344 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610⟩,⟨⟨(R u78 Z695 78),(R Z5273 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1658,Z5673,Z1658,Z1658⟩,⟨(R (R Z2608 u116 116) u118 118),Z6656,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5418 u93 93),Z943,Z943⟩,⟨Z1924,(R (R Z5859 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z3021 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4794,Z334,Z334⟩,⟨(R Z1177 u95 95),(R Z5516 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2112 121),Z6138,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3385,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z529,Z5209,Z529,Z529⟩,⟨Z1427,Z5602,Z1427,Z1427⟩,⟨Z2427,Z6404,Z2427,Z2427⟩,Z3708⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5303 u117 117),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1729,(R Z5713 u117 117),Z1729,Z1729⟩,⟨Z2680,(R (R Z6698 u44 44) u108 108),Z2680,Z2680⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4585 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z5435,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u118 118),Z5984,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7430 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4825 u93 93) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z5538 u93 93) u117 117),Z1222,Z1222⟩,⟨(R Z2183 u108 108),Z6212,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3449⟩,⟨⟨Z574,(R Z5229 u93 93),Z574,Z574⟩,⟨(R u126 Z1539 126),Z5620,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2495,Z6476,Z2495,Z2495⟩,Z3759⟩,⟨⟨Z803,(R Z5335 u93 93),Z803,Z803⟩,⟨Z1757,(R Z5742 u127 127),Z1757,Z1757⟩,⟨Z2836,(R (R Z6878 u44 44) u108 108),Z2836,Z2836⟩,Z4307⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4680 u117 117),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5460 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6036,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3206 126),Z7567,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4857,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u93 93),(R Z5559 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6284,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R Z620 u14 14),Z5249,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u31 Z1571 31),Z5641,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨Z859,Z5357,Z859,Z859⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5777,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6981,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4428,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z5396 u127 127),Z907,Z907⟩,⟨Z1893,(R Z5831 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2960 121),(R (R Z7159 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4778,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5499 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2073 120),Z6102,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3351,(R (R Z7723 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z484 78),(R Z4899 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1387,Z5588,Z1387,Z1387⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6356,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3619⟩,⟨⟨(R u78 Z701 78),(R Z5281 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1694 65),(R Z5686 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z6668 u116 116),Z2620,Z2620⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z5422 u93 93),Z961,Z961⟩,⟨(R u54 Z1934 54),(R Z5868 u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3032 57),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4799 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z5522 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),Z6160,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3415,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z543 u67 67),Z5214,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1431 84),(R Z5607 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6430,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3716⟩,⟨⟨Z776,(R (R Z5309 u117 117) u127 127),Z776,Z776⟩,⟨Z1741,Z5720,Z1741,Z1741⟩,⟨(R u54 Z2722 54),Z6708,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5439 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z5998,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3119 u116 116),(R (R Z7483 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z386,Z4830,Z386,Z386⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5544 u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2188 u108 108),Z6224,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3472⟩,⟨⟨Z580,(R (R Z5234 u93 93) u127 127),Z580,Z580⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5625,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2503 u108 108),(R Z6486 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3776⟩,⟨⟨(R u1 Z821 1),Z5341,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1761,(R Z5748 u117 117),Z1761,Z1761⟩,⟨Z2842,Z6905,Z2842,Z2842⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5469 u117 117),Z1079,Z1079⟩,⟨Z2031,Z6048,Z2031,Z2031⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7629 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z443,(R Z4867 u127 127),Z443,Z443⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5565 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6300,Z2334,Z2334⟩,Z3547⟩,⟨⟨(R u78 Z632 78),Z5258,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1606,(R Z5646 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6552 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩,⟨⟨Z884,Z5364,Z884,Z884⟩,⟨Z1818,(R Z5788 u127 127),Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5402 u127 127),Z915,Z915⟩,⟨Z1898,Z5838,Z1898,Z1898⟩,⟨(R u121 Z2964 121),Z7185,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4784,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5508 u127 127),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2078,Z6114,Z2078,Z2078⟩,⟨Z3359,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z493,Z5197,Z493,Z493⟩,⟨Z1391,Z5592,Z1391,Z1391⟩,⟨Z2404,(R Z6364 u28 28),Z2404,Z2404⟩,Z3668⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5694 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2651 99),Z6680,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4540 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R Z5426 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,Z5964,Z1951,Z1951⟩,⟨(R u121 Z3047 121),Z7332,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4813 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5526 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z6172,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z547,(R Z5221 u127 127),Z547,Z547⟩,⟨(R u84 Z1437 84),Z5611,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,Z3735⟩,⟨⟨(R Z782 u14 14),Z5321,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1749,Z5730,Z1749,Z1749⟩,⟨(R Z2745 u61 61),(R (R Z6744 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4645 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1032,Z5447,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6012,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7508 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4834 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5549 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6244,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3498⟩,⟨⟨Z589,Z5239,Z589,Z589⟩,⟨(R u31 Z1557 31),(R Z5631 u127 127),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2507,Z6504,Z2507,Z2507⟩,Z3800⟩,⟨⟨(R u65 Z843 65),Z5345,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1793 99),Z5754,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u120 Z2858 120),(R Z6949 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R Z5477 u117 117),Z1088,Z1088⟩,⟨Z2052,Z6058,Z2052,Z2052⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7642,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z460,(R Z4872 u117 117),Z460,Z460⟩,⟨Z1336,(R Z5570 u93 93),Z1336,Z1336⟩,⟨Z2344,(R Z6312 u28 28),Z2344,Z2344⟩,Z3569⟩,⟨⟨(R u78 Z681 78),Z5262,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1649,Z5657,Z1649,Z1649⟩,⟨Z2564,(R (R Z6562 u28 28) u116 116),Z2564,Z2564⟩,Z3866⟩,⟨⟨(R u84 Z891 84),(R Z5369 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1845 99),Z5802,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7027 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4392 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4405 u93 93) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,Z5383,Z899,Z899⟩,⟨Z1871,(R (R Z5813 u117 117) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,(R Z4732 u127 127),Z270,Z270⟩,⟨(R Z1124 u118 118),Z5489,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2061,Z6084,Z2061,Z2061⟩,⟨Z3319,(R Z7676 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z473 78),Z4884,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1341,(R (R Z5576 u93 93) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R (R Z6336 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨(R u78 Z690 78),Z5268,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1655 u95 95),(R Z5668 u117 117),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2584 u58 58),(R (R Z6616 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4467 u127 127),Z35,Z35⟩,⟨(R Z940 u20 20),(R Z5413 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1921 u117 117),Z5855,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,(R (R Z7234 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4790,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5513 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z6128,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3378,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z519,Z5206,Z519,Z519⟩,⟨Z1423,Z5599,Z1423,Z1423⟩,⟨Z2415,(R Z6394 u116 116),Z2415,Z2415⟩,Z3694⟩,⟨⟨(R u7 Z720 7),(R Z5299 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5703 u117 117),Z1723,Z1723⟩,⟨Z2668,(R (R Z6692 u44 44) u108 108),Z2668,Z2668⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4565,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z5432,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1971 u118 118),Z5978,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3069 u127 127),(R (R Z7388 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4821 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1217 120),(R Z5535 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6192,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3445⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5226 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u31 Z1458 31),Z5617,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6452,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u78 Z798 78),(R Z5329 u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4291⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4668,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),Z5455,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6024 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3202 126),(R (R Z7557 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4848 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5554 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u108 108),Z6272,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3517⟩,⟨⟨(R Z598 u108 108),Z5245,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u31 Z1566 31),(R Z5637 u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u57 Z2522 57),Z6522,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3833⟩,⟨⟨(R u65 Z853 65),(R Z5351 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1805 99),(R Z5770 u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u120 Z2924 120),Z6976,(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4416 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5390,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R Z5824 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R (R Z7114 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4772,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1128 u118 118),(R Z5495 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2068 120),(R Z6094 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3331,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z479 78),Z4892,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1370,(R (R Z5582 u93 93) u117 117),Z1370,Z1370⟩,⟨(R u126 Z2388 126),Z6348,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611⟩,⟨⟨(R u78 Z696 78),Z5275,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1666 1),Z5674,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R (R Z6658 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4497 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R Z5419 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z5862 u127 127),Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R (R Z7279 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4795 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5517 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6148,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,(R (R Z7814 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z535,Z5210,Z535,Z535⟩,⟨(R u84 Z1428 84),Z5603,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2428,Z6408,Z2428,Z2428⟩,Z3710⟩,⟨⟨Z758,Z5305,Z758,Z758⟩,⟨Z1735,Z5715,Z1735,Z1735⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z6700 u44 44) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4588 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5436,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1976 u118 118),Z5988,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4826,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1223 120),(R Z5540 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2185 u108 108),Z6216,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3469⟩,⟨⟨Z575,(R Z5230 u93 93),Z575,Z575⟩,⟨(R u126 Z1541 126),(R Z5621 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2500,(R (R Z6478 u44 44) u108 108),Z2500,Z2500⟩,Z3760⟩,⟨⟨(R Z809 u79 79),(R (R Z5336 u93 93) u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1758,(R Z5743 u117 117),Z1758,Z1758⟩,⟨Z2838,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2838,Z2838⟩,Z4308⟩⟩,⟨⟨⟨Z194,Z4687,Z194,Z194⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5463 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6040,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3209 126),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4858 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5560 u93 93),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6288 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R Z621 u14 14),Z5252,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u31 Z1572 31),(R Z5642 u127 127),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R u121 Z2541 121),(R Z6538 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨Z864,(R Z5359 u117 117),Z864,Z864⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5778 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6982 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z5397,Z908,Z908⟩,⟨Z1894,(R Z5833 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4780 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5502 u127 127),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2074,Z6104,Z2074,Z2074⟩,⟨Z3352,(R (R Z7727 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4900 u117 117) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1388 u95 95),Z5589,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6358,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3620⟩,⟨⟨(R u78 Z702 78),(R Z5284 u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1695 65),(R Z5689 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u35 35),Z6672,(R Z2634 u35 35),(R Z2634 u35 35)⟩,(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4529,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u67 67),(R Z5423 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u54 Z1936 54),(R (R Z5871 u117 117) u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3033 57),(R (R Z7289 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4800,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5523 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),(R Z6162 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3422,(R (R Z7839 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5216,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1432,Z5608,Z1432,Z1432⟩,⟨(R (R Z2451 u79 79) u127 127),Z6432,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3718⟩,⟨⟨Z777,(R Z5312 u127 127),Z777,Z777⟩,⟨Z1743,(R Z5721 u117 117),Z1743,Z1743⟩,⟨(R u54 Z2723 54),(R Z6710 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4247⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4636 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5441,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u108 108),(R (R (R Z7484 u44 44) u108 108) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z387,Z4831,Z387,Z387⟩,⟨(R u120 Z1228 120),(R Z5545 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,Z3489⟩,⟨⟨Z583,Z5236,Z583,Z583⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5626,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2504,(R Z6488 u116 116),Z2504,Z2504⟩,Z3789⟩,⟨⟨(R u1 Z823 1),Z5342,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R (R Z5749 u117 117) u127 127),Z1762,Z1762⟩,⟨Z2843,(R (R Z6913 u44 44) u108 108),Z2843,Z2843⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1080 54),(R Z5472 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2035,Z6052,Z2035,Z2035⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7633 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z450,Z4868,Z450,Z450⟩,⟨Z1316,(R Z5566 u93 93),Z1316,Z1316⟩,⟨Z2336,Z6304,Z2336,Z2336⟩,Z3550⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5259,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u31 Z1614 31),(R Z5648 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2556 u117 117),(R (R (R Z6554 u28 28) u44 44) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3862⟩,⟨⟨(R Z885 u20 20),Z5365,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1830,Z5790,Z1830,Z1830⟩,⟨(R u57 Z2945 57),(R (R Z7012 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4453 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5403,Z917,Z917⟩,⟨Z1899,(R Z5839 u117 117),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7192 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4785 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5509 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨Z3372,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z503,Z5200,Z503,Z503⟩,⟨(R Z1392 u95 95),Z5593,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2407,Z6378,Z2407,Z2407⟩,Z3670⟩,⟨⟨(R u7 Z710 7),(R Z5291 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5696,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2656 99),(R Z6682 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1952,Z5968,Z1952,Z1952⟩,⟨(R u121 Z3048 121),(R (R Z7339 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4815 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R Z5527 u93 93),Z1210,Z1210⟩,⟨Z2136,Z6176,Z2136,Z2136⟩,Z3433⟩,⟨⟨Z548,(R Z5222 u93 93),Z548,Z548⟩,⟨(R u84 Z1438 84),Z5612,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2463,(R Z6442 u116 116),Z2463,Z2463⟩,Z3737⟩,⟨⟨Z783,(R Z5323 u117 117),Z783,Z783⟩,⟨Z1750,(R Z5731 u127 127),Z1750,Z1750⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6760 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4648 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1044,Z5448,Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z6014 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),(R Z7512 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4837 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5550 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6248,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3500⟩,⟨⟨(R Z594 u108 108),Z5240,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u31 Z1560 31),Z5632,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u57 Z2509 57),Z6512,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),Z5346,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1794 99),Z5755,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6955 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4336⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5480 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2053 u56 56),Z6060,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4875 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1337,(R (R Z5571 u93 93) u127 127),Z1337,Z1337⟩,⟨Z2345,Z6320,Z2345,Z2345⟩,Z3570⟩,⟨⟨(R u78 Z683 78),Z5263,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1651,(R Z5659 u117 117),Z1651,Z1651⟩,⟨(R u54 Z2572 54),(R (R Z6564 u28 28) u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3868⟩,⟨⟨(R u84 Z892 84),Z5376,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1848 99),(R Z5803 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2949 121),(R (R Z7031 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4407 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5384,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z5817,Z1873,Z1873⟩,⟨(R u121 Z2954 121),(R Z7072 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z272 u14 14),Z4768,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1125 u118 118),(R Z5490 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2062 120),(R (R Z6086 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3323,(R (R Z7678 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z476,(R Z4888 u127 127),Z476,Z476⟩,⟨Z1355,(R (R Z5577 u93 93) u117 117),Z1355,Z1355⟩,⟨(R u126 Z2382 126),Z6338,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3608⟩,⟨⟨(R u78 Z692 78),Z5270,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1656 u95 95),Z5670,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2596,Z6618,Z2596,Z2596⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z5414 u117 117) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1922 u117 117),(R Z5856 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),Z7235,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4792,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5514 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z6130 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3382,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z522,(R Z5207 u127 127),Z522,Z522⟩,⟨Z1424,Z5600,Z1424,Z1424⟩,⟨Z2417,Z6398,Z2417,Z2417⟩,Z3696⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5301,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1724,(R (R Z5704 u117 117) u127 127),Z1724,Z1724⟩,⟨Z2669,(R (R (R Z6694 u44 44) u108 108) u116 116),Z2669,Z2669⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4571,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z5433,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1973 u118 118),Z5980,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3071,(R (R Z7392 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4822 u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R Z5536 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6194 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5227 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u31 Z1461 31),Z5618,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2489,(R Z6456 u28 28),Z2489,Z2489⟩,Z3757⟩,⟨⟨(R u78 Z799 78),(R Z5333 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1755,(R Z5739 u117 117),Z1755,Z1755⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6859 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4295⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4672 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1072 u117 117),Z5458,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z6026,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4853,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R Z5555 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6276,Z2295,Z2295⟩,Z3519⟩,⟨⟨Z599,(R Z5246 u127 127),Z599,Z599⟩,⟨(R u31 Z1568 31),Z5638,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u57 Z2524 57),Z6524,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3835⟩,⟨⟨(R u65 Z854 65),Z5354,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1808 99),Z5774,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z6978 u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4419 u93 93) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),Z5391,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R (R Z7124 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4773,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1129,Z5497,Z1129,Z1129⟩,⟨(R u120 Z2070 120),(R Z6096 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3337,(R (R Z7708 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z481,(R Z4893 u127 127),Z481,Z481⟩,⟨Z1375,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1375,Z1375⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6350,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3613⟩,⟨⟨(R u78 Z699 78),(R Z5276 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5676 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6660 u44 44) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4500 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R Z5420 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R Z5864 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R (R Z7283 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4797,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R Z5519 u93 93),Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z6152,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R (R Z7833 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5211,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u84 Z1429 84),(R Z5604 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2429,(R Z6412 u28 28),Z2429,Z2429⟩,Z3713⟩,⟨⟨Z765,(R Z5306 u127 127),Z765,Z765⟩,⟨Z1739,(R Z5716 u127 127),Z1739,Z1739⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6702 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4603,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5437,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z5990 u28 28),Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7475 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4828,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1224 120),(R (R Z5541 u93 93) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2186 u108 108),(R (R Z6218 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3470⟩,⟨⟨Z577,(R (R Z5231 u93 93) u117 117),Z577,Z577⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5623,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2501 u108 108),(R (R Z6480 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3762⟩,⟨⟨Z811,(R (R Z5339 u93 93) u127 127),Z811,Z811⟩,⟨Z1759,Z5745,Z1759,Z1759⟩,⟨Z2839,(R (R Z6880 u44 44) u108 108),Z2839,Z2839⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4688,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5467,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6044,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7623 u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z436,Z4862,Z436,Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5562 u93 93) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6292,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R Z623 u14 14),(R Z5254 u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u31 Z1574 31),(R Z5643 u117 117),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨Z873,(R Z5362 u127 127),Z873,Z873⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5782 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z6988 u44 44) u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,(R Z4369 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z5398,Z909,Z909⟩,⟨Z1895,(R (R Z5834 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2962 121),(R (R Z7169 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4782,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5504 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2075 120),Z6108,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3353,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z486,(R Z5194 u93 93),Z486,Z486⟩,⟨(R Z1389 u95 95),Z5590,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,Z3632⟩,⟨⟨(R u78 Z703 78),Z5286,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5692 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2635,(R (R Z6674 u44 44) u108 108),Z2635,Z2635⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z5424 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z5956,Z1937,Z1937⟩,⟨(R u57 Z3034 57),Z7308,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4809 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5524 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),(R Z6164 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R (R Z7845 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5217,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u84 Z1434 84),Z5609,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6434 u44 44) u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3719⟩,⟨⟨Z778,(R Z5313 u93 93),Z778,Z778⟩,⟨Z1744,Z5726,Z1744,Z1744⟩,⟨(R u54 Z2729 54),Z6719,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4248⟩⟩,⟨⟨⟨Z163,Z4643,Z163,Z163⟩,⟨Z1023,Z5445,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6008,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7485 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4832,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5546 u93 93),Z1235,Z1235⟩,⟨(R (R Z2210 u35 35) u44 44),Z6236,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3491⟩,⟨⟨Z584,Z5237,Z584,Z584⟩,⟨(R u31 Z1554 31),(R Z5628 u117 117),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2505 u108 108),Z6492,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3793⟩,⟨⟨(R u1 Z825 1),Z5343,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,(R Z5752 u127 127),Z1763,Z1763⟩,⟨(R Z2850 u56 56),Z6920,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4703,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5475,Z1082,Z1082⟩,⟨Z2041,Z6054,Z2041,Z2041⟩,⟨(R u126 Z3302 126),Z7637,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z454,Z4869,Z454,Z454⟩,⟨Z1317,(R Z5567 u93 93),Z1317,Z1317⟩,⟨Z2339,Z6308,Z2339,Z2339⟩,Z3563⟩,⟨⟨(R u78 Z679 78),Z5260,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5649 u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2560,Z2560⟩,Z3863⟩,⟨⟨(R Z886 u20 20),Z5366,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1834,(R Z5795 u127 127),Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R (R Z7023 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4455 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z5404 u117 117),Z932,Z932⟩,⟨Z1902,(R Z5842 u127 127),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7198 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4786,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5510 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6120,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,(R (R Z7757 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z514,Z5201,Z514,Z514⟩,⟨(R Z1393 u95 95),(R Z5594 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2409,Z6380,Z2409,Z2409⟩,Z3672⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5294 u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u65 Z1704 65),(R Z5697 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z6686,Z2657,Z2657⟩,Z4209⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5429 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,Z5972,Z1954,Z1954⟩,⟨(R u121 Z3058 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4817 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R (R Z5528 u93 93) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,Z6180,Z2145,Z2145⟩,Z3437⟩,⟨⟨Z551,(R Z5223 u93 93),Z551,Z551⟩,⟨Z1439,(R Z5613 u117 117),Z1439,Z1439⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6444 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u78 Z795 78),(R Z5326 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1751,Z5732,Z1751,Z1751⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6789 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4255⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4655,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1046,(R Z5450 u117 117),Z1046,Z1046⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z6016 u44 44) u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3198 126),(R (R Z7518 u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4838,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R Z5551 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u99 Z2230 99),Z6252,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3501⟩,⟨⟨(R Z595 u108 108),Z5241,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u31 Z1562 31),Z5633,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u57 Z2512 57),Z6516,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨(R u65 Z847 65),Z5347,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1796 99),Z5761,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u120 Z2912 120),Z6959,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4340⟩⟩,⟨⟨⟨Z247,(R (R Z4719 u117 117) u127 127),Z247,Z247⟩,⟨(R u54 Z1092 54),(R Z5484 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2054 u56 56),(R Z6064 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3306 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4876,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1338,(R Z5572 u93 93),Z1338,Z1338⟩,⟨Z2346,Z6328,Z2346,Z2346⟩,Z3572⟩,⟨⟨(R u78 Z684 78),(R Z5264 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1652,Z5661,Z1652,Z1652⟩,⟨(R u54 Z2573 54),(R Z6566 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3875⟩,⟨⟨(R u84 Z894 84),(R Z5378 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1851 99),(R Z5806 u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2950 121),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4399 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4408 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R Z5386 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1874,(R Z5822 u127 127),Z1874,Z1874⟩,⟨(R u121 Z2955 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4770 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1126 u118 118),(R Z5493 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2064 120),(R (R Z6088 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3325,(R (R Z7682 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z477 78),Z4889,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u31 Z1358 31),(R Z5579 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6340,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3609⟩,⟨⟨(R u78 Z693 78),Z5271,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1657 u95 95),(R Z5671 u127 127),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6620,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5417 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1923 u117 117),(R Z5858 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),(R (R Z7244 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4793,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1174 71),(R Z5515 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z6132 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3384,(R (R Z7812 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z523,(R Z5208 u93 93),Z523,Z523⟩,⟨(R u84 Z1425 84),Z5601,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2425,Z6400,Z2425,Z2425⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R Z5302 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z5710,Z1726,Z1726⟩,⟨Z2674,(R (R (R Z6696 u44 44) u108 108) u116 116),Z2674,Z2674⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z5434,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1974 u118 118),Z5982,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4824 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5537 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2171,(R Z6196 u28 28),Z2171,Z2171⟩,Z3447⟩,⟨⟨Z573,(R Z5228 u93 93),Z573,Z573⟩,⟨(R (R Z1472 u30 30) u61 61),Z5619,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2490,Z6472,Z2490,Z2490⟩,Z3758⟩,⟨⟨(R u78 Z800 78),(R Z5334 u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨Z2825,(R (R Z6870 u44 44) u108 108),Z2825,Z2825⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4675,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5459,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z6028,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R (R Z7563 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5558 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R (R Z6280 u44 44) u108 108),Z2310,Z2310⟩,Z3521⟩,⟨⟨Z615,Z5247,Z615,Z615⟩,⟨(R u31 Z1569 31),(R Z5639 u117 117),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u57 Z2525 57),(R Z6528 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3840⟩,⟨⟨(R u65 Z856 65),Z5356,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5775 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6980 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4420 u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5393 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,(R Z5827 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2959 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z296,Z4776,Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5498 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2072 120),Z6100,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3341,(R (R Z7719 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z483 78),(R Z4897 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1381,(R (R Z5586 u93 93) u127 127),Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z6354,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3616⟩,⟨⟨(R u78 Z700 78),Z5280,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1692 65),(R Z5679 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,Z4031⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z5421 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R (R Z5865 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3030 57),(R (R Z7287 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4798 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R (R Z5520 u93 93) u127 127),Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R (R Z6154 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,(R (R Z7837 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5212,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1430,Z5606,Z1430,Z1430⟩,⟨Z2438,Z6428,Z2438,Z2438⟩,Z3715⟩,⟨⟨Z775,(R Z5308 u117 117),Z775,Z775⟩,⟨Z1740,Z5719,Z1740,Z1740⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6704 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4624,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5438,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5992 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7479 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4829,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5542 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2187,(R (R Z6220 u44 44) u108 108),Z2187,Z2187⟩,Z3471⟩,⟨⟨Z578,(R Z5233 u93 93),Z578,Z578⟩,⟨(R u126 Z1544 126),(R Z5624 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2502 u108 108),Z6484,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z5340,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z5746 u127 127),Z1760,Z1760⟩,⟨Z2840,(R (R Z6897 u44 44) u108 108),Z2840,Z2840⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4689 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5468,Z1077,Z1077⟩,⟨Z2030,Z6046,Z2030,Z2030⟩,⟨(R u31 Z3231 31),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z440,(R Z4864 u117 117),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5564 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6296,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z625,(R Z5257 u127 127),Z625,Z625⟩,⟨(R u31 Z1579 31),Z5645,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u121 Z2547 121),(R Z6550 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3860⟩,⟨⟨Z882,Z5363,Z882,Z882⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5785 u117 117) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4448,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,(R Z5399 u117 117),Z910,Z910⟩,⟨Z1897,(R Z5837 u127 127),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z7176,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4783 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5505 u117 117) u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u120 Z2076 120),Z6112,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3357,(R (R Z7729 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z490,Z5195,Z490,Z490⟩,⟨(R Z1390 u95 95),Z5591,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2402,(R Z6362 u28 28),Z2402,Z2402⟩,Z3663⟩,⟨⟨(R u78 Z704 78),(R Z5288 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5693,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2637 u35 35),(R (R Z6676 u44 44) u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4535,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z5425 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1946 u46 46),Z5960,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z3046 121),Z7320,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4812 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),(R Z5525 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),Z6168,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z546,(R Z5218 u117 117),Z546,Z546⟩,⟨(R u84 Z1435 84),Z5610,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6436 u44 44) u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3722⟩,⟨⟨(R Z779 u14 14),Z5314,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1746,(R Z5728 u117 117),Z1746,Z1746⟩,⟨Z2735,(R (R Z6727 u44 44) u108 108),Z2735,Z2735⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4644,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1025,Z5446,Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z6010,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7502 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4833,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z5547 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),Z6240,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3495⟩,⟨⟨Z586,Z5238,Z586,Z586⟩,⟨(R u31 Z1556 31),Z5630,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R Z2506 u108 108),(R Z6496 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3799⟩,⟨⟨(R u65 Z840 65),Z5344,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5753,Z1764,Z1764⟩,⟨(R u120 Z2857 120),Z6921,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4320⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1086 54),Z5476,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2048,Z6056,Z2048,Z2048⟩,⟨(R u126 Z3303 126),(R (R Z7639 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z456,Z4870,Z456,Z456⟩,⟨Z1328,(R (R Z5568 u93 93) u117 117),Z1328,Z1328⟩,⟨Z2342,(R Z6310 u28 28),Z2342,Z2342⟩,Z3564⟩,⟨⟨(R u78 Z680 78),Z5261,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1646,(R Z5652 u127 127),Z1646,Z1646⟩,⟨(R u54 Z2561 54),(R Z6560 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3864⟩,⟨⟨(R Z887 u20 20),Z5367,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,Z5796,Z1837,Z1837⟩,⟨(R u57 Z2947 57),(R Z7025 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4456 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z5407 u127 127),Z935,Z935⟩,⟨Z1919,(R Z5846 u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7211 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4788,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5511 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6124,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z515,Z5202,Z515,Z515⟩,⟨Z1421,(R Z5597 u127 127),Z1421,Z1421⟩,⟨Z2411,(R (R Z6386 u44 44) u108 108),Z2411,Z2411⟩,Z3675⟩,⟨⟨(R u7 Z716 7),(R Z5297 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5698 u117 117),Z1712,Z1712⟩,⟨(R u99 Z2658 99),Z6688,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4551 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z7359 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4819 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6184,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨Z557,(R Z5224 u93 93),Z557,Z557⟩,⟨(R u84 Z1440 84),Z5615,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6448,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3741⟩,⟨⟨(R u78 Z796 78),(R Z5327 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1752,(R Z5734 u117 117),Z1752,Z1752⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6808 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4660 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1047,(R Z5453 u127 127),Z1047,Z1047⟩,⟨(R u71 Z2012 71),Z6020,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4840,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5552 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u99 Z2233 99),(R Z6256 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3503⟩,⟨⟨(R Z596 u108 108),Z5242,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u31 Z1563 31),(R Z5634 u117 117),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u57 Z2518 57),(R (R Z6518 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨(R u65 Z849 65),(R Z5348 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1797 99),(R Z5767 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u120 Z2913 120),Z6971,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4347⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4720 u117 117) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1103,(R Z5487 u127 127),Z1103,Z1103⟩,⟨(R Z2055 u56 56),Z6072,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3317,(R (R Z7663 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z470,(R Z4882 u127 127),Z470,Z470⟩,⟨Z1339,(R (R Z5573 u93 93) u117 117),Z1339,Z1339⟩,⟨Z2347,Z6332,Z2347,Z2347⟩,Z3589⟩,⟨⟨(R u78 Z686 78),Z5266,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1653 u95 95),Z5663,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2576,Z6608,Z2576,Z2576⟩,Z3880⟩,⟨⟨Z895,(R Z5381 u127 127),Z895,Z895⟩,⟨Z1857,(R Z5807 u117 117),Z1857,Z1857⟩,⟨(R u121 Z2951 121),(R (R Z7033 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4401 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27092 ok27092)
