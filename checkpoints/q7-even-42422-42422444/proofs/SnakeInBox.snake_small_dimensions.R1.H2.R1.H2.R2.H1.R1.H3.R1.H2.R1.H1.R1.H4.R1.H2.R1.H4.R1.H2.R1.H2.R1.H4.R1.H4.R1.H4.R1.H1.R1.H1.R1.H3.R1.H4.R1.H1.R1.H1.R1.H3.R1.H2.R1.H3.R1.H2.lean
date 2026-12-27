import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s13950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 855771900197208086) (lf 57349) (lf 57349)) (lf 3154468903) (lf 69826438324271) (lf 1117019160485757030)) (node (node (lf 352267) (lf 1071950177185087530) (lf 352267) (lf 352267)) (lf 13490495621) (lf 3244303) (lf 126455917625396)) (node (lf 1237015) (lf 12396716465226540187664) (lf 3490135) (lf 630578719320277000)) (node (lf 53330676293657) (lf 745501) (lf 900818890580885556) (lf 6051198665889813790732))) (node (node (node (lf 1335429) (lf 972881983183716374) (lf 1335429) (lf 1335429)) (lf 11215908654132681342992) (lf 679987) (lf 7379508360984463310872)) (node (lf 81605370723245044590002182) (lf 5973286983) (lf 3227941) (lf 917562)) (node (lf 48929945346057) (lf 48934106587159) (lf 3424627) (lf 855768600722751496)) (node (lf 3422871587) (lf 6510338129) (lf 136348770959418) (lf 675616914617319436))) (node (node (node (lf 4630585349) (lf 936833390257684506) (lf 4630585349) (lf 4630585349)) (lf 1396180759026647062) (lf 974935) (lf 10469343260)) (node (lf 3288473609) (lf 118760746287240) (lf 3391797) (lf 13422592072)) (node (lf 14563942553) (lf 66526963769431) (lf 3473791) (lf 7674593206973476683784)) (node (lf 3154436131) (lf 15504007331) (lf 1106020) (lf 855766402504769556))) (node (node (node (lf 581639) (lf 936838887815823396) (lf 581639) (lf 581639)) (lf 1564846) (lf 3318163) (lf 14630469676)) (node (lf 1812127763) (lf 6376005711) (lf 3440961) (lf 16643981412)) (node (lf 88521223348365) (lf 1117015867454570696) (lf 83571944439832) (lf 882780298453483528)) (node (lf 96768164659336) (lf 8121098343) (lf 117656804900950) (lf 747678906701889556)))) (node (node (node (node (lf 548869) (lf 6493992586751244533782) (lf 548869) (lf 548869)) (lf 11879702695) (lf 16040902830) (lf 9329164394)) (node (node (lf 1400971) (lf 114361960628294) (lf 1400971) (lf 1400971)) (lf 98530627489893313900199942) (lf 3178773) (lf 12080627764)) (node (lf 84023517438318590189256710) (lf 15101206729) (lf 3342687) (lf 5903624711100845686792)) (node (lf 123705863938201) (lf 69825498701911) (lf 98963160465419) (lf 855765302456254476))) (node (node (node (lf 1597575) (lf 8191237156723686408214) (lf 1597575) (lf 1597575)) (lf 105564995960976) (lf 2023603) (lf 9150395792063801491480)) (node (lf 1695889) (lf 44535120437257) (lf 3260711) (lf 109964048269376)) (node (lf 10330573015638421454868) (lf 52232641372183) (lf 3408249) (lf 7231844327605877866504)) (node (lf 12013838499) (lf 6510223393) (lf 1116998270033264704) (lf 6272613637970259607564))) (node (node (node (lf 4630683653) (lf 747685503771656224) (lf 4630683653) (lf 4630683653)) (lf 2039989) (lf 2039929) (lf 900818886352863276)) (node (lf 5436219409) (lf 14027415749) (lf 3359031) (lf 126458199326806)) (node (lf 50031738724379) (lf 66526426882073) (lf 702645114081869848) (lf 6494019600652427411464)) (node (lf 15503581351) (lf 7449927719) (lf 1106032) (lf 6051225691885624573972))) (node (node (node (lf 1122313) (lf 104464745283622) (lf 1122313) (lf 1122313)) (lf 175926222913568) (lf 3547567) (lf 917548)) (node (lf 14161240211) (lf 6375989319) (lf 3195205) (lf 917610)) (node (lf 87971467526284) (lf 9150593986187843141784) (lf 963856091224653852) (lf 8191237149027105013768)) (node (lf 95668988559498) (lf 7584129097) (lf 123154362826848) (lf 7969759133148945661972)))) (node (node (node (node (lf 548875) (lf 7674593214670058078230) (lf 548875) (lf 548875)) (lf 12819226795) (lf 131407076245678) (lf 9329164400)) (node (node (lf 9887652990688889487364) (lf 972885277557702724) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 98531217821735768159698950) (lf 3211543) (lf 1035926877858742324)) (node (lf 117657945956486) (lf 1728595) (lf 3391851) (lf 7674512142180183867400)) (node (lf 864779649611399312) (lf 105784551419033653416149022) (lf 1116991671687872523) (lf 7674512144379207122956))) (node (node (node (lf 1335443) (lf 1071939182068809750) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 2023543) (lf 109961363914776)) (node (lf 1695879) (lf 48933703852041) (lf 3457325) (lf 117660629778496)) (node (lf 10805780631) (lf 1108007568621101266) (lf 3539321) (lf 6272631650169745866760)) (node (lf 55528894275619) (lf 123710025113761) (lf 1117002667811340360) (lf 747674508655378444))) (node (node (node (lf 13221601413) (lf 7674728328156437577760) (lf 13221601413) (lf 13221601413)) (lf 136352328220824) (lf 210015244697710) (lf 475180)) (node (lf 14026940553) (lf 1712325) (lf 3359035) (lf 14630600794)) (node (lf 119857170497674) (lf 123709622509769) (lf 10201686040) (lf 7231916385199915925512)) (node (lf 11208532105) (lf 135805726941351) (lf 16643981323) (lf 8781343814799604269076))) (node (node (node (lf 9740205143286557491204) (lf 936839987327451174) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 106115624206496) (lf 3227913) (lf 1035926877187293236)) (node (lf 10182728842672787832836) (lf 14966989007) (lf 3260743) (lf 1032304)) (node (lf 2080595991) (lf 6107586635) (lf 1035913685531148316) (lf 999873890375745544)) (node (lf 24741897609229) (lf 1621357445350457416) (lf 9060614244) (lf 1071961174851829780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7969759134248457289750) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040583343) (lf 7583965233) (lf 10200907800)) (node (node (lf 385041) (lf 1071967769371164742) (lf 385041) (lf 385041)) (lf 40136939708425) (lf 3490073) (lf 14630469690)) (node (lf 13745439023113) (lf 14430134419) (lf 3457393) (lf 855766401699463176)) (node (lf 1335331) (lf 123160269373646) (lf 475147) (lf 5682272791614206427148))) (node (node (node (lf 1089541) (lf 6272613645666841002010) (lf 1089541) (lf 1089541)) (lf 99517749035156) (lf 991351) (lf 10201415704)) (node (lf 1140957193) (lf 114912455598217) (lf 3244337) (lf 12885819456)) (node (lf 14563877015) (lf 1108007568621101206) (lf 3359103) (lf 855775197792616456)) (node (lf 10773348923200854310916) (lf 123709555343520) (lf 14362001419) (lf 7674638245168773726220))) (node (node (node (lf 1105927) (lf 855777398694952996) (lf 1105927) (lf 1105927)) (lf 12886466734) (lf 3195139) (lf 105561572507692)) (node (lf 7674638256168252833928) (lf 114362766885004) (lf 3522875) (lf 15033303136)) (node (lf 15944730714125) (lf 119311441666201) (lf 83572212711448) (lf 909831587460890632)) (node (lf 1450149) (lf 135255434215590) (lf 1035945571099918422) (lf 720657308937617428))) (node (node (node (lf 7379382255801213173892) (lf 8191291208715307974694) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 13624713411) (lf 3195149) (lf 864790092957876276)) (node (lf 702645114753925252) (lf 16040845519) (lf 3244369) (lf 6272523563778688778248)) (node (lf 35736342749209) (lf 122060489244826) (lf 1138732) (lf 8781623031379431981064)) (node (lf 1433647) (lf 1630363545428901930) (lf 9060728932) (lf 999880487445512212))))) (node (node (node (node (node (lf 90117) (lf 720658408449245206) (lf 90117) (lf 90117)) (lf 7449468971) (lf 69826438291535) (lf 1117019160754192486)) (node (node (lf 614411) (lf 972874282441424944) (lf 614411) (lf 614411)) (lf 109964384813188) (lf 3260687) (lf 12080463924)) (node (lf 2080579607) (lf 101553901350691461298454544) (lf 3293533) (lf 7674476113383164837896)) (node (lf 87045020344130017658339344) (lf 794653) (lf 12080701492) (lf 6124985642184786214924))) (node (node (node (lf 1597573) (lf 1071961174986047510) (lf 1597573) (lf 1597573)) (lf 11216124826914795126800) (lf 1666396739890462770) (lf 810731502521712664)) (node (lf 1187979) (lf 48933166964745) (lf 3162407) (lf 16643981370)) (node (lf 18143619751945) (lf 52232775721031) (lf 3539315) (lf 693629114103578632)) (node (lf 6644097059) (lf 6510338081) (lf 12886007872) (lf 5903651734897633214476))) (node (node (node (lf 1409392645) (lf 6125057710773940551712) (lf 1409392645) (lf 1409392645)) (lf 170432221462550) (lf 16712130791) (lf 10469802012)) (node (lf 5435957257) (lf 118761216090248) (lf 3424565) (lf 13422690376)) (node (lf 14563877001) (lf 53332287348761) (lf 3506559) (lf 7969741112153366380552)) (node (lf 6912598055) (lf 6778560549) (lf 1138788) (lf 675621312663830548))) (node (node (node (lf 1122439) (lf 999889283538534436) (lf 1122439) (lf 1122439)) (lf 1581121) (lf 3449251) (lf 15033172012)) (node (lf 5570224147) (lf 5302214727) (lf 3473729) (lf 1032292)) (node (lf 720662262378037388) (lf 1008925627905540248) (lf 810733704162213916) (lf 7453367386077380771848)) (node (lf 58827831877675) (lf 7584145481) (lf 1035947770391609434) (lf 8191102047635353419796)))) (node (node (node (node (lf 286727) (lf 738672806958759958) (lf 286727) (lf 286727)) (lf 12819243183) (lf 131407076245678) (lf 136348502524016)) (node (node (lf 1663115) (lf 118760007204934) (lf 1663115) (lf 1663115)) (lf 98531217785703672605851654) (lf 3195157) (lf 963869283015376948)) (node (lf 118207768879251) (lf 15101206673) (lf 3514795) (lf 6272559592575707807752)) (node (lf 106113677893777) (lf 69825498701903) (lf 98965107114036) (lf 7231790286609372577804))) (node (node (node (lf 1204363) (lf 936831191234428950) (lf 1204363) (lf 1204363)) (lf 434227) (lf 1859795) (lf 10201022488)) (node (lf 1433739) (lf 5973286981) (lf 3309863) (lf 8043681241621995257920)) (node (lf 10330573015638421454856) (lf 103367511432038939215151126) (lf 3424633) (lf 720650711867850760)) (node (lf 15235063971) (lf 53332287299617) (lf 13422878792) (lf 855771899526119436))) (node (node (node (lf 10000343173) (lf 7674593220167616217120) (lf 10000343173) (lf 10000343173)) (lf 1581209) (lf 206716307161176) (lf 12080021548)) (node (lf 10805715085) (lf 1712331) (lf 3408183) (lf 14362165334)) (node (lf 120407060603027) (lf 66526963769417) (lf 900803497418096664) (lf 855777396815904776)) (node (lf 1035923583015338118) (lf 6912794663) (lf 917515) (lf 6272586620770541846548))) (node (node (node (lf 9739988966106397196292) (lf 999903582021730342) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12953575601) (lf 3383707) (lf 16643981356)) (node (lf 7748434236364146507923) (lf 7449731143) (lf 3162439) (lf 16643981418)) (node (lf 2214846491) (lf 1117015867454455960) (lf 963856091493089308) (lf 909801896486158344)) (node (lf 95668988559498) (lf 8121000009) (lf 1035951068926492768) (lf 855780696156143636)))) (node (node (node (node (lf 286739) (lf 7969741119849947774998) (lf 286739) (lf 286739)) (lf 16040452267) (lf 7584211025) (lf 136348502573176)) (node (node (lf 702640716170477700) (lf 999906875724578884) (lf 702640716170477700) (lf 702640716170477700)) (lf 1646665) (lf 3227927) (lf 1035926878798266420)) (node (lf 117657878806662) (lf 5839151171) (lf 3457387) (lf 7969660047360073564168)) (node (lf 1008911880453062808) (lf 123710025195735) (lf 1116991672963498036) (lf 7969660049559096819724))) (node (node (node (lf 1597587) (lf 7969903249436533407766) (lf 1597587) (lf 1597587)) (lf 169328347856932) (lf 8523817079) (lf 7896107267041817853976)) (node (lf 1695919) (lf 5436416009) (lf 3522861) (lf 12885721152)) (node (lf 119307817394327) (lf 999917878962176150) (lf 3187075) (lf 6493992579054663139336)) (node (lf 55528894341157) (lf 123709622460577) (lf 109960223506504) (lf 8191102043237306908684))) (node (node (node (lf 11074183301) (lf 8191237162221244547104) (lf 11074183301) (lf 11074183301)) (lf 172627285393450) (lf 210015244697694) (lf 900825483422728236)) (node (lf 11879587985) (lf 14027366541) (lf 3391803) (lf 14630649946)) (node (lf 1286173) (lf 136904298930391) (lf 963853892201398296) (lf 792708305905909768)) (node (lf 1450151) (lf 135255904018658) (lf 16644137080) (lf 6125039689778361270292))) (node (node (node (lf 9740205143287027277830) (lf 972868784883286054) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4765294659) (lf 3260681) (lf 98964502691892)) (node (lf 99516339626131) (lf 16040730831) (lf 3293511) (lf 16644030584)) (node (lf 6375596059) (lf 52232909840411) (lf 85771235967004) (lf 7969903241739952013320)) (node (lf 26941055082509) (lf 61030076604459) (lf 9329049700) (lf 882786895523250196)))) (node (node (node (node (lf 1106053) (lf 882809990636142614) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 1657386792661942320) (lf 83569594957848)) (node (node (lf 647185) (lf 972891874627551302) (lf 647185) (lf 647185)) (lf 48933703852103) (lf 3244321) (lf 15033172026)) (node (lf 48929945346069) (lf 14698569875) (lf 3482023) (lf 7231799291609604079624)) (node (lf 2617548835) (lf 123160269340878) (lf 1138746) (lf 6051207673089068548108))) (node (node (node (lf 872488965) (lf 6493974574551758274586) (lf 872488965) (lf 872488965)) (lf 170427658059798) (lf 8523800679) (lf 10201464856)) (node (lf 2214731789) (lf 119310502109321) (lf 3309873) (lf 136352327729216)) (node (lf 14563877013) (lf 1108007568553951382) (lf 3383707) (lf 7231871349203642138632)) (node (lf 10773348927598900822020) (lf 6913040483) (lf 14630838362) (lf 972854491232124940))) (node (node (node (lf 73735) (lf 855780697229885476) (lf 73735) (lf 73735)) (lf 1573055) (lf 3227907) (lf 1035937872303685676)) (node (lf 1204243) (lf 1695823) (lf 3350935) (lf 15435874404)) (node (lf 18143888187405) (lf 136904298930377) (lf 83571944325144) (lf 936853185225162760)) (node (lf 11879620745) (lf 135255904018598) (lf 1035945571368353878) (lf 8781370836397368541204))) (node (node (node (lf 1138699) (lf 855780697632538666) (lf 1138699) (lf 1138699)) (lf 14161584323) (lf 3244301) (lf 900818889976905780)) (node (lf 810733705035423890) (lf 53331750412361) (lf 3342673) (lf 6493884492663606050824)) (node (lf 35736342732825) (lf 120410617757850) (lf 9329049644) (lf 5534689831825006821388)) (node (lf 3288719403) (lf 1957999) (lf 9329164388) (lf 7969903248337021779988))))) (node (node (node (node (node (lf 155653) (lf 6125057705276382412822) (lf 155653) (lf 155653)) (lf 7449468967) (lf 69826438291503) (lf 126453166358630)) (node (node (lf 1155211) (lf 107764890779716) (lf 1155211) (lf 1155211)) (lf 47834058006599) (lf 3293455) (lf 12080513076)) (node (lf 5838675991) (lf 15101206735) (lf 3277151) (lf 7969624018563054534664)) (node (lf 87046200935750735069642768) (lf 191321466421276) (lf 12080734260) (lf 6272559594774731063308))) (node (node (node (lf 1204359) (lf 882787995034877974) (lf 1204359) (lf 1204359)) (lf 11216124835161333678096) (lf 2023651) (lf 8486313005409049673752)) (node (lf 1187975) (lf 4899528713) (lf 3211559) (lf 1008923970718318650)) (node (lf 48929945329673) (lf 52232775720983) (lf 3252619) (lf 7969687068957837836296)) (node (lf 11208532131) (lf 53332690018385) (lf 1035933476740448320) (lf 6272586616372495335436))) (node (node (node (lf 2483134469) (lf 6494001599448057430048) (lf 2483134469) (lf 2483134469)) (lf 1581237) (lf 16712130775) (lf 10469900316)) (node (lf 3288604689) (lf 1663051) (lf 3473717) (lf 136352864600136)) (node (lf 7969714099905612644488) (lf 66526426882121) (lf 3539327) (lf 8191102041038283653128)) (node (lf 10847144907794593103878) (lf 1892455) (lf 15436144742) (lf 7453160227091591118868))) (node (node (node (lf 1237127) (lf 765703200816054310) (lf 1237127) (lf 1237127)) (lf 21475369008) (lf 3482023) (lf 819244)) (node (lf 10403111059) (lf 6375989323) (lf 3522881) (lf 15435956326)) (node (lf 87971467575436) (lf 1117015867454570648) (lf 10470088732) (lf 7674728314962298044424)) (node (lf 90067113590792198824411146) (lf 8121016393) (lf 119856096428122) (lf 6494019607249497178132)))) (node (node (node (node (lf 155659) (lf 855775198732140566) (lf 155659) (lf 155659)) (lf 16040468655) (lf 16040706222) (lf 136348770959472)) (node (node (lf 1155085) (lf 130854635290694) (lf 1155085) (lf 1155085)) (lf 98531217821732469624815622) (lf 3277077) (lf 963869283820683316)) (node (lf 83573018345606) (lf 123709085524113) (lf 3309929) (lf 7231790284410349322248)) (node (lf 123708011454621) (lf 69825364451415) (lf 98963563118603) (lf 666609715362562060))) (node (node (node (lf 1335435) (lf 972859988790263830) (lf 1335435) (lf 1335435)) (lf 3959857203) (lf 1859763) (lf 864774698050256920)) (node (lf 1695883) (lf 4899512329) (lf 3326247) (lf 900825485704495168)) (node (lf 10268893333) (lf 103367511405016791359471638) (lf 3449251) (lf 7453205256490795139080)) (node (lf 11476983971) (lf 123710025179345) (lf 963880280480464968) (lf 720652910891106316))) (node (node (node (lf 11074084997) (lf 8191102054232423186464) (lf 11074084997) (lf 11074084997)) (lf 2040001) (lf 16712122584) (lf 98963563118636)) (node (lf 10805715081) (lf 14027415693) (lf 3424567) (lf 14362214486)) (node (lf 85772310036618) (lf 53332287234073) (lf 10201653272) (lf 765686708141637640)) (node (lf 11879637157) (lf 61029808136231) (lf 1138800) (lf 6493947549655459119124))) (node (node (node (lf 79791760533807327459983364) (lf 1071961176059789350) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12953575585) (lf 3178761) (lf 1032236)) (node (lf 1220629) (lf 7449862223) (lf 3211591) (lf 1032298)) (node (lf 2214846487) (lf 1794139) (lf 1008892087766876188) (lf 936823494653034504)) (node (lf 26941055131685) (lf 8121098313) (lf 1117015861950873696) (lf 936853186030469140)))) (node (node (node (node (lf 548883) (lf 8191102048734865047574) (lf 548883) (lf 548883)) (lf 12819226791) (lf 7584210993) (lf 136348771008632)) (node (node (lf 139271) (lf 8191291225207982391364) (lf 139271) (lf 139271)) (lf 44535120453701) (lf 3277079) (lf 98964503134260)) (node (lf 1253401) (lf 14698602707) (lf 3539307) (lf 8191020976244990836744)) (node (lf 1008911880453062800) (lf 123710025162959) (lf 98964502642699) (lf 8191020978444014092300))) (node (node (node (lf 1597603) (lf 8781623039076013375510) (lf 1597603) (lf 1597603)) (lf 169328347856916) (lf 8121147495) (lf 8486403077401597247512)) (node (lf 927837190414745734) (lf 5973286921) (lf 3178801) (lf 126456722931776)) (node (lf 10268893321) (lf 9076798002144061571222) (lf 3219847) (lf 855774098280972296)) (node (lf 55528894275589) (lf 123709958062288) (lf 14362001415) (lf 855777397084340236))) (node (node (node (lf 13221666949) (lf 936836688792567840) (lf 13221666949) (lf 13221666949)) (lf 172627285393434) (lf 210015244632158) (lf 105560230330412)) (node (lf 14027071633) (lf 1712269) (lf 3440955) (lf 15033204832)) (node (lf 18143888236565) (lf 123709622509721) (lf 1008889888475185176) (lf 7453277314084833198088)) (node (lf 11879637129) (lf 1108016365720846502) (lf 1106046) (lf 6272613642368306118676))) (node (node (node (lf 13490069641) (lf 999890383050162214) (lf 13490069641) (lf 13490069641)) (lf 5033746499) (lf 3326217) (lf 7379562419573154644020)) (node (lf 99516339626117) (lf 14966972619) (lf 3342663) (lf 5460866824533992112136)) (node (lf 6375596055) (lf 122610245001371) (lf 98959536521227) (lf 7969930263337716285448)) (node (lf 1351106279510458404) (lf 1630363545429098570) (lf 136348502524004) (lf 936830091722801172)))) (node (node (node (node (lf 1138821) (lf 104463671541782) (lf 1138821) (lf 1138821)) (lf 62126769446957) (lf 974947) (lf 1035911484024389656)) (node (node (lf 647199) (lf 999913472794427462) (lf 647199) (lf 647199)) (lf 5436416071) (lf 3277089) (lf 819258)) (node (lf 18143619768329) (lf 1761367) (lf 3359091) (lf 675614715594063880)) (node (lf 2885984291) (lf 122610177982670) (lf 117656804573242) (lf 6272568601973985820684))) (node (node (node (lf 1409359877) (lf 720660607472500762) (lf 1409359877) (lf 1409359877)) (lf 170432221560870) (lf 8523800663) (lf 10201579544)) (node (lf 3288473613) (lf 119311039013001) (lf 3326257) (lf 12885934144)) (node (lf 10805780617) (lf 1777753) (lf 3408255) (lf 747672309632122888)) (node (lf 98967120789636) (lf 7181475939) (lf 14630871130) (lf 6124994653782087483412))) (node (node (node (lf 188423) (lf 882795691616272420) (lf 188423) (lf 188423)) (lf 12886466734) (lf 3252619) (lf 109958276907052)) (node (lf 1543675923) (lf 5436465227) (lf 3375425) (lf 868452)) (node (lf 2214830101) (lf 123709622395033) (lf 1116976279532273688) (lf 999903580008464392)) (node (lf 1351817) (lf 7584145509) (lf 117656804786262) (lf 6272631656766815633428))) (node (node (node (lf 106507) (lf 104465013719082) (lf 106507) (lf 106507)) (lf 11953940559313576148996) (lf 3162383) (lf 117659824472116)) (node (lf 810731505810817156) (lf 53331750363153) (lf 3359063) (lf 855760904141242376)) (node (lf 53330676293661) (lf 999919527894007962) (lf 136348770959404) (lf 5682263784414951669772)) (node (lf 3288719399) (lf 69826572574827) (lf 126453166194790) (lf 8781623037976501747732))))) (node (node (node (node (node (lf 286725) (lf 6272631657866327261206) (lf 286725) (lf 286725)) (lf 11879702699) (lf 16040902862) (lf 136348770959466)) (node (node (lf 1269899) (lf 936856487383924804) (lf 1269899) (lf 1269899)) (lf 56630687899719) (lf 3326223) (lf 136351522422836)) (node (lf 5838725143) (lf 123709085573321) (lf 3318163) (lf 5534689829625983565832)) (node (lf 87046201075363972919787536) (lf 1826911) (lf 98962757812235) (lf 6493920523659648335884))) (node (node (node (lf 1335431) (lf 7674728322658879438870) (lf 1335431) (lf 1335431)) (lf 12953460911) (lf 2023635) (lf 810731503327019032)) (node (lf 1433745) (lf 5436416069) (lf 3227943) (lf 7517012026)) (node (lf 48930482233353) (lf 48934106488855) (lf 3375481) (lf 6125039683181291503624)) (node (lf 11476967587) (lf 53332689952801) (lf 105562445267008) (lf 693631313126834188))) (node (node (node (lf 4630618117) (lf 7231871362397781671968) (lf 4630618117) (lf 4630618117)) (lf 1482905) (lf 16577781975) (lf 864790088797028396)) (node (lf 5436088337) (lf 12175256455500754599946) (lf 3522869) (lf 14362116182)) (node (lf 1269787) (lf 48934106505241) (lf 702645113813434392) (lf 8781397851398063046664)) (node (lf 15503515811) (lf 7449927751) (lf 917511) (lf 8781325800401094754324))) (node (node (node (lf 1368199) (lf 8781415882289246978086) (lf 1368199) (lf 1368199)) (lf 21475368992) (lf 3514795) (lf 868396)) (node (lf 12013756563) (lf 7449731147) (lf 3547567) (lf 15436071014)) (node (lf 86321998758028) (lf 1117012018962432152) (lf 10470121500) (lf 7969876220142187741192)) (node (lf 90068884478223274941366282) (lf 8121098341) (lf 119856096477274) (lf 855777397621211156)))) (node (node (node (node (lf 286731) (lf 747680006213517334) (lf 286731) (lf 286731)) (lf 11745452199) (lf 131407076245678) (lf 9060728944)) (node (node (lf 9887580933094851559428) (lf 936856480001867844) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 98531217821735768226848774) (lf 3162391) (lf 963869284760207412)) (node (lf 963853893275631750) (lf 1008921229322158224) (lf 3342697) (lf 666607516339306504)) (node (lf 123708011454617) (lf 69825364451407) (lf 98965375549492) (lf 7453151215494289850380))) (node (node (node (lf 1597579) (lf 999881586957139990) (lf 1597579) (lf 1597579)) (lf 483379) (lf 135255098540210) (lf 8486367048604578218008)) (node (lf 1433735) (lf 5973352521) (lf 3195179) (lf 900825487046672448)) (node (lf 88520954929289) (lf 122610110881943) (lf 3506553) (lf 7969714090555602108424)) (node (lf 1351717) (lf 123710025179297) (lf 1008916276754251848) (lf 855774098549407756))) (node (node (node (lf 13221568645) (lf 882793492593016864) (lf 13221568645) (lf 13221568645)) (lf 2039961) (lf 1720444884563640414) (lf 98964502642732)) (node (lf 11879456905) (lf 1663173) (lf 3522871) (lf 14362329174)) (node (lf 981870491076804746) (lf 66526963769369) (lf 10200743947) (lf 7453250292487068925960)) (node (lf 1368229) (lf 131407143526567) (lf 16644104312) (lf 855768601528057876))) (node (node (node (lf 9740205138888510980100) (lf 909818389160575014) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953460897) (lf 3211529) (lf 12080070708)) (node (lf 29139004497941) (lf 14027448523) (lf 3227975) (lf 16643981424)) (node (lf 6375612447) (lf 6376087635) (lf 85771235917852) (lf 972852292208869384)) (node (lf 26941055131661) (lf 1621361844068073572) (lf 126452897726564) (lf 999903580813770772)))) (node (node (node (node (lf 548899) (lf 6494019608349008805910) (lf 548899) (lf 548899)) (lf 16040452263) (lf 62129856716849) (lf 864774695634173976)) (node (node (lf 253969) (lf 972888576092618822) (lf 253969) (lf 253969)) (lf 4899528773) (lf 3326231) (lf 12885426234)) (node (lf 18143619768341) (lf 14430134467) (lf 3285391) (lf 6124994647185017716744)) (node (lf 1008911880453030032) (lf 1008928926708973774) (lf 1105978) (lf 8781316788803793485836))) (node (node (node (lf 7158066364012550996100) (lf 6051252716781923729434) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12148056213) (lf 8121147479) (lf 10201366552)) (node (lf 1187857) (lf 119311039013061) (lf 3211569) (lf 12885770304)) (node (lf 119307280507017) (lf 1108004270019068054) (lf 3416479) (lf 738665110377365512)) (node (lf 10773132750418740527108) (lf 123709957996704) (lf 14362402902) (lf 855780695619272716))) (node (node (node (lf 13221798021) (lf 999887084515278880) (lf 13221798021) (lf 13221798021)) (lf 1414162721943142426) (lf 3187075) (lf 105560632983596)) (node (lf 14027202705) (lf 1613965) (lf 3473723) (lf 15033253984)) (node (lf 18143888236557) (lf 136903762043081) (lf 83571944226840) (lf 104462732017672)) (node (lf 1368201) (lf 130857387704486) (lf 1008923973335646294) (lf 855771900062990356))) (node (node (node (lf 13490135177) (lf 8781559997477323096102) (lf 13490135177) (lf 13490135177)) (lf 5570650179) (lf 3178765) (lf 8486367063997741006900)) (node (lf 6641530511650192507012) (lf 16040714443) (lf 3195211) (lf 6051162634893771505672)) (node (lf 1318945) (lf 122060489244874) (lf 109955994976263) (lf 8191327221019652587528)) (node (lf 1351106279510458380) (lf 1630363545429098538) (lf 136348770959460) (lf 972858889278636052)))) (node (node (node (node (lf 1204357) (lf 936853186164686870) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 974899) (lf 83570400264216)) (node (node (lf 647215) (lf 999917870841004102) (lf 647215) (lf 647215)) (lf 44535120453641) (lf 3195173) (lf 868410)) (node (lf 48930482233367) (lf 52232775721043) (lf 3391859) (lf 7674521149379438624776)) (node (lf 2886000675) (lf 1843297) (lf 136348502523962) (lf 6493929530858903093260))) (node (node (node (lf 2483101701) (lf 747682205236772890) (lf 2483101701) (lf 2483101701)) (lf 170432221560854) (lf 1040503) (lf 83569998069784)) (node (lf 2214731785) (lf 118761216090308) (lf 3375413) (lf 105560633278528)) (node (lf 119307817394313) (lf 53332287348809) (lf 3441023) (lf 7453232278088559411208)) (node (lf 1368103) (lf 15504007363) (lf 15033491552) (lf 6272568606372032331796))) (node (node (node (lf 319495) (lf 7674728330355460833316) (lf 319495) (lf 319495)) (lf 12886466734) (lf 3260675) (lf 109959619084332)) (node (lf 5570207763) (lf 5436465223) (lf 3408193) (lf 917604)) (node (lf 88521223397517) (lf 136904298930329) (lf 1116976279800709144) (lf 1071961174046523400)) (node (lf 1450121) (lf 8121016421) (lf 1117010364392734806) (lf 6493992585651732906004))) (node (node (node (lf 221195) (lf 909831589742592042) (lf 221195) (lf 221195)) (lf 13490495683) (lf 3211535) (lf 12080414772)) (node (lf 810733705035423876) (lf 12396644407632502259728) (lf 3424599) (lf 7231754255613330292744)) (node (lf 35736342700049) (lf 794715) (lf 864790088797028363) (lf 5903624713299868942348)) (node (lf 7449485359) (lf 69826572574823) (lf 126452897808486) (lf 6125039690877872898070))))))
set_option maxRecDepth 524288 in
private def p13950 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e22173c2e704ea0f341484947879a0a3a41ac0e10901206604182e509cd1ff621d8450834f081c0d381ea8f8f0194199450b8a1622923e2c445128d0496498828882431f140908119024a20d41f9881882431ff409087bf07e61f1a3fec7e907e61ff2418c79302421dea065c0d501961e42277c8310792203a121c2df053e13bc147423b8476107c121494786a611320cac0b9007606540a9808e928b022410880b492870374070877c89030174240494185d60f1c145493f81ca044a07fc21104b103ee07f801f01f524f61fe8450927708ac11f48bd89aa22f446643f987fa0fe2285c50b04cd095e1168256801f017c27988f511b223dc00781c4832b03540ca47b9818602e406087b8927309d41528937851613be277806e88c30354230493580820304156806e9267010414c828b126313bc036410d81ca0432419c31506ed079e0f6819d03cd1fee1d682f107351f163e28119024a20ca3e2c7c502421fea497c3b1032d24b62118469047d24ae2648264832b0ec40ca492984162452493c1c5002e0a2a477c2f911dd22ce10c88b291e323c40c24925845a094a488c15901e1243611989078982137c132425d814e0972244c109091e1222246c24b04bd0066078848d003106a60d481bc91e711c403748ef8432103a46bc3cb0a46128a257c2730515079e0fd84af03cd14ee1e5828e8a6f098c12c453588e201aa299c4e504cd14b626184be80a708dc02980fc8a4b11ec047452391e60a2a048c07d0121147602f85368a37020c488445780c2115a28bc2e1120d144e17288ee8a1f05b4486406f80b601ba035c05b00d501c602d807080db016c03641e78102079a146c06105190a2e030828a85130184144429180c20a42147c061051d042602e8108858f020c163408f80fa023a286c13112311266296849889ff14b427f44cd8a5a133222dc52508b5128629284a089cf14cc46b44e589ce139226cc4e709b1131e27384c68967139c25945098a36144a22fc53b08bd136e26d850e8a0f136c28444fb89b613ea282c5070a19140e28b8504893b145c24e44598a6a1162274c53509d1127e29a849e8847148c211445f8a3a108a1c2c5030709006622f801888b7116c00c445988b2006245dc089117507a604481e88397019c0e541eb811207aa088c0650221044e032811280f3018c03c4093810a024a087c065021d0536043814c829f021c0a748b1809e22c2450c067114112c628d84b091d30304474410d80ca04bc08649238766064a490c3990736247e18a837a923b0f74111491b810e245248cc067021922be02788ae838b017c0e2448380c62462050c483014124661aa835100f1245e1ae83b8922b035c230c2f1016902462308090891b145c24644ef89d611b223fc275014213bc23f44f789da14d427b491381a602d2475c0d304de0642277c53509ee0b1a240c0a111d6042223ec0a108fa1204299852508da13bc036800905110c0620b830092230304171845c85bb0b7402d8275053e0a2a243c4870141243e050847d0a6611b4037490d80b60474084445d854a016c22e48d788fa028229bc8d70389147e29b851f0845242602d8908921711c425c407380b601ca484c03f00d5241e1d383028a870194197810e89eb136c27a446188c20282295c47f014109a6285826883cb02040f244d38a6e134a285c4e10a5a14aa242c48501411406280850b0a85241608b8234919b08b411a44d184ca233426848d391a608ca481c22d04652406117825491ff0bcc05a48fd80ca043247dc21904c123e609e826d019a0642253c525094d23c624d84718a4a11c2474c05f11d1060e08e8182896f03541d98196895f12bc25b822291d300f403548e591ca089223cc53508f112d625a8222895714d425744a380be23c2230c47d0a6611da22bc4a30956115c230846d09e623a247bc48101411176050847d0902115c22e846d09de23a6474806e91eb149427748f38956141c27948f1833e0712477c27506520a4225bc535096d23b604582ef0169124e292849291d7124c29284808977118425d48e980120a2a247c533091d133e03580a1099e11b2473c21104c12396131825a91c7085413048e18a66128a46fc26b04b913ae29984ea91bb09ac12d48db84da097224ac4950a2e12a2245c5350915236623084aa8a2314dc28848d78956028423084848a3309b412d44b5814212d4267c53308f91196232851882a3021c0a8446988d2133a463c8c709a114e6465846b88d614e246ac44b046a234e29484c18a6e1302468c4e104c911ae23585270895233e219844a919b11ac26e48cb887e114a264c4dd098714ec26444638986099c23184e0919314e4463c53b097d23161158234918701dc1614521820a08fa24cc5210845119e2338498918306341dc48bf88c6133411f44fd8a7613f245ec52d098507a610881e8843f087c0bf82689177083c0f548b9887e08f2157c2af0eea0a743b742af855e0a843b648b7894614cc25a41ab8a2e12520d4c1a9035610ba45ac06301aa04fc15e807891670be405a4335884a10ac19a48b1819a018c09f82bb00f10ce6178830e86670ce42138332915f018c06882b900f122b621c834f08950c36183830d016922ae2288527115314ec29c48a78db20d0436648a58872112a451c22f04a522860d6820f0395) (ReplayFast.packedGroup 6 0x5bc05d8047015e018c02c8027059607ac3b5874d05ca080404881ef03e21d4c0ec873682771c4c38a806302760a5c386413b8fea03e401483870526009400d813b01fa0f2c1248367084a0f943fcc067088e0f623fbc29d10b51c6e0328063052e1c6a3fac7150e26019c031873d052e1cea38ac2ad0e291fce08e88f100d51f361d987ae8e2b0a9438987150f470acc4474715852602c4052830f0e260a9407c87f302760194412802500360ecc427811d0fd21e8c2ae471385261c42387c1e311451096032842b084a0cea384c3ff0ff917a621b844a81f30f6c07c82a50bd11c1e15a882c8bdf0ad444145e981f20b4425145d7818207f4273848108da001403542af80c60a9415744a3855a0ad444843db87b60a941aa43db80c60aba0d1c0af014a09bc114402983460a940144237833e1472014c02903460d5401481a3046e0ab41688890855308042514237856a068e0148063055e00a407cc06305a203e42f4876e81f30b4403182a105561d82014c5d70526018c014801b01f2068c1d68771052e0a0c3b441a381f2068c1498063053a0a5c3888764834703e414980630052006c3b682a705061d8207cc5d703460f6c2f782990552019407c83ad076620bc42b813b023a153207cc065004a006c44e882b02760ebc07e80f910aa08dc0a980bf023a05b438388608bdf068c09d81a30bae0f6c38483ad075e1c3c2f780bf05260194012801b01fa03e411b81530e221c5414f88250e26217238ac0bf00ca209c42f871382da1c1a388c02900360a0a387c2930052006c141884f053e2142384c2930052006c384870f053e0a0c44a83b310a51c3e014801b0506224a384c5ef00ca009400d80bf054a20bc09d816d01fa03e411b815310c61c1e47889088bdf0a4c014801b050601942f7829f112620941d788388bdf17bc44a8827075e047442845ef875a0ecc414811d10a517a614b87668baf0f6c2df43698a521304462435585660ad444d41a38346018c387835505661fd21aac3db0346018c38787f9056a1fdc1d6859b0bad068e152859b0346018c38a83db06d20d542ebc5ed07d617a21aac06500c61c441aa814486d30a8403187130bde018c45687128347018c38a82930bae068c2cd834306d21c4a0d1c06300ca1c1c38887090f9a17bc38941a18346068422f47cd823e0c9c2a94711875e0ec4389829b0e21175e031871500ca1c1c1ed87cd0e120504389829b064e1c441d885d68f9b018c38a806502ee051441e85ef875a1f3438843db873e0f6c2f780630e1e0a4c014801b052e0a0c386400d89e223d40d588f7001a0422456c29306d50f961f286008bdf0e7c2f7485b852e1d923f4c3eb0aad17be1ed82930162029418787e887cb0f941f585ee8fd30bec2cd80630fd20bf43ba47e985261fa21edc3db05f60a4c05880a5054a0ad43f4830f11351fa62cd87e887b70a9417d82930162029418787f487af0f6c21283d689ef029427b483d8526166c1b0483b80220a423d3c7a7107a05643d647a782b605543d34839823a213a3ecc06510060ea608c87d8869710cc22742fb8566166c17d82fd8696173a17dc29d00c61dc441c82fb05fa0a4c2cd876f0752045409d81410e1e1cac41d831d06c120ee03180650e3a05b406e80670e7a02bc24081fd0eae237c3a9483980c6020c03f876b0e460dd40a843a9853a018c05283a90e56065c41bc26d0ead20d60cd85828fd304ec1b547e785260d8227bc141032d11fe041847e858f13dc16347d582e220d20a8c02502a11f36031829d0e1d1f2600b8007126d1efe0328063053a1c723dbc46d09d60a223bcc3cb0b8916be115890c8b5b09cc499434d80c61de41e6876e86871edc1a185d7069a16b21a1c343068e16ba3dbc5550a960cfc2a9459b849a02bc052822900ce018c124859b03c11ebe05880a5061d1e8e12480fc8f330994385c4e50a89166e00d80270379158e2b1854c8b0b11cc278829f05120024036458383fa147222bc457038915e60cd8573840a07122b6c2ff11e613e22b5c67f0c8603bc31b45638aca03bc2c1455980ca043c01580b48907022c042802f003a0a0c16c41658af2166c241824502ca09bc13685590ac60214044887b03e61ed22b1c24502ca09bc13685590112216400e802d03791566042801d005a1ea40de87a489070914125848304de09b42ac802b003a03dc04285670f1207bc3f5455984da00ac00e80f70112159c3f344838496091412685d3025a156424181e30ae5120e2a485630056007407b80a30112159c3ea87bf119a047408f8105098e1c2c3f4856b0a62120c456856c8ab300ac125801d048a03dc0968085010e16140f187c90f5e1edc3cc87a3022e15623e4c24b048a00ac00e80f70156021413087aa8f6f07bc0f8815b1076076441b47af810a021c3be81ef03e21f340ec87c88f5307c40f687b68f4b1ebc0f7885a8b0b02243d2858502ae05643ea45858f4a0214044878502aa1ea22b3c5670aa203bc2c24521888214823e5c50909ad1e960428089010e1e9441c815b0f9516f61718938825b04b40158113123e16f23d5c9490fae05643d548bf917e14fa4a7c23f08d214c2096c12d0702159a48fc08b010e247a096c02b025a23f24a6c309077104b60428087026204b40b14165810a021c0b2494b893214fa4a4c15502ae)) (q (ReplayFast.packedGroup 6 0xefc07841c78782071a1f2c8cb0a020caa1edc22b087e1262160c07705810b561fe82d487230284281839087b3232c46482d083ef07dc1de83f686d322ac225436787fa0ad21b1c42706f50d861fe843f089d0d2e454834a838f071c1ec435f809e07821aac0270a950d161bf86d286870f641e981c908190cfe3cc845086770ff41fa841d08a10cc636b837f0da10bd610e82f4861f23f419d42fd84ce1c2c46542fb8cc20dfc33142f5836616ba172c50509e50b563cc82b4859706cc16588a485a706cc168c22b0465055e3e887db02ae1e5a166c5330a890b2e11588d28067009c2d840238066008c07e426984d2112a15ac43f08a10abe2238330850b231c4924257863200da121c30906b60ed2100c369114907de284854108a1070601385808347009c2d54195818615b20c6c43f0a710626061858482fb1ea43d241698186090a0afc2eb128d056e063851682b301842894155879a04ea0a8c07f0102095a03ec07d0b1a15d410e857f049a16441f3858680fb163404180810b1201f41fc859480fb1454259807d010207dc2ba414f88fa000c0088124803f007c01982828293030409d414584e60a3209dc7c908ad03e60be87d681e30f0401b40ed835a22ea048c2f506ea0e62047c0e511f901660d281ca8093101c0598408808f16fc1a085b680530f342b9402781220a94014802701220b4438d402980ca009c03180f10f7e1c7a013c091054a1c4c013808f005202440318047022e012410083b301d901261498048808f009c0478293008e01262cd836a808f1c4c013808f0122018c023855d06a61fdc2a983ad06520a5c3b44047804e1fa2021c46b089d009e38980f1011e050408a802901ba0244033806300b204ec023814f004e03e40b682cd052e1cec3a886ff03fa03140ad814908f20512013c091011e03c4023814f0276050408a802901ba02bc033806300b2009c021872d0e7e1d8c3aa816d04e6012406281fd028a05440f5874e82a705b406284808087024404780f1008e00a416a814104ea0b8c14b806700c6016439d872900861bfa0a7c14f0106018c16682970ec5053e03e8063052e1bfa0a2c491028a14aa023c0f1008d05161428108827702bc052824b045103e603180ed852e1ca2047c0f1011e0a84048408f811e018c01480ed00ca03e40a2872f012204ec14b876705a61c140ad81690a8d04ee031802901da01940a2872f0eea04ec1dc855481f30244157808f012200a414980b1014a0c3c06e8063004a0e7c1d887c70eee05d417483290126154c24b81890a0e15a41c8836d029e1c940ac83730e0a0b343b9408f80c602440148293014a045408b872f011e1d9c14a877501f2065c1d887c70eee0ca42db40f982a61eba047c2d107b5010e021807d01ba05b404780bb08f611dc22d81c109cd03c61528090812705d419481088123024c04881a302aa17bc0aa80f9012600a404880f102be0d5416582c9056a0464060806700b221cc445889703fa23a4136846d08de11e40ca818d113d0b2e15a87ba831b05d440c415f80ca1c1a0aac2930122024c3e680af11b60acc44440f98126024414984a30f9a03e20a9c18f031a09142b140f9855a1e8a078c35505a6128a049c0910052024c0aa803d0f5a02e407c85250f5a02e407687d901e103e60a980f90f4d055615982ad10aa0b4c427409382be024a09dc39f0595024e0aa8093012200a4032882b02da037409180bf007a0a4c1ed806b0fe611b41cf848f0a1e0c7409d836282ab024c014802502a605540af814d1081057e159809081f300940a64093812605b4048802900ca048c05f803d055a209403582d308de1e8423c808e81270a4c04987ae81e300f429a4093812200a409180bf007a024c29a849a81270e7c0488029024602fc012818502a60b540a687a68123018c01480650e3a037407c80f10e56045c0b681090926126c0af80930eda0b9405d809085cb0e7c03180650e3a05b408b818502b60242049c39f00c6019438e816d01ba045c08484930936029400d80c7030a054c0ad80930e01057e03180650e3a00a407c80f10e5605b406e81170212124c24d82930f5e1db406382cb030a054c0ad815f0e010b2e1d382fa82bf029400d8092811f056c04741518102067c22c41498086023e05d808e81e3018c078876f029213dc03188368293018c078876f07660802078c06300ca1c7408d833d01da009417e81510e0203c4391814f02be0b2a078c2fd01e215942dd81490b2d03c603180650e3a046c06e81710212124424581510e02054c078804905ae1d820a8c06300ca1c7406e81510e4605c424482e485fb0cf403285b706660e4c2cd82fd0b7d0b96021891081f303e4100c2930e22011a07cc0f900c6019438e802901da0804395811705ca0cfc1af834307d60fb42f843438c160fa42fa433f8ab60fa42ab42e58402018c03282cb828a1532100c06300ca1c741d883b30ee20c943b7413b849e0d8207cc0f9049e018c09d876f063a1f9a09dc33f068a166c2f640f985260c74031834306c61dba014c29301620294014830f0e261c54023c0630fee04ec3b040298e2a1c4c07c80630052011c3b0872b076604ee153876c808f018c14b872907661fda014c7f50e2a1c4c014806302761d8403182a70eda011c048c2d50e01011e03182a70eda) (q (ReplayFast.packedGroup 6 0x7b4111410f853e0b74087878e82fb0f1c3c58079052e250417283f082cb020411b416381fe1e12090c15f0241050e0a1879282bf0324102829f02a9056603180d1003a22ca0abc2c90f1504e61e481390102239c3c2413983fa14740cc819f025b07a43c2412183ba1bd2087c2df021e09cc167878a81df0f1c14e82df01de043e14588f5021d03be14e82df01de043e27c830081df005c004841703fe03240778223078e0a7423884a700de071437a878303a21e040f680f981da1e12077c29d05be03bc25e40f78f0e07fc064829f02aa1e0c0e78787053e0b7c0648781007e01bc23a80ef89f60c0205dc2a10f2502e609a81390dea0a8c3c9408f811e1dfc056c5190f11023e0b5877d0f12023c0568783042a1232056c93f11ce1e143c6808f026a1bd409c879305460c7408a80ad11f61e5a056c18902be002449840ab879a09cc1758290814706740f681b703ca22f412a408b817e060a042c08503e207b43cf40858f3607bc404407b8c321904077864a80970b7c1d5829b060500d648282668043008401a8282808b06cc142401d8b9a00741f385c2805f07c40f787de803b007401782490bee0f74306402f803a00bc1248602805f007412483c5005e021404485a10afa011430381e30f6a00ec05c808b011221fc2de887c805b10a421683d2803b00bc2e9802b049e012c0b280ab003a096401680f70ace021c3e7402d8056093c042801d010e00b2025c24f010a00ac00e8087025a00b601680fd02c500b60b280ad0156028c015802d032e1f1408780bb02ae113421884430096072c1ce807b003a00ac07e8551015602b4208808b0112048430485fd01f2169a0abc0a3032e12dc1ad8482825b059405181910ace007401580f7049a02ac01588fd04b202143d587d70f8204742a440f987920f2c227881d023e222a03dc443088a21ac05580ad082201ec30285e3071a176a03dc08b011201ec29c886d010e0f1c1f9883f06e6179203dc07b07920f1c432407b91020f2c43340498aea012437b81ed0df501260f781f10e6500be017804903be0114042808903ba01ea05dc0ab04b101ee18d857c80f31e041e1878a8097022c04383628093022c04380bb084e01241bd807a809302ec051801d049e059412480790486022c213808706fa02ac13084430092021401585250096058c2b3812d0bd6169407c8570825b04b42fd83dd0c2104b609685f30bce163c2bd83bb084504b6042808702c60f741ff81570add02ee22680a3003a050c03c82bd0576022c04282d8805f00bc2b9812d079617f40558261017504b6055802d0396098439c40bb815602b4044841101761d2c1f9875e8177022c3ac402f805e01160558260805f15cc022812d005d01ee05683990f8a0e72017c3c50116021c3ac8721005e1c6403d875c805f022c0428443005e007405d8409089a0a0c1d682d88177022c0568087124101ee13a82e306e60b1c0ac40458c2a0f142b9843f0116021403d8089010e05942d486fd0eb21c843a582e3008a164c128822b022a05f40d784630b5e0f6423b80bb03f611e20bec0450a6a1cd2022c08b0eb209d417180890e96021437e8231048e04b42af8719020a0a4427684f3093e23641548739039e074c39a817d008a06740db45758df21cc40f987488ae702ac13087568adb0e0c321444f889e099a282c50504cd0fb6170819487d70fac1f686de8ad31b041f386c287830f0436a456391fa00c40e5455587c20f9c36d454b8dbe0f7c372448b85f2122a2a3c05b00ba018438e4225818210641124221844224221f2c43d07c91506044821301a913fe1e5845a82ab0bac0aa44d189a2228a196c4cd09fe08fc210832c8a7314e443783c710ed14e61e583c9113106260cf82eb031114d62fb857d0366164a036c03f00d914ce10c840c8443242c110452d879604ea112c1fb044914ae072810e8097012c07e4525819a065a249c3c90af212b426d83f088b7003c14583138022005c28e424180ba017c12040dd8926116c18980dc837b015c0de449780ee125a291c94b08a5145e21f8476829307f40a44515887e22fc465430181920c02289c05b121d143e044820f0169141e17182750511141628284de8713030403740478baa16fc2db859b008e0e240c685ce8a0b134c12a45038706159212ac22d04a9102e05880af081514060338065104620341e6881c89ef045c13344c7807e0652259c31d06c9128e16f8194893308bc11e4047863a011c2e7400d80ba00320c4c3cd0a4600a2092c11d03120a7c0d5850f002a0014092449786b20b0a06ac0d511fd124607788d489170834489442f884e10a407543d187a210ba244c05501f907d60f181f488fb07b4132431b82fa21ec3da81f310b109e604582788297052c18d427984f200da06ec0dd0211118e231823288f710fc49d447986521f5223bc2d10a5a24ea219c433129e233a142c1e3050903ce079803686d310cc1b440438866010a235c05f0bad053e030814e86f3133429f4285850a240a18dc31b06f111661a4863a87ab111c1ea416785ae059a22bc3bd07e90cfe21f833e884706cc21f82d307b208ac263836f08450cfe1fe821d067d113e3858450859b0b3415a44098886101e1ad844c87f30d6c4a6430b8612245a182c30b060a02d21e0c34f0c6d0d061a086c681e3) (ReplayFast.packedGroup 6 0xac05b80c3016a0bc43c840d581aa1e0c072877b02ea1e34194812503a61e1c06081d7039e04dc37a8781007e01bc23a81730a2613d41e2883a826f075c15286f481ab03541108786821300c404081eb0f0903ae1e6800e81ab0304072877b02ea1e34194812500ff0f2c007c00f06260a42014c78904c2051406a878301ca1dec0b8878d024a0f341758029034e1e22014c02901821e1c46f878880531e3417580d50f060f34072877b02e201fc02e8125090a121c46c84f501d61e1c09c80290dea005c0038291020a133a075c0e50ef603543c1878d05d605c4092807f00ba121446c83cd03b215e43c040d58062035407580c10f0e08240e540eb81aa0424072877b02e201fc3c6812501d61e5c0eb86f5078e1172075c0d5006203aa084c78d00620bac3cb80eb842e072a06ac14701ca03ac0e88791028e1e2410a813f01ca1dec0b8878d01b6009401582f301aa02d43bf813701a211b437a848f023a04220e8c1d30f0e051c3c48215027e03943bd817100fe1e3402e812505be121425d841911c904fe072813f01d710bc01683d3085603aa0d3c20b04221e1c3c280c102c906660eb878282fb009401589290f1105ce09288a10f0a0204289416b926a1e2a0acc1d30f05039605d80e5028b03343cb40e5817603943c3820b0f11039605d80e50f0604f610a8788827303041e688350509039609e80e50f12030409c40e58176029c072877d024a0094015809702e605ac3ca877f0f1222cc02682150f2e1bd43c1878d054a05520a1c18902aa1bd209fc025005602dc06180b505e61e4209ec2eb0f19042604981090f2a0c74193839b0f260ebc1d681d301b104de3c880cb01a21dfc37a811d026b0a94039412583f202ee130878880970f3c1e8401583fa1e1c3c481f911bd00363c1819b0f1a00a425484ad11b206ac27a8015001a1e54191832903c9003608a800d0f22050c06187830f1a066c01484ad09f601343bf8413009500561758205079a045402f804d0efe0a441478011002a02ec3ca800d0f22030c14d848503e21e4a05dc11501261dec09b80ba818f083447f4087810207b425a400d833e1e340438797078e0bac03182f101a2007405a81f9024a1e4c1d6804d0efe07c410d80c5018e0a5c3c5839b05920c74197878f0ef609d40068290810f018c17880d1003a02d40fc81250f260eb4026877f03e21e3410b82130f061e141cd83cb05520c7419780870ef50496178878d0542077c06381590f11031e3c68797078e1e1c03180d1003a02d40fc80c70a1e07440e487850f0207b432d40c78f1a1e5c1e382eb009a1dfc3c380c50f060f5c22d863502da04d43bd40c38186031c092413387961e0a097c1a70f09030606280c1024b1dfc02686f4824305143c5406d86520a3a02cc2a5013e02640fc8067003a09d409083c51142072c02c878500621e040fd803f0f0e01bc23684eb05120c74089877b065201b44598794824302642de803f014502263c5827302f901e60ea80ef0f0d01360eb878d0f060f2c03c879311621e2c14b8273046e1e54174828b09e623641548785009a07740ef878101121e1a03cc04d00f21e4400e806301aa033610c8788809b013409e88b10f2622bc3c88079825e1e32026c7830f2e1e2c090804d0f260aac0ee80cc809b1e5c090878b0f060f2409f804d0f0201e4066857905260a9c256879109b60ecc1f7844906d5013602688b50f2206643c64121882a067a066c78100f2124a044c2130112033403185410f2204cc05a40cf882e03240fc821504221e0c3c281210f020aa445b818280db035c3c882430f1a034c3bf80cf0dea04740b6808100b6035c3c880b7053e0494194806d0f2a11b427382030f1223bc3cb422191ba1e22087c1fb03da14dc110410d82ea05cc0b7877b0efa1dfc086810f0de9038609380728147073c3c0408780c6129425484ab093e06ac084800501c2250c3c4808703ba25143c080b50f0a082c0518786850b07743c04251802a005c0848495038902ae17380ab048f055c3c7401389e213cc0d588d90212004c0e2424385be1e3211bc063019a22c41d7878b046e1e343c8827305be0a5400e819905f202d40fc8213042e1e1446b8782846f0af419c41f182da05ac3bd877d026e0cbc29541ef8f2604dc2a14133833607f416f80c905f20bdc3ca878f010604cc3bf816f0796160a0f2c77b026e1e4a099c08305be01840c4813311ea23dc0ba81730ef604343be413384ea0f2c145410f831201843c380c9007e01bc23684eb021e1e0c0fe815f0f2e0be417b87950f1e2064283817502e60c743bd893f0ef9043e0c48787019200fc037846d09d6043c1e280f70f2e0be417b87950f1e141c19483230ef61e4c0998562821f0b743c782f7021e1e5a0edc03f036f030c0374199825e1e4c458878b04e61e5c07784130f0e076c0be412f803a0334031812f04ea1e3c0db819905ee07941e58783042e02d20f2c0cd0312018c16f828f06461e544598788825f04bc0dbc79701de067a097c0cd03120b7c0cc828b05120f2c18e832706461e0c3bd8795042e04bc17c855883330074066806309e623640cc88f509f2062416f82f90f2a0e940ce819f83be1e1a0cec0c908320c0a0ccc0b503f2084c10b87850f06067c1e581c483130a7c14d82950dea1e4c458878a8307)))) (q (q (ReplayFast.packedGroup 6 0x2043c281ad03d1000e3c4800d0dea00443bd8003023a1dfc136804c80071e24008877b000a02dc00686f500c2098c001847304da12743bf816d01160e0c0c34003800a02dc00686f500d6012c001800680c31e24026c25d0009012e00280110ef605b43bf80cb016e003437a807303121e32003c04b0f0e00443bd8005016e003437a805b09ce23dc267846b08da129c0038073038a0a1c3c6404b8f1209ac018808102c500c6008877b000a034c3bf816d01ae1e4405b800d0dea016c273846d00e60a7c3c640138f02069400280a7014a003437a800f03960f1413c878f0a361e32008c01102b21e3401884eb000a004406b879100260c7400686f5053e0b7c29d40318022056423680050022034c3bf80d70f22004c18e80b7001a1bd40188793065e1e343ca82df02de0054025403185620382008c78d0f0e00c43c181fd00260c74026846d09d6238400883cb038a005c1464011809a11b43c380310f0607f4009831d001a1bd4151879307960cbc0088794809b003437a8005016e003c47e8115017201ca025c005016e01fa018c00f12321e3408a8005016e003437a803108da04d2018c013022a1e1c18e8005001a1bd400784eb0a1a02e406c85070f1e012c034401185d213ac00280b7001a1bd402d828f05220a7c00880cb00da139a009c00f02250016002878c801305b43bf4005801e001404e806100120c74089400580621e0c1e5800d0dea00140fe80c1002500260308065009a0b8c004878e809b0014018878303fa030403f4009809a1e4400686f511da002414c815680130014018878303fa003437a80c102aa1e5c10983cb0f0a0aa425688e109ea11b4146800907110186030802980521e5a030c00d0dea001401887830ef601343c881fd0182055417580eb05460c7419487930ff61e52026c00500621e0c0fe800d0dea030414f82df0a5900c6002821b001a1bd401882170f2e01343c880f70f190136018820f0f0a085c3cb80050182003437a8415039e1e040f3804d07e612e43c78471059205aa018c06700c21e44476878f0f1a01843c8806700621e54178801d016900c6030879100ce0014060800d0dea007405a82f30f2e0f1c0ff80310a3501860338005003a02d403c878d01de01840e540798f1a0f1416d800d0dea0acc0028419018203bc3cb82f905ee1e543c782dd09e623d427a84bb09f211d40ce815b00e60e7c3bf8115032e098c11280f8809b07ec0c14031811e05d43bd4005800a1e1a015c29f036d00160ac800507961e32002c0050f1202bc46f400582b200ac3cb801d001a1bd41028005016a00c43c682eb00250016102800d0dea0b6c002878d00270a9409d4005801a1bd400980048057007400686f5005608343c880b501860bdc3c6878f05ba13cc46c85bd007e1e040e68783055204ba006c19f009a1e44068801d00c600343cb82f3019a02d2006c78d009a1e4420a81dd0f02022445782b903ae0032026c199009a1dec03c878d03fa0b7c14e83cb033a13e447a84a7124d01360fe80c1009a1dfc0b6878d05be0a7427f4079809a1dfc00783a7075607bc3ca407185be0a54257406d82de1dfa030c21b0f2e0be43ca806101860b6c0d281ad0f021e140fd806d0832021a036c0b3021901a63c480a7039e1e0405b88a1021e1e12025c3c505920482009c0bf0efe04c400788fc800b1e3405f877f0ef6020c002832702821e4a002c0790ef60074060878701861e4403480310f1a0a9404d8097013200143ca891500ce1e0c1e5825100260a2a002c0790ef601a4018878d054a026c002804b00da019c0994005854a13c427a81ab08ea024c0028070810701e43bd801d01861e4403480310f1a0a9405f877f016e020c4978197096e1e5419983290aa60c34319408381821e1c05f826f0efd01e605f877f01821e1c0618791022a20c413784b680631bd4060878701861e441068209040e1e5c3c1878507920aa425684f50f1a00c413a8273048d012e05b80c30f2200740608787018e1e5c05a878d05de00c413a878e80630a944a0402b81ae031a014c0cd0175003e01580250f1a00a43be800f05d60ba417182df0f2e1e543c7879101220334182400f80521df4072877b024a036c012802b01aa1e540188079001e1e5c08482f9016a012c3c880cb123603443bf87870dea04740a9404b80f203543ca81370062012c3c1878d01ca1dec09280830efe05b403f40838f1a012c3c1818900560094007879701aa1e542458787009a1bd41e58148801f01e406a8795004a00a43be80830f0e246c3c8878d00961e0c1e68137006203943bd8125001e05b43bf804d0285020e3c6804b0f060f3406a879500f204dc01880e50ef60494012802b001e05b43bf804d08c21bd40af879080f300c402587830f1a03343cb83cd0f12082c10887870f0a033c1548791095a13d4055403181aa1e5401880c301821e440be8786806303943bd810700961e0c3c4878d0796012c3c1812500620594096404b827a00a43be80e901ce00c4025808300f21bd43c681d301ed012e3cb804b039501e603c878c810703543ca813700521df43c680e50ef60174092802500561e4423082f10efe02d40b680d10dea0474041831d064e1e4c1d6839706da0dd423f878e81071e34072877b024a036c240814f01060a641234137804a) (ReplayFast.packedGroup 6 0x404261804d00d9019e054822880cb1b641a7863a80c70d44161404180821b1a030c35d1185015e1a086d480ab015c1af40538972088a023c6d907061912020c3490c6d00fe4838902807b15b436a403b8ad21b1201bc0a90321005e18882c500c1004e00b80128067005c0784029802e02d2013c0170619009600b80368037005c07a80f2802f005c1268080802f020c2a681a3010a00941a880330052176400b802700360474057806304b20f2c3ab4029820a006a012c0170036168c0198083014a00942df8197030200a402980470066021419e85a300ce018c2e2843500a900a63bc806307521caa013c047010a0cf428585a2802f006c0238449010a020c01385a3014a019c031803b0b7e065c0c088490e4e04643e9803d1096005c423804104e612cc0144017810602940cb806700c61c9c424804708920214013802509120d940298231063a210c01f806b02d200a423783df002e127c0dd403d810602940cb806700c61c9c4248047034600cc0428027056e211c0208273007a11bc274844904fa0f7c03f85fe807b020c052819700ce068c04282b7108e018c39380af126a08a4422403b8036011c0d18033010a020c0338351007612dc1d6803d023a2124037884c807b019c031873d0e8a0ca42ec83e10bb900ee0318067003600ec08e80850e82168c0bf803d073e0194033806300661cfc20587470e7a0e7c01382ff09f223d403c8071059e1cea03cc06700c60f1c39e406580ce018c39e802705fe13e447a81050a0d00ee042801b007a01e41cf8083004e019c012806500de022408c803b10961f4c02984c7108500ee1cf8067075e21e43f1816100761eca044c06700c61c9c1d7874480df021400d81a306a2011c019833d0652176421a844b0a4e130c24c859c80cb0e7c033806310e21cf442481190fc205843d8803b8076065201ec06700c600f403282df05c21cf443a811d075e2122032c06700c61d04438811d05d2212c1d78878807b020c03384b7075a00f408e884905d2213201ec06700c61d14174873c803702142d1806700ca006c407803d030216fc03782e905be20541d6881080df019c032806300361c5c01385a3007a05fc0418025034606042df81230f7a014c402803f00de11d427d804701120c2440883e1060500f60238085067a022421a844b0a5e119c033806500c6006c38b880f0106009c05287ff0252065c25b803d073e128c408408980ce0194031801b0e2e203c042833d0106009c052808b01121ffc2978197096e119c1cf881102520b7c01e8194811700cc00d85a3008e068c042833d030216fc1a885d90bd2149c261823a8113011c042833d1149006e00d80330b89006e032806300360f2c38e401b8b4602240bf808300ca0094091801b007e0f2c3e180531015006e013806f08de127c023808300ca009400d83df07961f0c07e823100a6202c0cd81ba8113011c042833d086a112c29784670106009c0528065025204ac01e83cb1006065c25b83af073e20ac1f6882e808f068c04280470b7e0d6c2e74047834602141cf808b008d01e60d1808500f20d4428185be80f31594041854d014a020c0c885a30066019c032817b0b8a16dc08287ff0796200a019c06701120f5c1fd8079006609240e080270b46020c1aa85b3045610fc15a853d0a7e0b3426084cd120a08fa03cc06701120f5c1fd80850106023403c855d0bbe184c15a853f099a1484117859e811b0224042808b86ae173a044c089010a0cf403383d707f6022c3fc8425070e010c2ea408b80ce0f5c1fd83690bc1015602a81e08113019c1eb83fb010a0cf42d185e90a62139429384fd098610dc1e28083004e02bc032806306d2158412f81050a421c6411d881d08420cac174814904c9021604280af00ce0f5c058840c810b17141e280830b4602c4057840f0112155c2fc85f104be01640428500811302340448249015e097c1e280b1081e168c1ee860f0b1610ec115804b0792022a046c0af078a02c4207806700ca018c0478085011a13bc09383cb0e2d023e04183dd0ab5021608f811d0109022604485ce811b019c0328813079620b2045c3cb111902261ef83e10be1021e23e88a2810b019c031834d0e85020e12780818b82173c1f385c880ff0f9c1ee860080f30d5c1ad80468027004c18b825680e70e04369406d866a0f52017c02f0005012e02582668027111c009406b8566076a006c447001901a6266823c80c3051c1bd405b845e148202cc3ff0599015610d8268806300c4042879c809b06fc45c404b899208f201cc16d0309008e02a8023050500c60468085100e07cc40b402b814e0642014c02b05be1eda00ac3f70f96094a009c359066d00461ac82c0801f0b4446482b4801b0efc1e9400984561242003c0c5096900161178105069210ca001c789000e1e0c0e980070f0600443bd800d0dea02b43bf811d0006027c00280b70f0e03640ff81fb0f2e1e143c688a100b20f143c785ad02ad001e00a800380061e34175802880071e24008877b000a029c00686f50006047446d877e800700443bd80130012001400980110ef605c43be878900061e0c00380310f0e02dc053800d0dea003c01c8785021e028a01cc14d031603fa009c78900061e0c00380310f0e001405b800d0dea016c2678039008200fc009878a800f)) (q (ReplayFast.packedGroup 6 0x6c40d981b50a7a070c0b680c509822314482801309722472007c00f00e9029637883dd0dc501fe05180a480f3028c0e3407580ea1d9403c888e80fb01fc03e40af80fe248a01bc07f006d00ae03f802a804b101c01240ad87f20092055c409004902a61ad8024814f0d4c01240a5889a0092051c4430049028603f86b0800b01fc002409f80fe1afa04ec07f0325026e03f862c813301fc33c409780fe18ba049c07f0c8d024603f8658811f01fc30b408d80fe195a045c07f0ca901c601287c500e1022603f825b0fd9007603f801c8087010c02c4087849e0092042c7c50049020e1db888900ee01e444388b10eb5020603f825a80eb01d403b876c801f003c01a803b0ec1012e115843f009501fe126802480af015c28a4011802214fa03ec0310ced003e159800e80f30a940074077852e003a03ac2ad001d01ce1a3800e80ab0a1c007404d84360132022c92b0a41010602a81e1008a0102024c61b0092187a038c4090d9101be1f1800e80cf0314033406d87d2003a035c4cd082a2342034c0c502de018201dc29d001d00d6153800e803308ac290400f8d8600c400786830076003c33a867b05aa0874324400f8d82003c32f803b0d5e0bd4361400f8076003c36186ad07fa0ef4329822b087e0b4c26284bf0a1222a422f83f506c20c441b882c5070e0ddc355400f8d860bd42bb865d077a0ff41158367001e01a429e8545036a06c426084e5006a0062034c36706f211ea01dc24d0075005e04386a0800b1ae400286a907d21aca002c017000a1aea00bc069002e1ad2034c6b907ba1aca027c08705a10066027801880cf013c1c84013809e004a032c04f0141018e027851c80c3013c25a405788420f92027c0050ba20034018807d049e1f142a785b90b32054426a84cd00b501363dc80c9017a1c0a024c3e90c6100661fe8367045610fc29e85450982144428f84e5118a0fd413b80df04ce057400c404584f60a0a01fc2670992016a016c627007e189c006802d0c420fa4311402d881200b201fc03f0c51010e0bb83b8807f0f9c311403d841a103200bc40900190056115806f11890036006801500621a1200ac015001a005c37480450dbd0056350800d801a010c00b803d001a1a5c17a869c801b005c01f821d09a2078c00680150dd900fe1178017007a1af4024804c802b005c10e803104ca137c27184dd0a221194454804f007e1a0c0f1893d083e0052027c69f07fa0cec49e841b08aa0b1421e8387074220cc352403f84ca137c2698017007e24940d981e30db9013601e86b68093078c00a403d800a0124126803c8093012412686e0802b0ff4129801509b210742a2893c8093093400b86a30dd60ef40f1822d0366249400a84d7096207d420a86ee808700c4337403d80621a1a00bc6510062192c33486650cce19b41fe82fb056a14f429f866709a614441de84571202005c1ed402d8c4618941ee8626800700b4001803c805f10fc11e83791195001e21f80070479000e001802f03e61f92009c05d0025010601881a8807b00bc3ee40318492009600280250a7a134c375866b0e1e1a8a016c03102320122014c3c9078e21a2013c43f08a201a429f40258de61bbc21f893d0dd5007605980668037241423d401381c60372008c4410659003617d833103c61a641bf869a80131b2c0828638800f0de449e4005800a0f841f3806d001a001c00886da800f006c21c800507ce01b433f86dd000e01dc1258008800f00141f386dd07c21b6c00d8007001a10e40368041003a1acc00986e2801b00141f3800d0db9004600883c0803710e400283e70dba1b8c12286b3002701c410e8664801b1b8c1fe8368800b0014036800d0a96004c008c0110059003601280058052001403286df0db20f7c3728345001a1a141658668801b01940138447001a006c1fd838700861bc2013c0650c76229429384c3004e1b32002c02900da10e436f83df0dca00141a886f1007a1a140358668807b1bc4374800d07f607dc33481e30d410016366863b0de20014350402780b61a8200ec01d06a2230401e8227004d011e082847a805301b402383090026011c19e8079076a19141c9807280271ba4452852909a6004a012c06d06ba0c2446140138cd21c3c3504007800e004c1f3867e80271a14003c0070aaa152a003c00707ce01342b58201000e0f9c026856b0026015c036801d067a010415f8063088e09fc0278075038e009418c82af070e0e5401481c907ae0fec46286e3069612fa026c01300ae018403640098d661b8c11583fd00e20ad4007821b0a7e06bc0f084cd0099001e009805700da10e4003864507020024369833d00f20c541c982ae8013002431d40078872125c03f80070dbe1ba4366822b077a1bc40408325063e24b2040c52306421452003c5c70dd2172c36f86b90596001c378407f831e0c2a03cc4590d99015e03683090027004c023403d86a20c1c02b82af076209c429988e307ad0046223801080270f9c01e4011803a00440e3827f05020094085801280af109c2158342805b229c1f3805680370c540a5830e801b111c0e383d7039e0074006802d003608e2038c2650e1624f2037c4bf098622e2036c44907d600ea003c369031a1004452853109ca0da4176850b04ca05bc003406b845606cc169800f07b2145c25f83fb070e) (q (ReplayFast.packedGroup 5 0x340548115002a002c088817710420414009868f0d1a01640384015801a02b4008c115001e0034042801500220064082801b003a1a5200dc019001a021400a8011022a003c00f8111013204143398081045e011420c801b103d007e00c8105001a021400a8011022a003c00ec057070e04441db801b822a0204400881d024601dc38c88af1035006600680850d1a01b4345401580e619f2008c00d010a000c008801500de1a4a00ac00d010a000c0088177002a000403e86c9007e19c200ac00302ee01bc166807c80231a54348868d0002015408280110ff9003e00680850062003c3418689087e1a1433e893d0a7e133402d866e80270414050400f800a231425f84c3001a021400c800d073e231426084df097e130c45486cf0d9a16d423d8015087e232c15a821f0e12003c081838f06de08140d08062801f231426084df097e130c454847b002a232c15a810305da0814132806704cd0006000803107fe1a12000c3c9000208ac20280051172005402584cb099a130427082d104ca0574009400180020ffc04f400b810a0032000c00104560ffc00788b900161a9a007c1bf010200a2005c4cb099a130426984e1009d00061ff809f04560ffc202843b001e0174000800b012a090428b84cd03721384250805304c9003e1ff822b0806101421d800f079222e2007c469099a1514270845304ce01a41324007845614f429f854509821334272823509ee11ea001c07f0282000c015809d04c202bc0518025000e120c00f88b1006e029c1d780790222006c1a1800f00a200ca007c031037a003a00dc07f0282000c475400f806210342a381eb01f60c6c03d87f10fde1fac04487c105da104c0ff8175009a0182003c0a300fe0504001809d004a02bc00788f9000e00d403b8888800f221c01d888480070034040800300fe0ecc1d780a3004a001c01a8082800f0204003803b0105001e040888480070b5c051800d004a01fc0a080310046059c051800d004a008403f88b1000603b40f582070081000e051800d004a01fc4588141014e04440bb800303a6007401e83d6800700c401081bd004601040df81470062006c001800704ce137c26e84d31152009c341864f06ce1932013c2550ca1001e048808d0126022c115800680370204016862b063614140474013877600bc0d881b5018a004c0d9822b087e006c02f8241004e132c1ff851f044612ec1d1836f0709006e062802f02de08ac03080650e1212741d1853d0a7e061426084cd0035004e0b7822b087e0bb41c582b50a7a14fc260851f099a231423d81170026126c01c402f877608ac21f83d9119600bc28a852305fa) (ReplayFast.packedGroup 3 0x43800d0006000400380050c79001e04d83dd012e02ac0364005800200c40168003000e0bd40024007809202ac18480a900861872002c61b067e18fa001c63b000300c400086f1001a000c055806d0dc5000e05286e6800300040018005008e002c36640058002001400382b511960bb411585c70996133426084d309c208cc133826502f205fc0ff801700c1000e000800f000a000c08b8007056a01ac23d4003800200140068085022a099c27084dd099a22a41b3800908f500060078011002a05dc005800d004a10c40098689000a00041fd844e80031a2408d81150222000c34080010102208a009c0810022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13950 : (runProg 6 (evenMask 217) (s13950,get4 s13950 0) p13950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h30 h31 h42 h46 h52 h64 h79 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s13950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7193 u31 31),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1141 7),Z2840,Z4702⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7672 u99 99),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u102 Z1751 102),Z3385,(R (R Z5377 u42 42) u106 106)⟩,⟨Z493,(R Z2053 u38 38),Z3722,(R Z6724 u99 99)⟩,⟨Z777,(R u62 (R u46 Z2358 46) 62),Z4266,Z6887⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z7261 u31 31),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1203 u20 20),(R u57 Z2947 57),Z4787⟩,⟨(R u7 Z317 7),(R u52 Z1826 52),Z3491,(R (R (R (R Z5548 u42 42) u93 93) u106 106) u120 120)⟩,⟨Z555,Z2193,Z3837,(R Z6770 u31 31)⟩,⟨(R u1 Z825 1),(R u46 Z2456 46),(R Z4416 u93 93),(R Z6910 u99 99)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7378 u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u27 Z1365 27) u28 28),(R u57 (R u27 Z3034 27) 57),(R (R (R Z4927 u42 42) u86 86) u106 106)⟩,⟨(R u7 Z340 7),(R (R Z1868 u99 99) u116 116),Z3564,(R (R (R Z5666 u42 42) u106 106) u114 114)⟩,⟨(R u92 Z591 92),Z2248,Z3884,Z6813⟩,⟨(R u27 Z928 27),(R u121 Z2548 121),(R (R (R Z4566 u42 42) u106 106) u114 114),(R Z7044 u31 31)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7547 u99 99),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z3326,(R (R (R Z5269 u42 42) u86 86) u106 106)⟩,⟨(R u1 Z398 1),(R u7 Z1986 7),Z3616,(R (R (R Z5777 u42 42) u106 106) u114 114)⟩,⟨Z689,(R Z2289 u106 106),(R Z4046 u127 127),(R Z6856 u99 99)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u52 Z2671 52),(R Z4618 u127 127),(R Z7100 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z7204,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1161 71),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7777 u31 31) u99 99),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1787,Z3412,(R (R (R Z5381 u42 42) u106 106) u127 127)⟩,⟨Z515,(R u102 Z2067 102),Z3757,Z6733⟩,⟨Z797,Z2407,(R Z4299 u117 117),(R Z6892 u31 31)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z7269,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1232 u86 86) u120 120),(R u121 Z2957 121),Z4797⟩,⟨(R u71 Z322 71),Z1831,Z3503,(R (R Z5588 u42 42) u106 106)⟩,⟨(R Z569 u28 28),Z2207,Z3859,Z6785⟩,⟨(R u65 Z845 65),(R u46 Z2469 46),Z4464,Z6934⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7416 u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u84 Z1435 84) 92),Z3071,(R Z5196 u86 86)⟩,⟨(R u7 Z344 7),(R u102 Z1951 102),Z3572,(R (R Z5756 u42 42) u106 106)⟩,⟨Z609,Z2252,Z3976,Z6818⟩,⟨(R u84 Z950 84),(R u52 Z2620 52),(R (R (R Z4578 u42 42) u106 106) u120 120),Z7054⟩⟩,⟨⟨⟨Z141,(R (R Z7598 u31 31) u99 99),Z141,Z141⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3339,(R (R (R (R Z5274 u42 42) u86 86) u106 106) u120 120)⟩,⟨(R u65 Z431 65),(R u7 Z1995 7),Z3633,(R (R (R (R Z5783 u42 42) u106 106) u117 117) u120 120)⟩,⟨(R (R Z704 u94 94) u110 110),Z2293,Z4086,Z6860⟩,⟨(R (R Z1070 u86 86) u93 93),(R u52 Z2678 52),(R Z4650 u114 114),Z7114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7222,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1169 71),(R (R Z2877 u117 117) u127 127),(R (R Z4728 u120 120) u127 127)⟩,⟨⟨(R Z270 u38 38),(R Z7799 u99 99),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1791,Z3424,(R Z5409 u120 120)⟩,⟨(R (R Z544 u79 79) u91 91),Z2083,Z3803,Z6743⟩,⟨(R Z805 u79 79),Z2423,Z4307,Z6896⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7277 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,Z3018,(R (R Z4839 u42 42) u106 106)⟩,⟨(R u71 Z329 71),Z1836,Z3531,(R (R Z5608 u42 42) u106 106)⟩,⟨(R u92 Z578 92),(R Z2236 u99 99),Z3864,Z6794⟩,⟨Z873,Z2489,Z4506,(R Z6964 u99 99)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7463,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R Z1443 u91 91) 92),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R (R Z5225 u42 42) u86 86) u93 93) u106 106)⟩,⟨(R u71 Z367 71),(R u118 (R u102 Z1962 102) 118),Z3589,(R (R (R Z5764 u42 42) u106 106) u117 117)⟩,⟨(R (R Z651 u79 79) u93 93),Z2273,(R (R Z4012 u42 42) u106 106),Z6831⟩,⟨(R u84 Z999 84),Z2657,(R (R Z4583 u42 42) u106 106),Z7067⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z7613 u99 99),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R Z1656 u94 94) u128 128),Z3353,(R Z5335 u93 93)⟩,⟨(R Z462 u42 42),(R u71 Z2012 71),Z3647,(R (R (R (R Z5787 u42 42) u106 106) u120 120) u127 127)⟩,⟨(R u7 Z716 7),(R u46 Z2300 46),Z4104,(R Z6866 u99 99)⟩,⟨Z1082,(R u52 (R Z2689 u20 20) 52),(R (R Z4682 u114 114) u120 120),(R Z7144 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7234,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1175 71),(R u52 Z2897 52),(R (R (R Z4774 u42 42) u86 86) u106 106)⟩,⟨⟨(R u7 Z305 7),(R Z7822 u99 99),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1822,Z3437,(R (R (R Z5543 u42 42) u93 93) u106 106)⟩,⟨Z548,(R u121 Z2125 121),Z3829,(R Z6755 u31 31)⟩,⟨Z811,(R (R Z2451 u79 79) u127 127),(R (R (R Z4383 u42 42) u93 93) u106 106),Z6901⟩⟩,⟨⟨⟨Z35,Z7295,Z35,Z35⟩,(R (R Z1339 u94 94) u122 122),(R u57 (R u27 Z3022 27) 57),(R (R (R Z4864 u42 42) u106 106) u117 117)⟩,⟨(R u7 Z335 7),Z1857,Z3547,(R (R (R Z5614 u42 42) u106 106) u120 120)⟩,⟨(R u92 Z582 92),(R Z2240 u99 99),Z3880,(R Z6809 u31 31)⟩,⟨(R Z887 u20 20),(R (R Z2506 u110 110) u128 128),(R (R Z4555 u42 42) u106 106),Z6987⟩⟩,⟨⟨⟨Z88,(R Z7503 u31 31),Z88,Z88⟩,(R (R (R Z1600 u79 79) u91 91) u93 93),Z3319,(R (R Z5246 u86 86) u127 127)⟩,⟨Z386,(R (R u102 Z1972 102) u110 110),Z3596,(R (R (R Z5771 u42 42) u106 106) u120 120)⟩,⟨Z657,Z2277,(R Z4036 u117 117),(R Z6850 u31 31)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z2663 u99 99) u116 116),Z4602,(R Z7075 u99 99)⟩⟩,⟨⟨⟨Z189,Z7624,Z189,Z189⟩,(R u65 Z1692 65),Z3373,(R Z5351 u127 127)⟩,⟨(R Z488 u106 106),(R u71 Z2023 71),Z3691,Z6719⟩,⟨Z764,(R (R Z2344 u110 110) u125 125),(R (R (R Z4216 u42 42) u86 86) u106 106),Z6880⟩,⟨Z1129,(R (R Z2743 u54 54) u61 61),(R (R Z4690 u114 114) u127 127),(R Z7155 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7195 u99 99),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1145 7),Z2842,Z4704⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7714 u99 99),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1762 u106 106) u114 114),Z3386,(R (R (R Z5378 u42 42) u106 106) u117 117)⟩,⟨(R u27 Z499 27),Z2055,Z3747,Z6726⟩,⟨Z779,(R u62 (R u46 Z2364 46) 62),(R (R Z4274 u42 42) u106 106),Z6888⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z7264 u31 31),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1205 u20 20),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4793 u114 114)⟩,⟨(R u71 Z318 71),Z1827,Z3498,(R (R (R Z5549 u42 42) u93 93) u106 106)⟩,⟨Z557,Z2194,Z3841,(R Z6772 u99 99)⟩,⟨(R u1 Z827 1),(R u46 Z2458 46),(R (R Z4430 u42 42) u106 106),Z6917⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7398,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u27 Z1366 27) u28 28) u31 31),(R u121 Z3046 121),(R (R (R Z5015 u42 42) u106 106) u114 114)⟩,⟨(R u7 Z341 7),(R (R Z1869 u99 99) u116 116),Z3566,(R (R (R Z5669 u42 42) u106 106) u120 120)⟩,⟨(R u92 Z592 92),Z2249,Z3885,Z6814⟩,⟨(R u27 Z935 27),(R u52 Z2576 52),(R (R (R Z4568 u42 42) u106 106) u114 114),(R Z7046 u99 99)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7549 u99 99),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1606,Z3333,(R (R (R Z5270 u42 42) u86 86) u106 106)⟩,⟨(R u1 Z402 1),(R u7 Z1990 7),Z3617,(R (R (R (R Z5778 u42 42) u106 106) u114 114) u127 127)⟩,⟨(R Z700 u110 110),(R Z2290 u106 106),Z4060,Z6857⟩,⟨Z1032,(R u52 Z2672 52),Z4632,Z7104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z7208 u99 99),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1163 71),(R (R Z2874 u117 117) u120 120),(R Z4722 u120 120)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7778 u31 31) u99 99),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1788,Z3413,(R Z5384 u114 114)⟩,⟨Z523,(R u102 Z2071 102),Z3763,Z6736⟩,⟨Z798,Z2409,(R Z4302 u120 120),Z6893⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z7273 u99 99),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2961 121),(R (R (R Z4816 u42 42) u93 93) u106 106)⟩,⟨(R u71 Z325 71),(R u52 Z1832 52),Z3505,Z5590⟩,⟨(R Z571 u28 28),Z2212,Z3860,(R Z6786 u99 99)⟩,⟨(R u65 Z847 65),Z2472,(R (R Z4474 u42 42) u106 106),(R Z6937 u31 31)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7418,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 (R u84 Z1437 84) 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5198 u42 42) u86 86) u106 106)⟩,⟨(R u71 Z362 71),(R u118 (R u102 Z1953 102) 118),Z3574,(R (R (R Z5757 u42 42) u106 106) u117 117)⟩,⟨Z632,Z2259,Z4002,(R Z6820 u31 31)⟩,⟨(R Z969 u91 91),(R u52 Z2623 52),(R (R (R Z4579 u42 42) u106 106) u120 120),Z7056⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7602 u31 31),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 Z1637 92),Z3341,(R (R (R Z5275 u42 42) u86 86) u106 106)⟩,⟨Z436,(R u7 Z1996 7),Z3642,(R (R (R Z5784 u42 42) u106 106) u117 117)⟩,⟨(R u7 Z707 7),(R Z2294 u106 106),Z4088,(R Z6863 u99 99)⟩,⟨(R (R Z1072 u86 86) u117 117),(R u52 Z2680 52),Z4656,(R Z7119 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7223,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),(R u52 Z2884 52),(R Z4730 u127 127)⟩,⟨⟨(R Z294 u86 86),(R Z7800 u99 99),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1818,Z3425,(R Z5411 u127 127)⟩,⟨(R (R Z545 u79 79) u91 91),(R u57 Z2097 57),Z3806,Z6744⟩,⟨(R Z807 u79 79),Z2428,Z4308,Z6897⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7279,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z3019 57),Z4840⟩,⟨(R u71 Z332 71),(R u52 Z1837 52),Z3534,(R (R (R Z5611 u42 42) u106 106) u114 114)⟩,⟨Z579,(R Z2237 u99 99),Z3866,Z6795⟩,⟨Z882,Z2498,(R Z4510 u127 127),Z6968⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7465,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z5235 u86 86)⟩,⟨(R u71 Z368 71),(R u102 Z1963 102),Z3591,(R (R (R Z5765 u42 42) u106 106) u120 120)⟩,⟨Z652,Z2274,Z4014,(R Z6832 u99 99)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z2660 u99 99) u116 116),(R (R Z4584 u42 42) u106 106),Z7069⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z7614 u99 99),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u1 Z1663 1),Z3355,(R (R Z5339 u93 93) u127 127)⟩,⟨Z472,(R u71 Z2013 71),Z3649,(R (R (R Z5788 u42 42) u106 106) u127 127)⟩,⟨(R u7 Z720 7),Z2310,(R Z4108 u117 117),Z6870⟩,⟨Z1088,Z2735,(R (R Z4684 u114 114) u120 120),(R Z7145 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7257 u31 31),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R (R Z2902 u54 54) u64 64),(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R u7 Z306 7),(R Z7823 u99 99),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1823,Z3471,(R (R (R Z5544 u42 42) u93 93) u106 106)⟩,⟨Z550,(R u121 Z2128 121),Z3830,Z6756⟩,⟨(R u1 Z814 1),(R (R Z2452 u79 79) u127 127),(R (R (R Z4384 u42 42) u93 93) u106 106),Z6903⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7296,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),(R u57 Z3029 57),(R (R (R Z4865 u42 42) u106 106) u120 120)⟩,⟨(R u7 Z336 7),Z1859,Z3550,(R (R Z5615 u42 42) u106 106)⟩,⟨(R u92 Z588 92),(R Z2241 u99 99),Z3881,Z6810⟩,⟨(R Z888 u20 20),(R u57 Z2509 57),(R (R Z4558 u42 42) u106 106),(R Z7018 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7513 u31 31),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),Z3321,(R Z5253 u86 86)⟩,⟨Z387,Z1977,Z3613,(R (R (R Z5774 u42 42) u106 106) u114 114)⟩,⟨Z663,Z2285,(R Z4038 u120 120),(R Z6851 u31 31)⟩,⟨(R u84 Z1008 84),(R (R Z2664 u99 99) u116 116),Z4604,Z7081⟩⟩,⟨⟨⟨Z194,(R Z7634 u31 31),Z194,Z194⟩,(R u65 Z1694 65),Z3375,(R Z5362 u127 127)⟩,⟨(R Z489 u106 106),Z2035,Z3696,Z6720⟩,⟨Z770,(R (R Z2346 u110 110) u125 125),(R (R Z4244 u86 86) u120 120),Z6884⟩,⟨(R u7 Z1132 7),Z2825,(R (R Z4692 u114 114) u127 127),Z7159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7202,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1148 7),Z2843,(R Z4708 u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7769 u31 31) u99 99),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1770,Z3388,(R (R (R Z5379 u42 42) u106 106) u120 120)⟩,⟨(R u27 Z503 27),(R u102 Z2058 102),Z3754,Z6727⟩,⟨Z780,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z4276 u42 42) u106 106),Z6889⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z7265 u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1207 u20 20),(R u121 Z2955 121),Z4794⟩,⟨(R u71 Z319 71),(R u52 Z1828 52),Z3500,(R Z5552 u93 93)⟩,⟨Z561,Z2196,Z3854,Z6775⟩,⟨(R u65 Z840 65),Z2459,Z4452,Z6920⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7412,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u84 Z1431 84) 92),(R u121 Z3047 121),(R (R (R Z5018 u42 42) u106 106) u120 120)⟩,⟨(R u7 Z342 7),Z1871,Z3568,(R (R Z5670 u42 42) u106 106)⟩,⟨Z594,Z2250,Z3886,Z6815⟩,⟨(R Z940 u20 20),Z2613,(R (R Z4570 u42 42) u106 106),Z7047⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7571 u99 99),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3335,(R (R (R (R Z5271 u42 42) u86 86) u106 106) u114 114)⟩,⟨(R u65 Z424 65),(R u7 Z1992 7),Z3619,(R (R (R Z5780 u42 42) u106 106) u120 120)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2291 u106 106),(R (R Z4082 u42 42) u106 106),Z6858⟩,⟨Z1044,(R u52 Z2674 52),(R Z4636 u117 117),Z7107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7218 u31 31),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1165 71),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4724 u120 120)⟩,⟨⟨Z247,(R (R Z7781 u31 31) u99 99),Z247,Z247⟩,Z1789,Z3417,(R Z5387 u120 120)⟩,⟨(R (R Z540 u79 79) u91 91),Z2074,Z3799,Z6740⟩,⟨Z800,Z2413,(R Z4303 u120 120),(R Z6894 u99 99)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z7274 u99 99),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1242 57),(R u121 Z2962 121),(R Z4832 u114 114)⟩,⟨(R u71 Z326 71),(R u52 Z1834 52),Z3506,(R Z5594 u117 117)⟩,⟨(R u92 Z575 92),Z2213,Z3861,Z6787⟩,⟨(R u65 Z849 65),Z2485,Z4478,(R Z6939 u99 99)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7420,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 (R u84 Z1438 84) 92),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5205 u86 86) u120 120)⟩,⟨(R u71 Z365 71),(R u102 Z1954 102),Z3575,(R (R (R Z5758 u42 42) u106 106) u120 120)⟩,⟨(R (R Z646 u79 79) u93 93),Z2260,(R (R Z4010 u42 42) u106 106),(R Z6822 u99 99)⟩,⟨(R u84 Z997 84),Z2632,(R (R (R Z4580 u42 42) u106 106) u120 120),Z7057⟩⟩,⟨⟨⟨Z163,(R Z7604 u31 31),Z163,Z163⟩,(R u92 Z1638 92),Z3351,(R (R (R (R Z5276 u42 42) u86 86) u106 106) u127 127)⟩,⟨Z440,(R u7 Z1997 7),Z3644,(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127)⟩,⟨(R u7 Z710 7),Z2295,Z4096,(R Z6864 u99 99)⟩,⟨Z1077,(R u52 Z2683 52),Z4666,(R Z7140 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7224,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1172 71),(R u52 Z2885 52),(R Z4732 u127 127)⟩,⟨⟨(R u7 Z303 7),Z7809,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1819,Z3427,(R (R Z5416 u120 120) u127 127)⟩,⟨Z546,(R u121 Z2121 121),Z3809,Z6745⟩,⟨(R Z808 u79 79),Z2432,(R Z4311 u127 127),Z6898⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7289,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z3020 57),Z4844⟩,⟨(R (R u71 Z333 71) u79 79),(R u52 Z1838 52),Z3545,(R (R Z5612 u42 42) u106 106)⟩,⟨(R u92 Z580 92),Z2238,Z3868,(R Z6797 u31 31)⟩,⟨Z884,(R (R Z2501 u110 110) u128 128),(R (R Z4553 u42 42) u106 106),(R Z6973 u31 31)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7469 u99 99),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z5243 u86 86) u117 117)⟩,⟨(R u71 Z369 71),(R u118 (R u102 Z1966 102) 118),Z3593,(R (R (R Z5768 u42 42) u106 106) u114 114)⟩,⟨Z653,Z2275,Z4022,Z6833⟩,⟨(R u84 Z1002 84),(R Z2661 u116 116),(R (R (R Z4586 u42 42) u106 106) u127 127),Z7070⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z7615 u99 99),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u1 Z1672 1),Z3359,Z5340⟩,⟨Z483,(R u71 Z2018 71),Z3651,Z6713⟩,⟨(R u7 Z723 7),Z2336,(R Z4191 u86 86),Z6874⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z2740 u54 54) u61 61),(R Z4686 u114 114),(R Z7153 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7258 u31 31) u99 99),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1197,(R u57 Z2939 57),(R Z4779 u86 86)⟩,⟨⟨(R u7 Z315 7),(R Z7824 u99 99),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u52 Z1824 52),Z3472,(R (R (R (R Z5545 u42 42) u93 93) u106 106) u114 114)⟩,⟨Z551,Z2189,Z3833,(R Z6757 u99 99)⟩,⟨(R u1 Z817 1),(R (R Z2453 u79 79) u127 127),(R Z4386 u93 93),Z6905⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7300 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),(R u57 Z3030 57),(R (R (R Z4867 u42 42) u106 106) u127 127)⟩,⟨(R u7 Z337 7),Z1862,Z3551,(R (R (R Z5616 u42 42) u106 106) u127 127)⟩,⟨(R u92 Z589 92),Z2242,Z3882,(R Z6811 u99 99)⟩,⟨(R (R Z915 u86 86) u114 114),(R u57 Z2512 57),(R (R Z4560 u42 42) u106 106),Z7040⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7539 u99 99),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1603 u79 79) u93 93) u127 127),Z3322,(R (R Z5254 u86 86) u117 117)⟩,⟨(R u1 Z389 1),(R u7 Z1981 7),Z3614,(R (R (R (R Z5775 u42 42) u106 106) u114 114) u117 117)⟩,⟨(R u46 Z665 46),Z2286,Z4042,(R Z6853 u31 31)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R u52 Z2667 52),(R Z4610 u120 120),Z7083⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7653 u31 31) u99 99),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1735 u38 38),Z3382,(R (R Z5373 u42 42) u106 106)⟩,⟨(R Z490 u106 106),Z2048,Z3716,(R Z6722 u31 31)⟩,⟨Z774,(R Z2347 u125 125),(R Z4248 u86 86),Z6885⟩,⟨(R u7 Z1135 7),Z2827,(R Z4696 u117 117),Z7169⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7203,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1158 71),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4716 u117 117)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7771 u31 31),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1773,Z3390,(R (R Z5380 u42 42) u106 106)⟩,⟨(R u27 Z512 27),Z2061,Z3756,Z6731⟩,⟨Z783,Z2401,(R Z4291 u114 114),Z6890⟩⟩,⟨⟨⟨(R u65 Z26 65),Z7267,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1213 84),(R u121 Z2956 121),(R Z4796 u120 120)⟩,⟨(R u71 Z321 71),(R u52 Z1830 52),Z3501,(R (R (R Z5574 u93 93) u114 114) u120 120)⟩,⟨Z564,Z2198,Z3858,Z6780⟩,⟨(R u65 Z843 65),Z2463,(R Z4456 u117 117),(R Z6925 u99 99)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7415,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 (R u84 Z1434 84) 92),(R u121 Z3058 121),(R Z5195 u86 86)⟩,⟨(R u7 Z343 7),(R Z1893 u38 38),Z3570,(R (R (R Z5755 u42 42) u106 106) u114 114)⟩,⟨Z599,Z2251,Z3974,Z6817⟩,⟨(R u84 Z947 84),(R u52 Z2619 52),(R (R (R Z4577 u42 42) u106 106) u120 120),Z7052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7577,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3337,(R (R (R (R Z5273 u42 42) u86 86) u106 106) u117 117)⟩,⟨(R u65 Z430 65),(R u7 Z1993 7),Z3620,(R (R (R Z5782 u42 42) u106 106) u127 127)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z2292 u106 106),(R (R Z4084 u42 42) u106 106),Z6859⟩,⟨Z1046,(R u52 Z2677 52),(R Z4640 u120 120),(R Z7109 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7220 u99 99),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1167 71),(R (R Z2876 u120 120) u127 127),(R (R Z4726 u120 120) u127 127)⟩,⟨⟨(R Z269 u38 38),(R Z7798 u99 99),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1790,Z3422,(R Z5389 u127 127)⟩,⟨(R Z541 u79 79),(R Z2081 u120 120),Z3800,(R Z6741 u99 99)⟩,⟨Z803,Z2415,(R Z4304 u120 120),Z6895⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z7275 u99 99),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4833⟩,⟨(R u71 Z328 71),(R u52 Z1835 52),Z3519,(R Z5597 u127 127)⟩,⟨Z577,Z2222,Z3863,Z6789⟩,⟨Z864,Z2487,Z4486,(R Z6950 u31 31)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7461 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 (R u84 Z1440 84) 92),(R (R Z3232 u61 61) u64 64),(R (R Z5207 u86 86) u127 127)⟩,⟨(R u71 Z366 71),(R u118 (R u102 Z1956 102) 118),Z3579,(R (R (R Z5760 u42 42) u106 106) u127 127)⟩,⟨(R Z650 u93 93),Z2261,(R (R Z4011 u42 42) u106 106),Z6823⟩,⟨(R u92 (R u84 Z998 84) 92),Z2652,(R (R Z4582 u42 42) u106 106),(R Z7059 u31 31)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7612 u99 99),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1649 92),Z3352,(R (R (R Z5330 u42 42) u93 93) u106 106)⟩,⟨Z452,(R u71 Z2007 71),Z3645,(R (R (R Z5786 u42 42) u106 106) u120 120)⟩,⟨(R u7 Z714 7),(R u46 Z2296 46),(R Z4100 u114 114),(R Z6865 u99 99)⟩,⟨Z1079,(R u52 (R Z2688 u20 20) 52),(R Z4674 u114 114),(R Z7142 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7227,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1174 71),Z2888,(R Z4771 u86 86)⟩,⟨⟨(R u7 Z304 7),(R Z7819 u99 99),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u52 Z1821 52),Z3430,(R (R (R Z5511 u42 42) u93 93) u106 106)⟩,⟨Z547,(R u121 Z2123 121),Z3823,Z6751⟩,⟨(R Z809 u79 79),(R Z2449 u79 79),(R (R (R Z4382 u42 42) u93 93) u106 106),Z6900⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7293,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u92 Z1328 92),(R u57 Z3021 57),(R (R (R Z4862 u42 42) u106 106) u114 114)⟩,⟨Z334,Z1855,Z3546,(R (R (R Z5613 u42 42) u106 106) u117 117)⟩,⟨Z581,(R Z2239 u99 99),Z3875,(R Z6799 u99 99)⟩,⟨(R Z885 u20 20),(R (R Z2504 u110 110) u128 128),(R (R Z4554 u42 42) u106 106),(R Z6983 u31 31)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7471 u99 99),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1472 u30 30) u61 61),Z3318,(R (R Z5244 u86 86) u120 120)⟩,⟨(R u71 Z370 71),(R u118 (R u102 Z1969 102) 118),Z3594,(R (R (R Z5770 u42 42) u106 106) u117 117)⟩,⟨Z654,Z2276,(R Z4026 u114 114),(R (R Z6849 u31 31) u99 99)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z2662 u99 99) u116 116),Z4594,(R Z7073 u31 31)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z7622,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u1 Z1677 1),Z3372,Z5347⟩,⟨Z487,(R u71 Z2019 71),Z3663,Z6717⟩,⟨Z758,(R (R Z2342 u110 110) u125 125),(R Z4205 u86 86),Z6878⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z2741 u54 54) u61 61),(R Z4688 u114 114),(R Z7154 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7260 u31 31),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,(R u57 Z2941 57),(R (R Z4781 u86 86) u120 120)⟩,⟨⟨(R u7 Z316 7),(R Z7827 u99 99),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1825,Z3489,(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117)⟩,⟨Z553,Z2190,Z3835,Z6759⟩,⟨(R u1 Z823 1),Z2454,(R Z4414 u93 93),Z6906⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7325 u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R u27 Z1364 27) u28 28) u31 31),(R u57 (R u27 Z3031 27) 57),(R (R Z4890 u114 114) u117 117)⟩,⟨(R u7 Z339 7),(R (R Z1865 u99 99) u116 116),Z3563,(R (R Z5640 u114 114) u120 120)⟩,⟨Z590,Z2247,Z3883,Z6812⟩,⟨Z917,(R u121 Z2547 121),(R (R Z4562 u42 42) u106 106),Z7041⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7541,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1604 u79 79) u91 91) u127 127),Z3323,(R (R Z5257 u86 86) u127 127)⟩,⟨(R u1 Z396 1),(R u7 Z1984 7),Z3615,(R (R (R (R Z5776 u42 42) u106 106) u114 114) u120 120)⟩,⟨Z680,Z2287,Z4044,(R Z6855 u31 31)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R u52 Z2668 52),Z4614,Z7084⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7654 u31 31),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u102 Z1739 102),Z3384,(R (R (R Z5376 u42 42) u106 106) u114 114)⟩,⟨(R Z492 u106 106),(R Z2052 u38 38),Z3719,Z6723⟩,⟨Z775,(R u62 (R u46 Z2351 46) 62),Z4263,Z6886⟩,⟨(R u7 Z1139 7),Z2830,(R Z4698 u120 120),Z7189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13950 ok13950)
