import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s10097 : Store4 := (node (node (node (node (node (lf 155659) (lf 7315497005) (lf 131956428636256) (lf 155659)) (node (lf 10805780617) (lf 3424597) (lf 8191020978444014092300) (lf 10805780617)) (node (lf 11216124835161333661712) (lf 123151745466379) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1827025) (lf 864785690750566444) (lf 1827025) (lf 1827025))) (node (node (lf 188423) (lf 132507191877809) (lf 87968782811168) (lf 188423)) (node (lf 53328528777241) (lf 3408241) (lf 7453367393773962166294) (lf 53328528777241)) (node (lf 4094124077) (lf 7822284261949826400280) (lf 4094124077) (lf 4094124077)) (node (lf 6107603027) (lf 131953475846196) (lf 6107603027) (lf 6107603027))) (node (node (lf 5436088337) (lf 3482023) (lf 720650714149552136) (lf 5436088337)) (node (lf 12148056227) (lf 3506559) (lf 999890383721447462) (lf 12148056227)) (node (lf 13356277955) (lf 7822230220953321111580) (lf 13356277955) (lf 13356277955)) (node (lf 1558297154224275530) (lf 704570) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 84023517438318590189256710) (lf 3178801) (lf 7674755336560062316552) (lf 84023517438318590189256710)) (node (lf 11544125602) (lf 98961818288139) (lf 999907975907491910) (lf 11544125602)) (node (lf 7047012361) (lf 8855446047466539712540) (lf 7047012361) (lf 7047012361)) (node (lf 1933508) (lf 131955086458956) (lf 1933508) (lf 1933508)))) (node (node (node (lf 1335429) (lf 1941709) (lf 105558888153146) (lf 1335429)) (node (lf 10478020867438799912972) (lf 3424599) (lf 7453160222693544607756) (lf 10478020867438799912972)) (node (lf 16174817457) (lf 774702704831594520) (lf 16174817457) (lf 16174817457)) (node (lf 1827015) (lf 94565114232876) (lf 1827015) (lf 1827015))) (node (node (lf 10201669764) (lf 958547) (lf 7453115184498247565320) (lf 10201669764)) (node (lf 106113677893785) (lf 3449251) (lf 891795196571336726) (lf 106113677893785)) (node (lf 4362575901) (lf 83568924213272) (lf 4362575901) (lf 4362575901)) (node (lf 1531287650685190164) (lf 864790090541957172) (lf 1531287650685190164) (lf 1531287650685190164))) (node (node (lf 10403094675) (lf 3293455) (lf 936823494652968968) (lf 10403094675)) (node (lf 12148121765) (lf 954846689523597323) (lf 936857579513495614) (lf 12148121765)) (node (lf 14295867589) (lf 105563585773596) (lf 14295867589) (lf 14295867589)) (node (lf 15101304989) (lf 112163071557696) (lf 15101304989) (lf 15101304989))) (node (node (lf 1237138) (lf 3350935) (lf 5534689831825006821388) (lf 1237138)) (node (lf 26941055131661) (lf 835595) (lf 1071978764487688286) (lf 26941055131661)) (node (lf 7047094281) (lf 7822230229749414133804) (lf 7047094281) (lf 7047094281)) (node (lf 61029942616135) (lf 14227914836) (lf 61029942616135) (lf 61029942616135)))) (node (node (node (lf 1597603) (lf 62129856929895) (lf 1008911876090413120) (lf 1597603)) (node (lf 2214846491) (lf 3375457) (lf 7305676346494193844244) (lf 2214846491)) (node (lf 1482916) (lf 112160387203096) (lf 1482916) (lf 1482916)) (node (lf 6510223437) (lf 105565196386356) (lf 6510223437) (lf 6510223437))) (node (node (lf 614411) (lf 1941725) (lf 7231790284410349322248) (lf 614411)) (node (lf 1008911880453062808) (lf 3416479) (lf 8191147090228696973344) (lf 1008911880453062808)) (node (lf 4362592315) (lf 1080947480969560088) (lf 4362592315) (lf 4362592315)) (node (lf 52232641372183) (lf 8855355988668131672116) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 46732801155093) (lf 3440925) (lf 7305793433487435923464) (lf 46732801155093)) (node (lf 1368226) (lf 810733698323546123) (lf 114356189265982) (lf 1368226)) (node (lf 6912925767) (lf 123155772080156) (lf 6912925767) (lf 6912925767)) (node (lf 6510338139) (lf 123158187999296) (lf 6510338139) (lf 6510338139))) (node (node (lf 2214797335) (lf 3408201) (lf 6124985642184786214924) (lf 2214797335)) (node (lf 3288719403) (lf 7114014731) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 11543199788) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161895) (lf 15033172054) (lf 7584161895) (lf 7584161895)))) (node (node (node (lf 11074084997) (lf 1966319) (lf 123152148201558) (lf 11074084997)) (node (lf 4228112411) (lf 3514795) (lf 1071938082557460500) (lf 4228112411)) (node (lf 34638576050203) (lf 123155503644696) (lf 34638576050203) (lf 34638576050203)) (node (lf 16175079633) (lf 12080332852) (lf 16175079633) (lf 16175079633))) (node (node (lf 9961448981879765155846) (lf 25636356158) (lf 6124994647185017716744) (lf 9961448981879765155846)) (node (lf 11208532131) (lf 3539325) (lf 891803990382592038) (lf 11208532131)) (node (lf 4362477601) (lf 774704903586414620) (lf 4362477601) (lf 4362477601)) (node (lf 1745049) (lf 1008905279020646452) (lf 1745049) (lf 1745049))) (node (node (lf 7822230220957885309074) (lf 3260711) (lf 7674737322161552801800) (lf 7822230220957885309074)) (node (lf 11812520100) (lf 94563771711499) (lf 891820485338775620) (lf 11812520100)) (node (lf 7047012421) (lf 8265060165114212745244) (lf 7047012421) (lf 7047012421)) (node (lf 193520556818512) (lf 13690945612) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 2214797321) (lf 3457357) (lf 7231790286609372577804) (lf 2214797321)) (node (lf 7449468971) (lf 116554004594699) (lf 7449468971) (lf 7449468971)) (node (lf 12249124496039062568972) (lf 11543429164) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742797) (lf 15033172058) (lf 7315742797) (lf 7315742797))))) (node (node (node (node (lf 548875) (lf 1974509) (lf 868454) (lf 548875)) (node (lf 85232590957989897410068490) (lf 3490133) (lf 666609717644263436) (lf 85232590957989897410068490)) (node (lf 12953460909) (lf 7114244107) (lf 12953460909) (lf 12953460909)) (node (lf 1958097) (lf 7822284272944942678060) (lf 1958097) (lf 1958097))) (node (node (lf 319495) (lf 132507124990160) (lf 130849736343656) (lf 319495)) (node (lf 53330676293661) (lf 3457393) (lf 7674728322658879438870) (lf 53330676293661)) (node (lf 4094124061) (lf 864774697110732824) (lf 4094124061) (lf 4094124061)) (node (lf 6107619411) (lf 864790088797077556) (lf 6107619411) (lf 6107619411))) (node (node (lf 5436219409) (lf 3162383) (lf 7305658325498614562824) (lf 5436219409)) (node (lf 1417381) (lf 702645106632753163) (lf 8781650069469870669862) (lf 1417381)) (node (lf 1613893) (lf 810733700605444124) (lf 1613893) (lf 1613893)) (node (lf 1558297154224275482) (lf 15033172026) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 10256777031044682629126) (lf 3309873) (lf 8191291192222633558024) (lf 10256777031044682629126)) (node (lf 1409195) (lf 98962086723595) (lf 8781650087062056714310) (lf 1409195)) (node (lf 7047094341) (lf 98967589650476) (lf 7047094341) (lf 7047094341)) (node (lf 1933476) (lf 14227783764) (lf 1933476) (lf 1933476)))) (node (node (node (lf 1597573) (lf 1941677) (lf 954868679890862144) (lf 1597573)) (node (lf 88521223348365) (lf 3490135) (lf 7674521151578461880332) (lf 88521223348365)) (node (lf 131954281685164) (lf 98966247473176) (lf 131954281685164) (lf 131954281685164)) (node (lf 1958087) (lf 1008900881376870444) (lf 1958087) (lf 1958087))) (node (node (lf 106507) (lf 958549) (lf 7674476113383164837896) (lf 106507)) (node (lf 123708011454621) (lf 3187075) (lf 7674755344256643710998) (lf 123708011454621)) (node (lf 4094074925) (lf 1008889885857857560) (lf 4094074925) (lf 4094074925)) (node (lf 14832804037) (lf 7822338320538517733428) (lf 14832804037) (lf 14832804037))) (node (node (lf 10403111059) (lf 3227927) (lf 999873890375680008) (lf 10403111059)) (node (lf 12148056197) (lf 83568655269899) (lf 999907975236206654) (lf 12148056197)) (node (lf 14295801989) (lf 116558702215196) (lf 14295801989) (lf 14295801989)) (node (lf 14832803997) (lf 116561118134336) (lf 14832803997) (lf 14832803997))) (node (node (lf 1253401) (lf 3547567) (lf 5682263784414951669772) (lf 1253401)) (node (lf 90673421238057828838834188) (lf 116553870163979) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1477237857751449668) (lf 810742496698466348) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 61029942616103) (lf 14227947604) (lf 61029942616103) (lf 61029942616103)))) (node (node (node (lf 106663500726404) (lf 7584211051) (lf 105560230510656) (lf 106663500726404)) (node (lf 2214846487) (lf 3408225) (lf 7305703368091958116372) (lf 2214846487)) (node (lf 1482900) (lf 116558433779736) (lf 1482900) (lf 1482900)) (node (lf 7583965261) (lf 112162266251316) (lf 7583965261) (lf 7583965261))) (node (node (lf 42334217805837) (lf 1933532) (lf 7674512142180183867400) (lf 42334217805837)) (node (lf 123158188531864) (lf 3441021) (lf 999887084515213344) (lf 123158188531864)) (node (lf 4362592317) (lf 774704901707366428) (lf 4362592317) (lf 4362592317)) (node (lf 1540282755446358086) (lf 954862082821095476) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 46732801187861) (lf 3522845) (lf 7453367386077380771848) (lf 46732801187861)) (node (lf 11208532105) (lf 918820090991050763) (lf 122052770775102) (lf 11208532105)) (node (lf 12027736550504384708614) (lf 10469818396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510338135) (lf 12885737536) (lf 6510338135) (lf 6510338135))) (node (node (lf 1677910025) (lf 3375437) (lf 6272559594774731063308) (lf 1677910025)) (node (lf 3288719399) (lf 112155958018059) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 105564659515436) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 835670) (lf 13355938164705535279146) (lf 13355938164705535279146)))) (node (node (node (lf 13221568645) (lf 62129856913457) (lf 123152148201562) (lf 13221568645)) (node (lf 6375596059) (lf 3359083) (lf 6125039690877872898070) (lf 6375596059)) (node (lf 11584825526706189451290) (lf 10201382936) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 132506252353741) (lf 123157382692916) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 3288473609) (lf 3187075) (lf 7674521149379438624776) (lf 3288473609)) (node (lf 11476983971) (lf 3359103) (lf 91266444935206) (lf 11476983971)) (node (lf 1581216) (lf 774704903854850076) (lf 1581216) (lf 1581216)) (node (lf 1843353) (lf 1080962874132316212) (lf 1843353) (lf 1843353))) (node (node (lf 7822230218758660702340) (lf 3309863) (lf 8191246156226359771144) (lf 7822230218758660702340)) (node (lf 11141415048) (lf 1080958476085461003) (lf 936856481612562500) (lf 11141415048)) (node (lf 4765294601) (lf 8855355975473992138780) (lf 4765294601) (lf 4765294601)) (node (lf 193520556818464) (lf 123158993305676) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 10268893321) (lf 3490125) (lf 7305577262904345001996) (lf 10268893321)) (node (lf 7449468967) (lf 116554273030155) (lf 7449468967) (lf 7449468967)) (node (lf 12249124497688531337228) (lf 11543461932) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315742765) (lf 868442) (lf 7315742765) (lf 7315742765))))) (node (node (node (node (lf 548883) (lf 16175177933) (lf 16107044966) (lf 548883)) (node (lf 1269906) (lf 3539285) (lf 8781316788803793485836) (lf 1269906)) (node (lf 16174686381) (lf 123151745499147) (lf 16174686381) (lf 16174686381)) (node (lf 1663175) (lf 954857684774584364) (lf 1663175) (lf 1663175))) (node (node (lf 581639) (lf 132507124990128) (lf 5460866824533992112136) (lf 581639)) (node (lf 53330676293657) (lf 3482023) (lf 882787997316579350) (lf 53330676293657)) (node (lf 4362575925) (lf 918817892907712536) (lf 4362575925) (lf 4362575925)) (node (lf 1531287650685304900) (lf 7822284277342989189172) (lf 1531287650685304900) (lf 1531287650685304900))) (node (node (lf 1204243) (lf 3244303) (lf 8781397851398063046664) (lf 1204243)) (node (lf 1482917) (lf 774702701744422923) (lf 999895880608235568) (lf 1482917)) (node (lf 5704884293) (lf 810733700873879580) (lf 5704884293) (lf 5704884293)) (node (lf 1558295504352788506) (lf 835642) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 10201784466) (lf 3506491) (lf 936823496263729160) (lf 10201784466)) (node (lf 1400994) (lf 98963160465419) (lf 999913473465630800) (lf 1400994)) (node (lf 5436383241) (lf 810742494819418156) (lf 5436383241) (lf 5436383241)) (node (lf 1605796) (lf 14227816532) (lf 1605796) (lf 1605796)))) (node (node (node (lf 1335443) (lf 15906480301) (lf 954868680964603968) (lf 1335443)) (node (lf 990879889489084556) (lf 3440987) (lf 5903633724897170210836) (lf 990879889489084556)) (node (lf 3959857203) (lf 10201022488) (lf 3959857203) (lf 3959857203)) (node (lf 1958111) (lf 94565114363948) (lf 1958111) (lf 1958111))) (node (node (lf 221195) (lf 958517) (lf 5534689829625983565832) (lf 221195)) (node (lf 123708011454617) (lf 3375485) (lf 936831192845123606) (lf 123708011454617)) (node (lf 4094074909) (lf 1008889885857890328) (lf 4094074909) (lf 4094074909)) (node (lf 14295802005) (lf 918833285802065972) (lf 14295802005) (lf 14295802005))) (node (node (lf 29139004497941) (lf 3277079) (lf 74773770518536) (lf 29139004497941)) (node (lf 10847144907794593103878) (lf 83568923705355) (lf 108858631045182) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 10469687324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832738461) (lf 12885606464) (lf 14832738461) (lf 14832738461))) (node (node (lf 1677910037) (lf 3260743) (lf 5903624713299868942348) (lf 1677910037)) (node (lf 130304007577741) (lf 5771837451) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 810742496966901804) (lf 1679437) (lf 1679437)) (node (lf 57731273252903) (lf 131955623329876) (lf 57731273252903) (lf 57731273252903)))) (node (node (node (lf 9463472261) (lf 7584211047) (lf 1080969471202082880) (lf 9463472261)) (node (lf 4228128799) (lf 3440993) (lf 7305793440084505690132) (lf 4228128799)) (node (lf 12148048020) (lf 10201251864) (lf 12148048020) (lf 12148048020)) (node (lf 62128917192781) (lf 116560312827956) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 112160656171140) (lf 7449862207) (lf 666607518621007880) (lf 112160656171140)) (node (lf 2617548835) (lf 3473789) (lf 8191246169420499304480) (lf 2617548835)) (node (lf 4362592305) (lf 7084324429206577840156) (lf 4362592305) (lf 4362592305)) (node (lf 1540282755446358038) (lf 954862083894837300) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 99516339626131) (lf 3293473) (lf 7674728314962298044424) (lf 99516339626131)) (node (lf 11879637129) (lf 85767946993675) (lf 130849266532414) (lf 11879637129)) (node (lf 1630402) (lf 131951865233436) (lf 1630402) (lf 1630402)) (node (lf 6376087639) (lf 131954281152576) (lf 6376087639) (lf 6376087639))) (node (node (lf 2214797333) (lf 3391821) (lf 6493920523659648335884) (lf 2214797333)) (node (lf 7449485359) (lf 112157300195339) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 112161729380396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 868438) (lf 1941613) (lf 1941613)))) (node (node (node (lf 10000375941) (lf 62129454063665) (lf 936836691275677728) (lf 10000375941)) (node (lf 6375596055) (lf 3506539) (lf 7305631311597431685142) (lf 6375596055)) (node (lf 4362575931) (lf 10201415704) (lf 4362575931) (lf 4362575931)) (node (lf 131956429430988) (lf 12080431156) (lf 131956429430988) (lf 131956429430988))) (node (node (lf 5435957257) (lf 3252619) (lf 675614717875765256) (lf 5435957257)) (node (lf 1351717) (lf 3383707) (lf 8191246172719034187814) (lf 1351717)) (node (lf 12953452704) (lf 8855211860285916020764) (lf 12953452704) (lf 12953452704)) (node (lf 15034122392) (lf 1080962874132447284) (lf 15034122392) (lf 15034122392))) (node (node (lf 7822230220957885309060) (lf 3326247) (lf 891787499989942280) (lf 7822230220957885309060)) (node (lf 11812520072) (lf 918833285130780683) (lf 8191291226307494019142) (lf 11812520072)) (node (lf 7047094343) (lf 954848889755303964) (lf 7047094343) (lf 7047094343)) (node (lf 193520556703776) (lf 13691043916) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 10805780629) (lf 3375445) (lf 7453151215494289850380) (lf 10805780629)) (node (lf 7449600047) (lf 116555346771979) (lf 7449600047) (lf 7449600047)) (node (lf 1712331) (lf 123156845821996) (lf 1712331) (lf 1712331)) (node (lf 7584194637) (lf 16107044954) (lf 7584194637) (lf 7584194637))))) (node (node (node (node (lf 1204357) (lf 16175177901) (lf 16107044970) (lf 1204357)) (node (lf 10478020865789331144716) (lf 3359063) (lf 7231799293808627335180) (lf 10478020865789331144716)) (node (lf 132504104607917) (lf 123152416636939) (lf 132504104607917) (lf 132504104607917)) (node (lf 1958091) (lf 954857685848326188) (lf 1958091) (lf 1958091))) (node (node (lf 10268778629) (lf 132506990543024) (lf 7231754255613330292744) (lf 10268778629)) (node (lf 87046201075363972919787536) (lf 3252619) (lf 8191246163922941165590) (lf 87046201075363972919787536)) (node (lf 4362575917) (lf 954846689926742040) (lf 4362575917) (lf 4362575917)) (node (lf 1531287650685304852) (lf 864790090273521716) (lf 1531287650685304852) (lf 1531287650685304852))) (node (node (lf 1543675923) (lf 3260687) (lf 891787497708175368) (lf 1543675923)) (node (lf 1351813) (lf 918817891967762443) (lf 891809490222497840) (lf 1351813)) (node (lf 13758931139) (lf 8855247889082935050268) (lf 13758931139) (lf 13758931139)) (node (lf 15101305037) (lf 16107044922) (lf 15101305037) (lf 15101305037))) (node (node (lf 1245335) (lf 3522875) (lf 999873891047030792) (lf 1245335)) (node (lf 1417261) (lf 1080962874132037643) (lf 1071971067906293840) (lf 1417261)) (node (lf 7046995977) (lf 7084360466799689891884) (lf 7046995977) (lf 7046995977)) (node (lf 15839297700) (lf 123159530176596) (lf 15839297700) (lf 15839297700)))) (node (node (node (lf 1597587) (lf 1957999) (lf 954868681233039424) (lf 1597587)) (node (lf 990879889489035404) (lf 3539291) (lf 7674521155976508391444) (lf 990879889489035404)) (node (lf 1482805) (lf 105563317338136) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 12080070708) (lf 1712209) (lf 1712209))) (node (node (lf 352267) (lf 208914994790460) (lf 5903624711100845686792) (lf 352267)) (node (lf 123156108116120) (lf 3391869) (lf 7305703374689027883040) (lf 123156108116120)) (node (lf 4094009373) (lf 83569997987864) (lf 4094009373) (lf 4094009373)) (node (lf 120960574849172) (lf 918833286875807796) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 46731190542357) (lf 3277083) (lf 1071931485487349768) (lf 46731190542357)) (node (lf 10847144907794593103878) (lf 774704900767711243) (lf 1071965570347876414) (lf 10847144907794593103878)) (node (lf 1630279) (lf 10469720092) (lf 1630279) (lf 1630279)) (node (lf 53332690034775) (lf 12885639232) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 18143619768329) (lf 3342663) (lf 6051198665889813790732) (lf 18143619768329)) (node (lf 1062946280693907620) (lf 6040272907) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921925) (lf 8855247897879028072492) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808136231) (lf 737366) (lf 61029808136231) (lf 61029808136231)))) (node (node (node (lf 10000343173) (lf 7449960551) (lf 6845841494) (lf 10000343173)) (node (lf 6375612447) (lf 3490145) (lf 891794097059708948) (lf 6375612447)) (node (lf 4362510361) (lf 10201284632) (lf 4362510361) (lf 4362510361)) (node (lf 7584096337) (lf 12080300084) (lf 7584096337) (lf 7584096337))) (node (node (lf 112161729912964) (lf 25636487262) (lf 5903633718300100444168) (lf 112161729912964)) (node (lf 2886000675) (lf 3506557) (lf 891800694129475616) (lf 2886000675)) (node (lf 4362592289) (lf 7822194192156302082076) (lf 4362592289) (lf 4362592289)) (node (lf 1843413) (lf 8855392017465150701620) (lf 1843413) (lf 1843413))) (node (node (lf 117110136348821) (lf 3227943) (lf 882780300735184904) (lf 117110136348821)) (node (lf 11879620745) (lf 918828887084204043) (lf 7674737355146901635140) (lf 11879620745)) (node (lf 5436399685) (lf 864776894657544220) (lf 5436399685) (lf 5436399685)) (node (lf 53332689952801) (lf 13690912844) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1677893641) (lf 3440973) (lf 666609714825691148) (lf 1677893641)) (node (lf 3154468903) (lf 1080976068271767563) (lf 3154468903) (lf 3154468903)) (node (lf 12249124497688531386380) (lf 116559775957036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194667) (lf 16107044950) (lf 7584194667) (lf 7584194667)))) (node (node (node (lf 13221666949) (lf 13577312605488510992464) (lf 999887086058979360) (lf 13221666949)) (node (lf 1318945) (lf 3285391) (lf 720658410730946582) (lf 1318945)) (node (lf 4094124085) (lf 131951596797976) (lf 4094124085) (lf 4094124085)) (node (lf 5839167571) (lf 12080463924) (lf 5839167571) (lf 5839167571))) (node (node (lf 3288604689) (lf 3318163) (lf 8781325793804024987656) (lf 3288604689)) (node (lf 1351843) (lf 3408255) (lf 891803992664358950) (lf 1351843)) (node (lf 5033746499) (lf 98966515908636) (lf 5033746499) (lf 5033746499)) (node (lf 52232909840411) (lf 14227767354) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10256524826167014998022) (lf 3457325) (lf 8781541966586139164680) (lf 10256524826167014998022)) (node (lf 11812503688) (lf 954862082686615563) (lf 936857581124190278) (lf 11812503688)) (node (lf 5436399625) (lf 8855392004271011168284) (lf 5436399625) (lf 5436399625)) (node (lf 15101206689) (lf 13691076684) (lf 15101206689) (lf 15101206689))) (node (node (lf 10268876937) (lf 3391829) (lf 7674512144379207122956) (lf 10268876937)) (node (lf 11216124835161333678096) (lf 6040502283) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712327) (lf 11543560236) (lf 1712327) (lf 1712327)) (node (lf 7584194605) (lf 15033221216) (lf 7584194605) (lf 7584194605))))))
set_option maxRecDepth 524288 in
private def p10097 : Prog := (q (q (ReplayFast.packedGroup 6 0x9a40018001090206c4230400188e211ec05a80cf04b2093412b80fb00d6008c0ac846d030211fc01e807b01220004234400381f607bc011815908da054c0018005007e12040c0847f007a0244124403f80d60184230403d807a0104246400b801600a201dc03f007612362368159084911e6039842480bf05fc0b4847e80030a8c000805e861b06242404159803611e4241815902c611ec0bf847e8123024c048846908d601ec186446382ba120a230c07b08d1025e04b845f8302120222bc03102fa11f207fc0ff027211b211ac23509010e8e1878121024e0e8a1e2c3d302620f12187c1250256047c1c04047808e008217bc2f7061d10be09883c280eb123403a842e82af057c0ab8456885b118c0b084dc844b0414112420d841a13c20bdc03302f510ae0b08460883307b422f43c18412078a1b2c20903c10cae0978274806f030c10581e2802b005401b41cb89ea067c27b41af839606ba03ac075013e123421640f181e203fa186c04b00c9005e00b805a860f080c0f140d989d60362138c27f04e10c0e0cf81b282b7056c26d423d840e041c1124021804208f215ac0c1011d052e101814b05690bf600d80da85ef04c418640cb8302032a154c2010322044e0e982a880ab04741b2401380260154089411589c210dc272405780ae045217ac1a303aa13ea16ec131078104de16e832d03aa0caa09ac137026a04e42594137898a04dc25842f1839208ca0a0c14102a90b9e0ac81b28473144411c42e5832a077216ec1d103a60ca216dc19f0a390b5e27784f4834b05140d2414d828a13d2004c0090022053215ac0c703cd0ac61b58127074d0a9e18c811707a10a760e984fc852f02fc0f14237842e08da13dc1d3046d09e614b828b0506143a0d2c22b034909de11582b705060a6a117c12502560e0a044c22f0066094c044427383a6146212fc053034107ce0cb81dc82f3085411b41778426085c1de413f83aa1062042c1c90109018e04e806281c3063c070409b82c210aa041c09b01050436012813e81d7047c016802f021902f61398177040608b415381f3041607d416d82b5006200ac017825f04f203ac0bc80bd028607920f9c12b0416080c16d417784e607cc13b81f3054e07d41588177060d09de13c81f505e208b408f82b482ef07cc15381f5036e0bf4018802b032605140bb8277050213d418141f3854e07d4018802b005e07cc14e827b032605da153c22d03ea00c4017820b0406082417a82f705ae04ac15381f285370144289427384e6082416e4273806200ac0fa820305ce064c0bb827305360b9410182e7006200bc0f940e182be118205dc0bb01c102e605c80d0819f07bc06741dd8a2a0772030c09d03620182230c46102ca059c26f446189ae05a426c442b82ba130a05bc0f7016d05ce23081730855130e0ac84548983080c0f04467833e13ea21bc15f02ba119a0d4c051035110b6038842c885f10dc036842e891b01e403b8073091912f627184c1097a07a426144e389d213840f584e289d307b40f784e8858308e4152c2a50581148603d8064837f02d4067c0fb019d020e0df8082810b023404282ae8a3f04bc1008033056a09e40bd451d84fa0a1c0da448b809e144a10fc193043d121e28e848b02de121a28ec17102e6128a28dc19103b1146628a81da84830ad4120821e8a1302a409d42bd857a098a0d2c5090349145e14981da8a2b0a5c15b450d83921432289c19f034d0ab60e982ad0a23076c02ec2970581016602e800700b1143e0e9819f09ea143c0ec40c981920442287c1570365143610582328a17080c113450985060ada283c19f04fe06920f9c1f7042607ca282c0ab027513be13f81d3052607620d0c02d006209b40d0828d057b0a040d342bb821204f2153c29b054d0ae610182328237014c043410d821a046a158c031005606540bb426d83420712031c021036204fc1368062855f0724047426f839608ca0e6c1cd04dd0a7e14f823685530adc152c29703b1006600c80288533005c0144083805a020a0a9c02502a5018e010806280c30084030405f8042017a0d4c22b0351069e11581a6834b08ac0d2428985520a2213ac2b1055d09ae158827484cf09ac133425384d6094a14bc299052d0a2e14c828a85070a64141427b853209ea13cc2a504f10a6e15e829a845f0ae411742b7856e08ba157c2af045d0ad615a822e8037006c06042ab802a00a2137c2090465097e152825e848f006c01440cf8046033a01cc2470071090e01c82430556098409c80fe84d309a413741c38346073c0e14249849200e213fc2b104fd0ab60e98238854f0ab411740858092021212bc2a704ad09160108039048a018a159c239053f08bc27782ba84c70acc11740ef815604f205bc023016d033606180ee816f02dc066413f827e06c40a9424b801a0392122c24b054e091211fc23f04c5093e14f824e847b017c125823d0547091401c425b847e096a11dc23b048600e2120c2410545140e06281108a03089427fc183044d13f605081da89f705440d944f984a20a06154828089ef06cc13e8287857a0a1a27ac22b033e0692279c007001e0532136c26d049b0a7c12640cb831a088a060c0810051004e06580c1002513c60e6823289df0af415641c7841a071c11944ed857a0aea275c0bb01a107060e781a30381) (q (ReplayFast.packedGroup 6 0x600b81b700c6140c02c8033000200441f9807707ed00460318503002e06dc02c80330002006c008840507d2067c02281ff006e0dfa008c0630a06005c0db8059006600040a8800b092e07c41f6851304fa0a1c17a83fc80170504005817f02aa062c008806701a200340408073005e058c218401b873a0e5c1d0815103e2085424b818b0931000601080170a06016408480df00da0aac005800106ea0de41bb837f028a054400d84948067013c026839480030424036800100660f5c1ee8151092603a4071849080ef07c410a82190931018e00b81b70a0601dc08b833f073a0e541cb8151091609f41438063060501de1c883cd07960f4c14d815104fa0a1c03b83ce80c70e5c0ea8398802f141403181c903be005c0cc80b9021608cc0768084802f018c0e482ab0532091c28181b7011e005a031c15d0172002c03180cd02d10576282815c82d3019400cc01903c905760e482b90a1a042a086c10d02ba13240b0844882cf03d40de409b87aa08541e9408f83be06bc0de408984020222046c1d3054a09ea040c09b010210e40f5843e810305a40b384a280930aec04080de802f023c0468049002d003e0cf800e82bb05a40ae84468017002c0aa412182420d820b7c211048101760e9819700b9025e0f88096822b085c0fd829e821f043c08a4165840614020afc1d300b9056e0a081e080bb076402e817881cb039413d4159842a09020abc411024a0ee20a9c15103a6072a0a4c177073d051e26681ef097504f609e812d027a04ac19d413f86d604bc1a14097842a025a088c07f022103ee07d840703ee07f41ef413d86da04bc1a24139827204b4095833682730da40978340824f008c0a883c4824713e42454121832e064c1ac411d885e0f4208dc4d5099e05842274015802a0ad208cc1eb03d212e2088c0150102023a087c42d02d210dc22d410d889a13440af84cc820f0f2c09883be8177034406d40b7832e0f8204dc43d095a05942524079813601e405b844303d2111203cc09b00f201cc24e81ed093502de0f58418813702dc05d40658136019200dc01b027903ee0fb80fa820306441d840ff8252049419f40fb83f20f82062c2070449015e062805681c309fc07040f9845e0da409383a481e3084c13d4005800a074409f40df821202e606f80b901b901860308121023e0d8a030c37102560e3a009c01302210156187806100aa0d9a04dc42b013611440b18458813b0274078812f068d03de0a3836481eb05241b240f1821e04ac04e40ef820603ba073c4c1035608ca010c23d0306008206ac17f0316088a022c12d00a6011201ac03501aa048c097838081cb141c15f40e1828613d206ac1290069033e0fe82e48107065428f406d840a020a017c07300da10d2012c02500e600bc0b9816f02ea10a2066c01b05560aba017c02f084d02ee21e8079093d02de03980710881029e0cf8044813b0cf4096836e80cb0194232815b09bd0196070806508b90266273818b09bd025e0fe821e8087010c02084ae804b121c012848902ea12aa048c21303ee0902045c22b045a0e92041c19b044d01de0d181d5036501960ae815680c701fc14c406181ce0e8a00ec08b0039017e096811a80b7074c160404b8212142a022c22b057900fe09781ff04c500f605f81e48077082c08180cc80730804195401f803e06b4279805a806b00d419a811d066500d6093812106ad00be22a817108a5009624384a080130f04004401d803a00d2011c2dd079900861038107044d003e0fe81a4801b003424780770875003603680730865001620b81d30835000e110810a8003120c000842502c2017c23d4001800600f423f817f08f6003423a80d708de03542388483000600f423f8183090a07ac0df825d04d200140be818108fa1204086846900020192001c00d08ea03542388483001e000c07d847f090a062c010400f8906003c24281830316008423f400f8906003423a80d508e2008c06b846f02b211b40f581bf04ae003c04882a2801f120c23881eb05d10036006847f02fe11ec006847f004a00ec241815908da115c0c18485043603d40178261012e08ea006c48302b211b4007847102720034234809300e20084241821d007605642368039014e095411f80f1020211cc07380ba8073056423681d70619003e002800f0a4211a2017c03b02b203fa007c483001e00860ae847a801f0564236809301e6008c241821d0076090c018818508f900362908005807200fc010847b000a00f423f8183090a012c0f48482800b008423d8045001e11a404e81b1000a0914006802f00c1012e010847b001e11a4022803d08fe06040be848100c611f201fc45f08fd00e601f8021831212040078469013a05fc23f803d008a00140c2847d006200840358007005211e2007c477009611ac022800d001e00e4127818d030e120423e80830232018201cc00f016e012c2358099016a11c4011802d000a00e205bc03d030611fa007c485001e00f4067400f890a012c235802d000a026405a84710046092412d800f016e07bc0aa847a816f02d4238800d01ca02dc23940cf88fe060411a40b5801a0342030c0e508e500160028061090a03e4275847280c3060c0c5847f007f118c23d400588e203dc1258472800703ec0c18484800311c405a847b019e096412e825b049a) (ReplayFast.packedGroup 6 0x562018c03f071500060008023002e00b41f3805306a100ae0fb816e804704ec055802d015206f2004c0090079005e0188503005a00ac0dd839b0092008c1d983bb007208ac01080170a120d0a011c503005606ec1cd8031009200d4016803b008e0ec41d58023075d011e281802b03760e6c01d802d008e0edc0a983bc808f00ac0dd850307360644281802b037600cc1cd403b8a0600ac0dd839b005a00c40018035073e00ec0a283b502be0eda01dc503073600c400e83b0807300c4281802d076605141d640318a0600b401883b3076a000c1db805d00320e6a018c03102860d92018c50300320e6c001803101ca0102018c503029100ae281802a805b06e4005402389ea09c40a881f102d5000609d80ad0001007e017831e802f0eb4041836a802300bc19181bb07e6004400181f10829004620880110a060e9c08f84088023000c20a8503074e08b40cb80910825003e0078011079d003e00f800f002e14240de401f805e06e4011800f02da007a007c02f002e02ac15d80ef036e06ec011850306120c2c1988327065204ac007402387b2073400b401f80060cb41948331064a065400e832e8023140c1cc80230372007c1f2802300d6049400b802d06f608341ec81fd03760042016c1bb03fe0f94035801187f200441f74017804606ec00b4023805e0c5a00fc00307f9005e00183f907f60ff400b8503073208b401882bf01e20fba00bc503069e04b409483a9004204f2009c0350735001601783128007005c10180d500760a5c0b280d10212007c00c800303720c1c26080d70286004a001c0230406035401d829702ca0344084801f003206f40a58029005a000c01c806705ee011c03c8004808f116c253806f096900b600c8203037a052c01480d5005a043a011c1650212080c14b80d1008e13040a180d701aa00ec00f8019009606e4009c013031e000c01c810700460b5c08e4039899e132c01c80048027004c0868107078a054c08e404b803202ca023c20305fa079a01dc20300320a5c0b28109029e0c1c06b80d1003e011c0868003023600e4002803a808f059408481268077112c0b084d2807304640a340378a0600e41f3840b03a6022c206840f006e0e0c07c8114807300bc0dd83208037006c02340118036004201ac197020100c60fb8274805b00bc09b402b805e0c2a00dc0310a0600e40188503037600ec00d830b05a2013c0d082e2803700d40dd802b038e006c026402b805a00ac16782c500960b6200dc01b0586097c166401b805a00ac02881a100360b54142825300bd0136016802b05a60b1c179804b8246017a01dc031037606dc01d4035836e06ec01a803b805e0b2201ac1bb0a0600d401782c3007302f41784035825e00d412882810072014c0d3819f005e0b2a01cc30b09160b8201ac02d0056017c043804f061500c601a8503005a00c401c802f0596068c0e781c3051a0a2427d82e8807300c401782cc806300c417181b905f60bfc13c826501d60bba018c1b900620a3c133803901d600ea01cc031051a0a24170803905bd00ee018828d05120bac1768039839e119c1744031805a00c413681c105f100d60168031060a0c040d18503038a0e6c147826701d60f0a019c01d073d00be035800a804b04fc095812d06710086081803b0186036200fc207018a041427f401d8426023200dc145035100660dd8000802f080c065401380460432005c0010016004c1538016802700040058013006e0df409580178a060e6a009c0370002002c1be800b0002005c281839b045a0fc41ff801304ea09dc15083e701ea0f6c010804b012e1002009c20102ce0f6a005c50300150036115822d0729002e00582470031002e00d800b002e00040de8021005e004c09d809f00ce003400f801d03c2019407d820b030a00941c983e100c208b40f9402f800206f410180e6804300040ce82030982019c137801f048e02bc03a4013832202da005c0170042002c07b80f5002600bc1e58391079a074c14d804d04fe01c428b402f8042005c00580f70026029408b802f055a0e5a017c131071d002e00b80330042002c115822d005e0f2c02b8390805f005c019800b045a08ac0108001014a140c1ca803903a60644059802e80670f2408b85030725002e00b8033014a002c1e68191006a0232026c2db0535002e0108057001500ce010801700660f3408b80390015010628183968073015c1cb40338042005c0e981db052213b413d829304fe053401983cb00ae00d601a805505520dca01ac20f018a026a019c1d30472045c099827303f2140c1cf4021802e0004058801b0042029408b850301fe0e4c1cb81d303220234107802f0552033c1b180c5074100be20e8181083d008600d80010162005c1e48349079a028414e81d303220a4c14a808d04d60a241078021072203241b98201007205ec11482e7084100861a480a1045a04b402680cf004203141ea4021869200d40448372803703d400540178016005c07a8310802f000418c831503a6146c14884ed063a08dc18d401183a6067c1158273014e044c15b829f05660254020828b01fa011c0da400b837a000600081b7062a0c4c18d81510016072c0ea83168017050c0a28365062100060318017036e140c02c800106a60d341a5833f02a20144005849703e20d5406f82470981))) (q (q (ReplayFast.packedGroup 4 0xbc00f830b032e00aa016c00506b9002605f8008800300040ab402b80020a9a012c001056100460008010804300041e9401d8002042a00bc00506bd003600e802d07d2005c00e8503005a0e54092800d0042000c1f6402183e202441f5401d8006140c00e83a1003a002c281802103760e6a010c03300810076012800b004206ec01583ff003a100a015c151042a07c404c40258042005c092822b07e6008e0f8802b07e9008600183f7002e002c0dd80030802016c09883c6802f000c00b800107a9005e0008017002200040af83d2802f000400581bb07a100161f18005002e140c1ca401780020f9c01b80a3025208b4139800307da07dc1f5400583760012000c02d003206f4016800100920fb40108019005a000401c83e68003006400083f1007e00041f981f10046140c01080250276027c00b822d032e077404881ff0711000601f80210276027c00b8001032e017401e801d02560e32000c19f007e008409d807d0032008c00b822d00020d440d38045050207d4018815b007500fe010813b0046027c02480190a0602741fb8401007b005c11681d304e6076c0fa829301c2078201dc1f102a2125a01cc197005a140c0118139002e08b401d83f300720e1201dc197005a140c0118139002e08b402e811303fe0e1a01cc1f103fe) (ReplayFast.packedGroup 3 0x35c00c81b900d60004001802f02a2005c0f881630029005e02184a9098e12fc25b849701e6024c00d40158802074c0e583ec8023001406180030045001600281e280130f9c016805d002d001600080190006140c0fa823104160824030819d001a07940098143045a00440dc8009056e02ec141807f004e005427a80050055004600c80030412007a000c0010021008e00e80b8803f140c0ce801e80030fcc00183f70002009410a81f1032e00340c184230045009600c83f08003000c00c8503024a04a4000802506860834018401f803e0032018c503033a00d4006402f87fe065c202402b824206440cb835a803f)) (q (ReplayFast.packedGroup 2 0x1406e80db01860072000c001016a01a2002c00100f600a400380688003001406180010032002c00880150372000c281817f02b600340fa82310412003c08880130056068c0228008802b004400280c70182034c06b8001002a00340c08183001e075425e813500410056005801100fe001406380c101a6) (ReplayFast.packedGroup 0 0x30002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10097 : (runProg 5 (evenMask 217) (s10097,get4 s10097 0) p10097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h103 h109 h114 h117 h124 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u124 (R u114 (R u84 Z2707 84) 114) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u123 := (R (R u124 (R (R (R Z3119 u92 92) u116 116) u122 122) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3123 u92 92) u116 116) u122 122) 124) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u44 := (R u108 Z2242 108)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u115 := (R u124 (R u123 (R u121 Z3046 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3047 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3048 121) 123) 124)
  have u95 := (R (R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93) u127 127)
  have good : Claims4 f s10097 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u62 Z2792 62),(R (R Z5491 u27 27) u91 91),(R u1 Z12 1)⟩,⟨(R u108 Z590 108),Z3710,Z6898,(R u108 Z590 108)⟩,⟨(R Z1208 u20 20),(R Z4595 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5222 u93 93),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2914,(R Z6341 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z771,Z3827,Z7266,Z771⟩,⟨(R u62 Z1509 62),Z4828,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2089 57),(R (R Z5324 u27 27) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3335,(R Z6791 u116 116),(R u7 Z343 7)⟩,⟨(R u114 Z899 114),Z3885,(R Z7630 u116 116),(R u114 Z899 114)⟩,⟨(R u65 Z1689 65),Z4942,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R (R Z5422 u27 27) u91 91) u93 93) u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z515,Z3545,Z6869,Z515⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z4279 u107 107),(R Z7830 u116 116),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u36 Z1828 36),Z5039,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u116 116) u122 122),(R (R Z5461 u27 27) u91 91),(R (R (R u114 (R Z2607 u113 113) 114) u116 116) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 (R u114 Z2815 114) 126),(R (R Z5512 u93 93) u107 107),(R u65 Z22 65)⟩,⟨(R Z678 u46 46),Z3719,Z6911,(R Z678 u46 46)⟩,⟨(R u84 Z1226 84),(R Z4776 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5281 u107 107) u117 117),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩⟩,⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R u57 Z2936 57),Z6725,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z796,Z3861,(R Z7276 u116 116),Z796⟩,⟨(R u62 Z1516 62),(R (R Z4868 u107 107) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5344 u109 109),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩⟩,⟨⟨(R u65 Z418 65),Z3388,(R Z6851 u95 95),(R u65 Z418 65)⟩,⟨(R u114 Z908 114),Z4011,(R Z7777 u95 95),(R u114 Z908 114)⟩,⟨(R u114 Z1755 114),(R (R Z4953 u27 27) u91 91),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 Z2390 126),(R (R Z5432 u27 27) u91 91),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107),Z3613,Z6884,(R (R (R (R Z545 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1079,(R (R (R Z4351 u27 27) u91 91) u115 115),(R Z7852 u116 116),Z1079⟩,⟨(R u36 Z1837 36),Z5198,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2619,(R (R (R Z5468 u27 27) u91 91) u115 115),Z2619,Z2619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2826,(R Z5618 u107 107),(R u65 Z33 65)⟩,⟨(R u7 Z707 7),Z3758,Z7111,(R u7 Z707 7)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R Z4802 u27 27) u91 91),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2041 36),(R (R Z5314 u27 27) u91 91),(R u36 Z2041 36),(R u36 Z2041 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u126 Z3207 126),Z6740,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z807 u79 79),Z3875,Z7441,(R Z807 u79 79)⟩,⟨(R u63 Z1557 63),(R Z4880 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2207,Z5370,Z2207,Z2207⟩⟩,⟨⟨Z456,Z3454,Z6856,Z456⟩,⟨(R (R (R (R Z969 u67 67) u87 87) u91 91) u115 115),Z4059,(R (R Z7789 u95 95) u116 116),(R (R (R (R Z969 u67 67) u87 87) u91 91) u115 115)⟩,⟨(R u36 Z1773 36),(R (R Z4959 u27 27) u91 91),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2404 63),(R (R Z5436 u27 27) u91 91),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u28 Z552 28),Z3653,Z6888,(R u28 Z552 28)⟩,⟨(R u7 Z1132 7),(R (R Z4407 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,(R (R (R Z5208 u27 27) u91 91) u93 93),Z1928,Z1928⟩,⟨(R u36 Z2672 36),(R (R (R Z5474 u27 27) u91 91) u107 107),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z2873 u87 87) u115 115) u117 117) u127 127),(R (R Z5797 u107 107) u115 115),(R u65 Z64 65)⟩,⟨(R u7 Z719 7),Z3763,(R Z7172 u116 116),(R u7 Z719 7)⟩,⟨Z1461,(R (R Z4806 u27 27) u91 91),Z1461,Z1461⟩,⟨(R u103 Z2064 103),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u103 Z2064 103),(R u103 Z2064 103)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6751,(R (R u7 Z317 7) u39 39)⟩,⟨(R u65 Z840 65),Z3879,(R Z7598 u95 95),(R u65 Z840 65)⟩,⟨(R u28 Z1623 28),(R Z4928 u107 107),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z5383 u107 107),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z489,Z3503,Z6864,Z489⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4219 u107 107),(R Z7801 u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u36 Z1821 36),Z5005,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z5456 u27 27) u91 91) u109 109),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z3675,Z6893,(R u28 Z563 28)⟩,⟨(R u7 Z1145 7),(R Z4555 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1949 u46 46),(R (R (R Z5213 u27 27) u91 91) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2780 62),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 (R u114 Z2809 114) 126),(R (R (R (R Z5499 u27 27) u91 91) u115 115) u117 117),(R u1 Z14 1)⟩,⟨Z625,Z3713,(R Z6899 u116 116),Z625⟩,⟨(R u84 Z1219 84),(R (R Z4607 u107 107) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5237,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2925 u116 116) u128 128),(R Z6709 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z774,Z3829,Z7267,Z774⟩,⟨(R u62 Z1510 62),(R Z4829 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2095 57),(R Z5327 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3382,Z6811,(R u7 Z344 7)⟩,⟨(R u114 (R u84 Z903 84) 114),Z3975,Z7631,(R u114 (R u84 Z903 84) 114)⟩,⟨Z1712,(R Z4943 u107 107),Z1712,Z1712⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5424 u27 27) u91 91) u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R Z519 u27 27),Z3550,Z6875,(R Z519 u27 27)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z4283 u109 109),Z7831,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u36 Z1830 36),(R (R Z5193 u27 27) u91 91),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u116 116) u122 122),(R (R (R Z5464 u27 27) u91 91) u107 107),(R (R (R u114 (R Z2608 u113 113) 114) u116 116) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 (R u114 Z2816 114) 126),(R Z5608 u107 107),(R u65 Z23 65)⟩,⟨Z689,Z3722,Z6912,Z689⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z4784 u27 27) u91 91),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5293 u115 115),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z2971 57) 62),Z6726,(R u7 (R u1 Z195 1) 7)⟩,⟨Z800,Z3866,Z7278,Z800⟩,⟨(R u62 Z1518 62),(R Z4869 u107 107),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u108 Z2173 108),Z5363,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨(R u65 Z424 65),Z3425,(R Z6853 u95 95),(R u65 Z424 65)⟩,⟨(R u114 Z910 114),(R Z4015 u107 107),(R Z7779 u95 95),(R u114 Z910 114)⟩,⟨(R u114 Z1758 114),(R (R Z4956 u27 27) u91 91),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 Z2393 126),(R (R Z5433 u27 27) u91 91),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z546,Z3620,Z6885,Z546⟩,⟨Z1101,(R Z4383 u93 93),Z1101,Z1101⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5199 u107 107),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2620,(R (R (R Z5469 u27 27) u91 91) u117 117),Z2620,Z2620⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u63 Z2827 63),(R (R Z5621 u107 107) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z710 7),Z3759,Z7121,(R u7 Z710 7)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R Z4803 u27 27) u91 91),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2042 36),(R (R Z5316 u27 27) u91 91),(R u36 Z2042 36),(R u36 Z2042 36)⟩⟩,⟨⟨Z267,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6743,Z267⟩,⟨(R (R Z809 u72 72) u79 79),Z3876,(R Z7458 u95 95),(R (R Z809 u72 72) u79 79)⟩,⟨(R u28 Z1607 28),(R Z4923 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z5373 u107 107),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩⟩,⟨⟨Z459,Z3458,Z6857,Z459⟩,⟨(R u84 Z999 84),Z4079,(R (R Z7794 u95 95) u116 116),(R u84 Z999 84)⟩,⟨(R Z1791 u39 39),(R (R (R Z4961 u27 27) u91 91) u115 115),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 Z2407 63),(R (R (R Z5438 u27 27) u91 91) u115 115),(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u28 Z554 28),Z3671,Z6889,(R u28 Z554 28)⟩,⟨(R u7 Z1135 7),(R Z4519 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,(R (R Z5209 u27 27) u91 91),Z1931,Z1931⟩,⟨(R Z2743 u61 61),(R (R (R (R Z5476 u27 27) u91 91) u107 107) u115 115),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2885,(R (R Z5818 u109 109) u115 115),(R u65 Z65 65)⟩,⟨(R u7 Z720 7),Z3801,Z7189,(R u7 Z720 7)⟩,⟨(R Z1472 u61 61),(R (R (R Z4808 u27 27) u91 91) u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2070,(R (R Z5320 u27 27) u91 91),Z2070,Z2070⟩⟩,⟨⟨(R u7 Z340 7),Z3318,Z6759,(R u7 Z340 7)⟩,⟨(R u65 Z849 65),Z3880,(R (R Z7603 u95 95) u116 116),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z4929 u109 109),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z5387 u107 107),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z490,Z3505,Z6866,Z490⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4243,(R Z7810 u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u36 Z1822 36),Z5009,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5457 u27 27) u91 91),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z3677,Z6894,(R u108 Z581 108)⟩,⟨(R u7 Z1148 7),(R Z4559 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1950 u46 46),(R (R (R Z5214 u27 27) u91 91) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2781 62),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z2812 126),(R (R (R Z5500 u27 27) u91 91) u115 115),(R u1 Z16 1)⟩,⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z3715,Z6900,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u84 Z1221 84),(R Z4623 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5268 u107 107),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2926 u116 116) u128 128),Z6713,(R u7 (R u1 Z101 1) 7)⟩,⟨Z777,Z3830,(R Z7270 u116 116),Z777⟩,⟨(R u62 Z1513 62),(R Z4851 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5342,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩⟩,⟨⟨Z387,Z3385,Z6817,Z387⟩,⟨(R u114 (R u84 Z905 84) 114),Z3983,(R Z7702 u95 95),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u36 Z1723 36),(R Z4944 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R (R Z5426 u27 27) u91 91) u93 93) u115 115),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),Z3595,(R Z6876 u116 116),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z4299 u117 117),(R Z7846 u116 116),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u36 Z1831 36),(R Z5194 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R u114 (R Z2610 u113 113) 114) u116 116) u122 122),(R (R (R Z5465 u27 27) u91 91) u109 109),(R (R (R u114 (R Z2610 u113 113) 114) u116 116) u122 122),(R (R (R u114 (R Z2610 u113 113) 114) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z2818 126),(R Z5612 u115 115),(R u65 Z31 65)⟩,⟨(R Z702 u94 94),Z3737,Z7038,(R Z702 u94 94)⟩,⟨(R u57 Z1242 57),(R (R (R Z4799 u27 27) u91 91) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z5303 u115 115) u117 117),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 (R u57 Z2972 57) 62),Z6731,(R u7 (R u1 Z205 1) 7)⟩,⟨Z803,Z3873,(R Z7285 u116 116),Z803⟩,⟨(R u62 Z1519 62),(R Z4876 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u108 Z2177 108),(R Z5364 u107 107),(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨Z452,Z3427,(R (R Z6854 u95 95) u116 116),Z452⟩,⟨(R Z940 u20 20),(R Z4019 u109 109),(R (R Z7780 u95 95) u116 116),(R Z940 u20 20)⟩,⟨(R Z1760 u100 100),(R (R (R Z4957 u27 27) u91 91) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2394 126),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u28 Z549 28),Z3647,Z6886,(R u28 Z549 28)⟩,⟨Z1118,(R (R Z4387 u93 93) u107 107),Z1118,Z1118⟩,⟨Z1924,(R Z5200 u109 109),Z1924,Z1924⟩,⟨Z2623,(R (R Z5470 u27 27) u91 91),Z2623,Z2623⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z2830 63),(R Z5622 u107 107),(R u65 Z62 65)⟩,⟨(R u7 Z713 7),Z3760,Z7145,(R u7 Z713 7)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z4804 u27 27) u91 91) u107 107),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨Z2044,(R (R Z5317 u27 27) u91 91),Z2044,Z2044⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R u63 Z3231 63),(R Z6746 u116 116),(R (R Z295 u69 69) u72 72)⟩,⟨(R u1 Z814 1),Z3877,Z7471,(R u1 Z814 1)⟩,⟨(R u28 Z1611 28),Z4924,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z5377 u115 115),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩⟩,⟨⟨Z472,Z3473,Z6858,Z472⟩,⟨(R u84 Z1002 84),(R Z4091 u109 109),(R (R Z7796 u95 95) u116 116),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),(R (R Z4963 u27 27) u91 91),(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115)⟩,⟨(R u63 Z2413 63),(R (R Z5440 u27 27) u91 91),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u28 Z558 28),Z3672,Z6890,(R u28 Z558 28)⟩,⟨(R u7 Z1139 7),(R Z4539 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,(R (R Z5211 u27 27) u91 91),Z1937,Z1937⟩,⟨Z2772,(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2897,Z6329,(R u65 Z66 65)⟩,⟨(R u7 Z723 7),Z3808,Z7195,(R u7 Z723 7)⟩,⟨(R u62 Z1504 62),(R (R (R Z4809 u27 27) u91 91) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R (R Z5322 u27 27) u91 91) u115 115),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩⟩,⟨⟨(R u7 Z341 7),Z3322,(R Z6762 u116 116),(R u7 Z341 7)⟩,⟨Z864,Z3881,Z7615,Z864⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z4934,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z5409 u115 115),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩⟩,⟨⟨Z492,Z3506,(R Z6867 u116 116),Z492⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4271,Z7824,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u36 Z1824 36),(R Z5016 u115 115),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z5459 u27 27) u91 91) u115 115),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z3707,Z6895,(R u108 Z585 108)⟩,⟨(R u7 Z1149 7),(R Z4575 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z5215 u27 27) u91 91),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u62 Z2786 62),(R (R (R Z5485 u27 27) u91 91) u109 109),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2813 126),(R (R (R Z5503 u27 27) u91 91) u117 117),(R u65 Z21 65)⟩,⟨(R Z677 u46 46),Z3716,Z6909,(R Z677 u46 46)⟩,⟨Z1223,(R Z4659 u117 117),Z1223,Z1223⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5272 u115 115),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z2930 u116 116) u128 128),Z6723,(R u84 Z181 84)⟩,⟨Z783,Z3854,Z7275,Z783⟩,⟨(R u62 Z1515 62),(R Z4860 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5343 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩⟩,⟨⟨(R u1 Z389 1),Z3386,(R Z6849 u95 95),(R u1 Z389 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4007,(R Z7716 u116 116),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u114 Z1744 114),Z4949,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u126 Z2388 126),(R (R (R Z5428 u27 27) u91 91) u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107),Z3596,(R Z6881 u116 116),(R (R (R (R Z544 u67 67) u79 79) u91 91) u107 107)⟩,⟨Z1076,Z4303,(R Z7848 u116 116),Z1076⟩,⟨(R u36 Z1834 36),Z5195,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R Z5466 u27 27) u91 91),(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2825,(R Z5613 u117 117),(R u65 Z32 65)⟩,⟨(R Z704 u94 94),Z3741,Z7048,(R Z704 u94 94)⟩,⟨Z1288,(R (R Z4800 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2030,(R (R (R Z5313 u27 27) u91 91) u93 93),Z2030,Z2030⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6733,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z806 u72 72) u79 79),Z3874,Z7437,(R (R Z806 u72 72) u79 79)⟩,⟨(R u62 Z1520 62),(R (R Z4879 u109 109) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z5368 u115 115),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩⟩,⟨⟨Z453,Z3446,(R Z6855 u95 95),Z453⟩,⟨(R Z943 u27 27),Z4055,(R Z7781 u95 95),(R Z943 u27 27)⟩,⟨Z1765,(R (R (R Z4958 u27 27) u91 91) u109 109),Z1765,Z1765⟩,⟨Z2402,(R (R (R Z5435 u27 27) u91 91) u109 109),Z2402,Z2402⟩⟩,⟨⟨Z551,Z3651,Z6887,Z551⟩,⟨(R Z1124 u94 94),(R (R Z4391 u93 93) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1925,Z5205,Z1925,Z1925⟩,⟨Z2632,(R (R (R (R Z5473 u27 27) u91 91) u107 107) u109 109),Z2632,Z2632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z2836 63),(R (R (R Z5791 u107 107) u109 109) u115 115),(R u65 Z63 65)⟩,⟨(R u7 Z714 7),Z3762,(R Z7156 u116 116),(R u7 Z714 7)⟩,⟨(R u28 Z1406 28),(R (R (R Z4805 u27 27) u91 91) u109 109),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u36 Z2047 36),(R (R (R Z5318 u27 27) u91 91) u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6749,(R (R Z296 u69 69) u72 72)⟩,⟨(R u1 Z823 1),Z3878,(R Z7472 u116 116),(R u1 Z823 1)⟩,⟨(R u28 Z1612 28),Z4927,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5379,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z485,Z3501,(R Z6861 u116 116),Z485⟩,⟨(R u84 Z1008 84),Z4211,Z7798,(R u84 Z1008 84)⟩,⟨(R u36 Z1819 36),(R Z4966 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2463,(R (R (R Z5455 u27 27) u91 91) u107 107),Z2463,Z2463⟩⟩,⟨⟨(R u28 Z560 28),Z3674,(R Z6892 u95 95),(R u28 Z560 28)⟩,⟨(R u7 Z1141 7),Z4543,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1948 u46 46),(R (R Z5212 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2774 62),(R (R (R Z5478 u27 27) u91 91) u107 107),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2899 u64 64),Z6337,(R u65 Z70 65)⟩,⟨Z758,Z3823,(R Z7200 u116 116),Z758⟩,⟨(R u62 Z1507 62),(R (R Z4810 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2086 57),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3326,Z6763,(R u7 Z342 7)⟩,⟨(R u114 (R u84 Z894 84) 114),Z3882,(R Z7616 u116 116),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u1 Z1672 1),(R (R Z4937 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2310,(R (R (R Z5421 u27 27) u91 91) u93 93),Z2310,Z2310⟩⟩,⟨⟨(R Z514 u27 27),Z3531,Z6868,(R Z514 u27 27)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4275,(R Z7825 u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u36 Z1825 36),Z5018,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u108 Z2498 108),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u108 Z587 108),Z3708,Z6896,(R u108 Z587 108)⟩,⟨(R Z1207 u20 20),(R (R Z4591 u107 107) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R (R Z5217 u27 27) u91 91) u115 115),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u62 Z2787 62),(R (R (R Z5489 u27 27) u91 91) u115 115),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10097 ok10097)
