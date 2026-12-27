import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s43134 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136349911933048) (lf 90117) (lf 90117)) (node (lf 105563922071696) (lf 109958276907048) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377215173) (lf 1130496975025029142) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960177) (lf 6272631656766815633428) (lf 16040960177) (lf 16040960177))) (node (node (lf 79791760605864921497911300) (lf 105560230330379) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 1117012565899018284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1486246156383641610) (lf 138001058709546) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 140204310388959) (lf 7305658338692754096160) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214731785) (lf 327704) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 1144019866924957760) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 8191020976244990836744) (lf 1777753) (lf 1777753)) (node (lf 3408169) (lf 8191246172719034187814) (lf 3408169) (lf 3408169))) (node (node (lf 10404224882845061103626) (lf 900825489059938368) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956063) (lf 1035953273251348580) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008066820260004) (lf 891787499989942280) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424613) (lf 8191327257303536304202) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597573) (lf 14630871080) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 125351037157416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 138001058578458) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 6272586621870053474326) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 900822187169611834) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 1130525564072607792) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 8191246169420499304480) (lf 3326211) (lf 3326211))) (node (node (lf 7674638256168252833928) (lf 105560230330392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 20669939732) (lf 8486529204579442917448) (lf 20669939732) (lf 20669939732)) (node (lf 122610245001371) (lf 828750301493461000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 972878686393663536) (lf 3326257) (lf 3326257))) (node (node (lf 8043618171440365453450) (lf 1786012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 1130494775062216712) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941351) (lf 828743704692031500) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1026915282100977708) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 7379535393577343860780) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 1130512368859136032) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 139275) (lf 126458468065382) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1026940574290968634) (lf 4228259887) (lf 4228259887)) (node (lf 14027448521) (lf 1130522266477199422) (lf 14027448521) (lf 14027448521)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303))) (node (node (lf 1677893651) (lf 7114244120) (lf 1677893651) (lf 1677893651)) (node (lf 1107989974287270054) (lf 17046683734) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 139652943790238) (lf 738665112659066888) (lf 139652943790238) (lf 139652943790238)) (node (lf 3408193) (lf 999907981276201030) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 864785690750451752) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 1130488178260787212) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738601) (lf 828752500785184780) (lf 66527500738601) (lf 66527500738601)) (lf 3441023))) (node (node (node (lf 1105927) (lf 1026922978682372154) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 8486403088396713525292) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125765) (lf 1130525563267301412) (lf 119310502125765) (lf 119310502125765)) (node (lf 206716307046488) (lf 6272640667264605274138) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695889) (lf 1144040757645852683) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 14631305280) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1130534362313244752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162395) (lf 936838889426518052) (lf 3162395) (lf 3162395))) (node (node (lf 10256777031044682629126) (lf 1277992) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 136353669906518) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 792708308187611144) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 999903577860980798) (lf 3293515) (lf 3293515))) (node (node (lf 12819095703) (lf 1116994970222805032) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1130488178797658132) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324327) (lf 909804097522712588) (lf 69826438324327) (lf 69826438324327)) (lf 125353386082328)))) (node (node (node (node (lf 548871) (lf 102258474024967) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 1785896) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404162) (lf 1130512368188047382) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15973843120) (lf 8191102047635353419796) (lf 15973843120) (lf 15973843120))) (node (node (lf 79174032212100) (lf 109960223178824) (lf 79174032212100) (lf 79174032212100)) (node (lf 837765199679471754) (lf 1116987273641803820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113263322349706) (lf 1130514568553513002) (lf 113263322349706) (lf 113263322349706)) (node (lf 1148555360443678910) (lf 7305676353091263610912) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5436088337) (lf 837764092583575576) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 13422641224) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882073) (lf 6124994647185017716744) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260715) (lf 972868785957175334) (lf 3260715) (lf 3260715))) (node (node (lf 87421711769747) (lf 1035933477881299008) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732696719620923834398) (lf 1144040763820064870) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 936823496263729160) (lf 1892455) (lf 1892455)) (node (lf 3228009) (lf 1071978764487688286) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1204363) (lf 126450682626059) (lf 1204363) (lf 1204363)) (node (lf 3020234789) (lf 125358956118056) (lf 3020234789) (lf 3020234789)) (node (lf 127007486173379) (lf 1130514567479771162) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023635) (lf 828750302432985110) (lf 2023635) (lf 2023635))) (node (node (lf 9887652990688889487364) (lf 125358553751652) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 138001998348358) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 8191327234213792120864) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1035937872303685656) (lf 1812127763) (lf 1812127763)) (node (lf 12819308711) (lf 9150620998433449492552) (lf 12819308711) (lf 12819308711)) (node (lf 1126020317460381850) (lf 7969714090555602108424) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473717) (lf 936845486496284720) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 17046929534) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 1130507969201946632) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720846502) (lf 7453151215494289850380) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 1144008872412823596) (lf 4630814725) (lf 4630814725)) (node (lf 10846892702916925472774) (lf 9371783753541599313964) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729259986953) (lf 1130525562998865952) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800679) (lf 972878684648833046) (lf 8523800679) (lf 8523800679))) (node (node (lf 253963) (lf 14630871146) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 1144034164602814522) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1130525565414785092) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 7969786163542802956324) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 14630600728) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989973884518550) (lf 16644784248) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 778329) (lf 7305658325498614562824) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 972891881070067792) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 119858310512680) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118384) (lf 1130496974353940492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13282128667113555558440) (lf 828755799320117260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 136348502523915))) (node (node (node (lf 581639) (lf 1116994971229945914) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 14631141420) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 1130500274633703462) (lf 119310502125705) (lf 119310502125705)) (node (lf 2056411) (lf 7453250302382673575962) (lf 2056411) (lf 2056411))) (node (node (lf 1302663) (lf 10469310488) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 139650862661696) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775720983) (lf 1130534363252768862) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 1071946878650482724) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 139648446742568) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 136354073313400) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007363) (lf 972878683709308936) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 936856481612562500) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 116561117970472) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1130496974890811412) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 828744804740546580) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9329000472)))) (node (node (node (node (lf 286739) (lf 105562176487464) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 16643981352) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276696404100) (lf 1130525562327777302) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974947) (lf 999900282278887444) (lf 974947) (lf 974947))) (node (node (lf 109960827576454) (lf 1144024265575612488) (lf 109960827576454) (lf 109960827576454)) (node (lf 24741897609229) (lf 864793390150582330) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 138000118644778) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 972878685319921696) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 94565113888792) (lf 11879456909) (lf 11879456909)) (node (lf 417811) (lf 1035944475950366792) (lf 417811) (lf 417811)) (node (lf 136903762026697) (lf 7674521149379438624776) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440941) (lf 7305703380186586021930) (lf 3440941) (lf 3440941))) (node (node (lf 120407060603027) (lf 119860190478408) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117051) (lf 9150621013826612281444) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808365639) (lf 1071931485487693832) (lf 61029808365639) (lf 61029808365639)) (lf 3391851))) (node (node (node (lf 1597587) (lf 139647305891880) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 139652607492136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 1130534358689366042) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056371) (lf 7969714098252183502870) (lf 2056371) (lf 2056371))) (node (node (lf 95117487743109) (lf 14630838358) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 138003206307928) (lf 14966972619) (lf 14966972619)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 704536) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 15436775526) (lf 16577405095) (lf 16577405095)) (node (lf 8523604055) (lf 6272631650169745866760) (lf 8523604055) (lf 8523604055)) (node (lf 3522875) (lf 882809992917844030) (lf 3522875) (lf 3522875))) (node (node (lf 103914654638221) (lf 126458468204646) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 1103500665089097736) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 666609717644263436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 900822189115768890) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 8486367059599694495788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1130496975964553252) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040055) (lf 8191246163922941165590) (lf 2040055) (lf 2040055))) (node (node (lf 385055) (lf 139652607492107) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 1144016568390074426) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 138001997692998) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 116558232961156) (lf 126450951569432) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376005665) (lf 747672311913824264) (lf 6376005665) (lf 6376005665)) (node (lf 3227975) (lf 118759604682840) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 1116987273641295912) (lf 6375858207) (lf 6375858207)) (node (lf 869298094524989600) (lf 1130512367516958732) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1630363545429098570) (lf 765688909446594572) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94560952975371))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 116559775973420) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311039013001) (lf 1130512369261789222) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007277) (lf 8191327230915257237530) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 10469687320) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 105560230510656) (lf 35737416605713) (lf 35737416605713)) (node (lf 65427317907527) (lf 6272523563778688778248) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178789) (lf 7969786164642314584102) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346057) (lf 11544002604) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107373) (lf 125358956118102) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 855758702970912776) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 8191291226307494019142) (lf 3277151) (lf 3277151))) (node (node (lf 10625612834976808763408) (lf 1035933474257109032) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235375299) (lf 1130512368053829652) (lf 15235375299) (lf 15235375299)) (node (lf 17114718439) (lf 675621314945531924) (lf 17114718439) (lf 17114718439)) (lf 105563585773579)))) (node (node (node (node (lf 1106053) (lf 327691) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 125358553464872) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1130493676758532122) (lf 56630687948871) (lf 56630687948871)) (node (lf 1666396739890462770) (lf 8191246162823429537812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 900822185827434554) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1130512369932877872) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 8191237162221244547104) (lf 3227907) (lf 3227907))) (node (node (lf 14026940553) (lf 119859250151448) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 1144024264971305032) (lf 12550824099) (lf 12550824099)) (node (lf 16644776136) (lf 6272586614173472079880) (lf 16644776136) (lf 16644776136)) (node (lf 3211569) (lf 999900283755282474) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 1117002669220626504) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 1130485978969063432) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143526599) (lf 6051198665889813790732) (lf 131407143526599) (lf 131407143526599)) (lf 3244399))) (node (node (node (lf 872488965) (lf 864785690750451723) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 1117019159478976552) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 1130500274231050272) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 6272631657866327261206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 702640716170477700) (lf 139647037456470) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 119859250380858) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 1130511271360757822) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 747687705076613156) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 14227783704) (lf 12013756563) (lf 12013756563)) (node (lf 16577454247) (lf 1785942) (lf 16577454247) (lf 16577454247)) (node (lf 140202699612367) (lf 7305649318299359805448) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277119) (lf 999906881764573252) (lf 3277119) (lf 3277119))) (node (node (lf 846763051944411276) (lf 1035953269090599012) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 1130534357481406472) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755017) (lf 6272568601973985820684) (lf 66527500755017) (lf 66527500755017)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 119859250782266) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 109962706092076) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 1130512369127571492) (lf 57729796874249) (lf 57729796874249)) (node (lf 2039929) (lf 972859989864153110) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 1144039658738401380) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8486403099391829803072) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 138002266128458) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 1071957877390688292) (lf 3326231) (lf 3326231))) (node (node (lf 47830836387863) (lf 94568469332008) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371814563866) (lf 139654620758136) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585318751787155488) (lf 828759097586614280) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3424585) (lf 8191246185913173721150) (lf 3424585) (lf 3424585))) (node (node (lf 14966595743) (lf 119859250151464) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1130525561656688652) (lf 5033746499) (lf 5033746499)) (node (lf 1941733) (lf 792710507210866700) (lf 1941733) (lf 1941733)) (lf 1105944))) (node (node (node (lf 40133852274697) (lf 119859653435456) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 94565114232876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211819656) (lf 1130525563401519142) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826438225983) (lf 7231862355198526914592) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 139648446742552) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1144034165005467712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 828743704423596040) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))) (node (node (lf 10330573015638421454868) (lf 900822190525055034) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12684992669) (lf 125351439925334) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727093284) (lf 882780300735184904) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490145) (lf 972886378143219782) (lf 3490145) (lf 3490145))) (node (node (lf 88521290514576) (lf 116561654906920) (lf 88521290514576) (lf 88521290514576)) (node (lf 11953940559313576148996) (lf 1130488178931875862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718383) (lf 7674566191972782178324) (lf 17114718383) (lf 17114718383)) (lf 10470088790))))) (node (node (node (node (node (lf 155653) (lf 94567060045864) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1117002666804314152) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 1130500273559961622) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040730801) (lf 6493992585651732906004) (lf 16040730801) (lf 16040730801))) (node (node (lf 79791760605869319544422404) (lf 1116998269764829248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 783720904639398026) (lf 9150611975841031946284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328513094792527882) (lf 1130507971483648042) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140204310257855) (lf 7674593220167616217120) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3288473609) (lf 5771690008) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 14228717640) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 666607518621007880) (lf 5973401673) (lf 5973401673)) (node (lf 3162411) (lf 891803992664358950) (lf 3162411) (lf 3162411))) (node (node (lf 1270031589404983306) (lf 105563585953856) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823216705583) (lf 125358956167268) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099004218327990436) (lf 8781541966586139164680) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 8191327260602071187536) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 125353386082344) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 126450683002920) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1130507970409906202) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 6051252714582900473878) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 16643981323) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 14228602938) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 138000521297968) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 891800694129475616) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 13422362648) (lf 1204243) (lf 1204243)) (node (lf 20669825044) (lf 9150611991234194735176) (lf 20669825044) (lf 20669825044)) (node (lf 1126021967331868874) (lf 7231844327605877866504) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375413) (lf 101166881767472) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539877081226) (lf 15302099044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866543) (lf 1130496974085505032) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 7010429357724455305228) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1130514567882424352) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523817079) (lf 8191102048734865047574) (lf 8523817079) (lf 8523817079))) (node (node (lf 253969) (lf 14630600711) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1035947773545726010) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 1130525565012131902) (lf 14027399313) (lf 14027399313)) (node (lf 3260687) (lf 765702103586127908) (lf 3260687) (lf 3260687))) (node (node (lf 1677893637) (lf 136347495612440) (lf 1677893637) (lf 1677893637)) (node (lf 1107989974287270038) (lf 15302606948) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1144036915530023070) (lf 8781388844198808289288) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440961) (lf 108864000032838) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 900814488306286632) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 1130491476795719692) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139051561) (lf 7305649320498383061004) (lf 57731139051561) (lf 57731139051561)) (lf 3539327))) (node (node (node (lf 73735) (lf 1026922976333217803) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 900814490588217388) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 137999715991588) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905708437720) (lf 6494019610548032061466) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302667) (lf 136348502524010) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 134704670769240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195163) (lf 8191327236412815376420) (lf 3195163) (lf 3195163))) (node (node (lf 10671546515) (lf 125354795368488) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 125358957035620) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 8781442887394336833544) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 7674737355146901635140) (lf 3342667) (lf 3342667))) (node (node (lf 14966579351) (lf 1144016568389681192) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1130491477332590612) (lf 13624713411) (lf 13624713411)) (node (lf 61030076833871) (lf 8191327223218675843084) (lf 61030076833871) (lf 61030076833871)) (lf 126452897726488)))) (node (node (node (node (lf 155659) (lf 102263641554984) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 15301640232) (lf 3422871587) (lf 3422871587)) (node (lf 954873085387358340) (lf 1130514567211335702) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857723101360) (lf 6494019607249497178132) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 900799099506311300) (lf 1026930675263766600) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 7379562422871689527354) (lf 1417261) (lf 1417261)) (node (lf 119860593516682) (lf 1130517867088445482) (lf 119860593516682) (lf 119860593516682)) (node (lf 1148555360443547838) (lf 7453250305681208459296) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5436219409) (lf 864785690750451736) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 136352864600136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901705) (lf 6493929528659879837704) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 999890383721447462) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 105563586117696) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719070832476190) (lf 136354072559722) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029942616135) (lf 8191327221019652587528) (lf 61029942616135) (lf 61029942616135)) (lf 3309929))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 126458467762216) (lf 55528357437477) (lf 55528357437477)) (node (lf 927851487757353094) (lf 1130517866014703642) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023603) (lf 7010483406417541988374) (lf 2023603) (lf 2023603))) (node (node (lf 1206973497100812292) (lf 125358553464843) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577765) (lf 126456320278586) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 138002266783818) (lf 14966989007) (lf 14966989007)) (node (lf 3211529) (lf 972865487422292000) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 109958276907032) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 1144024264971468872) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956382669815962) (lf 8191075019440519381000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 8191327243009885143088) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 125358553923684) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 1130512367248523272) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1071983720075411622) (lf 7674512144379207122956) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408249))) (node (node (node (lf 9463472261) (lf 1144008871808172043) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 105564659515436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 137999447556128) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523800663) (lf 999900282413105174) (lf 8523800663) (lf 8523800663))) (node (node (lf 385035) (lf 136354072682616) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 8486529196882861523002) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1130514570432561222) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 792723701350400036) (lf 3195157) (lf 3195157))) (node (node (lf 85771907383428) (lf 139652607492120) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 17047437438) (lf 16711688377) (lf 16711688377)) (node (lf 778273) (lf 7674593206973476683784) (lf 778273) (lf 778273)) (node (lf 3195205) (lf 999913478834339920) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118368) (lf 1130500272888872972) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196222757367775272) (lf 7305676342096147333132) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 139647037456395))) (node (node (node (lf 1122439) (lf 1144016568994218042) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 125355869110316) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 138001058676774) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056379) (lf 972878684917268506) (lf 2056379) (lf 2056379))) (node (node (lf 1433735) (lf 94568469331992) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 116561118150720) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 138004682096744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 765703203097755686) (lf 3178785) (lf 3178785))) (node (node (lf 48929945346069) (lf 837764099160358956) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224218816401005428890) (lf 139652608196734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 999900281473581064) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 972885278631592004) (lf 3342673) (lf 3342673))) (node (node (lf 35736342700049) (lf 105558888153128) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 1130500273425743892) (lf 14161600707) (lf 14161600707)) (node (lf 13503584176538449985582) (lf 7674521155976508391444) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 136348502523928)))) (node (node (node (node (lf 548883) (lf 105557411561483) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 17046683688) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 137998776467478) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 101165002719252) (lf 974899) (lf 974899))) (node (node (lf 109960827576452) (lf 1144024264971190283) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055082509) (lf 9150449853951027707962) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1130534359763107882) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 999900283084193824) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 864793387331960856) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 119860189904968) (lf 1532083) (lf 1532083)) (node (lf 136354006204616) (lf 7969669054559328321544) (lf 136354006204616) (lf 136354006204616)) (node (lf 3457325) (lf 7969786166841337839658) (lf 3457325) (lf 3457325))) (node (node (lf 120409073885339) (lf 1026930676673052744) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 9371981942711529554020) (lf 12953575599) (lf 12953575599)) (node (lf 56631493189671) (lf 5534689831825006821388) (lf 56631493189671) (lf 56631493189671)) (lf 3441003))) (node (node (node (lf 1597603) (lf 837764092583575559) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1035953265466703912) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 1130493677161185312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 8191075027137100775446) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 14630871126) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 116560715497530) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 138003608961118) (lf 16040714443) (lf 16040714443)) (node (lf 3326217) (lf 7674593222366639472676) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1785880) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 1736810) (lf 12819259559) (lf 12819259559)) (node (lf 6376054815) (lf 6493992579054663139336) (lf 6376054815) (lf 6376054815)) (node (lf 3162431) (lf 972881985465417790) (lf 3162431) (lf 3162431))) (node (node (lf 720662262378037388) (lf 14631010410) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 1130522262853320712) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 116560715898938) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 864785693569187884) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 1130500274499485732) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114783975) (lf 891795196571336726) (lf 17114783975) (lf 17114783975))) (node (node (lf 647199) (lf 139652607598718) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1130534361642156102) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 972878685588357156) (lf 3227927) (lf 3227927))) (node (node (lf 116558702747780) (lf 1144040757645852696) (lf 116558702747780) (lf 116558702747780)) (node (lf 32439015923739) (lf 139653278580836) (lf 32439015923739) (lf 32439015923739)) (node (lf 729121) (lf 8781397851398063046664) (lf 729121) (lf 729121)) (node (lf 3260743) (lf 1071975470918910040) (lf 3260743) (lf 3260743))) (node (node (lf 10805829787) (lf 1144008871808172072) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1103492968776024076) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098538) (lf 828759097855049740) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 102263641554968))) (node (node (node (lf 1122313) (lf 116561118552128) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 119860995915820) (lf 58827831877675) (lf 58827831877675)) (node (lf 972891882211819716) (lf 1130514568285077542) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941693) (lf 972862188887408666) (lf 1941693) (lf 1941693))) (node (node (lf 1695919) (lf 125354795368472) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 1026940574693621824) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 6493884492663606050824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 8191147093527231856678) (lf 3162407) (lf 3162407))) (node (node (lf 18143619751945) (lf 116559776546860) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 126458467762262) (lf 12685107357) (lf 12685107357)) (node (lf 1603338648727339076) (lf 7305793433487435923464) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3318163) (lf 936857581124190278) (lf 3318163) (lf 3318163))) (node (node (lf 106113677910173) (lf 105560230330408) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 1130514567077117972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911055) (lf 6125039689778361270292) (lf 16040911055) (lf 16040911055)) (lf 1277963)))) (node (node (node (node (lf 1138821) (lf 14228185128) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 126458065109032) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 1130494776270176282) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 891794097059708948) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 981894682412384314) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1130514568956166192) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 882793494874718240) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 1035930175722176536) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1035947774485250120) (lf 12550824083) (lf 12550824083)) (node (lf 136354006204616) (lf 6051252706886319079432) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244337) (lf 7674755355251759988778) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 1144024266984898632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 1130488177992351752) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 900814492534374444) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 1144040757645852712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 138001058627616) (lf 57729259987013) (lf 57729259987013)) (node (lf 2040053) (lf 6493992586751244533782) (lf 2040053) (lf 2040053))) (node (node (lf 774698310208405636) (lf 139646433148939) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 1026922976333447226) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1130512370872401982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326221) (lf 8781397866791225835556) (lf 3326221) (lf 3326221))) (node (node (lf 14161240211) (lf 136353669906456) (lf 14161240211) (lf 14161240211)) (node (lf 16577454231) (lf 15435874390) (lf 16577454231) (lf 16577454231)) (node (lf 140202699612319) (lf 7674584199774221926408) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309887) (lf 1071964475802632260) (lf 3309887) (lf 3309887))) (node (node (lf 846764701413179532) (lf 125354795417700) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389105) (lf 1103463281961631756) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500754985) (lf 6493929530858903093260) (lf 66527500754985) (lf 66527500754985)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 119859250151435) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 900814489246040108) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 1130514568150859812) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988264484952) (lf 999881587628425238) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187975) (lf 1144039658134208523) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 900825485704495168) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130534361910591562) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408153) (lf 7305793448880598712356) (lf 3408153) (lf 3408153))) (node (node (lf 10256524826167014998022) (lf 102265050841128) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1414162721943142426) (lf 14631469142) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 891817186803892286) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 1026922976333217832) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 137998105378828) (lf 6644359235) (lf 6644359235)) (node (lf 1941677) (lf 972878683977744396) (lf 1941677) (lf 1941677)) (lf 14228185112))) (node (node (node (lf 40134926082057) (lf 1026926277217255488) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 1026940573351444524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972891882211803272) (lf 137999850209318) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1720444884563640414) (lf 7305649331493499338784) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731789) (lf 94560953106456) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681310224) (lf 8486529200181396406336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 7305577260705321746440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 999900283486847014) (lf 3309863) (lf 3309863))) (node (node (lf 10330573015638421454856) (lf 12483526714) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 864795044787617948) (lf 1144039658134208598) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 125909316706469) (lf 7674737322161552801800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 999907975907491910) (lf 3514795) (lf 3514795))) (node (node (lf 105563922088092) (lf 119860189790248) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111478853827) (lf 1130491477466808342) (lf 117111478853827) (lf 117111478853827)) (node (lf 140203773452495) (lf 7969714097152671875092) (lf 140203773452495) (lf 140203773452495)) (lf 14631010443))))) (node (node (node (node (node (lf 286725) (lf 94560953106443) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1144024264971190312) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 138001058545686) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906513073) (lf 738671709728833556) (lf 15906513073) (lf 15906513073))) (node (node (lf 79791760605869320014209030) (lf 1144019867529101376) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 837765199746654346) (lf 9371972904725949218860) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416439491) (lf 1130511270018580522) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203773386943) (lf 8191102054232423186464) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957257) (lf 125351036780568) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 14631370824) (lf 12953460909) (lf 12953460909)) (node (lf 8120901719) (lf 5903633718300100444168) (lf 8120901719) (lf 8120901719)) (node (lf 3195179) (lf 936839988938145830) (lf 3195179) (lf 3195179))) (node (node (lf 1270046982769172490) (lf 119859653607488) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 69823216705567) (lf 1144039664308437092) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074083391570215076) (lf 7969930263337716285448) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 972891875701358672) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335431) (lf 125351036780555) (lf 1335431) (lf 1335431)) (node (lf 2751766563) (lf 136347495612456) (lf 2751766563) (lf 2751766563)) (node (lf 127007083520195) (lf 1130511268944838682) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 6125039690877872898070) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 17046757502) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 12482953274) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 1130534360165761072) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 7969930276531855818784) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 109956934729752) (lf 1543675923) (lf 1543675923)) (node (lf 12819308723) (lf 9371972920119112007752) (lf 12819308723) (lf 12819308723)) (node (lf 1126021967331868826) (lf 7305631303900850290696) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391797) (lf 7674737344151785357360) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397525) (lf 1278058) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866527) (lf 1130500272620437512) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805189808295) (lf 7231790286609372577804) (lf 135805189808295) (lf 135805189808295)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 94565113888779) (lf 2483200005) (lf 2483200005)) (node (lf 56627600613411) (lf 981886984891351084) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745223) (lf 1130517866417356832) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147495) (lf 6494019608349008805910) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 14630838378) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 119859250544698) (lf 3154468903) (lf 3154468903)) (node (lf 114912791167120) (lf 138001460822078) (lf 114912791167120) (lf 114912791167120)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 1243006692703223812) (lf 139646433148952) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107986675349635222) (lf 15436824678) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139652943691934) (lf 6494001586253917896712) (lf 139652943691934) (lf 139652943691934)) (node (lf 3506497) (lf 972888582535184458) (lf 3506497) (lf 3506497))) (node (node (lf 6375612447) (lf 11543085096) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1130493675819008012) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500509225) (lf 7969732107153134878732) (lf 66527500509225) (lf 66527500509225)) (lf 102263641554955))) (node (node (node (lf 188423) (lf 1035930177937129530) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 9150485875051465343020) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013063) (lf 1130534359360454692) (lf 119311039013063) (lf 119311039013063)) (node (lf 136905708437688) (lf 828755800259641370) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433739) (lf 139646433312779) (lf 1433739) (lf 1433739)) (node (lf 8781505959783715651750) (lf 12885770304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070629994644) (lf 1130534362850115672) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244315) (lf 972867686445547556) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 126454307012648) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224227824150620029098) (lf 126458468663398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789635) (lf 891813890416492552) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 7969885260326791331908) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 900825483422728232) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1130493676355878932) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324303) (lf 972854492306014220) (lf 69826438324303) (lf 69826438324303)) (lf 7113736199)))) (node (node (node (node (lf 286731) (lf 102258474024971) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 15435874344) (lf 6644097059) (lf 6644097059)) (node (lf 1026930679425286276) (lf 1130517865746268182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973613744) (lf 855785094202769428) (lf 15973613744) (lf 15973613744))) (node (node (lf 900799099506311300) (lf 1035937874518523976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 981890284365807674) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860392116362) (lf 1130522265135022122) (lf 119860392116362) (lf 119860392116362)) (node (lf 1148555359906676926) (lf 7305703374689027883040) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 9731940489) (lf 119858310512664) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 828744803935240200) (lf 5973286937) (lf 5973286937)) (node (lf 3326251) (lf 1071947978162110502) (lf 3326251) (lf 3326251))) (node (node (lf 120407194837147) (lf 1144019868938387520) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575611) (lf 139652607492202) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 972852293282758664) (lf 61029942616103) (lf 61029942616103)) (lf 3342697))) (node (node (node (lf 1597579) (lf 139647037456424) (lf 1597579) (lf 1597579)) (node (lf 6778331173) (lf 14630600744) (lf 6778331173) (lf 6778331173)) (node (lf 8486430125394151096454) (lf 1130525562596212762) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419))) (node (node (lf 9887652990688889487364) (lf 126458065379430) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 12483117114) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 138002669437008) (lf 16040730831) (lf 16040730831)) (node (lf 3227913) (lf 999887085186564128) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1117002666804314136) (lf 10403094675) (lf 10403094675)) (node (lf 16577454265) (lf 1786068) (lf 16577454265) (lf 16577454265)) (node (lf 1826911) (lf 720650714149552136) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 972874283515314224) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 14228357226) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 1130514566271811592) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 7969660049559096819724) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633))) (node (node (node (lf 10000343173) (lf 864793392096739386) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 981890283426283564) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 1130534359092019232) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 101165136936982) (lf 17114800375) (lf 17114800375))) (node (node (lf 253959) (lf 139652607492103) (lf 253959) (lf 253959)) (node (lf 7449468967) (lf 1035930175990972474) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130517868967493702) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 8781442902787499622436) (lf 3277077) (lf 3277077))) (node (node (lf 954848892909928580) (lf 1035953265466703896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 126459138850916) (lf 16644571321) (lf 16644571321)) (node (lf 6376071249) (lf 7969741112153366380552) (lf 6376071249) (lf 6376071249)) (node (lf 3162439) (lf 114361558171728) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 1035922479140667432) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305052832) (lf 138001058463756) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076801067) (lf 7453250294686092181516) (lf 61030076801067) (lf 61030076801067)) (lf 9060024344))) (node (node (node (lf 1237127) (lf 1144016569262653498) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 136350985551916) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912455598217) (lf 1130507971215212582) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056429) (lf 999900282681540634) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 109961632350232) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 116561118314560) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 5460866824533992112136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244321) (lf 828759099599880230) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768329) (lf 864785696924631084) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227823600260169882) (lf 125358553514084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1035953273856082082) (lf 101164197412872) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 999906876395864132) (lf 3359063) (lf 3359063))) (node (node (lf 4362346521) (lf 119859652853800) (lf 4362346521) (lf 4362346521)) (node (lf 15235342531) (lf 138001058529300) (lf 15235342531) (lf 15235342531)) (node (lf 13503584176538181550126) (lf 7969669061156398088212) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 139647037456408)))) (node (node (node (node (lf 548899) (lf 109960223064104) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 14227783720) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 1130534358420930582) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 1071957876316946452) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 1106006) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 9371810782835944980538) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 138001058758704) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 900822184887795736) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 1035937872303800392) (lf 1466531) (lf 1466531)) (node (lf 14564360392) (lf 8191029983444245594120) (lf 14564360392) (lf 14564360392)) (node (lf 3522861) (lf 792726999885283370) (lf 3522861) (lf 3522861))) (node (node (lf 120407194820755) (lf 1035937875927810120) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575583) (lf 1130480481410842632) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 5682263784414951669772) (lf 61029808136231) (lf 61029808136231)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1117018059967332392) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1130494776672829472) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 720658410730946582) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 125353386082390) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 119860996030522) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 16845832296) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 7969741127546529169444) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 16643981336) (lf 12013723795) (lf 12013723795)) (node (lf 12013854871) (lf 16644735096) (lf 12013854871) (lf 12013854871)) (node (lf 8523603999) (lf 828752500516749320) (lf 8523603999) (lf 8523603999)) (node (lf 3211583) (lf 999903583229689918) (lf 3211583) (lf 3211583))) (node (node (lf 846764701413228692) (lf 136354072854648) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1441187619047604256) (lf 1130525561388253192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273498697) (lf 5903633720499123699724) (lf 57731273498697) (lf 57731273498697)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 116560715268107) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150449846254446313516) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 138001058660388) (lf 57730333810761) (lf 57730333810761)) (node (lf 2089207) (lf 936831192845123606) (lf 2089207) (lf 2089207))) (node (node (lf 647215) (lf 1035953267681312868) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 900825484362317888) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 1130517869235929162) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 136347495776280) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 136354877866086) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 663585) (lf 6494019600652427411464) (lf 663585) (lf 663585)) (node (lf 3293511) (lf 1071978769453793374) (lf 3293511) (lf 3293511))) (node (node (lf 10805829783) (lf 900822184887795752) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 1130514566540247052) (lf 4765294659) (lf 4765294659)) (node (lf 1630361895557480490) (lf 7305703363693911605260) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 105562176487448))) (node (node (node (lf 22541666164741) (lf 116561117970443) (lf 22541666164741) (lf 22541666164741)) (node (lf 58827831894059) (lf 119858310856748) (lf 58827831894059) (lf 58827831894059)) (node (lf 936859236700815496) (lf 1130517866820010022) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 137455329968316) (lf 6125057710773940551712) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 7600842271574581133446) (lf 126454307012632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1035947773948379200) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65427317907479) (lf 5903624711100845686792) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211559) (lf 792724800862027814) (lf 3211559) (lf 3211559))) (node (node (lf 48929945329673) (lf 119858311430188) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 14630600790) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339044) (lf 7674728314962298044424) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408225) (lf 8781587036667273412678) (lf 3408225) (lf 3408225))) (node (node (lf 106113677893777) (lf 1144019866924613672) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1130525562193559572) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 828750302298767380) (lf 16040911023) (lf 16040911023)) (lf 14228357255)))) (node (node (node (node (lf 1204357) (lf 9060401192) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 14227947560) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1130496975293464602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 936830093333495828) (lf 2056437) (lf 2056437))) (node (node (lf 614411) (lf 868363) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 8412616119798322495546) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1130517867491098672) (lf 6375989323) (lf 6375989323)) (node (lf 3285391) (lf 7674737335355692335136) (lf 3285391) (lf 3285391))) (node (node (lf 14027071633) (lf 102261695397912) (lf 14027071633) (lf 14027071633)) (node (lf 3422855189) (lf 119860190068808) (lf 3422855189) (lf 3422855189)) (node (lf 122610245066955) (lf 6125039683181291503624) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260721) (lf 909820590197129258) (lf 3260721) (lf 3260721))) (node (node (lf 8043492070650799079562) (lf 1736860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1130491476527284232) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 116559776374828) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 136347495776296) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 1130507970812559392) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 7231862349700968775702) (lf 2007269) (lf 2007269))) (node (node (lf 774704907479523466) (lf 125358956118027) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719403) (lf 102261695627322) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1130514569895690302) (lf 1712209) (lf 1712209)) (node (lf 3162383) (lf 828755800930730020) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 14630436888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577257623) (lf 868438) (lf 16577257623) (lf 16577257623)) (node (lf 139652943790286) (lf 7969732104954111623176) (lf 139652943790286) (lf 139652943790286)) (node (lf 3350935) (lf 936857586492899398) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1144039660147687524) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 1130484879725854732) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273269289) (lf 6272586616372495335436) (lf 57731273269289) (lf 57731273269289)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 119859250815034) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 981894681472860204) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 1130517866685792292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 206716307161192) (lf 6272613645666841002010) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302673) (lf 1117019160485757030) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 14228652096) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109380) (lf 1130525566220091472) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3424537) (lf 882795693897973796) (lf 3424537) (lf 3424537))) (node (node (lf 84023517438318590189256710) (lf 105563585773608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559979) (lf 125358553464918) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 7969786148149640167432) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 936853183077679166) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 1035930175722176552) (lf 12819095707) (lf 12819095707)) (node (lf 5570650179) (lf 1130534357749841932) (lf 5570650179) (lf 5570650179)) (node (lf 15906676909) (lf 101164465848332) (lf 15906676909) (lf 15906676909)) (lf 9060401176))) (node (node (node (lf 79790579942186610048679940) (lf 1026926274868150283) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 1035947772606201900) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1130534359494672422) (lf 1663051) (lf 1663051)) (node (lf 1720444884563640382) (lf 738678306798600224) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473613) (lf 102258474024984) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132547092496) (lf 9371972915721065496640) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511405016791359471638) (lf 7674512142180183867400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326247) (lf 101166210678822) (lf 3326247) (lf 3326247))) (node (node (lf 10330573015638421438472) (lf 119859250954298) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564735) (lf 1144040757645852758) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 7969885227341442498568) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539297) (lf 8781650087062056714310) (lf 3539297) (lf 3539297))) (node (node (lf 864779649745649808) (lf 1026930672914726952) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907571876035) (lf 1130493676490096662) (lf 125907571876035) (lf 125907571876035)) (node (lf 1144045712428351662) (lf 8191075026037589147668) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 125354795655268))))) (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1736744) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1130507970141470742) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973843152) (lf 7305658332095684329492) (lf 15973843152) (lf 15973843152))) (node (node (lf 110510650499205) (lf 1144019866924613643) (lf 110510650499205) (lf 110510650499205)) (node (lf 837764100167843978) (lf 9150620983040286703660) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 1130512369530224682) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1148555360443678942) (lf 747685506053357600) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3288604689) (lf 126450682626072) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 125357748158536) (lf 11879686289) (lf 11879686289)) (node (lf 5973401625) (lf 6051207670890045292552) (lf 5973401625) (lf 5973401625)) (node (lf 3244331) (lf 8191327237512327004198) (lf 3244331) (lf 3244331))) (node (node (lf 10404224882845061103626) (lf 1026926278626541632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732417495893935505438) (lf 126458467795046) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820014244) (lf 8191291192222633558024) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424615) (lf 999913473465630800) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 126452897726504) (lf 1597575) (lf 1597575)) (node (lf 6778298403) (lf 139646433148968) (lf 6778298403) (lf 6778298403)) (node (lf 127007486189767) (lf 1130512368456482842) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023651) (lf 6493974572352735019030) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 14228185174) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 14631256122) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 138001461477438) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 936836690403262496) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 1026930672914726936) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 1035937872572366920) (lf 12416606375) (lf 12416606375)) (node (lf 1126021967331803290) (lf 7674566185375712411656) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424565) (lf 891809490222497840) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397517) (lf 16644276344) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325167) (lf 138001058430984) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846534) (lf 7305577262904345001996) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 9150422824656682041388) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 1130522264463933472) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147479) (lf 8191147084731138834454) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 14630600715) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1117012566838542394) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670547) (lf 125358956118040) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287171734) (lf 1785962) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1144036915530023070) (lf 828753600028393480) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522881) (lf 999910180299456586) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 94563771711528) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1130494775330652172) (lf 106115288670369) (lf 106115288670369)) (node (lf 13282196222757368004680) (lf 738667311682322444) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 105562176487435))) (node (node (node (lf 319495) (lf 102261695397899) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 14228488236) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 1130496976098770982) (lf 114912455614601) (lf 114912455614601)) (node (lf 2089211) (lf 7010528444612839030810) (lf 2089211) (lf 2089211))) (node (node (lf 1695883) (lf 1144050653854679160) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 138003608305758) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277083) (lf 999889284209819684) (lf 3277083) (lf 3277083))) (node (node (lf 18143619768341) (lf 136349911810088) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029082) (lf 14631469162) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 936849886690279432) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 891820485338775620) (lf 3211601) (lf 3211601))) (node (node (lf 8191210140627843104918) (lf 12885426216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 1130494775867523092) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324271) (lf 6124994653782087483412) (lf 69826438324271) (lf 69826438324271)) (lf 7113736203)))) (node (node (node (node (lf 548875) (lf 102263909990440) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 868392) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 1130522263792844822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15839396016) (lf 972878684514615316) (lf 15839396016) (lf 15839396016))) (node (node (lf 109960357789828) (lf 1117002667811340360) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055131661) (lf 8486367067296275890234) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 1130525563669954602) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9408965512754617893054) (lf 792721502327144480) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805715085) (lf 1026915279751708696) (lf 10805715085) (lf 10805715085)) (node (lf 483379) (lf 1026937276695609416) (lf 483379) (lf 483379)) (node (lf 8120901657) (lf 7305586267904576503816) (lf 8120901657) (lf 8120901657)) (node (lf 3391789) (lf 828759099868315690) (lf 3391789) (lf 3391789))) (node (node (lf 102814874558611) (lf 13423050824) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 1144050659424714872) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 999873891047030792) (lf 57731273252903) (lf 57731273252903)) (lf 3359083))) (node (node (node (lf 1335443) (lf 139646432772107) (lf 1335443) (lf 1335443)) (node (lf 6778363941) (lf 136354072559656) (lf 6778363941) (lf 6778363941)) (node (lf 1035937878814244998) (lf 137999044902938) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056403) (lf 7674566193072293806102) (lf 2056403) (lf 2056403))) (node (node (lf 86321394720901) (lf 139652204912766) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 136351925076026) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 134704671424600) (lf 13893198023) (lf 13893198023)) (node (lf 3260681) (lf 6494001601647080685604) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 1144024264971190296) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 15302557796) (lf 12416508055) (lf 12416508055)) (node (lf 6376054863) (lf 6125057697579801018376) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 1071953475720249392) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 125358956576868) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 1130517864806744072) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 8191020978444014092300) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 864793387331960843) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794660253702) (lf 8412580083304722071596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712130791) (lf 7674737329858134196246) (lf 16712130791) (lf 16712130791))) (node (node (lf 385031) (lf 139652607565950) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 9371981919621785370682) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1130525565549002822) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 909828290805055524) (lf 3162391) (lf 3162391))) (node (node (lf 116558702747794) (lf 125351439925272) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 15301689444) (lf 1531963) (lf 1531963)) (node (lf 6376071201) (lf 8191102041038283653128) (lf 6376071201) (lf 6376071201)) (node (lf 3211591) (lf 999917876880851032) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 94565113888808) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 1130507969470382092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459)) (lf 2684551179))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1130511269750145062) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056381) (lf 101165405372442) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 14228357144) (lf 1433759) (lf 1433759)) (node (lf 26941055115281) (lf 1026926274868330560) (lf 26941055115281) (lf 26941055115281)) (node (lf 47834326425623) (lf 6051162634893771505672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 7305703377987562766374) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233367) (lf 900814493943660588) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559227) (lf 1144039663905783908) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 7674701293364533772296) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 7969930297422576746566) (lf 3424599) (lf 3424599))) (node (node (lf 4362346513) (lf 1026926274868150312) (lf 4362346513) (lf 4362346513)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (node (lf 110621361574202983892762670) (lf 8191029990041315360788) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 10470088744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 14631469096) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1130491477735243802) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 7674737328758622568468) (lf 679987) (lf 679987))) (node (node (lf 106507) (lf 1785995) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 109963645616186) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1130507971886301232) (lf 6376005711) (lf 6376005711)) (node (lf 3219847) (lf 7674728328156437577760) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 12482723864) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 1117002666804428872) (lf 1466515) (lf 1466515)) (node (lf 16644776148) (lf 675614717875765256) (lf 16644776148) (lf 16644776148)) (node (lf 3178801) (lf 972878685991010346) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 109961632628808) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114341567) (lf 1130484879457419272) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 5903624713299868942348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162479))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 1144039658134208552) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 1130496975696117792) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 8781370837496880168982) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 136348502523990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1026937275756085306) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 138004682702958) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 8191102056431446442020) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 17046683672) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 17047388286) (lf 12819161239) (lf 12819161239)) (node (lf 12913288357382309134366) (lf 7231862342004387381256) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244351) (lf 972885284000301124) (lf 3244351) (lf 3244351))) (node (node (lf 846764701413228684) (lf 139652607737982) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926222913568) (lf 137997836943368) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273498665) (lf 6051207673089068548108) (lf 57731273498665) (lf 57731273498665)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 102263641784378) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 9371810775139363586092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 1130507971080994852) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023655) (lf 8191327228716233981974) (lf 2023655) (lf 2023655))) (node (node (lf 81605370723245044590002182) (lf 125351439925259) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8412616123096857378880) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 1130525565817438282) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 101166076461092) (lf 3293463) (lf 3293463))) (node (node (lf 47830433718291) (lf 139646433312792) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814629402) (lf 16643981418) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973352481) (lf 765686710423339016) (lf 5973352481) (lf 5973352481)) (node (lf 3342663) (lf 7674737351848366751806) (lf 3342663) (lf 3342663))) (node (node (lf 12819112095) (lf 102260353220648) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1130517865075179532) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164155175485482) (lf 7969786150348663422988) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 109960223064088))) (node (node (node (lf 22541666230281) (lf 105562176667712) (lf 22541666230281) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 1035922479141011500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 1130522264866586662) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2089087) (lf 828752502127362080) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 10469851160) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 119859653197888) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 6124985639985762959368) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 48930482233353) (lf 1026915283510263852) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559197) (lf 139652607492182) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 7969876220142187741192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440993) (lf 8191327255104513048646) (lf 3440993) (lf 3440993))) (node (node (lf 864779649745649808) (lf 13422362664) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953940559313576148996) (lf 1130534358286712852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114718415) (lf 7305631310497920057364) (lf 17114718415) (lf 17114718415)) (lf 14228357259)))) (node (node (node (node (lf 1335429) (lf 14630060043) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 14630436904) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1130500273828397082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007267) (lf 8191327227616722354196) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 16643981319) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8486403096093294919738) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1103500667773452336) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 7969885240535582031904) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 12885426200) (lf 14027202705) (lf 14027202705)) (node (lf 20669939748) (lf 1144034165542338632) (lf 20669939748) (lf 20669939748)) (node (lf 122610245066907) (lf 6493974564656153624584) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 972870984980430890) (lf 3309873) (lf 3309873))) (node (node (lf 8043618172539944263818) (lf 1278038) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 1130493675550572552) (lf 12819325087) (lf 12819325087)) (node (lf 135805726941383) (lf 6493920523659648335884) (lf 135805726941383) (lf 135805726941383)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 119858311290924) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7084387488397454164012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 1130511269347491872) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007253) (lf 738672809240461334) (lf 2007253) (lf 2007253))) (node (node (lf 774704907278172292) (lf 126458468032614) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719399) (lf 1144016568389910586) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252492816) (lf 1130517868430622782) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3211535) (lf 7305676355290286866468) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 125351037157400) (lf 1220629) (lf 1220629)) (node (lf 855785096216887446) (lf 16643981398) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610177917086) (lf 8191093033839028895752) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375425) (lf 972886383511928902) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 837764092583575592) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1130485979237498892) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 7305631306099873546252) (lf 66527500738633) (lf 66527500738633)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 1026922976333217799) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 8412616112101741101100) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 1103500666968145956) (lf 114912455614661) (lf 114912455614661)) (node (lf 206716307161176) (lf 7305631313796454940698) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 1144040758250029158) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 12885606464) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109332) (lf 138002668781648) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3490073) (lf 891802893152731172) (lf 3490073) (lf 3490073))) (node (node (lf 10256777031044749778950) (lf 109961632350248) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015911276715) (lf 126458065109078) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 8191147077034557440008) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 972881980096708670) (lf 3260747) (lf 3260747))) (node (node (lf 14966579355) (lf 102261695397928) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 1130485979774369812) (lf 6644392003) (lf 6644392003)) (node (lf 1957999) (lf 891789699013197836) (lf 1957999) (lf 1957999)) (lf 14630838296))) (node (node (node (lf 79791760533807327459983364) (lf 1035933476472012864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 119858311020588) (lf 102815948431523) (lf 102815948431523)) (node (lf 1486230763019452426) (lf 1130500274902138922) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1720444884563509310) (lf 6494001599448057430048) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957261) (lf 109955994943512) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 1116998268758081600) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 7969660047360073564168) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3375401) (lf 7674737338654227218470) (lf 3375401) (lf 3375401))) (node (node (lf 1269787) (lf 1026922980091658298) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 139646433312854) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260036) (lf 8191246156226359771144) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 1071965570348154950) (lf 3391845) (lf 3391845))) (node (node (lf 105563922088080) (lf 1035937872303685672) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377182403) (lf 1130494776001740822) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040960209) (lf 720657311219318804) (lf 16040960209) (lf 16040960209)) (lf 10469851147))))))
set_option maxRecDepth 524288 in
private def p43134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c6498209057a41cc81350a5a0ca01548228088a1430bd47ed8248a13b1ed4379507783d2419433182a9194a0a8c6498055208a19bc335866707560f4483b8fb31771419684e80e320c942765ee86632136424c62680970cde19b484e82b720ca07840ee8c15186242940b6816721414296094806520aa428e0ad907f0da14196331909b05aa19ac3339064a1432fdc5dc80591fc9419683283aaa13f1edc371509d97ba198c84d9093189a03ec82a82d5012e0a2c3358667053a0a24632802f008641e461880a90d6a1a4c370909d0756078460a8129030542763319065213719bc336866b056a0ae405182db212d4116331866f0cda19ac33380d901ba037c1d58303208a0ad484cc2b9212f084414450458cc619ac06e866701be0eac1818ca5075a038406c828b0cde19a4089810f021a122c6708c4d07a22ee466d90550652018c04e8c7d057e097c82250958962151a3a6c7b50e991a7637186978f6e1afa004c1830dc61b9c34b869d0d7e1d7c06b800908fd424e0eb866b0cce0b541df83aa8cc7198c65b509182524202830d0610d89423e3358667075603d41d6849103e2035c82386eaa11b19ac334908b8142067a837c6310c4a01b403783448cc7418c649866b0cce198c03580e901d62ee41d5907d0776313483b8ca48cc719ac333906f20fa198c65283bb0756422606e830aa10f1a4c354807ca0fb19ac33381d7077a0eaa331d0631926198c1468c65051e2f748378c4d20fa2ee483bc063020e415415e809b20ee07940f081dd19d23054618903f210b04a4841c0d721031afc83fc6970dc6060a83bc2bd0cd6199c1d5832b06520eb460a8c7d02da41da83ec05520f70434044507983ba40aa83bc25f020e41540f886ef0d3a1c7417d506f81be03948318c930cc60b54652828d18ca0a3c5ee8055016e0b7c63e8209057603bc195906f182941ce03382490de61a4c354810320aa41cc0b6800300f941be02a8237005e40ac61881c7025241bc0d78c4d20e641d60448bb8a0e7019c0b6825f02b60924838c6d50f361be2837cc310252071c033866f17ee06d47da8bb902d200ec12f810320db056c03e906b8d9e41a63da86a8a0871edc3654663a08632dc1dd8ca520ba198c11c8c6504b20ca463e5043a08619ac33383ab20ba198c16f82d518fa329412c823918c9410e334883f01ba07740eb9042a0cf31341de8cb6a0cb0eec65b50638cd609060518240a0c3092482fc69f0df5417633489c8a0b7012c04447918f721e4282cc6fb01ae1a7c362504d8cd619a4826424185b60a1211cc239003e090282bc46f207541560de866b0cd206fc0e08c31182a414e050904c819b0344066905184120922827c54719d1409e8138c14a09b04cc0d1504b85ea412606b8717208f1ed435e50458cd2042c17a87170d261af406b8493092a40f2821c66f0cd225d40db81b500a602ea820c053016d40fe33484a1093a40f66698fe119b540ee035808ea073136c0a8503787a20eaa7d3c66d0c5a187402780510b09271e7ca865a8cc7198c33686690c5a18742c0857f138e181c2358a5c938f19b4303805d1f4e33ac31686250892334c2a090290b51198e4e386629f4f3e9c5dc503580e20f842175033804240c60198236a05f01447d346638cd2189430e86631501271e81389c6a05b0454044502b8cd619a4672c0a10345271e8148ce50c5a189460a8ceb0b5219a433389c709d213ac6748cd303ca29de25a8546938f29dc2dd89c69f33190c7cc5029865232da813c32b196d40960798542a04717c43445009a0121cb2810c219043618e280fc63b0a22198a80ec6430cfd401e803872ca0371eac80cc7b90e49405e34990158eca12fa809c6510c760d2c3325011897a182a807cfc700694036108805504751c9e0f683b28d4b1c9c1d986a50e85402e3dd90098f7a1c8a36fc6670c9a1a22353c6a70dbd401e3de87a8a00b19cc1e6500382360c2a800c63b0cc51db63de876c9fff19ac1b3836906320a0a7fecff70c713fee3d787269ff30c2418080f49fef00bc018856c9feb087c16e82829fe70ddc33a4ff185b60a027f7c2d905053fb631e84dc9fd70074018840a9fd30d9c1b580a304220b6c14142a184220a841404fe787220d9a7f2c06b1fc7045c0444fe1814a12bc1f4848e88ab11546c284411af9115622a8d89088a35ea7efc14b005e08f27eec2f71fb71bcc3da871686d719ac1b54fd981ba038429f4fd783c614fa399c7b50e653f5633383750ce93f4e07080f103f1115622a843f1b013f46038842a9f9f01ac08a808a9f9b1d4c7e5c79b0da93f2607380ed00693f1e10982150c713f1603884af08553f0e035811d08e2022a7e0c6070c1e0b5c7dfc4b901e93ef670f8def09d638627ddc1d90a7d3ee608a8fb783aa07e27dac1151f6701ac0444201822a01ac237808a83f7080406e81fa9f6301ac08b808c9f5f07640fc4487814a0f8c2434541895201c422f83e1085914f62a080f10a793eb60ec8fab8956150a7d4c06b0952119c2164fa780d60464236808a890f129c2434fa58952119c2154fa385ba0a127d0c65d1f3f15d47cec7ab0eff1ee43bf4f9b8c6e18a40ed81dd06853e6632e8f978cfa3e563d48f938f7a1eea284c6470a12197a7c8c13b03393e3e2e2850b0cc13e3626684cf00693e2e32f8613063d) (q (ReplayFast.packedGroup 6 0x2e8482d8bc6a28f048c0949146a2a719a433384f30a8e31e28a8c10b01ad453e18f900906ad45363de872ca29704740ff5149820603f485790fd1729451e83c8c1aa28b19a48a1c0a5091545060838103173944fe18f901b0cb944f604f80baa27707040e38c168e331c1438c82f6a27319b4304513789d22dd25e2c28d178944d601d807ca26718c4312907d068944c66398595199544be3db86b6a093412417b512d8cd2306c61485951fc2309a895cccd22363372894c055016d448604e912100ce078488d8c8f224f072c892d12501ad448603680f70216040c07e8c8b174644845e451258d821a6c37b824ea2471edc38251218096447e233808aa23b019c87f511b896a43d288ccc73175a43fc0818fdca22f06fc88ac0d70156444e35e87b50d694446036808b221f19bc025804d037143f625390fc8d47127c2518cca8d3f1d5c06b86a30d8d1a4e37986fb0d261a7c35487552185443636080d6a217035c35e86c10d261a6c35487512187430c040510981ae107436091078f4e1d42882c6fb0ee61d52881c06700d231c2880c203051143fe104824aa1fb027c87dc669091543e63188625068943de1ec84f3084543d633486670a8d43ce81582db21e300bc14450ef85b60a22876d077187143ae334849f094643a664d8fe11931439e2e783d909054136050904ca06f3f846674847a06e426c8318329108e3202872c6d302b5434e3348667093212946458fad191d42d6091812920f23072423d02906520b7c037866f0cd6199c04d8c95108e0f441d5833701ba06f40f281dd180a30ec85a90d302ce02240268bec979b309c7f08c28908f325481490370652426c16f866b0cce075c1d58337108e2f32871c07d0006056a832c10b09324332423cc05051e0b2404d806f20ca071c03280fd051e0eb4164809b108e438c07a84912199438e336811d0c15211e05288470b9e32aa832c3ad00de3084815908d003a00bc0fa8089046e315407e804320ca435605482f50d6e1c663db8718992b0ca464a50c9809a0222820c0a5094e03d281bc32920820b7c8149037219206f40f281e103ba075c86a50e1a1ae035a86fd0d101ad436e3d386d2a1ab027c8228c9521b6435286ec4f31809436e02a90d980de022285ac2c3180a30ec61080650252041c0ad90b521af1b4c3d386c0a1ab430460290d3974e019416181031876308485a816d025243463618fcb02b5433e8688ba6a1930b7c81b9041041e015404f904500de40a4337866b0cce0eac07a83ad07a20cdc83b90750516430412b90c9192a1244037862d0c4a169c2548427011a301403290cea1a309ac65a50cf858642bc866c0d70d8a0be4865c69f0e3d432660281c71841431e7d6860aa18b431461681cf17f143160e381cb1821430e003841ca183026404d8c1ca15f042c0818baea0eb083c02a8236a0830b7c04f904500de40a4337866d0cd6199c15890af07560eb41948337206e0f4407a907720ea41046408c05192a308416481c70132124404f80652096040c85f8ba6a17b30740e38c00a083325485e8c54835f027c0d79040a17b0a3464050ad8f6a1b3a83ac329215a012c83a50af85be027c822806f205203740de81e503c207740eb90b101360b2485e90af0652416c83250bd98a62ff460c8c3318c2041c25290bca15f40a416f809f208a42c4164809b03ae07840f281bd01ba19bc33682b1215e30e46018ca1094a42ec5d290bf809602ea85ec065210942ee032803d020205b4859c07d01ae411e82386a8a15f40a416f809f208a42c40eb81e103ca06f4078866f0cda0ac414683292166027c3348107215e42e62458c42a16f13cc0b050b38592026c85987170d261af485acc051966019425280d6a1670b2417b50b186523202373c79b0dcd42be33485cf14fd42b616f806f065240dc044907598aa419664a8265174d40de337866b0cce03740879036a0ab19ac333827313c617844ee49cf8cce273c4e985e1139941163358217051140a681481f6996f117c2064663875a07c20fbc1f718ca41948228c7d0cc6096c83a466383ee319463e820500ce198c145866f0cda19ac3338cb7018603440de9055189a424c65282b105b60eac855c3ad214142967ed82f4996f07dc6328c7d040a019c832809f208a198c3358667196e329416a829f1926026c16290a521560eac1dd82490dee1e9c83786c101ea124406b50ab8cc6419414f8c93058a026c03381e519d240fc854c0d70d82429e34d86f720a142968328cb7194a424c6269045020241d65dc804b1f6532de0fb8c6518fa0814832809f0cc619bc336866b05ce0ac416d8289005e41e4618809920ea41cc0838c4d20fa32da83ac66b05b6419404f8289004a4114248903f01ea07946745073857e41a60339061a0c2035a0fbd065208a198c15182a900aa324c652809b057a07dc07481bd03ca07840eb8ce9182a313481f8065020e035c360869b0dee40a463e905104be41d205cc09f0171419e83486f2a04f071c0ad41f7a0ca198c1548ca520e62ee40818063204e31341518c93057a4114335866720ce0eac0fb82df035e31f45fb825f20a200ec37986930d5201f465b816906563052833d02720cd41de0d3908ca0e7409c626906500aa3ed2813d07701d6409c8528bb8a04f41dc16f8c7d20ca198c1548ca504be) (ReplayFast.packedGroup 6 0x41ea112c7251736308409f91b1044a1f9460c822d0fce307c3f4c267185d1f9e035866f078e045c0da80891f4e26ea3f2c7251736308409f91c512a108963928b9b0cd624741128c1b0fca30648a7837d12a11f9603591b1045a09644a78c1f1f4e3f8a112c7e70cd624743f487e50cce255c3928b9b184204fc8d8832f06522fe461181cd22ca0e0c36a879b0e12254460c8225045209e460e91db842e0b6414449518cde476c7da8fe507991c96610834b027e46c4333866b23ba255c48e87e712aa1c943dc87ab239616ec135826904c6254460f8c191836094c18291db046d1c96187806323621c94397831f06ae0d6c112822904b60e0c1c2827918361c1c19787a717f21b4c8b251dd82d205cc5fc8c17065e0f1c60d825f183d476e09f866f0c3a18bc02e805509c606e44d651d9887a30928ebc6690cce14f28eacc110cf230528e9c2a901754746601826b1825411e06b904700fd473e00e804b03760682623cc4717f605dc5cc4c4782e205bc5ce4c0f981e311c0b68bb2a39b09ac61750c981ba03a486451cb8c8619728e4c1d7212641e483b802f003a426c11b51c7814219a433581a3033e19bc017801d025a08dc15481ba8d371a6c63451c597c20ef460b816706562fe28e1c6691291470686d8706a37f177c30447ad8f5e1eb28dec6c501ad46ee611904d180d46e6849909aa36f2fe48398bdea36b30148d9d04d184146c63348a2ca35f0c3c19051ad8512320a8d5c6310c4a0d228d4c3bb1841469e32585310cfd4696187831ea34732f424f8cc6a34302843358287050a00bc077902aa33f114c01f8080a33b09bc1e39077178a2f2c1488c52a337074c83b504d83b641328cbc0a10cd219ac8cb5199814219a4335803900762f3c5f79197825a06a40d041af821e06ba82ec16d02d22f8c83b8bbc939f0c3c1ab47bb8f7a1eec80e46cb8d961edc35540cd85ce18b4312905d2052211c06689cea1f330742e78c28819b0b9c82e8847019a31ac1308cb4a0bb033417390f920ba31ac12c825f18aa2e9c852c04f214943e633582e30cce43e41d580cd20de418c19b91970bfa095c24884ad097200bc83c90c1218a199c335833707560eb46028065190232b415e810b2199465e33782e707a2417417390cf0be6045407a801b214946563348667232319b47d6860ea1f30b8c066906305ce19bc334866701e206f40ee81e103ca075c2fe90c107a243e42d19191195232cc4e484a105d60bcc6028c2109e6464e0949158a32319a4526518f895a03d28c6c2bd057e319a8c0c4b90a8542d60328c8f190e42d40e790b6a2bb01945d18c91190e05b42248084819b0b9c066869b20ba45748c0832923122e848c5c26b18f5462602690a4a2bf128424e915ea3030b8c195907d065219bc0da8bff186a46045f3515d85ce41e4017801d065242945d0823722b709946275073825a41e2066c0cd22f60b8c83e82e70cde429400e804b009a013c8ae9079065606dc839915b17ca059c5fe50a580d619b404481190c1d41ce334890c819b03348bd82e320fa418c3379141214a007483c90c106564624839825f22d22e745cc805500b206dc5cb918182ce23aa852c32b20c6429483c90c122f60b8c83e9141019a46248c09072a3132e8c61b8c0104be05b447d507385c60afc0338667041241cc24885fd0b123f7487f50a5805e19a411b9169139103368bd82e320fa0afc831866f0cd2199c33581bd018645fc1d5832b075a44ec050902b033e00bc011801d025a06ec11b907b22d242940665187891e4616253860aa307310c0e08c0aa29f0c3c8a7518184be09845db513ba2762fe40df8bfaa2ff06f461b81bf038230748268c00a2fb16c47f09118a2f70b9c89c516582b604a40928be08e071ed43814bc5a2ca2f145e450118cda40428bcc66919123f84643517780ce0b0c854517581460b6c3358289040641ca8b9c2090b2a09428b8c7a70ded45be6008be9174645b60b4815aa2d7040c07e8b94939f16a44e7516984b2097c5cf516585260a3c628515d8cde0074025804f20f2426c5e181b718660a4c8adc25912b1455e37691558f4e1ab289ac669175a3f845d550f380ce097c89a469b8656211c87991550cda19a43338bff0d3607040e7915b186943ce33580950132026c60d8c6703ba43ca8aac0f702062e8403591548d37455c4238bff00ca40a48b082c301ae1b0434d86d30ea245746339165186a075c83e83bd22cf037c0ff516580ca45848b2816d02ce05bc5d08be718ee01ac026808f08d211bc7d98c7118de03740708c7b07aa454c2c58422a2cb451c03286690cce057429e8c7909e614c46388b8d1fc2173c639515d8cd6028c16d82850512426c00f80250422313c132907b1741455e4238bff00ca40a48b082c30cd6455c63380a305b60a141449133051600bc61a9079020e070460d80992091455e4238bff228e40a4161915d186a041c8ab516382da07c28abc065013607048b080d70d821a6c369915902b605b40b38ba117ce01ac026808901ba03848ab51618cd2127c251915f98e63f84638515d8136211c8a39029058619a433381d720fa037c07580f322aa455c8ae91590932129463a8fad18f1457633686690cce073c8add0c718f1456603280d721ae05828abc66922a631c47f08c730b9e28b28aac10301fa))) (q (ReplayFast.packedGroup 6 0x41340ef8c1124120774603922717fe476c60082c703a62fec08081bd00c6026c06b86c50ee61e7436087a70ea21af43da86a902fe1c9407880ef01d2038c33491d1218630542e78c0b091e00cc91592298b12095a861c0f101de018c33385fd0b4616246048c130892430a8e8d04d23a241340ef8c1124120774603922717fe476c60082c703a62fec08081bd00c6026c06b86c50ee61e7407780e924522ff410782570b1248ac60a8603245b1544606522b8cf217b2914d04d04d2304a913c1dd209a18c431282430691489608091411871488e07780e30cd641441249101186d41b603190e30ee61bec1248011000a41b2910d101191d438e03186b10dae438a90fc4a5207d48762458cd6a437310c7f08c40a433318c90bd1c3192148563cd8738a42730dc8e18c32a42306f48b1520f84c63312906c0d70d7a1ed438b82faa4170a7c5df52098cd212742508c0b1fc23022903c49d01ad198e0de80dd01de19bc33682b71866198c1855205858a082404d86670d861be406b82510b12178c2fe903f19d11a5e00b80d70d2e1a52901c7730e152fb6318862502e605b45f68c0502564806036816503c20d028ffc66b18a631fc84bc0a3212d47f616b85fca3f347e461851c38422470a8fdc06d03c605928fcc351192547de2478c9aa3db072404c91eca3eb084415a51f385a2319a8f8c06d03aa05928f7c6c708421d5e39e8756853f027c335829f050947b61c381810e761dcc374501ba396406c8d25113a226035a8f5c055054647a61088236a3cf1afc06b51e586a21a7606b869d030147861e3834ca3bb31fc1a88c96a3b7028c3964225844a0eda8e9c1110615470e33580a3053a0a1a4aac16912a9455e8ab81f0a36f018c07c91b6a37305a45f651b7815201fc8aa86b8a36304a40ad519d86a209da8c4c34d0685244608d8910988f199c33581dd17c30b541d5491183a640ac011802f209a028431886252126311c1a44725811e24445f091890e4a4134050866f0c62189433681d3205641dc01191b906921cb415a811b188f0b4c07a825717cb17cc31686250cda311a5f0c911011e028439281d3205641dc0178bde833f028433786690cd60b4c18580dd0222067c4a8d02b025a06ea488d1b117c23154047904d17c246c45fe8725014219a433581d3033e06945f28169011e074c8d08c51122246744a851b1811e411411b9189a09a18c4312802f041e41e41a4505d85da0eda822c0a10cde19a4335801d00b201540d081a303a606ea623c5a70952181a5f0cbe10e49303e1bf83b097c346c4114808f0142088c0e99077205600bc5ef866914fd2f7e337866d0cd60ae415b8b7f85a20a22396c66b23b51c96047904d0cd218c431286670e4a1cb41a58b7f03ba0d248e18b8d209a01cc6238c0f0cde07741e681df01e203bc3338bdf17f630f462481690cf22f8c5f08c4c97bf41340398c47181e19bc0ee83cd03be03c4077866702e605b45ef91bb182219e460a8be18bfa180c2d185170a32136c23a4b7f811e19a44dd89488e5f1ee439746ed80c604040e081f102b6436c37649bb8cde0284334866b033e40ac09681bb014e41344dd472d8e4a023c82680a10cde19a431886250cd60f441a1907303ba067c8e381bb014e1cb44ddd05d17be25560b98bfa8e5b18c4312808f209a0d0c8d8866b0c3a0df43338957123a0c3c1ab872d0f7a1ea44dd866512a926ee8e5826918a91c9604791b1238601cc82680a10cde187433486310c5a1894336866b188e303c3928b7f02e605b45ef91b71376300a5bfd04d00e6311c60780a10cde187433486310c5a1894336866b18722fec0b48be320e626ee8cb812d0692068c16980dd208a0c2c15b820f00b208f40a884db0afd1c961358c4b02da304a047d1b10cde26ec60f8b7f182e023c5cd825f1842306c194832f18460f345fc816d0e49023e4dd808f23122f825bfc08f17c22dfc5cd91cd80d601348164b7f9376307c8e691b09377023c5f089bb15e301ac0268fe293772e6c4dd91a91376023c5f091b10c621894333866b15e22fe41a1834906960f1c60b816d12ae24744aa830f06421cac3a487b3239609a460c8059041e0c1411b4af19376023c5f0812b236219bc318862516fe0d0460d83c704b6306402c814b036e027c08891d2937746c457889bb16ff0cbc6104af1a36247748f080771846018c5fc91ab02da0b4c60b811b06160a2c57881fe8d771dac39e86ba95e32fe40e686670cd6038c0ec9045185a307486082c723ca309c2798af1157a0dfc5bf51e58cd23f84614849d01ae1afc3db87050eba478e13c8015090547768f180630cd2199c335909305aa305c1d591dd020206f40f081e517f230b40b6807f0d521ed4367875b02be056c279800b0026309c7f08c29093a120a8f1d1b100f6470a8f0cc230e4b199c3358724a3bf01c425483e10855477601c803d1782471660c916582220aa41855129813e044415491288fcb424c60f42258f5a1d0a047c22518420d343f2808f17351f963f28225236225440b48bf9065e26ee60d89ad84c630ba4a8c6670cd6255c48e89210fcf0dfc8a747e5844a46c4333866b18420d340478b9b04b6306c194832f18462fe40b4872592ae24741bf8920811f04fc30e862f00d61c944d684df09c61444028808e8e4b01ac33781b9221e) (q (ReplayFast.packedGroup 6 0x49b40de80630132035c361879b0e721afc3db875d2412078407880e30cd2122c04c84a5037a49c493accbd24e7173c24052718cf249be1a8838aa4cf19a43359267187949b690481d503c2198c07786690cd6040408180f9020a305c61e8c4d18722f0c622829f21fa30dc933cc43245b0d44905c5cf1589482693280b70cc606f407780e300c619ac5fc8bff18220264931920924ce3004144803304222ff412d922d182a0b349369269020603e49058c02a4db03c407485890b2a10cc604522d816e198c5fc92651822038c078866b01de499c600828917fe08445fe825b2412498c04c81bd00c6199c2fe858924d649a416582bf180e300c8998603245a2fea934d0590495499e05b9265182248245ff92630cc62fe404c81bd01e203bc0318667058a49a460a85fd0b12499c12586fb0ee61b1406b926b820604146018603181949a605b8bff058a499460892090cc62fe404c81bd01de018c334866721f6302c2e78b8d0cf2301c8998bfb0202035c35f87b70eba1202933c263182549960f181e52355498e07780e30cd6080c104828918014986334849f0946486a92fc0f101de199c2fe85891fb6093a92ec5cf1905496e16680630206483292cc2bf01e203bc33385fd0b12092c7edcfdb05f5494e1829062a4a30a2461b49ad83b2079461e40b7a4a226b405b815501de494c1318cc52266312a92bc42d086a020292ac7b90f4a1862929c669141149460aa86310c4a0df41a4514784c6339a851cc2d03b2305a4d6c0b702aa03bc3188625186a44cc1a440b7816e428c4d691470ddb05b4376524f84be49361318ca2935b198c0de9219246a307c61083bb135948d60b681290dd94896031825b007a01f2902c305079946de1a88386a35b455438d512981de038c3358203041246b2851c1e902aa198c8eb81e68d9f03c406e84c485d719a429e40b7875a05b408081550cc606f403190a3135a306c04c91b10d9e1b543da879b0d6a1aa436191b701ae02dc627803d00fa09a463d40b782020374071806305d601f401b8039178e44a405b8c6905464632175c663183602641d6810101ba03bc1758c6922520c2c5e391c5851600e405451b78c6218948af91b6935b05b40808663037a48648e28c1f240a30648e18c1d058a26b4836520582da040433181bd01e203bc031866704b6081483690e3059a1dcc61886fb246947160de9219238a05b40808063013246c436786d50f6a1e6c35486c30df248145e592250072096c03e521982da040412f82bf20d94816031816d037a46c436a879b0df21b3c3da86a9020203c40778667240a4864836807d059a001401e9211246b09342c485fca433096c1319218a423324c8e18c64a40b018c0b681bd23621b543cd87090df21b0c04c810101e20374077866704120b1406b82510b120c2c2fe828b04f209dc90285e306a2079466351c582da04040de80ef00c6471404c91b10d9e1b543da879b0d521b0c37c921104be096c131922522ca318a912c1bd01e203bc33391ff04120b1406b825121d616248e8c5fd1949428e1d681e90cc619bc0db91d1238a026433781e90cc606dc031816d037a428c8e2521182da04040de80f101de018c333906d00fa0afc16282cd000a00f48ff824d053e16242fe8c92a38b05b40808663037a03bc8e2906d057e0b1460f829f1839471633180ef04be096c8e28c1ea1f703c407190faa3a3198c0b681bd00c6306c04c90a38252428a8dbcc7903ca0d22331c6310c4a41340ee834903a603c407780e30cd2199c8ed921117c648ec3314be38136025c04e8c371792322487e90448cc748448ed81d303ba06f40318663190630dc08091b717c6035a8dbd1db186e0b3c1608c9318fe180c822c55119152f8e8e881d323b630dc0b692352421255614580a88cc747440e981dd209a06f403191b70cc625540b68c3d17c60b1c01c80d70d7a1ed435a80a905160a448228c328cc746dc8e881dd037a018c33180032332056c16390e0a36f074c0398101228203e48db8c388cc7074c0398663244a0774331924b242206f4031923501ad492e16382bd192d198e90881d303ba06f40318663236e48d406b82c7059230f466392498c06491e2a88cbea46b47440de80630cd2199c36087a70da6057c298894a97c72f0c8cb8be2a36f05fc39281d3020204146228bc321fa48d46214663a3b605fc39281d3037a018c05380f9236e0a2c138829101ae1af43da86eb0cc641161079045046d46de07c921123a207740de80f101d2018c05491b70d721adc21a87a70f6e1b4c35f815f01ae13cc16382c91976331c2d18430a423476c8e881d303be07740de80dd01de018c6618c49191e04040b6809b058e491c06b86bd0d821ed43d386b50dd61b4c908815b075a0ebc001812519422fd41859197051602a45ec5247a3b6077c647809b23a2074c624816d01e2038c334924519ae3f842478ccf07c612542518cc919ba33a401f843d21fa2f6430191b7051e3282922c0f101de199c24d849f199e33a4921c5a30bf949062e78cd6a47f00e401d8bc7232e2f9a91ec063007e114c03f515f8cd2457a91dc49d094a128481f85fd0b4648e62458ccaa46f0b3c64952358b9e180c6265233a3b619b430485a3190e32646208cbb058e040c918c3af05f548be132826b18c5489e21e841ca3a3) (ReplayFast.packedGroup 6 0x32d283ac4a303b240da668cfe119ad32d6334866b15891c7e8ed90c1037a26b461e8c23198607549369085180d1bc62799158816f19b405b86088d5b05b48d846a38d46334c24d8cda8177330c0f18c06816f32d40f486630072476c86081bd01e203bc03186670cda17f42d1860f0e3e0a2c8a382bd051a0a3c37886ad03ca339c05b8bd9017643f43548cd70f6a49145dfc6bd01ad1bc601c8bbf03c60cbc65946ad8e3e451c147828b00721ab4135922f20ea2f6a356c71f228e0a3c145866d0072183c07880ef0cce17f42d1866323b643040de80630d5a02ec66886f117b6126c87e8cd88d5b1c7c8a3828f057a19b401c860f01e203bc33385fd03d2198c8ed90c1037a018c35486ad0f6a1e9c35e871b01ae48cc918849b179e43f465e4bbf82da2efc83a8bfc817703740718063010a01f4224803701762f428a3c03901e203bc33385fd0b4632d48ed8073191e32440f281e304d6430c6418c01246246b48ae471f8cda00e430780f101de199c2fe85a3196a198c8ed90c1037a018c3379147056a43f438f8c8f1922321c64481e504d6126c86190488e3f19b401c860f0cde476c8a382b521fa03c407786670bfa168c65a81e90cc643040de8063057a48840f2871f24120ebc6138c2909364332910c03901e203bc33385fd0b46198c8ed90c1037a018c05b8ccf19ae126c8245209857a19bc65a81e90cd219ac1e6871f23170ebc1a88a8ca28f00e465a81e923b6198c337866b019a0f34861871f075e27041358c2f147e324238fc03901e203bc33385fd0b46018c6618cc51976078c1358449180e0bdc0b6871f010a1dcc3584a3f875e0d4451f4cb5807203c407780e30cd2199c91d866d0c1214b40f486630072476c86081bd00c602dc65a81e72186035c35e87b50e2e48c41978ca6a187492c1608c82a107035c82486bd0f6a1c5c9188c83051a315a65ac039065200e429681e103d202dc8ed8cb5057a320265ac6630072476c86081bd00c6035c35e86c10f6a1e9c35487510da6430c0b691b118411bc68ed8c91057a035c35e87b50e2e48c46628329196902de01c866300e6433c197832903cd00e633181bd00c6499490481e103aa489c05b8c1b186a31b463c915f0132040406b86bd0f6a1c5c01c8c69231648c201cd20903aa02dc61a926518f21bc401c40b7a44e03c40778667007217f42c4920903aa499433180e300c619ac05b9083185a312404c8101228e48849388ca1075e4964101820924a149c6078866701de17f4334862d0c4a180c2d68cdd1fc2124c66b5147a10649948a35221837a035c36087a70dee03bc071866b24d243fc91052518512323a841d22701e203bc33380390bfa162490481d50cc606f407180630cd219ac9389083182e04045e6921b051200cc101848f24d20274614521ba18230741049268979b19a424e84a11799420e938922701e203bc33380390bfa162490481d5037a018c33480992106494493e9269093a128490d527d8206041461c86031889494607780e30cd6080c1049250a107026493880b7244e03c40778667007217f42c481bd01c6018c334862d0c4a19ac08085ad08263f8493e8203002208241449179093a420a93ed2690496125c24e86f319aa1ed430187172462326a938c0392412075412f82631896328c301855119bd02de91380f101de199c01c85fd0b1248240ea81e124ca02dc0de8063237630f48948cc301320404936920f24d149b6334849d094232f492bcfe11975489e01c920903aa0784932922705960afc61e8cc32492325a913c039241207540f09265186a31b463c82c118d21bc6301855118e900e690481e1007208c611882cd059e31b2118cc7d0596331a01cd26d241207849328663037a03bc07180630cd600e463e8c31198e33a481f809901ae1af43da86a90de2489c6498289050a080c108828b18ca096c01e9269010208c42da8ceaa44f198c6188099037a018c81f922381ae1afc3db92138dc6221e1a88184807349b490481e124ca198c334803918f2330c6168887191e0d44909849f094640de81b8cd6a427221c64782090cc630b404c81bd01e2038c031866901ae1afc36087b70f4e1c143a8827b0b9e335c7f0848f199e0f4c1f185951993489c66448878cc630b404c81bd01e203bc07480e300c619a433582890066080c108848f18c2335c12d803d093e49a406b85890b2a1af466787b5244500e6936920903aa078433786690cce00e41e69213110e495c61a8c6d18d2496e33c925aa4af03bc938925704be096c8ff52718cde07840ea83cd01de038c33486670cd6080c1029129051247fc33c8c3724b70ebc57c5257894a06f4031809920c1221e337920903c207541e684a50cc606f43338c1b1846305c60f867904be0ebc443925aa42748240f081d50072129433181bd013649c460d8c23182e307c12f83af24b500e6252926d0cc606f407880e300c619a49098725183600e48608c1d21f2035c2e78fe1091e1b048968c2707a60f8c3d38c250ea2489a01cc663037a03c407780e901c6018c3358289053e470c01982031782306404b803904b6035c93486bd0b1216543da8c2724471aa492b5213894a49b490481d5037a018c04c80d70d821e9c37b92710a9630d4909825b244549ee2d48430a4f319a43338c8324ef19e45c45271894a)))) (q (q (ReplayFast.packedGroup 6 0x491621a842aa48745e424f8c92a477442c921522f81e203bc33490fb243e333c9228cd0a1f740fc3018ccf092e333281ec669207942e655f80b7007203c4077903f0c0633266678c410aa2333255fc6630072476c86081bd00c62afc66490b91862307491782c901ad42e687d90b8a46f04a460050fba47643ec55f803923b619a40f481d7135a320c6639237180e13cc8eaccbd0b9e2dd285cd23b21f6332455f86630072476c86081bd00c642e406b92470cd2199c0f391d5205142e691d90fb0cc600e48ed90c1037a1afc3db86e3030604a485c8c06a48f0794921cc830592331a91dd0fb19922afc331803923b643040de806303c2320c66382c901ae1afc3db875d246e48e68738cbca46f198c01c91db218233240de806321f62afc6638c830592035c07880ef01d2038c33490b7891e42dc1f18cb8a3ab0b246008c8f09e62dd42f38b76a2bb430433486670cd645745648187025247528aed1f906a24572919c4db0a2948be6648abf0072198c07880ef01d2038c3349209091e42dc1f18c24a453136c28d522782d205728e8c06302da057287dc6630072476c8608cc9037a018c55f910b01ae1b0c3cd877121f6324c8e88c3723ae152c64750fb957e43ec90486630072476c8608cc9037a018c88580d70d7e1edc3828351245209dc1459226a4532afc01c841301de03a4101862d0c4a169c12b5227957e43ec90483510cc600e48ed90c1199206f4031910b01ae1b0c3cd8739016e0374077922186160eb41c35085a10a304290ec6690cce19ac56452098072476c33191f78e4a47be87c8c30a3b3173c24149b78cd2199c33c89b6a3a306f40ea81d922bb300464784f30a6f19e429b510b858e48da85bc6c10f4e1d441e9803300c610f4914841c99932afc25184a123ae33a255fc0b701e2038c3348603157e126c24a848b19a92afe05b80f10cce03bc30185fd0b1200e433191db218206f407180630cd22afc6648c9119be0b1c22180d70d821e9c3a8848b083a0f6466c4cc9957e03c433380ef0bfa1624331803923b6038c03186690892442c66490b70842107427983d307b2123c60581d5188542de86081bd0ea21d4c3d3879b0d821b5406b82c7186e30740ea8c01025242da664c06301e206f401c91db0cc6430407786670bfa162455f844922ba07646648c8ea2bb442c03180f1037a00e48ed8663218203bc33385fd0b122afc2248c3719930b1c06b86c70eae3322885c06301e206f401c91db0cc6430407786670bfa162455f84490cd2442c66487510f4e1b0406b82c70a7a323a664c0630cd2199c20e83d90a7a3322885c1e90072198c55f837d016e180c29681e70aa20cbc656507f8aa230aa55fc0390cc62afc611832918412afe05b80f10cce03bc30185fd0b1206f483f8cc519be075c0f081e50886312c6098abf19cd41fe078866701de17f42c486630072476c86081bd00c6112488589ad22ba30f40ea8c07025213cc210907f0e9d457601c832903ae30ea4d6c9ad1986075c624510b8cce19a429e80392216330c8a3c3291965442e22480b701e2199c07786030bfa16240de924703c2442c55fc129157d442e0f480390cc6079c85cc32918092afe031816d217102de01c8663037a03c407780630cce02dc60f8abf192e075c0f081e5108e30e46018ca10bfa40fc0b681290b12328c64c8449094242e6279815d1f9a108255fc039016e03c407780e30cd22afc8758ca5207e326424d848b19352afe01c91db016e31fc3318c1f06a203c407786690cd62afc64c8fe1193640fc9058ca4a07f199c9214c3f86a2004c0c34abf8cc600e48ed90c1016e31fc16381bd00c6035c36087a70ea203c407186691946112455f841d07a60f648fb4abf81e203bc33385890b16474238fc4f30cf22afa05bc6630072476c86081bd01e203bc07180630cd2199c38f85fd0b12168c61f82c1016e07540ec903f01ae1b043d387512172434c6738c1321ee13cc66c842307a6123a869c26b089232d285cc6630072476c86082c1037a018c06b86bf0f6e1b8c6138c871812428e1a890858252061a83ad145199540fe07880e30cd240fc667849d247140fe07880e30cd2128424d921c816f30fc16080f10cce03bc38f80390bfa168c2c480b70cc6476c86081bd01c619a46258c4104d6112465a849b217132d6031910a987f1c7c01c80f101de199c2fe85a30b1202dc33191db218206f403189ad187e30dc61e8c4b1882312415e81e1089212845fd80d709e647ba61fc0b7135a1c7c01c80f101de199c2fe85a30b12198c8ed90c1037a018c0ea81d7180e430c6628cbb1986112427984a10d3e108238fc03923b6211c86180b70cc643040de80630e3e30fc6188c4d23f207540ec8c1519d204a481f869c987f018c3318039016e211c8ed90c30e3e43040de80f101c619a465a90850b9e41d406b86c10f4e1d4461f90d3182e428c61481d51fc2123c5fc8c2707a60f8c27991d9083530fe83a80f101c6018c33486790bc233240ec8c431fc2123c62083d307c6107421e8c3e999303c407180630cd2335c7f0848f199e0f4c1f18cc8a0eb19a493084a520e9434e1a886630072476c86081bd00c6035c848c6c30f361ce41c55085a18206f461b8c1d21a6075406b9091180132d63348667011e32d461b81d9191e19e45c64cb586a2) (q (ReplayFast.packedGroup 6 0x180c2c4929519bd4b0e16b871ea07312ac25c8ce098ef029433484b1091531be01c90f4989f028c35f87b70d2a1af43da86a90132018c3358289003e00bc1018211189e00f413280170102049c223843d17ce31dc81c8c6ea513028c03180d70d821e9c3a880390cd2199c33585952522151c07984ab051232741019288a583018c2ca825b24d14afe16780990392018c06b86c10f4e1d4401c86690cce322463392bf14ee321a95fc0390cd2199c2ca92911f56322a908c6c10f4e1bdc64980a30e5a31f41be823100c6484412d820504914af695d8ccb190e124c55f8ccca577104c24d849519122afc66a52b985820b2c63452b78cda0b748ea860ea54719a433380392301198e2098c89157e198a933c6690cce46028a3cce9228e0b24251809900c608249478595256e49a2808d267013207241a89010a4cf03e40829266a02319a405292a320224aac66e52a38cd23f846748ccf09460b2403180d70d821e9c3a886f7257201bc361879b0e721afc3db870500720b4c9538cdd25464a4c2c48257040609ec2f0838aa547029433492a2a57333a41648ccf00c645cc63c52b784be328295acc7919d218b4312866b199e2b362d8859515990a7e168829ea28f451c63c528f8072199c33582d5251e0eaa17ac0990072018c333866b01461cb416d906318f20a241d5828b059a080c10883ad18c2096c12486fb0de61dcc3da86c50e2e035c17a81bf1942424c62452b381ae1b043d386f70cd64124145828704060922958c0a50cd24a8c94952af8b1631ea956d2a721263112955c4a709151a6e34d8c6aa54f029433492a6a553129c8a252a7894e047c91bd237091d4a9620d92a387a61232663d029198d4a8636990b518020cac640529f8ade08ea848c67906a2072c848528181ae1b143b9879d0bd928fe08081032502310a436cc890cce19ac1a8867910da21ac07a811f147d2b3e2548ccb0cce19ac5f28cd90b162b3a94eccdb0c5a1894333866b253945de12f9176a53b16c48988acea50f4a1c66a529b8cda181a94cc4b322894a5e081849b21a53f6e12f8fdaa52b098c93452918926018c1ec9290a4c3199c2fe85890926041404c8063058e035c35f86c10f6e1e9c37187510dee30fc9498ccf207e31e49308ce6a527018c948c44308393f6e7ed9050a51f0eec659442b80c619ac396828918f20844165842b18c14a3608180f917954a2e08184a10b1e434a05bc0b701ad4a2612f9268a0c3097c83052878aa2310a942c66d0c1d4a0e7fc83bb20dd4a068498c9aa4fb00e4256860323aa19ac64d8a3f19b209ac93e880b01e949f664d866f0cda19ac93e51d58cd6028c144802523a949f604f8bd5056a0a3c41b4a3f993632241be866f0cda19ac08e811318860f345ea82b5051e28fa8eac66f0cda19ac0518285051203d410891d4a4c3098c87f5237804e03d2917c28d019948268a18cbca3ab044c15c4cc18cd6028c16e8289006619a4259848e8cc7018c3358c8919aa028c39682dd020a198a55fc4ad0c5a189433380a30e5a0b7438fc5ad0bf9198e144844318e608441658c5b0857035c12d803d016f1b048aa80808073198c05b810301f2041401c8c1f178230ac87e8603241100e605b8105020600e407880ef0cd219ac55f81d703b21c7c8a2921d085633046618cd7245a33a2660c6670cd619a46609137959214c455c4cc1885603bc0788039016e040c082871f243a451455f81d703aa19a41a88c07198e32f42e791d5226e33028eacabf03ae03c405b81050e3e10ac1a88cbf23aa32ea215c0ef01e200e405b8103020a1c7c90e8abf03b2075c0ea91db01d219a43338c83190e30046478c93191619e45bb84e9191a119458f842b07c232142298c90a43b40fc64c86031999475606e92608e3f2afc0ec81d703aa02dc08280f90072476c33486670cd648bc91b91d506a22b1455c8ac924d6173c33c921d0e3e3042935cce909e630528eac6691986301c6638cbf179e13cc87e91d4a46f19a43338c831802323c64984f30cf22dda38fd2370e3e499e5ec90fd19b91c7e333866b0e3d48de5ee90fd19c1487666d8cd70cf24872917cabf03b207540eb80b7020a040c01c91db0cd219ac93590b1245e180c8ee90b9194148be334866b197e33741a890b989e62ae2858cc7f0c06322a55fc0b7020200e455f832918752afe05b810101f22f0c0828c4521fa00e48ed8c37157e499c6264abf816e040493e40b78072198c07880ef0cd22afc05b8c271fc240fc90440b7957e02dc331803923b643040de80f101de018c85881d503ae0764923922f01ae1afc3db86e3030642e491b50a3982a428c66352719812321c8518cbaa173060c0c2812906a2301a858d1d70072476c93890b901de03c455f924720520b248585271a17200e405b8abf245e198c8ed90c1037a018c06b9271065207848149283250230ec3348fe10cc600e48ed90c1037a018c06b86bf0f6e1d7435e87b50d5230140b6928523b232aa942c0f101d2018c1e98007085610d403f5283957e32a2940c03924ff476c64052718d7e1edc3ae86e3218206f407880dd0cd206140c1801324ca0d4465d8cc71fc2476465e5265990e30dc64785510a9e322c646926188ca1312928c67924811b1e36380d6a48f491c16382c9197640fc6635247a3b6320c643903f2215) (ReplayFast.packedGroup 6 0x33a4251849f19a24c123b8c4910cd24b0c7f0860319ba127466a45378a6e10ac63786690c5a1894333866b01ce03cc25584b5097212c481c92d118ea33542d88595170e2b0c5c485cf06fe4afc57a8305050914de0e4842b013200e433486670cd644048e2853718f231d463e8679023e2b2446788d301ea0d448f9453783920264031842b2202471411880d70d861e6c3b886690cce19ac94a84131fc2484429b8351158a4944564453780e200e429b8c8d99ba323c5c7c11f18c514de03880990392471401c86690c5a189433386790a6e234c97c80f505a2322c5c7843524f52e3e33486250cce2c7c2328c8d200214145c752f982fe19bc088811b255f06dc4db52118392026403180d70d7e1edc3ae86e3242240f461f847ea52b00e4334862d0c4a199c33585b1260a4a542ca88bf15862e241a8867919b2323a94ac6bf0f6e1b8c0e480992615471601c92c305ae01c4301921718ea322c1658209252944060e4842b0132018c33486670cd6039c07992f90462035c35e87b50d6a440497984a919ba338433c8ac906a2322c96591c505094406334862d0c4a199c20985b1220231e463e8679255e2e22880c1c90132018c06b86c10f4e1bdc07980e70cd2199c335930d0b2a2b0c5c483510cf2323c8808250a61b072404c806301ae1afc3db86e32617221c90852f9839210ac04c8063096612b425b8cd518ea33341ec82cb01ae1b043d3875125f210742248cdea5f3163c66f52458f6e1d72631c0a305a203d24aac35110b910ae8eb809900c619a4215895525f6318c6618c6d1976072c0388fe1197a4c2c11880d70d7a1afc3da87b70d521d7423f83d3248a4be2985c03905ae485c6628c8308b20b1498052fb8cd2125c249903698c72554215803918c608c497d9304a613046c07a52fb8132072403180d70d7e1edc37181c901324bec44380710d7e1edc3ae80990072336423f9178a5f71afc3db86e303924bea982c6690cce19ac6678cd30cf22b244678351190e3366168921698c700e433486670cd64b0c16b85fd00e23f842c4921718c6336463c8c6706a244da66cc1c90132018c16580d70d7e1edc3ae930108b211fc66c530180c6405e06b90170d79420603180d70d7a1ed43548081000a49a2631c1c90132018c0098c6318ce420416380d6a42f19ac051828522bb0c1c07a508181324202631c0150392026403182cb01ae49a435f826304b61edc63186e3187e485a4aac42b0132018c33480e701e612448ae8cc31976072c7f084b7197a08c466380d70d7a1afc3da87b70d6a1d7423f800712aa49ce9398c8292ab19ac14f828512aa2f3a97cc063000e483c040515d8856018c8ae929b897a4a6a979c6690cce19ac6678c7119a619e45648351190e470c62c825b146145760e4849101e6039c04c866b096612dc6658c710596035c35e86bf0f6a1edc35a86e30eba11fc0038c3f190e0a7c142895517a110ae04c80630cd218b4312866708261254221842b258608c42d8915d198631b466381cb0b2a035c5c486c10f4e1d4429892f8a2bb104c21592c30462110c24a809902fe00e403186690392035c35f86c10d861edc3d3879b0dc61d443b892f925e6046c98080a5091e009c01880f505a205948ae53018d821e9c3a886bf0f6e1d7431284130c5a16c424a809926024a4c982847f22614c1e633829f178d4c1636087a70ea2125431284130c5a16c49809293260731f42c78ceaa60319a433383d9082e335c93b8cdaa5e7104c96186c10f4e1d4435f87b70dc6072497f849525f64a4c2ca92f2a5ff33a497ec55118994bee04c801303054be6209841b08420f4c1ec92db2262336a215c443092a104c04c80630cd218b431286670856330c63681cb25f2331c11885b10b2a035c5c486c10f4e1d442988420a5f3125404c84b3197a0f6497b92910b1e331297bc74f25df1edc3ae847ea54b2f3c14f8c828857110c24a8413097a026401c806303924bbc11884bb01ae4a9421580ed01ce19a40b28bfd80621232215c0990392018c06b86c30f361dc435f87b70dc603cc073817f0cd64574935842b23860a242798bfd04064b045ff52a58d821e9c3a880e708861254031866925494bbe977803901c218c431281ff078e0d0297ac0630d7e1b043db87a70dc61d44331841aa5df072424a809900c64bbc06b82cb25e731e42a88c34a5df12cc0768443092a00e403186bf0d821edc3d386e30ea2198c20d929325de304e609858f18f213cc5ff4c1399ce13cc60952f181da4bbe0b281c90132048c0c146638392026400983d9030e0d4433152ed8cd2150a975c0d721ae0572974c0d70d7a1b043da87a70d521d4403f800708354b8e334866725c54b9e31686250cce0aec38f52e587a60f6496d8cd4a5c732fc7d68c3ca5c305fc0df913b066e30f296fc111259d4ab616a92aca5bb19a43338fad212632fa96dc66925b3029424752d7a0de03d296ac2c3059a31a2555c5e115554b4e88d8c40a5a312ac25a8ccca59f01bc16980f4959b335467085cf15994b36334866718723eb464e4bc38cd2199c9658fad186e0a7c5e152cb97ae0a7c64552c999260a7c5ee52c38c5a189433392c2959b104c31686250cd62b3463a52c785c240fa962c6690cce00e42488542a49f018c2c4924f24d1464e0e4809923254a5603186670bfa))) (q (ReplayFast.packedGroup 6 0xb4c8ed80990072018c33190b12476035c35f87b70eba3104808809900c610ac8ed82d30916198c858923b01ae01bc01c86690cce19ac3b883511592217433c91f381ea047c67050b185ce018c33385fd0c0642c42c48cbf25ca337c1638449221120fe25c84ad19b9198e245842b05a6476c04c803900c6198c91d80d70d7e1edc3ae883f1883320c65f8cc7254e48e241fc09900c6035c35f87b70dc6221c3b8c6bf0f6e1d74245842b05a6476c04c803919164a9c23f8c888cc702642568cbf23e6322a245c42b007219a433387710916072497090930a8e2302245c48b08561dc4331832918de32ca331c48b242210ac01c866705a619ac1d587710cd244dc9418305119209cc41f448b8ee210ac01c848b0cc6310486e8cc3223632ea8e2d1c5197943768ed80390cd2199c2a390b78cd219ac6678c8f19d23f841a8920b19ad31069638c6f199d198e04c80630ee210ac169848b248e035c35f87b70eba476c334866321ba320c6638cbb1fc249d2331c77108560b4c8ed806f007219a433592c71976321c2a8835118822174984448b8ee210ac8ed809900c6198c245923b01ae1afc3db875d2022320c66390e7228a32f2808c6bf0f6e1d7421591db007219a43338547013233a4647901121ce335a245c42b05a6476c6378cc30cd219ac647926106a2122c66b46638ee210ac16991db00de026403186690cc648ec06b86bf0f6e1d7486e8c83198e439c65e80a5216d43763b8842b05a6476c037817f007219a4333866b21ba046c07a885d11a619e48fc50dd8a5a10ac8ed86690cce19ac97f8679159230ee1a892508cc71dc421582d300de00e433486630aa230f408d889701e9198e21582d30ee2199c2fe858923b601bc04c803900c619a43358c3b023603d4052885d11a6198c1c180d69877026403186690cd6154457a8c3701ae0d44331848b90ba122a3b8c42b23b61dc41be909306524b8419b90dd24ae30ec814525d98121ab46204c3b8132018c64082c901ae1b043d386d3180a46c40b68c3aa4af12dc65450dd8ee210ac333833706fa424c970832923b619a492b902921ba14f48a3521188560ca493f5147a28e323a86ec4430132018c92882c901ae1b043d3875121ba19a43339210a4af1dc42158329097232cc3b8842b0cce424c1be92e123b60264031866924a2495c06b913704ea2e342988b74a26f19a4333866b226d495e259877108560cdc1be909325c2018c36087a70da6495c6218c0b02da04a4279815ca4af1afc3db875d013211fe1ec847ea4a3154461b47718ee24a6a908cb75084217845bb47718856476c04c8063097212dc46087711976321c8f9c351058e32b606b8ca78d7e1edc3718184918307240e58cc28ee3026403188c101ae1dc465682c7194d32b621591db0ee23202460c771097210ac8ed8cb30966110c6408ca70cd2199c33592f506a214c45644771896612e4070842b05a6476c037809900c61dc406b85f304ae0cbc10788c10cd247cc1638c07198a32b462b51f38cd232446008c51195b13cc1348a1e95eb30f41638c368ee31dc4215844300720cbc57a8c6b878e07fa57acc3d18922fec27992f48ee310ac8ed809900c61dc406b85511183330c1638c8e8ee310ac03186c10f4e1b4c19785510d5a3042331c6c10f4e1d4435f87b70dc64a449498663197910ae01c842b1182124457a8c6b2586446c3b84c6b85aa40a490f84a3093e44ac95386a32236335a57ac491092a43d497d48c1885619ac16a80390cce0eac1dd906f0cd22bd463588c118ea047c953860301ea31cc81480a31192173c63348c188562bd463591f3205219ac16a80390cce0eac1dd906f0cd223046548cad1fc2047c65580f5014623242e78c80a3e719ac16a80390cce0eac1dd8fab8c0632b2460cc6b15ea10ac33582d50072199c1d583bb20de19a4316862508264b0c81485b10b2a32b4460811f01e931ae57a842b007243d45f68551251d0bd617a8c8e97db00e433382d50cd60eac1dd909318752bd621580390cce0b5433583ab0776424c57a81bf18752bd657a842b205219ac16a80390cce0eac1dd8c6b0072199c21582d50cd60eac1dd83ad2126026403182cd01ae1af43da8c3b0dd62fb40f84af58072199c21582d50cd60eac1dd84ad195a10ac84984b91f5612dc33582d50072199c1d583bb15ea32a27d5c1cb037e312257ac42b0cd60b5401c866707560eec63584b9085619ac16a80390cce0eac1dd8af51965312e162905095eb10ac25980e70cd60b5401c866707560eec04c8af5058a3eac65583d918964a427d5c66b0b1e0c141428c909897026497b4af580c6035c36087a70ea21bdc57a9293002a094257ad0930a6f163c2a88c4a885700e4334842b0a6e32fc08f8af50922180c8d1910124ad2bd62158537197e00e4334866715ea3eac6614af5885614dc65f811f013200e4031866903962bd43018231198e035c35f87b70eba440465d80711fc232f48e280f505a249ca8e2c669014649744645101998e31b4334862d0c4a19ac20985950b6222fc4608b87158603d41688c8305fe09cc53e4af5885614dc65f8c6d0132018c25384a9095a32f465d8231198e0f642ca80d70d821e9c3a8841d0892331229bc42b007219a433385370922151c57a4cd18cd212448a186a295eb12443348771243e) (q (ReplayFast.packedGroup 6 0xd44962826f0cde19a4336866b19ae43f415a8bd9207b0a3c5224c778856061401c8c77193243a424e91c498ef0614215849b0942326c63b8ca097b70614215803917b6487c62786632142128c24f903d206f19a481b50a18cde19a43338cc7192633a4051872d1f5a31f41e68c4d04be0ebc4f64663830a198c3348ce1093e33447f08cd4989f43ac6524bdb830a10ac3b8c0390d361dc48bc849d2546323a3b8c4a1257631dc647469b89224ada17acc9d18fe0b748ea4185885606143b88c4f2052211c0fb82f50d361fee03180730cd218b431286670cd627645188a2d0bc209cc2e7917d14550bd62158771189e211c0fb9029030a198c04c817f0072018c334862d0c4a199c5ed82f51946319c12f8a31145a178451585b1082645e489090bd22490bd633181850ee22f6c2158c4f108e07dc814809900c612ac3fd80d703960bd23fdc0390cce1dc433580f307560eb4331818517b612a4255842b189e211c0fb86c10f4e4a8483a87fb18e141d6031825f20e92f6e64582db17b5313e3b88185085600e4039866f0cd2199c33582e307564a142568c4f00de0ca41e890cf1042047407a4c4f8cce1dc4171842b007219ac0c28c4f057a428494284ad07560eb404c806318de31ec63c826b03964832850c185189e0af401c86670ee24186335903f85c60eac1d68fdb80c63f6a627c0390ee20b8c0c286630856018c5ed84ad2532328c6488c4f207e0cdc87a8c87089242d2627c185007210ac331877105c62f6c2568ca3192209ac33385fd0b124a64644809902fe018c316862518ce31bc2d6918d224a44848624bdb8072199c33583ab075a018c64580a30e5a418c1448c750516080c12f82bf21412f4605292aa8ee3313c33191dd0132018c0c2842b0ee2476c86180d70d7e1edc38286e30cce0b848308bd1197e12b42fe92c70b1232ec8698cc497a30b84037842b013200e433486670cd60d4442e8187002209dc1479285095a4a642fe80f524fa16240898bdb258e4a5c5e8506185c2476c3338c8b095a17f49638589190e434c64847718ee2313e21591388ff703cc2538c4f07b231ca3b8c66323ba0614215809900c641843b8924b01ae1af43da86a90ff6451c65d8c6d04be082492785411972467c66251478132018c91147fb8cc6477404c806308561dc492580d70d821e9c37b8185228a31d23b8c66323ba41843b8842b00721fec95b8c828ff71fec33191dd20c21dc40c2842b013200e403182c101ae1af43da8717228e319c12f82fb24620eb48a58c36a3bb07240df92e311814186830842b2496061404c806301ae1afc3db86e323ba221c63651dd8d821e9c37b8063228b097c8285061882606143fd84ad157e4b9c64181c9228a112464847fb830a198c3358c75191632fc16580a305ba0a240e4820320c10616331842b007219a464e81850ff632944238c69192a326487491278952328c63f85cf249a28b2651c2db23a932564238c69194a19bc334862d0c4a19b433584130b2a16c45c38ac31456096c64a826f0b9e09cc64d8a7d21fa0ad264acc7f05b647fa3fdc1850cc610ac64e80990072018c33384ad05c6328c8ea85fd18fe16243fd921d18d231bc13182c5224e32823fdc2e3095a199c2fe862d0c4a104c64a85ac830b10ac89c842b192e07240c291db0ff50616331842b193a12b464b81c9013200e403192b901ae1afc3db86e3256e47740c247fb8ff631fa874c66921d11a6e12f869aa38b446c65050618132018c830514780724ada42cc6790b2a2e223fdc09900c610ac92580d70d7e1edc371826f007219a433591dd10b2061c09181290ff5451604c806301ae1b043d386f70d7a1ed43548c6704be02040028248a16b104c6478c8918020f6485a84f30db21d5c20d50dd992e404465241f784624b540fb507581e6039c3358289050a080c14590a0919346341628c688ff705946014663897a122e942842b807219a433382e7085601bc8ed82d30916124433187fb243a41d4663849f0d5a047c07a88d30bca232283ad21f007242dc81ed11b19a11fee331849105a6104c24d86ad254e180c35146ada28a3352331c491092a1264249903d258e41d2245c42b0916198c0e492e121264b744604663891610ac16991db00de0b9c04c817f0072018c33786690cce19ac33190dd21260eac1d68337228e487481491c50592035c36087a70da61ab408f80f5013e06dc3fd51c5986e48d460051478132018c6208fab0592035c36087a70da61ab4254925c8d5b018c62286ad18194376331848b08560b4c8ed806f05ce00e4858921d238a43748f99146a38b32fc663811f254e471407a51f38cd219ac1a8901110ba47ca8a3c6690cce324c6418c8b0cf2047c46980f4a1634b443b88c411f5642c480890b6a16332fc2548cbaa02319a4333866b06a219e45644fab8ee233842548cd29883322c2548c868ee312b425b8ccc8cc7122c21591db007219a4333866306521dc47d59029216231042a391468ee3198c21583370916476c04c80630ee240a48588c41228e12ac2588c8b19aa0b2480850b18cc610ac01c82d3066e122c8ed809900c6303460092a70592302c808c0d721ce491435f4c41813219a4333812909e62dd45bb85e722b11dc604c8669095a20fc6458c0d226e04a42798b7504ea4562331c48b0856) (ReplayFast.packedGroup 6 0x3cc07381850e4a00e4334866b095640e42588c2b19aa068c2e7802f0512322a5bec625070618b420985b1194603cc0c280390cce433c9538ce1185631d466e8595209a19e460684f316f9433e0c2869f070608c43188625219e434e8268348a19f124407980e7030a1c943358c31183630a487c809d23860a7c1448c191782080c07c92c0a0ff12440c2872500c641fc04d80d70d821e9c36990c50b9e302c8b68bf2a18b018c60a916d17ed41fe24880f301ce018c03987fb013a035c86b916e99a3110c082849101e6039c03182f50ff6302c5f9809b007605a48234ca387064a6a609d04d23552fb60e68c1518162f5e2e78c009593313483b8bdc9293324c2ca8c66904306146188c1b0b2a104c312862d0b620b3c08284bd0922018c333869f097630b433c88e101ae1b043d3875125610e0e0c280390cde19a433582d70c062e241c18c23197e028484681a3004604b456481852376308c334866b014200e40d1812d17de05a48cc8063092212cc25c84b7197a330c65d83d912910e0e30182d7030a00e433786690cd60e0c5eb838300722fb44108ca32586304c88d92fa9947061401c806f258e4b3c7fc8c2702360c1c0cf4c138cce0b5c1c185fd0b12180c5c481850072018c3188625258601c488d92170d3e0d248268c1b185e0b2c131921a9043180c20992c318de20825f6c669112d20860c2806f00724b3c7fc811b060e067c378cc2d20fe305a1c1c6031712061401c86690cce19ac0738491096612e434f88210de230ac41f8cd5209a068c04e8c0d024613cc5bb8ab907064562410c18509721a7c25b849101ce180c5c482d70072018c334866b1042309c04d82c7209a068c06b8c09024604b43608bf10f4e05a487246f1830a12e434f84b30922039c3018b8905ae00e4334866b17da1fec6148cd701360b1c3784bed97da476c0c284b90d3e124407680e70c062e2416b803900c619a43358c13209a068c0178123025a095c2c4929105ea1d4c163879b191e30045f486d5192b13cc9134c1397da476c0c284b90d3e12443018b89183a0b1c2154bed830a12e434f84b30922039c3018b8905ae00e4334866b17da31cc3fd8c2919ae0b2c04d86f097db061425c869f0922039c16b80390cd219ac5f6904d034600bc1448c13058e32361658c6698270f6404e84430c062e2403182f501ae1b043d387511826106a5f6c18509721a7c24886031712306c16582f517b7163c6174bd798562f0e050908d0346008c0968ac9959203d25c4c1850072040407c8105188a2f5c83b8c2a8de341340d18c0b02461bc2564c111023606ea4a4c44309e601fc20d89198e9a1aa2356c185007219a43358c23190602843564821830a00e4334866b184e1ab464347fb830a00e4334866b18523224356d0f103451a7e0e681d118224134616442b813a110c98042f580c6027434f9290830b00e4334818501ee0404081810505ea10ac9468c39193a027c87e8a3f091640a44238c9518d2449c64c448b85c612b483e92d688570bd40c2810117d90bd60c281050206040417a86ad08564b3486e8ca088571ab401c8185020603e408282f5091619a421582d3254e1fec6638cbd0b9e28b40c286ad05ea1fec6638105007210ac169810301f2122c9538cbd0b9e19a403b89488ff700e40c2810301f2041417a848b08560b4c95386ad01ee19a43358351158a217496784ab0ff6404492047fb8072061408180f9020a0bd424580f7085619ac334885d259e12ac89b8ce888571ab40c2810301f2041417a848b0cd210ac5e78cc718da43f465e85cf241e28b2396cc6d198e19a431686250b6232ec2ca8b86885719ac334842b0d5b0614081810505ea040433486670d5a4a349668c97194a31fc04f8ca10e5a19e46348a31030a040c92646ad830a03e408282f5020219a433392c917864a9435691db191e19e44a5807714611ab60c280f9260e04040828bc305ea4b2401c80f70cd2199c3568771260a01c4646867911a603d41688a3104c632423b8c6690c5a189433384130b2a16c445f8b890cf23232356c185020603e408282f5091619a431686250cce12a42d892f30b2a2e2435686790892339a356c66909822c6a245c6690cd6327465f8ce125960d448088ac519ba173c66a84b10d590bd624584ad0c06061408180390cd619a408282f50856325a331d09f0e9d122e0c2810501f2040c334866b193a32fc965842b86a227640c286690cd601dc48c4185807210ac0c2849101aa2b242459029108e313c33184a322c2328c921825f0ff5122e5648185092210ac01c80730cde19a4333866b05c60eac1d6877109164a645ed806f06520f4408e8fad01ea2f64867882097b703542488c6f17b23f6c8af8c7897b3326c24e8ca095930614215866f0cd2199c3358bdb17b2487c627866319a20d445628ac90bca33a47d683cd189a42f61d78a8c99a306145ec866923463f846684bd997b606142488bd9258e4a6485a8cbb093632f285ac6690cd60d445534bd9830a124401c86690cce2f649368c778a8e330a5eccbd9091631dc5ed842b007219bc33486670cd60d4485a8fad079a2a341d792d2a16b42d4335866917b60d4463b8c7904be276285ac18518ee457c12f8bdb06a219ac33489d897b3122c63b8bdb030a1244334849b24120614250849b0856))))) (q (q (q (ReplayFast.packedGroup 6 0x32240b4809b0e3e035c248921f14ef151c66b471f80c6434237dc42b0daa476c63a86690cd6028401c81a3025a048c1c18cd1209a06143928bf52216018c333809d0df6035c248849d093e413a37dc1850e4a476c5eb806300e61b043d386d30df6173c8b746fb8d7a1ed4354806317ee00ec0b4807d04d633aa36ac6fb08560e0c0c280390cd2199c1188be9209a1b540e6869f14ee302236ac38308561bec1188be90cd219ac0508039034604b4668904d0daa3eac87446d5885608c41c186fb17d202848268cd10cd219ac01c81a3005e048c096871f0daa09bc5648c4f093a127c24990a119c12b268d0828b013a19a433580a10072068c096812319a2413403180d70d7a1b043da87a70d6a1aa43698ac917b248fc5ff8be7015205a45e3807d0546456a5ecc09d17b12b260318c0322da2faa36ac6d518de2b225f4c185007230c463a8c1f1852309c60d809d093e2fa488d869e97d3097c08180a300c64aca37dc42b0706061439286fb23b631d48268cd117da442c8eb8c750cd219ac0508039034604b4091904d08261a8c0c2872500c631ec04e80d70d821e9c3698bd717d2173c935922717ed2fa60318be9192a323a5ebcbd7182931ee0318c8918162fcc66b809b02d213cc9754bf5993631fc2e78ca48df710ac1c1823118261bea5ecc28b04be018c824471f8cd603cc144907e8df7104c312862d0b621a8c0c286690cce19b46188c751852306c37d81c30d3e431c60b46fb8b2a02740c28c1f04be040c3339289185a19e451d442b8706061401c86690cd610ac38f86fb00de4a1417092c7184e028484681a301ea04b465146fb8856336421580390cd2199c2a386fa91c327044df837f13a51bee1c1842b11c202848268039211a3344334866b0346008c09690c305ba4ae403186fb18d2319c91f8bff17ce31e404d816922be035c63d86bd04d6421a37dc38308561c7c47080a1209a00e48468cd10cd219ac0d18023025a430c16e803125722f6412f904717e210cc37d8c0b19be2fca5f8cc0919be2fc237dc2090136018c2c4924f21fe127437d8c1117ea1dcc0b490e297b30e0c64d8c99013a2f6421950c3807242a633680f50c1e328e3378ca2a08f2fa466f8c0097b331fc5ec8209249d238695c8185007219a43338c291836151c0c28039256e307404e8c1f04be040c031869f185a2f34854471f88560e0c01c866f0cd219ac47080a1211a068c011812d0e3e4a1417080f51947047408981ba8e3f10ac470904d19b20e0c66886690cd6028401c81a3025a4ae438f82dd1946326c7d5cc7318162fcc12f8cdf82d241b266cc185007219a433385470d3d334601c8101020643b49464ca387b2126c04e92b90cd219ac0508039034604b4091904d00c6035c35e86bf0d821ed43db87a70d521a5436986f716fa328c5ff8be722a6489a651c6690cd6028401c81a3025a048c0318209002e00ec8a28bea96fb19a433580a10072068c096904d18fe2fa46008b7d18cd23862158383030a19a43338c1f18520b0404e88e1250a0b842fe8589185e4a5c0e1869f1f5a305a470c383030a307c01c86690cce151c0c28c1b013a0b0434f8c2d251630ba38fc4130c5a1894333871e88570e0c0c2803900c619a433580e701e6124425684b9096e2e2434f842b209a068c0178123025a0a2466688e1199630245f8809d02d2437a470c3830cd603cc0738669007210ac0d1802f05123334096904d030a12e434f84ad01da238412b85891945333692590c318fd328e6688cdf1916335464e809b252d2df60b490f291c30e0c609842b830a12e434f84ad171212dc2488c1f185230ac61382c108551ab61d681fe87070614392803900c619a4335838311c2308c8dd8cc70142068c8cc8031025a2fbc0b486ad01360b242e78cbd1fc2123c65d8491094e12c45c48cbf1986110c0e790468d5b238435682d1190523861c180390cd22df447091db05a62f0c8a18c7491c32df40c280390cd219ac4708ca3014a3f842478c270062068a651c8e107062df4318862521a6328a36ac6690cd6028401c81a3025a048c82681850e4a018c04e849f0b9e2fa4600816902b61b543cd86c301ae040407c8c3720ee2f22564c1850d3e19a433580a10072068c0968123209a018c6498ce9218a026c90f86d50f361b0c56480d69947061401c8c2718ea01c466c48e196fa00e433486670a8e18941c1862d082616c41188b7d030a00e403186690cce1a7c651847d014a123c01883d307c640ac6128c31185a44b421e84a30cf2107447087510f4e1b0406b80f9171243f45e04ca38c4a0e0c5be86311946434c6664ac9820203e45644ccd8c4a18b420985b1030a00e43338c2b1862306c6168c75023e19e42ca80a305a2237c07a4ca38706061434f82310c621894869810508261a8c0c28c31183630a42ca82f4978719bc334866b178531d60c291f696fb061439280390cd203cc6518b7d23b631d47d58c410b9e333466584a919a931d607980ed0706476c63a86690cd6039c01c81a3005e095c31686250826169a81ccc010dda30da63ac1850e4a00e46158c31254e43e25bec185194631d434f80f301ce0e0c39280390cd219ac1188b7d1f5640e482681a3005e048c09682891882173c8678ccd9fc24a9c66650cfa0fe2e242548ccaa07330ac2548c2698eb) (q (ReplayFast.packedGroup 6 0x2f0a1e8c275030a178c1c142758706061401c86670cd60b7c19483ab23b619bc13a842b07a241dc84d848f019a47245e2448f830a0e0c2158847007209d405082df00de42343358667075619bc19483d103ea03d425c833703ee300c0e78ca0885709d41c181850072199c33582df066e0eac1d691db21262f0c376848b097240a213ac383119206161c180390cd2199c3358275014a061482681a30062123c07984b1075644cc1d6848a830b09d4052842b03ee030c0688383030a00e433486670cd6306c60f86d5183a0b6c1d58289075a00cc83a848e8dab10ac0c28c1f1836097c33482751fc2309c23e81f701a6030c06883830e4a018c31686250daa40a42d8912d20aa273487f909b0d2643f42218c2a8dab07dc06180d1070600e4333906084eb0e0c01c86690cd609d405081a3005e43bc334866b04ea028401c81a3003a00bc826842b0706061439286d520522fd437690772136033411b8bc48d9b1e6c36646ed83ee0614392917f0b9e460a36ac3830072413433486670cd60b8c1d59133075a4604245c6690cd6028401c81a3024641340fb848b0dda073c624448b97f607146084275885607dc06180d10706061401c80630cce19ac60d8c1f04be09d4051906305b60a2414583ab040642aa13ac18503ee030c06883830072199c3358c75207e3072138c4b9258507de1c1827104ea07dc24585e3a532211a245c38304e209d40fb80390cce19ac16f833707560eb48ed80a50cd2424c24581a30e3e2f0c09184b320720b24814448b84e20e0c13a88c903ed09d61c180390202041437992ad19a107de13880a5007219a4335842b04ea068c018848f01e6124425981f7159109d6138842b0cd23f841c1818500c618b43128c1b184e307c12f82bf0daa40a42d884a30b2a486c414917484e30e0c0c28725007219a4333866b0bc6476c16f83ab075a0cdc1388b89147e1bcc05081a319a2048c84986032072173c81442718706178c01c86670cd60b7c19b83290756476c33787fb106e02848468271108e0f440fa848b250909c6334866b106e028401c81a302460e0c33383ab075a06143929093137640e413a8271060a242241bc66b070600e433383ab030a1c9463a8c1d057a09d41388c1f2126180c5ec9283060a20da5eccc2b182e2df625c89e38aa230b23fdc3830bc600e4333866b05be0ca41d5806f00c619bc33489e3014242340d1907302461c7c1e881f501ea12445be80d7013602743fd4b7d87060ca403186c10f4e1b4c5be91b902b52df61c18329030a46d238fc6690cd6028401c81a302460e0c33382df066e0eac1d691db00de018c8498bc3137640e407084910136423c06b871f17f5278e1c185e311930ca40c28c208bc70e0c31886250bc61bcc8268cd10fcb311c1dd83448de7040c0808383030a1f9460b45e3870600e433486310c4a199c33585e305760eac1d686f3014241340d19133068a00bc09183bb0512232481c46f38cd60e0c01c866705760eac0c28c1b057e46a460f45e3870600e4334866b0de602840d1802f21de2df42158383030a1c9403180730cce19ac5ec902917ea128c24f91610bc617948bc825f13c609cc88c4bd996fa1244334866b0de6028401c81a3004642341c1907308560b8c8544b7d8de60e0c56482db16fa026c04e8c8896fb0614392842b07061bcc56482db05c62fd4814806301ae1af43da86a916fa173c8bb8c72959319a433580a10072068c091802f209a0e0c0318667075644cc14483ad137640e404d80d70d7a1b043da87a70dd61b4c0f8815b17f51bce2158185183e30a460d86f3092212746378c2c8de7097c0c28c29013a0e0c03180d722ea1b048538c1c88570e0c0c280390c621894333866b05aa0eac1dd91b306890e0e0c280390cd219ac2158c230142068c0188383091a32f21c1c185085646ec61186690cd6028401c81a3025a2fbc0b48123070633443928667013a1bcc63691db190633342e78cc70df620840e781c11986464461e482180c61c7c06b46fb8922126c9638cba8de702740c2842b2376308c334866b014200e40d1812d17de05a41c18cd12332325c87986ab0f6e1adc37981c1187a41dc0558bce8de70e0c2158c97030a46ec61186690cd6028401c81a3025a2fbc0b48cd121e61aa43da86bd057e0274031866701ae124424e8c7688570e0c0c280390cd2199c21586f300de476c66692990df619a47f080a5030a00e4336866b1042309c0d18031230d208633480a5007219ac564882117fa068a410c1850072018c3348667183e2fe48608c310206128c06b86c10f4e1d4441092db07a60f8c612843d083613cc2a38c2c959300e441092db00620592410c66d23091bce334842b030a00e433386f30df7425434f46f387064ae4334842b1fc2029423e8185007219ac37990e9184e31c4081904d0346097c0968bf08de70e0c21586310c4a434c95c86d508fa06140318c31183e306c89684a30206097c37992db07c6309421e90810d26003412546f3830a129c258882118551b563348fe1030a00e403184b319824b6c01883e32056309460f8c271836307401f843d0206097c04086a90f6a1bcc5ed90fe88570614392842b0daa476c63a904d17da10ac36a91db18ea19a433580a10072068c096812307063344826910b00c6199c37d8c0b17e6) (ReplayFast.packedGroup 6 0x173c1a480dd03aa078c1c140bb84e231b401c8ba9091e061406e80ef01d2038c30e862d0cda19ac66280bb23860a2462b8581003e09740468a0b08c615c465c41f7809e3f9205dc1f704e202ec6038129030a180c65f8cbd00722ea43788bcf0e3f012c7f246f1892602640de80ff001102ee1388603197e06140aa81d50de202ea138c6310c4a0d24138848f030a037407780e30cd607540f1871f0e5a119c8888829003e0a243fd482981ba03a404647fb8cd219ac3fd835112f91fee64989b7191d1cb601c866f17722ed48088ba3053e4aba38fc18503c60754138848f0d4603c406e80e90c5a189404480210b5210ca138c1850c6218943018271069233540ea81e31886154466b42718c6218941a4818501de180c06e80e901c619ac0ea81e30e3e470c14f8289003e022404c803917422e545da8b9d0a6e2e7c03382cb093a09c238fc18503c6180c0ea872d0bc60d44351804b226e078c06e871e8e5b078c30181d50cde06dc2f186f386a219ac4bd46a380722ed45d785511739178e6458c370aa2323a247c099030a06f4078910325861a8c118848f197a31b46638cbb22520f642ca85e3180e04a437985cf19064a948e18c570086005c34a87b70d7e1d3c06b90f701f626b2379c0f125861cb22f1cc6d01e24b0c6638cbb0b2a189431685b10cde19a40ea872d0b9e320c14f81b71361123e31281850c62123c1a480f12586336c89886250c5a16c4334866703c649dc66b448f8c4a18c41a4818501e24b0c07780e30cd6078c3fd86f31052123c64742718086445a0c2c1850072211c5cd4185830a00e44238ba8830b09c4335818501460b4414480250cda178c3038859823e12a407a4847830a028c33582d1105320a414445e38cd6061405182d1051200948e1829f050a0a2c13880990392178c08b87248bc71a8c88185e30ff620fe08f8837895603d2414c1170ee11fee312862d0b6200e4334866717422ee45d58859176909c6335818501460b4414480390ff603841388771173509c60c287fb096e038433580a305a20a2401c82710ee22ea23fdc66b01460b441448025242d09c604c82710c06061405182d10cd60a141458289053e470c137910325864af407085e30ee30094392c01f0111178e01c8ba1175e2e7c5ca82cb008603fc056d113015906160c28271011e07244608cbd1906331c88d883e84e3178c61182710d3d178e4608271a23609c21c1c039175201c433483d108ce023488789b2830b18c4312834907060614047847f0e4a0e0c0c2808f0ee220a488d847f022e07dc33485e3197a331c2e783d108ce44444d945e3a236104c04790c10ff620dc6398c43206e019c90f92872122119c06b85e301f62f5241bc3510cd219ac90547fb86a2446c08b86690cd61fec233911112f91fee3fd8ce8905311fc08b8829220232ea414c6690cce0d444148cdb253a19e453b48298cd2199c2a386f386a2199c33586f30b9e2b4433c92b48de7189431685b119a61bcc67447fb90523382047d1ef011d1dc60c2838308fe1c941c181850cd218b4312866b0ff6446c2d88771197a31cc6658cdb06a216545614771830a43041c187fb223612ac29681f7106e1dc241fc5cf0e5920de88184910cd219ac1a88837158a173c6268109195920de566912a8ff71fec2098837216e330a41bd0b10de220a680892fc8ff712ec25e87fb197a335c66d83510cf24a723fdc7fb198633a41a885cf25691fee312862d0b6242c437987718e5a173c66346f38cd219ac1a8901126062b0a23fc0390cd219ac5d48bad245a2ee20c2c38300da00e416b8185023611fc07a8725173600e4334866b12aa2ea223fc185007211fc3928b9a88ff061423f80390e4a2eb223fc185070607dc860847f0f6e1bd4379872580da059400e902c8de712dc881803917422eac10482510b1e2eda23fc4b709221d74909847f19751b563718039110e2ea20c2c60303ee1b546158c1702120614961911b13c51b5616b838300da00e436a92c322361bcc5da811701ea006c38fc039176a01b404446f38c0644dc1a88cbf0de3154461e46d58c060e0c0fb84b9030a1b543768c49021220fa376c351226d1b5665f8109187914de01c8b9d02122eba1c1c38300722e8c036902d221e3ee2247cc930c5a189464385b1129249e21c1c383183a430424785368bc7012c08b806d011914de33486670a8e30dc64980391746045c6338c83191e15443b89264891f30dc6448c93093e319c03381f70c5a189424780d70212322c62084ab0952252464785b124f1024e0288092891f1afc3db86e325e2320a1c1c0391746045c03682d70706122e07a802902c90e0e64486031916124c633806700722e8c0fb90c1096e0e0c06b80ff179210ae025907a8707322464383d90926430497786be83ef07dc16382c518d907de6468c82830b12dc88184b90922180c86080d70d821b0c3d3879b0dee1ce40c281f70de2124425b910301ae1afc3db87050dc612e4070860305ae0c2c145838306a20f4665f8c3d0aa2330a1c1c27704eb00440c341f7875a12dc88184b90c0609d48db8c1b185630b40fb8c2684eb12dc88184b90c0631b465f8cc3197607de104853704a1061635f87b70dc6320c9788c1c8073199c3358039070607dc0c282df07560eb419b827507a2424c89d848b0962))) (q (ReplayFast.packedGroup 6 0x27405d8c232572307c60b81c3020e1c7c0938c31093e0f42093c10718460ebc60d80671192126c613812724be446a464c09d020e070c03383d0908f028c7d1471f8176022c6118c1b2572307c60b8107185202740e18067185a2f341e8c0d70d7a1ed438b9231024f0984617408b8176049c1e8808a88ff076493343d198da325c01c8ba90462315c12c85e3192e315c33786690cda320c158828d1391022e09380bb197a44e463691d701150bce16e85fc830b01ac027808c811730f40df8039175201ac04c866b198612741e88119030a028c16e8abf0512119c00f808a830b00e45d48119192e041c03382bf01ae1b043d386f700d6320c662826121fe420c2c7804f223e32ea093c127017619b43348667030a431c23f818501761c7c17945e3822a01ac051866b0462178c044471f8c6218941a481d50e3e1c9608781fe8e3f459c46446d580722e8c8088bb488ff061409380bb2572072404c8039075a11fc5d68c731936335c035823100ce487c62d8259121210ac5ea447f81760eb40c28127007219a433382f30daa11fc5d08c7900d619e4466842b0e4911fe36a847f075a019c392871f00722ed433c86690cce28c48f591688e4b127c23f80a32572072404c866f0cda19ac46480eb01be211c11882b90e4a0a1a484c29301fa412a423c039176a45ac33c80d70d861e6c39c83888dab11fc1d692b90392026401c8bb919d201ac118921f0daa10ac5ee46d598ca03f414986d488ff028c01c866b174a0454118847f0bc7007c0258bdf050d11fe01c8fb317490bce0c2812701760bcc2f1847e85e700e42f18ba2830b061431886250e6a0bca36acc7d18ca019c12c904a85e719bc05d83cd024e252461c8ca50daa32820c2c66f01760f3409392b9039202643348667030a31cc64d8cdb18860ebc08382f3108e335c484854709222612423ccdb0cd2199c4aa41858176049c4238185129219a433385470cda09c24c2c067014619ac07984ab050a0a2c15190652096096462e49498cde02ec1e6812712921bc401c86690cce2ee45ce925b1769255633c8af8929319bc1e681b7129219bc0db8c4d136e31224a4c3af0cd226120c2c66f079a4ae40e48099007219a43338ba518d230e46278ca50daa3284484804b021a151c0338039174a01ac25584b5193a32640c283d90b2a1b043d38751011a10d420e49098cd2199c81288c9814619bc336866b21320a1236ac6690cce19e457c81ed129509c6255860a824f049c36a86310c4a09c2093c66d0cde02ec09380a305ba19ac142828904220ae436a810f004a007c95c81c901321a6c07a84ad096e440c464907b0cd60b74051828904220a141458039174242bc8b49048919300e483d8ba48dab02ec336812701460b7433582890422080c012801f0c5a189433388c901ba03c42fe89090daa00e45d08b9d228245a403383af24b124260198025007218b4312866d174a183c7d285ac919319b433780a305ba19ac142828904220ae4012801f05164ae40e4809900721a6c46484b901ea04344848ba491934ae40e48099119241ec484c03917422e748a0916900ce0ebc82548c980722e9461c8ca1021a03d425685511939049e09386310c4a09c4423473583c60d2236ac60f223e16b2093c0bb0072049c5d68c8906a20bcc38f848f9912326c33786690cda19ac15a903d17a90bce6448351193619bc1e68c43075e19a43358a8c824f02ec093884711922424247871f06a219a43338fad01764ae40e48099007219ac5d08bb500ce127436a87b70d7e1bd439a80d712922a341799050929307241d691b6891f0d4405d866f0cd219b433582b5129240f42474949807219a4335903d172924261a8811d0cd200e4337866d0cd62e9442e82310562314c5228291217e2f2a464c039174604740fc910f1f69221e36180d6908f19bc05d83cd035e1bc4379c66f036e1bcc3348c7f186e0ebc4c241af807219a43358ba3174a462c5ce41278176049c0d78c6706a2211c38f8c6918ce19bc336866b056a2f1c1478a42908f06bc6338351017631a433786690cd60f3485e8c34835f02ec09385e3035d20a624991508bc7178c38fc04b1f691bc6025806b20f5178e85a85e2891f19bc33682b50cd219ac5e5848f1489178e337866d056a19a463f8a69091f2f14118c04f1f6906be05d92b90cd2199c8c08067039202642f18351194e061464e8c4519ba041c90341858926035c0858109187106068228c8e824f4ae40e4809900722e845d78ba3174a019c085849306a2082406b86bf0f6e1b8c382827705160a3c5ca8185035e2e5c0938180830b19a433391810d4502ee31886250cd6061407180ef037a02ec6118c291836027403382cb0462023c61891c3053e0a1424f8c1917820a2c02180ad01f6305c138c1d5069108c660d82cb00ce30a404e81bd01e203bc07186670cd6180c2fe8c2f18561624249823123860a7c1448c191782080c12e8828846330a43018c2b092603bc07886670bfa16246178c1b00722e6c0de823101fe1c7c5e042318596019c01c8b9b243609740fb8c18817706140de80ef01c600e431686250cd602642478271175231b40339129017608c466391a30de2320c95291c30512315c01985a9198a3ea42c6825d197e20a607f92688de309c405d8cc7030a32f424786310c4a) (q (ReplayFast.packedGroup 6 0xe413b81270706476c666866f079a022c0c0809d209a00e45d2914117322e7403281cd075e14dc5cb812502ce07c40ef8bb5093a437a0f8c039209a2e64032809d0cd2199c0f886ef0f361b0c06b8491093a151c5da453780722e8c5d2866f0cd219b48cb8b95056a0a3c52642eb83022ea213bcbad030309dc175806b0cde022483d80dd030109de09690c9205507ae092816702b5049e04589110706022c093803917520bac0378fe2824f0e0c037808b024e045c1758088833f00c4207412787060b4c8ed806f0116413401c8667175a2e745cc8ba3013a070c03282c7024e2ee424f85cf0a6e1a8c5da867904ee067c580828b0bd61e643ce879f0f4e1dcc39e86d30d8a1c3406b827903d600440ad42778b9e127c1638039209a2e640328b9d03860274333827712ae035c0b380fb172e465c5ca46a38142077c41f45378072476c5d185cf093e0b1c8268b9900ca2e740e1809d0a6e035c35f87b70e0a1d7413b819f0516478a13bc6c30f361ce435f87b70d2a0b1c01c904d173201945ce81c3013a0284334866b075a0e2433c8bb503be446c0d191c71756048c0968b9f07b22e5c1038045002d049e01c8b9d0386027416991db00de028433486670cd6049c30182770b1217f412b80f1005e068a2f1c66b16fd123e01c8ba68707304c04542eb809a028433786690cd6473a0c0c1bb211902ee1168fa0815b01940338bfe811f027403380390cd60b5c3018baf0a6e124c06b86c10f4e1bdc0478251040608241448ba2811f0b5c01c86670b1217f425b8bb70b1e2eaa045c08b23b602ec614808f024e309c034849b03020bac60f8c23184200e45cd811523b6307416390c100de08c40448c19006e012c146832f17822fe407e81cd01590bae6118c17183e0ebc33783cd00722e6c8528c1f23b63074337866d18320ac414687e91381060605d8c290116476c0478127184e0f6424d82e11846307416380391736430403781170c0630ac617844103021bb460b418180d2199c0e1810901ae1b043d38751083a16245be85fc81770bac04580bb0302325c01c8ba9022a476c641806f0cde19b4118808918ae0ac4887828d12e1060601c8ba9022a476c037866f0cda0602175c0bb011601bc36a82eb022a022488781fa85d702ec36a81150d460d4404591db0bc633340e490c100de19bc336866b075a0f2411880890562012c8878383065e46dc39d87730dd21d841758c9b178a25aa175c1c90cd2199c2478c3f1f5a0bac8ec90a2891f0d440e490852022428a1c1c6d5011601bc05d81150bc619bc1e480891f4e012c00f8091086a19b48ed823105620eb43518351199a072486082e1024e095c1c18589065e46548db87370e761e9c3b987510dd2421424781c9187e127420e92708dab1a8c1a885e30176022c8ed80390daa1b8c5d346d5807219a4333866d1772431c36a46e38072049c5d586690cd60cbc8ca8b9921722ed2351c0bb0116476c2f1806f00722e8c08a8c7f0cde19b411880890562012c8878bc512e10606351818120b60ada0c0c11b05a601bc3188625061606041e386e28bc742d42f146eda0b6046c16991db0cde19b437683c704620adc18546ed82360b4c03786310c4a0604371c01f0036095c1a18be50d7b075407a46a380de013c81645e3811602ec8ed80391746178c027910f1f4e01446288c85192215c44d145e38072476c5d181818236436205dc08b23b6430405d8181197a44e464b8c3d020e06fc01c8ba923b6333433382e1024e1bec65d806907b2035c36087a70ea24a1425685fd0b12331420e843b205e32e223fc20f047910ae107823a85d7124c24f8ce0835f037407085468303022c05d866f079a06bc17581190cde0f348ed81810de50bae05d9284835f476c0d740bb8cce0bac05d43d1822e416a1c1c66b00d2202442f88330456316213bc039174614dc5d78bab176e0b1c249806907b209d622091088177022c8ed90c100de00e433488c101762ea465e8c83187a330c08b849d04ea331c91d85cf11860e0c65d90e70eba1edc35f80d701f6416c5e742759986492461e40bb81160b4c8ed80bb19ae32241a8827519b619e49438acf10da32ac19781e684eb335c30192868177022c05d872d23b619bc13a81b70ff509d608b818180de416a05dc08b23b6430430186a3024e10ac05d82d3022e0c2c14591db030209dc46083d101ae1af435f87b50f6e1d94371870508fe322c1a88275233911fe23f8ce7199e110425f447fa3b630ec89b40bba3b6180c0c0842b024e09dc1e880ba83030b1c0c08af488570b4c248849b21f50f468ed83d119ba1bb464543d1a3b6042461b86ed189109de0348cc8824f12dc96340bb83ee045c30188c123b6430430e86690c5a19b433580d70d7e1edc38283050b0202ec6458c5d06a2081c56089d9045609da05dc62d0c3a19b42c080d70d861e6c39c86bf0f6e1c148ed86690cd602ec1e88127187627621e8c2d323b6323c1a89220824f19a4335925106a2081c13b822b158102ee63085511865022e0458127017611fc04780390bc62e6a05dc127011630a404e80bb1846306c95c83d1183e00e45cd866f0cce19b433582310bc6306460e82b104b20a3447043d198461a7c60f8067185a2f3401c8b9b00d60eb41188c1904b224242158bc0824f022c60d80671852) (ReplayFast.packedGroup 6 0xcc11e4b9b89523f425ccd07104a12e5e25484c4972b00cc2064b8d800e106a5c4c63b0ce92dfe339860e96fb0afc2c68fdd04952c0612586f507f31a841fc4af989e6058257ac3e106a52b4686582fa959f16241a94acd8d0a151a564c05501712b167e3823e957f45540404a778d52290e84e8248947f1d5c20e4a31809e3eca516c58f13c70f5420e49cd85c60ace25b80f4855f0acc33982ae93771a142a249b7821e44f24d8c113227926b608e81f8930b1d1c1d941b1836219d24bec3e707ca18e238cc07d20d61f92103c2bd051a081c38c827880870afc12c8042921304ac8648164808703f40218293121125d608e84c492d73fec8d2495782da1f924aac4350a310d1e02a913c867f0cfc31583469293441420e4911894a48aa004c09d0011242604b90d491c3019c93448cd80ce4962464c0672249230e04e929690db0afc94542f589360bd242fc2bf1fb51a4e034869290b3070485d418180ce0602419c09b233920a61609230901302748ec47bd813a439a3dcc2cb23251ede03491728f6b127487b47af80b23f7a3d3c66b1fd107ae0e081ea8f4701c442c47a1838247423cfc1c124311e7624a92928f2f016411b47958cd63f9a040c063010101f6031807c8107018c041407f80c601fa042c06301090926033824884f3026c13c41838132060a0c3c099030d107e034841e883b01a420e40a9812e02a220dc0690835108e0348422884301a4210424d80ce0932128c06704a1092e033824a849f019c127416180ca05820aec06502b9057e032815e82b701940ad4481813a1202055c097015509ee04d827a8907027424147878f5e1e1a3b7c7af0edd1d663d787588dbb1ebc36e47818f5e1e02387c7b90e1d1a663d386988f131e9c3c4477b8f6a2efa348c7b50d211d6e3da87968e931ed43ad47478e921d1a398c7490e611cae3a4872a8e2b1d2438a47798ef61de23c7c7a10f291e0e3d087828c331ef430c478d8f7a1e3a39ec73d0f3d1e2e39e878c8ed71cf43b547738ee61e723a5c7730f151a563db86948d431edc3a546198f46186200bc6a1002d1a6634c80168d2b1a5400b46918d22005a35fc10100c61afa3fdc35103920b1c1c347e980ce312a3f2c12900ca409a3d2c64f203d1e6e33390228ecb028c7fa476381463fba3b0c0a31fe10a8605182a08ebb01c47d240bf813e02fa2c0c63d0b0112260528488891b0294246425780de095a144c0a305110a0605182808507028c141428581460a12143c0a3050d1a3e333868e8d1b199c34646898cce1a221b3c66b06cd1a1e33386868d17199c34544df8c7e137a292c6690a49149e33485268a5319a429445238cd2148a216c071085902460358090817b027c05e416580da05922bfc63d0afd161e31e85868b0718f42c145858c7a1612272c63f09c9138631f84e089bb18fc26e44e38c7e138a046c06b0119199631d866486db19ac1b643698cd60da21b2c66b06c91d460508f90833b02840ce419b8142066a0d0c0a1034114ae334852a885f01c4217443180e210c2044c47d01111a7e0e4869e807300e489a473b8c9e400239cc3e91f891cde0278fb084030144100472d80722ee238fc03917691c4e01c8bb28e1700e45d7470780722eb2382c03917551bee01c8ba48def00e45d146f380722e82377c039173d1bb601c8b9c8dc700e45cc46e180722e5a36ac03917291b4e01c8b9a8d8b00e45d446c380722eda360c2e3231d1afe8ab807c8d6f0a6c2f1c7290a6f1e84389443384be48c21efc10321e50f761ba82b087a3096417b43838392019c8d8435380e210ca175d0db0e6d0a7e0ec854484ef438c0f8c7730e75035e1658067039246dc06b905083030b2c0e4835120a20e2c06bc6f70f4e1cda044c08b0c621894044904d0fc9023e2988a748113022c16a86310c4a199c3358089068a07841d59253011e022c044818101ae424c0f84181a0de0f42093c73d0ec5035e0458089011e19bc84981b70cd219b43358c8112fa09cc0938974811f123c044c08b21260b5404e86670cd60eec19583ab2276038c07480dd01ae0224335808b05aa199c1dd83ab01ba03a4047905b0cd6022c16a866707760eac06e81810615023e047808b05aa0eec8498039174207c401c8669145a45945cf825d176d07c63378669036e26ca047c0d7011619ac16a866707760eac06e80e901c6424c195913b013a023c044d1c3053e418c2f1828b003e022401c8b9b173a2e7c5ca8129008603ec05481830d6a068e3da86e0811f19ac04582d50cce0eec1d580dd21260cac89d80e3011e0c2c074905b030319bc336812783ee0ada047c03917422e8c16285cf011e2ee206bc08b0cd60b5433383bb0756079407880dd21260cac89d80ad05ce02741be866917fe2fe45fd926318221274185828b024e300406b82c515ee09e45c68ac50e0e1c2c1a983b10f4e1dcc3a086f70ec21ee412884830f4a19241ee83df0c31049e04590930cde19a414f81b71341035e04e866718022f5c16286030bfa30342c4810920b20942045c1270116028401c86690cd606040e981a3004600748168bad175202740e9908d034a41dc82680390cd2199c5d28b9922d62e545cb82c100ca073402081f101521adc3db86bf1052035c5d7849d1f5a2ed20f8c03905160a3c8d08ba28303022c01c82eb0116)))) (q (q (ReplayFast.packedGroup 6 0x1ec6928d1d1a5a1df62c785c310fe42ac43d43b59d0615643be874700de01ac68f8d2d1d0e42fc12f83b49a3f01bc03590c51a3a09841da8d1ea18b09ac73f83b5876a180c1be86dea18703a406d81ff00e201ac3e68815102207b48528d271d3a11247534df39fe214042888df31035430668e82611a3d42fe037806b1d1e34b273fc26304d639fa85ec06f00d63a1469582631d5937ce326834b1be542ee1c890b786de0f32420c229045a21026f9c0e901b607fc85c90b710a621cc03585590eea1df480c8747234a0edc13382651a5933d6037806b1bfe37cc1318cf4a17301bc03683a106260d2285bc7db03da21ca741c06f00d6349c74182631d4d3ace037806b216e42e469dceb304c634ea85cc06f00d609741348d4aa16f01bc0358d891e0a096c77050b58bba161a858c07100de17c42d750af84b63622855c07100de42a62b185aca14f01bc0368397067d429607680db0989428e35787530886106c003807e9827070c60950a1857e238284cc69304954256144828321230c4c847c37106cd42360ed8164a10f081455fc2cd04951c3655f87688097012c386505780a2415a842c4b708593a3e747825f1d0d420e07880e103fd41fe07080df0d0a17f283dc3e325b141de32a8688a0eb147c672506f838e04a40b0506980ca073c8de506587e218e2830c01f0295416e2908fe0a0ab0b14128505180b6103420784db08f13efe0e681608e1b04340464279813a173c104827904960bbe7df86fc84f30bbc13c870d1f7f1cf42f442ef85de3efc2f4504f8356054a823c4b307e212223c6c78d0e4541160b2834898f70dbc63d4823845e08a4411448b80da122a81fc06f04ae00ac07a503d8cd60dbc33a50398be2194c34350378c8a196a816c04d207515ce2af8572a05319541cb868aa04f075c65050258ce606dc5e5cbcb0369408e2b1857e98cf16042bf805d18cd40461fe84050069067e00e819e817f015c05f4be797ce02023cdc6530f353fd61498dc89fe319343324fef8c9e1992469c53111a53fb604f8029003602847f4c15103713f9e11791a49fc714fc3464fdfa03246ba7eec3211fb71cac3d9865e9f8b027c00d80a3005608f415b47838f061ca27c8c375013e028c1828f909f7f1dcc8de4fb9a03246927d8c55f0ae93eb605280a11f493eae06c80e303f13e9e04f80a1036d3e9626585289f47006c01582369f23176c15a4c25893630927c5c2d9042e095a709d23d19d741ac0ad4ce985a6337a673c21d043e18e2670c639043e0daa66fc20f04ad33764d8837901711a4603382050d21336e08d83c70615336604e849d0ef5335e16581d1221933560b8815e99a7192433e4cd18236333e0eb80f4999b046c665c1d901e9332625b8430998f0b441414cc385a2330a662c28b253d330e14e8211050132fe6ee80411c2532f61d987410e8640643d68f8a8f771eec3d44cbb8abe15da605cc0b083532e66d681711b2532b608e810f1b55246624a844312321082653c5cf040d329602c81508d6b0b541854481893e173c07f80ab0d6a1d242404ca38b9e17aa650c0a305b603d264ec4871b51326e09281291b291b2e3658144993304e46724c978d2a1aaa64ac06525d5324e02e8034992315a4646c6570c71322e251858b0839321e07980e104ae007c0464c73895e31ca642c1c121c2057a641c3610ec132062e9837d04de0d92156c2ad18ff044489e4c7d9ff61d0a63dc38d06260d9263cc55d0ae931de328866482a704b40cd414f82a600740a74c7589961372639c3e9085931c63c0879298df17643074c6d8bb219d2634c63b08230de42ed867488131024010841098cf0f8c2054c658996137a630c4cb09c50d661bf835887cb18cc2c0857f00ba0f942054c5d8132026c6204c5b8326149262cc4011fd9315e321865e98a70b6c1d54c518d421d9a627c14909c531362b385650069312e265852298930bfc8ae4c4786e219d2622c5f901e9310e182860a98830c3c1ad4c3f84220a0a61ec09d013630e261dc68306cd30e62af85d4986f019c3aa910720be4434006824a986b027424f877a9867027c08780f4985f007411b4c2d87c211847e84c2b80ae02e2612c3d90892308e20e89199232020260fc4b503a6147c29f4c1983b2047441b4c1780ca13cc3da8fcd02c1305685686b498270b041d78386982300fc081826b08a60202606c03f087a1074605c91900fd30260ed81330335301e28f8750980707340ad4c01825a074c0d2819a97ff1aa40404bfd80ae44f25fdc47101212fe6300867497ef13a40b04bf5895615122cfc5990b3e18e25f9c6770a892fc608d81fe97df03bc0ff4bed8ce6181a5f5c6550d0d2fa61f683eb0c712f9e833824a87070e0c8388248878b0f1433a4bdd9f6a075400e816497b717dc3434bd9840a29dc9124bd780da078407a4bcf805e052a5e6c3c10ce92f2e029913c978f0b14104809b20d12f1616b830a8d7b01b435e4bc388ce02325e0c6050ce92efe1858bb981e613125dbc351058e068c3818bb7002209ea5d6c11100aa2eb25dbc3510392061a5dac31306d52ece1bc85db056d2ebe16a81e5107d2eb6154913c974f07945d346c183c201b43604bab896a0d4a5d4c2bf0b1a17a25d3c2e31f7d2e9625a843097470f845d0c4b51fa12e7e08a81fe86ab0c3c1aa4b9d881a) (q (ReplayFast.packedGroup 6 0x43d4685cf6308b23d9a67ec5d920451df627987dc8b5f1124221843d041a10d407680db098a3da2106c5af086a03b406d80270032342c20584db041a01ac21a80270032102c26d80ed01b61df467e4d0b80e201ac87a8f6f1c2e342c67d50f9834e02e27b7cf6f0b5d3e161b9819c9c3b191c32f45af8b5e43d470e845500e201ac6bd854d1af938767c280711c3943de081825f057e1dec64a86a9000601f283ec0ed01d6009c96d907d011543d621a90a49ef3110c7a44f6588ae3cf222ac07100d63e1422a90f5087e3622228c4511eca116c7b3445188a2114c7bc4f6b887a11242238f6aa1eb01c403584551b1931ae07480db18d543ce10488e09f0b111c22484431f0943c6162911ca1df0a9c3cb4bd984b62f62876c1cd20d943ae3dd91caa143096485050e9a45e1bda044c0890e0d439e0c9831306cd42e632a90b8a1cb1f4c7edcfdb235d3dbe26d8f4a9c3b387422b84591ef138767b7845b1ee5342e22c8e1a841b110c70e420b841a082c30c45af886a03b406d806b102216bc6858cfd898a33f2870c753220e3f2c886800b02b9342e2d78811086a01c40358d0b214a35ea6bac43b1ae936162b185809ac335846a84d0b886a03b406d85af098a2044155806b21c2342c6c250e180d6204421a82ab245235d421d8d88a1a719d41e0834ca18f491437a4fd5859641b22d7c5af102210d407680db00e2431c7ea845b08a6434c1558071245242947b150d3898a3dba7eac4350556342c7ea50c7886a0aac21e8449088e431c28c8f6aa18f111c22485af102210d415580ed01b648a42628f848b5f204421a80ed01b616bc70ec449098a3872703d019064516be15580ed01d201c40378e071c32386c13185af104e341c2a245af8b7220aa2d5c5af0c4e16aa862c0e901b607fa858c1c11b25342601380191c6e1032408c81108b2115c68484351fab0aac03885191ef13e2630b861309f13df6856815a9c6f18f46364e2b80e201b471681691bed379e321867a90230aac4088d0b8a16140c45b481180e2342403588111af93426155806b0882110c21f89551b19341e32990b099ef0dfc80e4cf580de01b4611c6290c6e0d22456c0ed004e1222446d019063d222e11691a4902310d415585188feb01c40358d65088235b23bec07100d6340c2208cfa855703a480980db0fb207fc86a806f10221fd4155816d02d21df4288886f218a136c40a888b064640643a083b705ce09ac747477d85561f643fa816902da03a480980db03fe008c00c815119ea206a349c015000a308a155c2ab0fea041440880e92026036c3ec81ff21aa03b4038806f00da1df47198e351c5a38942a28263092a163c349824f059a0b2c71b86851c551df6037806d004600643be81730a2205446f88de704c63e223fac81101d2404c06d87d903fe4354075806f00da01ac0118019111a345c6848d050efa14440a88f8904c209743fa8d0b1a0e0c2c15391650375223640880e92026036c0ff90d501da01ac67b8d2b21a615140358d2d00e234940378d1d0b1e42c44468511115933de40880e92026036c3ec81ff21aa01c4037806b004600643be81670a2219440a88fd51a0633dc67d8f7d0b1e42c4863481181d2404c3ec82ab01da01c4037806d21c2434c2a288110b5a16bc31a8685069142d6038806d00d6345c2208d0e902303a406d81ff00e22044872881d104e3e2420a90b510fd439607480db03fe01ec0f6887f80e201ac69684411a492046038806b102221dc43f807b0b7a10546c050b588b23a8a445c223045a08a444590b51075433e2ec857e9fab01b403590ce8d2f17747ea407580ea1a5a870c07100d643747bd84591afd437622184411b1d43662ee8674981b0f5460648b5845a22d26aec25904b635723c1c783063d1f5e3eb85070a1a22223ebc7d70a061f72869c0ed01d2434a86bc07100da01ac6c58d1509d635fa155c2ab21ab194480050d38c9a1512756cd6902de3432155c0ed01d20aac2a28eaca19f37d48678cf900da01ac868c1671a19433e0368df500d634826facdf502da05cc6f44df59bea05a471450c580e237dc6ff8cf52189431e0f6887ea18709448388160a15734440b38cfc9e97008c00c81509d5b03a406d8f4b217e1f64855806b1d5a42946c34ead80de01b475690c31c853ab60388eac9e9742ac07680db098a3d2a85ec0e901b607fc1bb81f89d5b05b485e8ead1d42431622488149a0301b40358d151a0234aa861c07100da396c728844904c62052855c7d9055603b407480db0a22151463b8f7d215642fe1a581fe9efb03a40768545004600640a8806d00d63df468a8d0182ce34027bec06d1efa05cc6f750ab80da01ac6958f7d1c653e260f688109efb03a406d8023003205a40b6834b03fe05446fe4f299e523dec2c68f7c9e53163c2ca8f889d6719ac6234df3876237ae3a387c29ac309646b047e3a0320c823bec7d703da21ba1dac16d02e637aa155cff10a0237cc1a5864d0cce18ec07680db21860ed43be81ed098a1f5c07580db00de3acc3f18e831e0a097c794830b054e0aac33a4e8380e201bc22482631dfd1f8e038806f00d635ec6c48d4b0b1e170c3f190ab0fc11df607680db10de1f5403d84c500e201bc0358d7b1b121df46a54d1f84c234ca1dac0e901b607fc326807100de01ac1da886f0faa) (ReplayFast.packedGroup 6 0x45be80c879122de0c828e1d1fd0c1d46ee1118580a373194428a90008c4319ac31051b798fa0c8a8dac63b2079468e3268686a307342c8d150fd8c8a460a623cc4721fa26728d9c6510c7146c62ef91ab85ce183287ec37321f946a6244906587de41928d1d1130911342e01980211a15444e07980e1233d442e5f6860905a6442608f830a988f311c4ce8fe9a212442c8898fe88c430dcc0c985250c4219d28d0c36f06260e341b34fe986e6064c7f4511985060b4488c519f86164482884c02f00624422685c3f107c6342a623cc47133946762d99036a33309641d8519787e215b28cad1210911464e89c8488a3230f8c7e48488a243129c890518b845a31e28c3c62b0f2946162538488a30716cc32e5181874245fe32a868a992319ac1898c90a2fb0fa42578488a2f311cc0288478988f064c6235177a03a26143e14bb5833a2ed2862d0c50d1545d631e8eb2946717142dc8a3296eb14145ba51739c0e197a8b7c6150ba945b60528f8d09ba137c1f181470069459e31f8eb2a21f029401a814b221d45862988b70a2bf00841f1915d89c6456e096814a911f00ec447486f807621ba8abc02f00620a2407992d8a26f03bc0789136a2a700c40108150a2a304fc190513b804e44ea8a3c2250cbd45162828b5ca27703b496c5009a0120d52803c37f2396401c1aa513987e20f8c2bf421f843e08442c05137851200cc96c511fa23e1f0289ac1db02660672899c53116b5381e70387aaa26319345ed512d9f26469a895c5e10ec544a663e83b6a24f3ecc23a40bb8b8202ea892c0210479186e30d8674a24312cc305430386060ae270acc41201246923ddc7bb0cbd38460aa84fa988f14943108669188d21fe43f91a69c1b383470a86791c21447e3d691caa23b074c07a4c8580ca321288dc58f0ec5446616e8608a1eb085c16c8288a14711942d5508d8c9a1a2a49cc505127107f60e981fca0ab04148514e8f822a024273fce7f1d1d3dae08582fa99af019c66b4919820a246260bc1cf182d39ee163926e87070b2c1c14b7d84c22df217ac10505e9217e081885e9aeb18d482a4cdd897a39ea668c4491ae911467b584509863072c0c34bf7839e2fda614c2d519a120ce16388329053041c4144955893e20223dec49b0f791ede16487b68f6b01a43da40fb83be2552020c04101f5309e099908c983b044c66e41eb80ca07aa3cac36f0f29306e04c8669013a30a47f08c27013630748ed8c1b198230c4316862521e9422e334866b034200c484580f125b207740454e1781d201ac03887050cd203b43338e170a8e1c7a688c1df1a210a8616d82a0a22f077c6035113a1f6442c89e5111a2861224265910f87c6138a885c01f0042442614180f3091144162ca8efea203064c29350ff8ce643f60c985250c6e0daa87dc0df01c20a0c0198488a1eb16542d8889aa1db12d461650c58c560d9285fc22f053542d60c98d08a14b0c4c1a050a1872e41da84cc5b7045631e283ec02f003a08f283ad2e90002003c605505586ce0db41b887648d271a4c12650438cae0d147cac6350b593dbe0b68fd49ecf040c77f4f638c6e0d127adc3c717e13d1e1ea841e9e4b044c05e4eff8d264262741c20920a939ee22183de9cab195c2b185a68f4f0dac14e87a69a2304ec83a4d098996149255fc1df02a5271e31c897d12ef15ac01a47638c86271c33d43f7842e1d8a024c049089615c41fb4955896214842a14811902208a411689769023256411789628efb176c18546cb85a6095a22ac0211fa108362ca8abe807701b4035820d007610d407680db08aa1b2c2628d108d97083485a445580da110c22490f51ca9083610686cb02d21152365c6cb007610d403590a51ecd1b2e40884350d96083407680db00d639ec22a81690efa25542628d2692ab10d4684477d80d641f4376445580761df44aa84549cf7115421a8519041a059c01d877d8efa0aaa727c67b10ff3e5432f4811902221fa715c205214121fe01d86cb086a21fc83e8d09a17a342243fc44310fd0a861ae82a09a1708dc2c24c6b85561faa40bc25f1055115601d8435214a11523fac48f0ce91b2e365806b21ea1fd46b346cb80761124221843501da036c2628f4c8d733d547a385cf1e3116be279815c807716bc038803b086a03b406d8f4308b2131479e403b886a08342d7803b214a31ac35c81690d960ef486246cb8d7201c403786cb1e063dcc7938f5b057e041412f90ec8d9701c403784591d063bfc7928f57057e040c87646b980e201b472743df9a1611342298f72807716bc106807100de1b2c74083df1d1a00ec35c82a91cf6096c40b46b981b6006489e403b80e200ec6df80f91c561ae40554e2b80e236fc07c806f1d0204fc715803b22aa01f4729c2631d450f7e10686cb0b5e01c40368e2d024a04fc715806f1d020f7c355904300760512727ce4f08b2394a365c81121ea16bc106806d00e2393c0928173020200ec7b98e830d9601f2408c551102103ee07d80aa8faf18cc27145af80d601c46b2806b00e210d407480db0fae35f428c82ab214a35ec2a890bf1a49083621a80ed01b6131410685af00e201ac7b38f631ae53d9e6ba8d79086e36227b1cd7b089636026bac4411ae9385e036806b0cd21b8c27988b08b5f385c229844d0b5e10d403890a51ee5385e2d7820d00e2))) (q (ReplayFast.packedGroup 6 0x1ec43d685bf027e40643c88f930eda1de4137831f05d20bc430b8b47187a2ce43218531234e13e46f38381075e01a42f290170ab1154e18d8553165921fe2828b5a8aa71a0c1b9819306ce0df42a989e90c8621fc53849e98a0a29c22a9c1930c860dcc11789e90a0a154c2a4917715d527a665e8aed0abe02ec4f44cbd997a45b48b94ffb8176272218dd29519c20c6c5a54cbb8f0632ea3c0c7811ff60c8c18f813f0c2a4a1c27146838d06064c94b4683a51a37cc3418b4899c3064c341c37306ce18fc26590b524fe1a0c67052979be62d2294ad24d166d4a4e0c991a0a51f1c3c3a0528d9be62cd2945c10b097d4a262f890390c122ebc303527982160b0c824524da49a3e761b9819322bd196e32d8f9d1f61497e2fc8ff9243e03d28b3c373005e459a924c4b50b5548de84692790a7d47260529236a1ff08bc87f4df3a39237ca8b7c22d22dd449e0bf81b49be7497c9248ae116962ce4534912706fa28248d382ed1be54a1e1fa8576927b14c449e4a518bc22942941c55f0ba5492692f924924fd33863358ce1176949fe0c9837318b614a48fe9238a493132c924527d8f063ec293dc115037549e636f84b9211949de258853e856701c415952758b6a31e27d2c1931f4949ce30781f708e949c65f48352a4df06dc0298150a4db15fc935c05d046d1d9633587649f2f3e5c32f490d83da2432934c4b1228549260c983732491499e4db8057037140c602e9031081549961fb926386520d92930d2390a51492631b84d3176a007c924525f8742449a92ec0e10a89496e2588488a4b317dc2608606998f0844663524d86e6493292bc5d91b09494e0f683b6a4a317642c349b7836a26dc0dc524f803e00cc205524da2be062c1d0918120ee32362fb853e962318f42b18c8c9437286c2dc85bb13f1286e58885c51435492e2b38236a493054491a524785da0ec28fec0e323f9490e492893b16c3141c5b0524182ca0cfa91fc4b10966468a91dc51909b948e62588544a46b0dcc392836703ae06d2918c0a101460da2917c4b91f75249628785050a162492916c0d901c607fc7d35167831e2ed218dc37322be063c1b9915f22ce062c0b2431986320c6c01a522b8142027c0dc5187a30e4892392c1b50e4a06e2914c37d0d15459e18983a10caa459c1a4522781e614fa3b2c3650eca18e2912c3910d15488e1f18488a017402c1904cd38c863f7258cc5050a162c62640c5610bc232046694c6d86e618f43358c6ca443141459c521f83ea0f3290ec4c70c2e454290dc5d91711486631484d52001485e1c683132089484e114831ea423094c907c5ad0b52482e25b8fd0a3fb03bc0f28ffea38f04fc7ee5151a2a2138a8cbcfc7046d449e328831305330dcc893426f86e61c443a183b1076e0df40f48365037609bc0538298a2db04fc0f481b4a2bf0c4c1d08366a2bb0c4c1d08364a277158c2c1512786ce0d940c5818f07ee4112862c3e309193e868e5888d9f421eac30a888c9c0f184c3c14c479c0e19823f1c7e3188e2d1a759c5db1d65311e62387e3216a2692578c5d9094e464a3f1caf123fa1f8a578cc47216a132c292915f0c7e122425990c5238e311c3f1917d216a132c292915f0912129c25991270a22319423c8af10c19449e62387e3216a132c292913b22be122425384b323e6449c206513b8996457c24484a7096647cc8ae9127803e465c8d950c5a07a3acc88949b585a618223f1d0c5091a0f8c01080332286129c070913b1fc2311c3f1912722d91f8e86287e31369449e8938518a413195c2b58638a3f3044430551e3845e08b44e8516787ee0d925dac36b06ce0b6c14147e3a18a47e48c090c5091a0f8c1f883ef004200cc89d8c4708fa2ed4904916d0a02138c09f863f0cd61f8c5a58a690c8608bc8b94bb5a18a311c5da848d006644ec010916d0a020f8c1f783f10c7e19ac23e91e30fc7176c3f18641062618e23f1c4e3027e0dcc8b3917304de088c3f182b6a3c7342c5a14bb5a28612cc25391e31769467e2df89e496ef190c5bb516f845e27225bbc64716ed459e26e84e30a0204fc32f916f0f551f8e1b984dd09c6140409f81a90cbe0dac3d5830d0fc52ed62468033228603cc141803101e203845da8673233d43168628c47216a269a862d0c522cd460e26584dd18ca0f8c02d840ca18b311c2658525032e18fc81e90c50bb242d44d189a90c86482a862c3912189459e623920f0bb2460c2ec9166a41f311c85a89a7188e42d44d192098abe267c3239208a38b03cc8e2520d827e3192905c55f241302ec4b049c78cae271a903c4cb23ff017402c84e29a17176468551fd891a0fbc1f891b2a3e7176430351b38c7619ac18991b2988717648a1848d094e12cc6218d0a988f47cc62391f9a286123407984a7096600cc8fb828318f547de2ed8c42a3e7311c5e8914301e6038425991ef8c0e1df430651eb86260db28f1c5db0c0d4776117822d138147663b98754a3af1e043a151d58bc2192433d4fe9a242450a623cc470bb63fa44ce51d189e636ba862c8ad0bb619cc052868d218a12cc2fc90fb01e9473e3a58754a3930c4c63d838d0ca20d2c1fb8340a1ff08b44e94fe99fd243fa8e3d17d0bb616ac8e383f718f5471e32b917d0bb6169c2d583f104aa12248e2c0e1094e0c2c306512d86ce197c1be912d0f51) (q (ReplayFast.packedGroup 6 0x14b40bf835693cf488c25991c48c270c2c306435786ae184c33f483b86fe491c50847c1844a101c1ff80bb0aa6176462b87a90f663e4c3a3883b0f8229f47d684cb189614a429681911c9e407401a85671556315c3d590190176292c4f38a8f2376469253ecc570f661d1c3d5872f203202ec5708a4714aa29941bf83b1234a0a341aa4a65a51a276252acc570f564064553837f15fe4692523ca4506fe29f47cb47c18aa6176488992228f0f075c91581fe86d70284051836a8b2f29945238a5513a22a1c544837f0c9215842f0867d0f7e1f043e190190f0e1d1c8d291990b2d08961128b349bdb3c3c7fa8ebc9baf3cc479c86791e752e1e8e4860c907721bc01d8b871075373e0528dec9b8b07941b34225a0620894685c5d91bf52efe5df8f131bae0a447644bbf977e0a341498dce977f37141478ec095ff19843d98747248e2bfc4ec4a1b8df6022c76c86ee8ec717648908d0a8e5b013c81d42258aa60c2c5e282e7152617645df90311a161cb43b183e517da286c0f48b37044a315a50dc0bb036e06ec0968ce50a4614b459b8a1b1ff51d8e2a990310616342c05d85d915d20f9459685230a5214b40bf8a1b0ec52a561148a9496b706445ad49518cea25440db51038a8a149a685cd0b09110c2e079830aa063176467e90311b094226028903a9bf73bcc660d1c90c112f160779088977f047c5df472da3922f1237bc5d90b010c2e070830a8aa70ddc1d68a930bb218f481e86750cd2154c14583051a52426c15a82350466022c8ed82891982455c81d847d1fc244dc890910305761cb467286fb0d8a00e42a184a3183645ac34f90cc8aa718f42ec83770cea19a46fd81f503e6024436a85530df6033404591211a164b62066d063019a0a3c37b45538cd2176418090930116154c95486069bf718f41bb86750c5a40f46fd858506ee06dc0dd8c7f0f2d084e31a821324d93e8606f80f31f414a7e0ee8ce4a53b09cc70a4c2f805e30ba839c05d0afd37ee70b81b70376028463f812d20e6016c0458ded87c600d267fcd131bf633fc0b68deca403002c3bd4d29860a0ae2689cd291a2605cc7184d2982ce05a46945167881615942c050e9860a0ac41e6907985b60a2276cc24121d131fe019802f0cd2339483c80f117174b6c0454ac7a4020d12540c4cb247529fe5408ac716ea2e2a41dc83b22ce491c43746a58d4a0c7a53eca7f0bc229f257fd1cb0f661d1c1d8828d200d2bae16f825695273b6463f85d9253a015411b85670afd2a4617185fc8ec71d8c57589e715fe09cc54949e79c9e2a444f34a8f951e16e454543b386fe0eca47ec35111f935f621d8d7ca53b31fc928529b9e663d3c33c8f52a52f134c0c892972533496c29452978a46149424481911f9148d60c6852496bb0dfc5ae418f828e063c91a4b7584e62dd294ac65714a618e2946c5c50b762a7a54ad1a515294a1e1148e14a4ff08a48d2524d868a490609b8638a457037c06e83aaa2ef472430549e7a3963fec3d59019063e08a44f34c7f80ae3b6463f9176a4433dec86e8f86a3fb110422c8d64a2ef3b645288c6e94cb299454385bd13a1294e18a917694a3015c4d84763966e1d8c5288ffb151217845434a5194a2294a3b1c76314d9472606f80e10bf943de29e84cb21ed45de18b8034a2db12ac2624ed99db20aa405985d91de544ae2fe860c9de744ac3074d5f9abe3bcc1358d4e9abf09841318d5ea2cf00ec40a512d85c2095a895c4c5095a18227cbc6431f2d447e78f8f5f06a239ca87bc53d0a5206342a284b90956183213cc2cd04f141d62a280ef0bf9393e3218e4ea013019c87b4f9f832214a2575cf9f15222bac1878a9295230c3c5484ffb8ec643ac555c37f15553e86262860a9f3f2b9c8e587630f561cbc1ad8a91952217845474aab95562ab276cc3790bb218f42c0862d0ce93b3e23590d49c0f35b4791825f1df937ce7c68035028e137a6f3c637068135667998f21075e3a42670c531143d32f6034907498db016c0a84b8786fe2142097c12f026218e25c2c31706812e060eb83aa95db2bb477682631ab12dd68d2837f20112dbe0ff81b296cf14c442b4b5d8d4a46925adc4d30a492ce61a6924095db09841358d4695d7447c6f34a71896a11e24f4c47922f23eca4bbc22f1f4120ee01d883a90ff064c29447bb85060b74168860c8d070d3419f4617869a0d122aecebd1db2173c76745538966472227cc3a10f350e8e32b85a88637006c0a8922a83170dcc0c591fc85330e8c2fc8688817702ec636829917062db41898ce085330c4c926831b017631b41b984f919c22e145b886430a0a197c3d587a90f223e4c64091a717020df432b829889f302ec6368373228a2d8c5b78b5d0326190c896431b98da02ec6f98b5081770c4c05d42f19c0e15d2174c56912ed09be32187ba817709bc341916705d2338418d864305e214145ba855f0176287a178cc7b23420fdc0c592170cae0bc453f8b87045e15742d98f9f23390bc6321855f01760bc432d822f011e44ac53e42f18b6628aa174c26f0d06459c94a929318f646841fb818b242e195c5b3887f0c860bc404782e914f90bc6117865b0b662d92174c5e10b661d8a137c6830636190c2a98ce104de29fc2af8ffa84df154c6708683244208bc18d855319c21a0c3218ae10cbe3e848b987ab0f52) (ReplayFast.packedGroup 6 0x1f7432087df034a03b407485450fda22b463288a68fdb00ec038806f00da01ac7bb8f071cae362c70f8e4f04de39342518421024a07340b487531f9605723efc81d0fbb19043ee87df0a62141c63547df80ea1f7a3eec641034a03b4074854500ea1f743efd001116d1f76038806d0a620aac86b8e571f7a05a43f54641834a22bc63288ce834b01d40118019027e069445c8f4b0c82052c3ee900111cd1f7645c80ed01d215143238fdb10d642d446746418a0e1fb20d2c0230032054403a8641115a0aac0d288b70c8604fc037806d0fbe0df41a4831310ae1f747ed47df8fba09ba0d2c641115a03b40748545034a03b4074854521ae0aac06d806f00da1de43f585071e0e395c0b68ea903fe0f1c40b8f2a8ef301c40368e4b1e9e13ac7a041a5804600640a5850500da395c86b81a502da1f7a0d2c64b0a0a01bc783806d1cae04fc07480db1d5207fc0d283ad1ce2071c09481830dd209bc0f88fdb05960e1a320c0ed01d21514401877921ae0aac265852500da21044008641034a395c3f5816d1d51210686b864b0a0a132c292806d1cae04fc01180190296316c0d28ea902da43923bcc2ab099604fc45b8779103a0c3c669480381da03a42a2813f00ea210426585310ef20c3c669880290832074401d0011df501d63288075103a01d432088b68ff337ac1d946418a0e1faa03ac65500e9106631586290326316c1b98c3a80eb01d420c87f901da03a42a282ab0c82036c3f581ff03da0d3474947f98ca2106432a8efa8c83220c155864d110a14c443b44198c82106432a88ac8833106432047798ff2316c42b44198c5214b420c41ef8f661d1c3d8877903de156408583b689f7049426484fa8c83190407480750cb201bc011826f0f970df459c46418c82195445c464180ea036c07481ff0c8203b4038806f00da01ac32b865511be22142a287cb0fda07b401d8e331d0a3a84695914702ae163c20b816904be040c3488c468b270dcc1b340758caa200c46788411006164c03a86571c9e22fc2f088c49083207403a480381da03a432a85451ca11ff642088028fdf1ff411687ee903b14143eec50f0fb9164e32a881d0a62229200bd019061e46948d79255007a05042c983db147e005a40ec0750caa190431485490cbe1eac80c88a70076091445c88ad0a5a14943fc819316ce46bc8d2813f09c6100445a881c9ca318a420c4e4d8b2a446a720c43d1ed122b646785311161224601d824491131fb429887dc80eb194403a4419915a148a122c8890a62224203ac0ed01d201bc03688b7083201d47208ef70caa151203ac41910561fac036806b00ea34341318e4c80eb22dc3e480ed01d201c4035806102ae056432b90a711ba151477d8245048e35ac03a8f40883320ac72880ed01d201bc03584190fd619542a28efb1a9e3c2c0b68d5f078e3a1220cc0ed01d603a403886570caa23742a28efb0bfa3ca203ac417083201dc03a4e5181da03a4038806f00da195c32a88dd0a8a3bec7218e510b1e396a87bc401219d3bee4738531116d3bde038806f1dee13cc77d50e182d2059c6964bffa0320c3c90e86188d2300f43488bfe992f325c04050df8bb60c1430450d18cae29fc31a8348a127176482ac401204540c616e8ce7212940762d1912c9ed70b0c7b54e7b839239ea7fdc6671c6d20ee2ee883a98ff19ac63f4911859e24427fac06521bd3f7e03290e0929316544a4820c9817113401f807e8f4305b482a84431f961e84009800318153cee89491ae9e6315a47e84f138c9a1a1c171908c9e1f3fac6364ed9809a0232760c5d925121e6a6fdc05b081537d608e918e988b17dc6224d8d85ae33326bec39b073203d26bbd1c30c0d2fbe7078d6902d239225b7cc7b071a0a741e6430381660c0a58cc05700b606ca57fc0a1014a14a2228c4511aee35f46c64aab8142027c06c80e316dd2a4e314862b027915962b283ff0afd2a3e8b385869513424c0454a878c6a189c1a14a818b4218e253fc6570b59063e18c818e93cf132c2678ce4831f063c01a483b8ace08cc2c047f5a1ea154c2d4421f843e0a222a9c5f5051108962a9834d044a0de454985d90c7a279c41d823520761fd253ec0df17dd29960e98ce494ab03c4525d143011520ee2ec883a93cf0894447c5d922e920ee15b85978ace1bda15bc2b705720bfc14442258b2e33f441d82250aa6279c5328925169120ee8188596852f09cc14b4597844a165c58c8b588b2f08942808a550b2e31d4921459794aa19a405d8553044a14042ec863d1496223c5738597166a3eb426583ff080e37cc2b38aaf06fe20ec2c089e70e7e3f1c6258f930c8214b433f4a559692292e49282248f1b37d469090d119f11b5626585290356138a1abc78d0ba5033637d80cd0da908961ab82250bb2292c5a584cb09c615fc2c381492495292e1ab8553044a2d2c26589e714a90d5e11285530bb20d5c67e8d850446279c5258a6589962956625852903be43dc1858544949702ec5258a7f15cd292e05d8c570f5640643e0d1a5154d0d5e05d82250aa60d5c3e0859715ce2d2426584e3027e2abc41d8fdf0e811f061ab80bb044a154c2ec8a8118ae1eac80c87c115c229545328587148f088c8d247c1948e29321abc0bb044a154c3e0859715ce2d242658aaf06fe20ec3a0873f0e5e3e4c4f38c4b0a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1072364c4a7244519ee00e867a847f017401a83ff047d1a5604d80991b791a462bd823e8cf700c42064641857a0bea308c11917f517be027823d046e16c62ee857e8b2323d40f689888af31c940ea81b48a6701340a8452f895e0fa41a944fb8b1a421c37e878b0b9113d661b841d09e3003c00a88e089df14c4276c98303da23c220bc98d03da23e21eec3e324b50f6e8ec85e8864312942f7431d8bb60f72178c31d0c220bc218ec88d0cb90aae2f885a6849b124c25f423f80ba08fa122c56324ae33f4819805d241e094c11b42278c66149429483f124b507be3348b8883d73e3426e41a58e5646920d1c36f06d20f340e98df482f30dd4902415780ba373a0a2c5db2079050e15f8f668283074c0cd40b780c602da076c0a3013e0abc40340eb823201ac0f288368183028c16c80f48153126c1ec841a80eb117c5d14061838e0572022c1cf15f101060208c1503d5005e00b88948033040c04040178fb2005c29682ab003221c4074806f0046228428487b30e8e1f2c3934019802e14b407480ed0a7e069400c82ab2172018403a806f00da0e5c1a48637007602a4428804510a502a685c806100ea01bc03683970692188c45085071c2e01b4035850906221eac09f8d132032319485e91a5103608b411486751152177441e40618fd607bc3e94019802e14b415580e901da14fc0d285010a2e146400c87eb2172191c70e87d30f9a1eac187814520320c7c200822d0fc1006607480ed002e14fc29682ab0a2e132c28c81a500ea0064022c06f00da42e41cb88690692202c284830d0f561dfc80c915107ea100443085c1045a15e200cc0e901da005c29f852d0556145c28c88a10c7e385c2848647028a1eac2009019234a208c3f783770cea176c3fe4017834a40a4022854b034a01143ec824501b603a40ff801910de42e44268061002e1444439406180e201b40358d0509e6349200bc86f0f8e21e406d80e903fe0c84283852f007601c403680610a2e220c2848647062205143d5816908024064716887b234a13b411380168033011406d80e903fe0c840d287d9048a141c299803b00e201ac0118019018213d427981571a4a05a46fb814b02a2136c74a803f1ca6050485c80a90206451c79d8868815301c40358d2501d6009404086a90d56068c84e912f03061fa472f8e8903520a046df828b0151050632088148183011406d80e903fe0c84036806b1a0a03041318e348183011406d80e903fe01c40368e2d09da13c40358d050fb20c84283803b00c213bc39387430e7e1b7410581790286050406080810d524274124824d0196105c64b40c180da082c0358d0500e238b40758061018a030408180f90492389c6da86f522ca1a5471183db063a1862277c1a500ea48a2190c07100de01b471284f31d01091612290290a0e03a406d806d00d6008c00c81ff19fe052c0a8832103da213485a8878864301c40368320848b141c07480db00e201b40358245205207fc6898311110607b4190ce3109e63a7a188c6471fb5091603a900083df14143238fdb027e31943ed41458a0219647ed8517027e3182022c03b034a03a406d806d00d60aac12287eb0a0a191c70e902921721eac3d481ff0faa1f4c80c876d03de3f6c8d284fb008a051436486cd215a1abc03f8d2b03d63452122c1a500ea03a406d806d0a0e09143bc90d71cae05b475481ff077a1a2a122c2ab0076069407480db00e201bc036806b00c2145c12287c9205242e444181ff100221a40f6813f09b63cec7198d2b1d0a3a8474c91af04be040c277815709ee00fc1ea87230416325a122c5071c3a191c3d59019007603a406d807100de01ac81490b903fe200c09f84db1fb621343e281ed03de0c8419191471a563a147508e99062209941ea8690834b164403a81a5048a225433d85011c3a1ea47c987ab2032191c32c80e900e201bc03680230a2e14641a692170fbe14c48d38e4f06fa177c1a48cf50c6a16c443288271fb6469409f822d11aa100427147df905a21ac46f91a524fe08b442488d908021774811459180ea0694122889501da03a42a288a50a0238743d48f930c8e01c4037806d0a62469c727837d0bbe0d241868f290b211f760b483208b2301c4037806d1e02390c2c884ef0c3119ee28088a51c3a1ea47c9806f00da469c1be833e8c83008c00c851102a1091612288b7055606943f688a6848b19ec32081a501da03a42a2807500de01b403582451df6200440187dd0fbe34547218e4b078e20ac12f8e468fbf200c037806b02d235ac1e3882b1abe363a3eec80311ce192c038806f00da386470487dd077a1f7c1a4480380da34044018dfd02da37ba401c16902e638ca400c0e901b601b40ff88831a0207b46fe81691c65091615585310076091428888ae8cf70694011801902a219ec77d87ed8a22224233dc023003205440a5813f01da03a42a2807500e201bc03682ab11ce192c3f68869235e1c8c7c991a70cf60df42ef83490c6a16c446e91d511c51fb685a88ca8fbf01c40378635062621a48d787231f2619ec2ef85950b6223723eec8e700de01b419f834506fa0c3480591a68c831fac44482aa834b069407680e90a8a01c4037806d0c821f7432187df18ae1ea47c987ed0a62469c86b8f771e0e395c7de82cb09de393409281cd02d2056c1058b988fdb) (q (ReplayFast.packedGroup 6 0x367c6ce82c5048633b408187eb087a1b246d24243894e367c6ce82c50412165412591710e361bf439e84a30bbe090c052806b0232013c6d885ed0bd2368c17288290cf203d46cb8d4783b236ba2f4c7570b2a128c2f48daf1a3a365c7e18dad09ce11142104d1d820e07145be40eb893612546d48dab014a03aa2f4c2bd0412163c130824b0dfa1cf40f282f9094636ac2558d1c816702cc6ce90f10dfa1cf42f485cf0677416c6d440b3896a07940358bbd17760b6c6508361022a34446cb81c11b26302419d80b30501351615f858d094a2df429a85ec8ec31634130801b057e019c101800d002a00141048d9d05b60a0c144828b06c20bdc6ca871b220e455464580811b4e33b46a28daf094a072c3b04d4580e20b6c25a81e501d632846d58115093249e40df8d9696fb16341308761013602640068d9d1b2a2df41b082db05160a123b0c2bf00ce23847159049040608246cc828b1b3a0a84641876106be2ed2635c58d17ce31aa69ac1d1039236bc2908d949a6736ac2c482bf17ce006c03982e7177a2eec84084950932125c6d38db31b5e01c46908d9702422e9c6d1879f1b26078c699873897cf00040068be69a4316240ec84b500e2168c6cd8db1057e098400d85f5183203d46d5811519da11646988d211b5134c604e8493210134866d8811519da168c6cd82610b1234c46d18d211b4a1fbc8338c109a67109400d82610b32162403887ef213a1aa4040803702ca04dc94a4d31896a34be342829e9a571ce46d44d2187c2496a68fcd93197241b268ec59517e72fcc2f6478985f236c2215cf8b1b390be62208d1f08563dac135826719da36641188d9705f2322c1e983d91b52154468e42f99a3e10ac7b582671b3209ac6768da10462365c1308d9b0652368c0e1810b05860be4145849500d2441c886809b1a4110ae215826b04c2099c6768da11b36366411883291b2e0ebc6d1442b8b16110424a842b083a441c3c4442b8882125421587898ed24a2a215c3d51b4a005400382c30216347c17b828b0b1611048aa91710f12020412585c919da366c2b78051085636641468d2187ee367268fc58b08820b0c24a871b0e2e441c3ad8c8b084217b41e983d90a6236a468ed25b1b5d346e25190471b6534566d88d1384ba07dc6cc40b386f202cc0dd4c7da48e31f4909427181ea31141388bda9a0b3a4469081711c513406080916299eb20cc8e0906e99e706ac33a4cf199e20a441468dba99e336dc1478e3a8e1b0414386824c99df05b40af4cd3896e40742d1803306a5328e0e084eb02bd1d9e010842c890709342e78767248a120a64bc679161931ae16682632101319e85689568d7712dc1a944bf8d7612fa623c2c9194530ee61d8ed71dfa096c6b64c3b9876098c12e8d3498773ac41348d4695db2bb47034c159cfe43046964bfb842608e24aec25d04c6350a474c95d11d12ece5ca8b999cea098c68d4b9584d2097468e495d83da257257cc11d078607640ff48bf8272066a415c82b15f2238c45f4b67a3ba27ba57cc82b04ce09a412e8d44947f12ac36785449437110c21b8d78937b045c049498d822e02424c4cc670811260e90c851482a3016c095815092ef361c2248f70855718cc31482aa91a7234c459431b814a028c050836d0c6e14a200dc31b112e027c0508fad003606cc3fb431b8636225a4b5c09f01462eca18dcfab01c600a47d680d903fe0ddc18d401b9f5a00a400d815092d3039c07180a50142440a4a5c291051e380a49ec62b0c6a169a47cc8f521190f7e22483de91eb039c07188e79f5a14fa471c26304d609a475748df852e25ac388436b86260daa46ec58f1b0522be45788dd19de0a3467948dd851e0a4469948d98bb2182246ac62b1f29233e6cc85711b49232e3be8606918b028c05083a123d522fe68f8d2e917304a460b48b7805a006c206427580d203fc13a48b5a20e10723dac0e701c615121b4c0a301420dbc1b446638f6a198c61848af99e234c41498d54915b176c5c448a986ee3fea420c5c11081229e08880b8914b14847dd48a1a35a0bea30ac9bd045a25a218fc615063d22568fb80ba91231aa403e488d8422055a444c8370c0d2216261860e910717d46fa487b8bea182243ccaff0a7d21de49e894a90e7195c1a4435b861e09cc1ad4871845a406a437c5d923e6201c304486ba47e464a434c1d903a6461a1b1c363222e1d92432c0b30571218631f83790ce9215e1d4816487df0fbc28e92d890a718fc428c341068a07849268164909b08bc1784849803e2e52420c22d05e120f62ee8580906f12e46c6482d83be3712415c8231ac23502411c82304be096c76548239d72099477a481d8cde19b41588a1a8c83040c1358640903719cc0db48178c8625da40ac63f101719a433a4807a3462ebc36f480397160f8c045480180b61372098c12d026214923fec0a305ba37d23f7c2cb049d1fb63148de68fd7128c88247e185ba0a223efc4a9086109663ef8ed71e46096477e47df8fbe099c12e8eec8fbf3b141308eb08fb7008404644399b4a366c6d384a3040a0f5421c89488e7f00f439f47d984d602123eac03d00fd1f4e756817702da39223e5c257066240823e4c12f02951f1e1bb81b68503339c14047c582da37c23bccce70ec11cfe132807c8e4b460c29446dd88be477a366c3d90936) (ReplayFast.packedGroup 6 0xb342c688e10ef6001444849cd80e2006c07a8ca105760b7c16a8d9d1b36367c10489cd04961bf439e8ba918a3173c48cd17d1b5114d61668263092212d425484af0bda36bc6d58da908b2041429a8d308fab1304967402b9f6633b2012c2171b3a083c6cc802b004a1f542d1891918a2369a3eac2171b3a083c6cc80330056009435d8da709e636bc25c8ba70d0a07943ea829f1c3e0482645c01b0d261d3e4a48da28d270b041678d9f1b66047c25692ce87f31124131858f0d25080608b82d304ae3ecc6c98db1006e013c02888cf040236946d88dab0896042c08b809117ee11a46d3849507aa322c1fc874e9af315446d74bf79b5638ac6cb420180a236942c4810b1b2e045c6d886111b5a113c0b7809108ce369c2758ca31f9a3d1a085c20117ee369c27d8db1021636b46dd8dab205e36941ea8da104623ed4467801f065e364c2758db5225a35e46d94db5a2762882100cda11b6a364c5fb8da709f625246d18db1003601ac1188fb504023664467801f04ce379c6cf8dab05a6180c3088c1904ae0cc46d98dad1b5e1a3c72a84eb0cf22dea5fbc4fb1b6204545fb8da1046202446cc846904ce367c1e3833120020d326dacd8d09f52fde27d806b022a2fdc6d781d9003612d407a82e1259e0244233860c99eb119c3ed8fa897ef042c6d681150a9a36ac580c467172d1af63f486fd0eae13ac7a34201840236b40288115011a40bc2318dab1b76369a27dcd9b1b62045435e8db31602367c0fb80911f66366421a805104ba13ea580cb011b4e36c41308115012208c421a846317bb366427dc8cf09f51af66cd8db1022a1af46cf8b011b4e2fdc048823108c6233c92889ca960336c4130810b1b5a36ec6d5902f1b4a0f54222858f057e04547d98231006e366446782051601042e6d881150c2202441188dab08d236640858da68d7b36c408a86bd0c2202446d584691b8a369a35ecd9b0d7a0f1c1df8bdc8d7b36b40358db1003620dc6d782d7022a400c301828b1b5637146d384b717ee30a471386bd1b3a368c0e98d93041236542748cf497bb2f7419f410b821636ec6da4e5f886a114c21683e11b492fde25b811500d6028c81382dd1b4603d435e82cb03b2074c6c98daf19362fdc36b905f1cbe0814124825d1b612fde5fb8dad08d23f3c010920a939b006c2c7858d1b4e27346d94e5f84623662729c1cd00ca3944886915922e200441284e51801600348614279893e09e2726c1c11ca1380e7268d929233026c2d18da700d236c407b80e101ba037c06c891919da046408a8e271b56365c6cf8495057a0a341338e03209124662d18da71b6203dc01e844904d2020435486b11232432c6cf8bd9857a0a3417b4919823e36ac48c84950932369c2d18db29233046c6cb811f1b5603dc07080dd007a162404d8bd91b4e246472982c70592368c6d983371b2613cc72dc9bb1b5d395e09a92409ca7018c42c877b1ca3364c0e18e4d866e368a5ecc11b1b2e047c6d580e1007a36c422c8dcf0b12088c358874b1b6209a422c85c90aae233c6168dac8fab047c6d58e4d01ee045c676811b1b2e2f646cd80df0faa369c72882568fab046c6cb811719da05b40e0809b00c6047c6d580f701c2037422187a109e61f546d786a922aa1dec71282c91b4626ec6d94e51806603841a94e4d89261254723cda90a5e369a5ecc16d058a2f62721c2e7097a07a471881209c7710d407b8dab195a04642328d9719da36b46d881770fb138ce1b090f49c6304546cb81191b5638b62348e2b8aae36b2714d087030a3662713c06b022e03d2712c09b058e4432711c0c701a6125424984970932369c6d48daf1b66029429788371a42367a5c7c2bf058a367c5c78d9c9c3f12b44dd4e1987d21d72649c97d1925385e0378bbd17761cfc03e8d99006e083c01f803512fa3692704cda11c0f0cbc6c94c8b883a322c2c4858f1b66366c3b8912c9c0707040df8dfd9b2637de6138d949be310dc6d28051086a40ea6f7c41d1bd7163c6d84dbd841e366410d8770939736746cc8d9f055e0a344e5421b8436085c6ce822301c2045c6cf82af051a36f42318db10b06233c4e5c267139536f60198fd098a32e9c8e840eb894203ac6d745c7878e3682085c3d51b6e125400d85c71b8a15c46cf810b1ac2163c6cd82e11b7a106c6f584b31b52093462880489bd7045403586bd01ea364c0ec91d09b7b0f546de4de784d2099c6768dc51b3d373e08280809ac3358420e4dc59b4236ec6d682011b4a07dc6cc85c700d6006c41b8daf07aa36dc24a83c717e207546c984f3083636f63a786a10091171e6dd8dad040236941ea8db71b660be42c58c8b1b3e1d540fb874b119e171c32c91e11b4136ee08a8413097a14046dd8473012136ee0288fb49b6f110c21f843719da36d66d682011b490f4614683d09b1b0cbc6d04d798b163694467843b191635868e785c89aab18dc3148bbd177616242c592711b4d35163f183ef89620fba4a4c3291b410f5e39c8da681270f641eb8da71b4a118c0494761813643ca121c119048610d40c242438486041c1188d96848736c416684a30b2a357c6aa87990bda1c6c08c806b05ce13d417d81bd0702368c6a287611b5e252425583d91942090c6d44d5f84c236c26aac5950946441c8b8841d002a08322f4c10b059a097c22187ea8487))) (q (ReplayFast.packedGroup 6 0x2646ca81db1a3d1e8613182cd18d51dc667382888e6700946cd826301e2031c3688daf094212746d38da907d21222368c0251b3606f40f181e503b2364c3688da28e3303540128d9b0b1e093a368cf6f1b2d16be2978da88a3b041c08183899b2e042c6764219837a07840ee81e51b26326c2d78dae82bb0b0c17d408380fa020c0828453089236ac6d285411b4d03a60ea81d31b261f946ca40c583ae07840ee8d9715a2364a012cd8d004a05746d980c501ba36c410c8da70b161b44074421982ba364c03280ef1b7a095c10086570b3a367c6d08db30586042c6cb8107018a06f45de8bbb06520c9c6d18639075e20a438b8733186a0e246d486791b5e14747f040e98216365c0ae8db31b2603a41008d9f020e1e843a740e981ba1dc2012c15d1b66364c06281bd19da01e40748101004a36b45188cd51f961abc042845b1b6105766c980c501ba03bc10c8257193a40742c48da70da233b40b68d971b42074c0ec81d71b2a326c6d78da302ba0112368cdb11b26042c7d980911b2e013c028843502de36944678dad0c220f546d584951ac1086606e801f1f6633b43688d970432351a368cced1b2605b40128ba91b5908661078d99007a085c6ce809b043203140de8d9703a6075c6ca836d1b460d4416386d10c0636c46d58459020a125c05b46d19b3a36646cf82af051a26fa0aec6d10db2448c3ab815d0406083c10b8d991b3a20cc145828d19b6367a0aec257203a16246d38db10942112464240e99b2e075c6d181d91b5e074c6ca80c501de03a412b8c9d0b1236cc3f286d70ee62442074cd9703ae368c0e98d95018a086410b88fd1b39009667680c5020205b438c8db3193a083c6cc803d00fa1aa485680e9037a07740128c9b02b91c66676816d020206f44ab87190002000c01e8ff51b320b0c16480e91b3e23846ce471982da031408081bd0e3201f40058cea8e3301e403180c5037a040438c90b31b2a0b3c0ee8da2946333b46d6817709d236bc6778db090b303c406e846908ab115404640c59c1203bc5188ced018a01e40b6807b1b66365c42c81d303b2083c66f8c9b1b5e40742c48da7008a13cc2508d558db21d5c2104a319aaa037412981551b6208046cf8267146236626aac0dd01de1dc412b40c59b6233b40de80ef04d209ac6cc8da11b3e0cbc1948d931b4603146cb81d319b6365464d829d0fca36743688351197b427c0c34c9d81de095c6d8901d1b4e16240de80dd193a32f4676844919de36bc2508d8d1b2613cc6428fcd02bd33be0f181e503b2364c0628d96997b36c47d99057009e44ec4678904993b40746d380ef04ae36c46d684450b12037464e8cbd1b5e078c0ec8d931b2e03142758ca31f661b6402887571e8e369265ed01d1b4e139c4814c9d9b5a07840f28d931b5e13a44814ba999da06f41078d99007a21645d48da303ae07840ee81e51b2e364c64d8daf020213a403e906b02b92ea6676820f10b2085c6ce821906fa2ea46cb81d31b2a23f61b688fc9753085c6ce82c706fa33b410788590136366401e8063037a04048598ba91b5e36c40f180c51b252ea62508cd31b4d21666cc82691b6105de6d68cb902ee07546cb40799b6221646cb81d5197201e46d0485982ee36846d6807992ae21646cd80791c0d255e2518499093e369c6d58da908ca1ce242cc58d04c60b340de88591b2607546cb810118d610d4224845308b2369c6d291df1b552166166816d1b2e07640eb8daf1b46093c37e873d122101e60b68d9703ae368c0ec8daf0cf212946d081551972177c0328ba9020a01e46d58db10d1a21644ab8799220e321403b8a0508ca369a642c4f308412ea60eb8da3059e07646d78679094a074c6ca8099037a221c36392150e7a17b42c48f8b1cf636724abc1d71b460b3c0ec8daf0cf212942f6885981e203bc5de8bbb0b1235543e547a1837a0b3c25187a109e636bc0ef8d95193602647fa47a19fbe321404d86ab801e367421185891f1503a66d880c599da04046d181bd01d2038c5de8bbb018a36cc42c86ab04d236646d0820f19d232f419883270b12166c6d3863908921e846d781df1b2a326c4ab8e130db23f2c6d287570d5e324c03f84d3000e1e7420e8dab09363272355c0c51b6633b408081bd01e22ea46cc803d0e3201f46ca86a90d56077c85686a11b5e33bc0ad84f309d2004c6d38dad0b46332461684651b4a01246d54ba9818a36cc67681011b4632f46d384490f4202146d786a903be42b4568c9571b29216667681011b4606f46cf82c1075e09ac56890e2818b33b40808da3037a03145d48d9503be36bc33c885904ee367a42ccced02022ea46ca81df1b5e12940628da3037a03a40718063177a2eec42c82691b32368410787a119d20cc41938da70b3a18e409d8c931b4a48f470992010d5121666d18daf0cf212942ef8101037a438c3b989110b121a34674882f10b2366213bc101075e09ac13b8388997b03bc2d18cde8f4304040de844909e6128465e87a1059e0b046d58db31b6b180c6cf4ba9818a33b46da8da709462ea26dac129018a33b45d48499093e36ac6d483e9037a03c46768e131b4a117c7e84ba9825202640de8820818b03c406e80e919da031416482cf058636746d18d9f204e07840ee8d971b2636540b688e11b3200f4134871891c30e7c661489180c6) (q (ReplayFast.packedGroup 6 0x32c15d802f019e0a246ce82c70e9d033e01482bb0046032c018801d005e2ef45dd8319019e16be12b835d8b362a02067c0310052008c00e8319069e032c15d8123005e004409b84d30276364c96c8d951b52033c2c485a31b4e0b143318acd1b5d0b1684783f706d9033e2fe83a1212a47aa065c2bb004600a401780111b360afc1628d9f1b3a032c62482828197366c1628d9d057600bc14482cd1b6612cc6d484b71b4e0f6425c8daf004614d46d582c51b3a0afc6cf82cb1b46035406780cb024600c400e8029069e0c641b0835d1b2a30c437291070f4e36641028699007a33b46f88dee8a6b0b346d98011095a2e3a27dc1cf039637f2274c1651b25139e2c682cd04c6092c37e873d0a6911b624c84a3093e36ac6d38da9014a1e8a13bc6771b2e070406c8d9f002201cc0b681211b420ca46d1869304ee36c222ac16d0382000c35f442b858e3672009c1cd22aa01940628e251b3a1aa43a681550016004c3bd82cb0582366c6cf842b19da3e2c2c485a30f3a369a215c21704010e0e0e68065018a05b400384550d5245543a690ad02b6002c00983831b66334c6d384950f3a38942c4842a88ab0314227c07f071311646d84007839a01940628001000e000c01e815b1b321b6486d8ce90eae16243ce8da70b4636cc1c1c499059e443210ccda3039a364c0e48df6830b00440b2401984be00620bbcda51b4e0f5424a8069014a10d40628011096205dc6d981851b2e086403581171c4e4b3c63182d51b3636746d18595038622d47124219897a11d20c2c0110236171c0ff4177896212f400882d7020f389c23a40e9896e004416b801b1c4d012615f8107040a092c37a905f0d4201246d7849720d202746954049896e43b47e88da507a601246d8408385ae463a03cc119012101866d88ba107c236940308dab0896248a030cba102321f6a012c01105760b0c7138d9e802300946768011086a020c6d380f101ba1152012c01100f236ac0418da701e2115c2268a311b59004603c8dab0022020c6d384931231004603c8dab02ee365c1c180791b560314030818519da05dc6cb801101d2364a008c0251b36019c03c8dab018a08640de82cb221a45c40418da704a2004442c8ff5048f05bc6d6421980f236ac06280831b4e00946cd80f1013a02640658da91b2a0fa40ed81dd03be364c6d18daf1ca613a47e884691b5906160bb8d9700f236ac06280251b3636c413186d11af105de03c8dab018a01840128d9b037a13ec0e981d719da36546d1809905964204082c2631b6103160828109071101862c480831b4e01e46d5806119da042c6cb8e2d0106369c078843080c316240418da700f236ac0128d9b00ce06f4062806118e636a404e9016818b00946cd82cb048e368c47088fd018901862c480251b3606146d681771b62098c03080010fc906160418da7004a366c0de84611b623694131803f016e02742d7408380f236ac0418d9303aa365c074c1e31af1020e03c8dab092a00946cd8067037a03a46d681851b2e042410c84f31b5e07940ef8da31b2a326c1658099221a3fd4883816d19da020c20fc43508de36c45168da4843301e46d581851b2e08641c1cda303ca35e210cc0791b5606146cb8495021200946cd82cb1bd6394a0c2c0791b5612540128d9b09f6074c0ec81d719da36546d78da3020a13cc3dc40e980f236ac24a80251b3613ac0748d9709f6074c0eb8ced1b2a368c08287b881d301e42ab8daa80f300946cd807919da36c40c28d9f1a2606146cf807919da042c6cb80251b360374074841f1b5a0e0c36c844f1b2608642368da708ce38a4399446d82de328a10ccdb100f233b40128d9b01ba163c10c8da700422f0a227c1851b3e01e467680e91b6200946cd80dd03c207dc6d18d991f660b2c10280210432092a20fc1851b3e01e46768471131903a60c28d9f00f233b437e875701d226321c1c75701d236c403c8ced004a366c06e902f011a0e0c0108218870701e467681851b3e1d5c07487370f1636c46d288cf089e1722074cdb100f233b40128d9b086a11c4233846d1b5a369c6d2858f1e8e139c27580e91b5d06166d8807919da042c6cb80251b3606f413082bf020e061421a847108ce11b46d68da71b4a163c1ea84f50e32128437e8daf0eae078c20f84eb1b2508662c4858f1f52369a0c2c0251b3636c4130807919da0374817808d030a3694467802124a227f421d875d1b4d03a60f18d928107037404840799b6200946cd8263043204046cb81d503a6075c6c98d951b4601e407483830dae3f2c002905f0d5e020c2c487ee80f308640818d9f00f21cce3018db284331ccc0128d9b04c606f44488da70b1e112427a82cb1b46238410c88fda0d60212448c0251b36098c39981bd11fa36a404e8911112201e46d988e11b460b2c4648589199123860eb81e11b2e05b46c9489191fa36a404e80251b36098c3688daf0e6606f407888911b6601846d688e1247a28c66168da491c300946cd8067037a1aa44708cd880c300946cd82630da236bc22d8060922323f46d4809d004a366c13186d11b5e1ccc21a84651b5a05dc030c0850d5245548568cd71b4607840ee8d931b2a13a464d806091fb00946cd82630e6606f439c843508ca117c6d2803f0f4236cc3f288e1857e36d23f2c177004a366c03381bd2166) (ReplayFast.packedGroup 6 0x417c3ab84f309ee357c1288daf1b3e0054102820b107e107437f8dab00f6110413641f1818e369c03a8d930246008c014801101ee031407a8dab0956129c6d78c171b5106be01781f1035e14743658d9e835f05fc0d7877305b20b7c6ce833d1b451dce0f880ce835f031c6d380751b26008c01480110922128c25084951b6636bc6d582e11bea20fc07a8317023204f467684d304ee06ba0f8c94903e236c234ec0751b2602640e381230196019434e433d80ea364c04c81c70246032c03291e483e3368c0bf80c71b4e01d46c98023005200443b982e10d3207c4248849501ea36ac656833d0232365c3548c6719d907c603a80c702fe1dcc17086990b36364c0e380991b4e0194065812300620074011802900222ef45dd91bd110e07c47e580451b5e12e43c586770a8e134c94a478b9cf60e2c6ce834f21e91dce549893d0b4e18cc09e46e5895236aa357c1390276169219dc03f0e1a0cea123c3611b3908360b68d96818f01d46c98065019600c40638491096a12bc2548daf1b5236ac0e7809d018a1b1c3b5820d085e10d4126420d818e12d46d780751b2612440e784a91b56031409180cb095e36a404e915900ca46f43b984b71b66162429885ec818f00c40638fd080c3042c030816f1b2d031e03a8435048e3f2c357879d19da031c6cd820d1b3e1b9465c8461026b04d46d246e58a3a1f646d846d788ca117c65c8db1247a3692106c02f0022083416986e4818f1e7467682471f961abc36b905f086a032c374878b1b3e031c106479d8216119c2348bf68f1710d406581050b3e0202374c25f0032167e0028248848f01d46c9879d1b46091c06981cf0382071c1068daf1b2e36546cf810b027204ec67686e91b36097c065803100222ef45dd83530b12167c1278db30dfa1cf45f946e985be1ba2123c79d1b4610d403a8d930196048c01880230052056c123835319da162465c816d08ca365c6d58db118520314711878a8f3b10d403a8d930196048c0188023039a056c1a98589048e33b465c816d08ca365c6d58db11c460314106878b8eba366c3afc5a30c191d76131844f97ce2322123c10b08d2091c6cb420d80ea364c03280cb024600c422782d705a60b541688db31b36368c6ce81cd0136083488680c51b563f442328db10b1a3a0c82f84670dae33b465c8c028e6741c4741444f80ea364c0658123004600a400880f50f46389c07b811b1b5633b46cb816d0382056c7fa8fcb00021abc22746e980ea364c0178bbd1776073c0e081c71b5e365c6ca8c1f0272169412b46e588da36cc2d182568d43046c6cb8db102da10cc836420da2e22b3c741418399da04d66088db081871ba40f892030dca45c4104883304920bb43fd4075830601d46d982e11b36030c16e8d9d003a037c16b8d9f00571fa412f802a8187060c03a8db3026636541718da305ba36741a880c3024601de65e86f480eb060c03a8d9f05a20b4c6ce8d9b0e661bd403b858921e234540828cec80ef1ccc37a818300ea367c1698d9b00ce04cc6ca82d51b460b446ce8351041204d41b680c30132032c35091e70eba369c2ca820d1a2a33b403b891a8ebb060c079803106a51cce0998d95030601d46cf82d51b460b446ce83510186048c65e407580ea36346cd40759abe147406181830266365404c80cb00ea36bc252875d19da1afc0858d9700ce14748de90cb0ec2367416d88291b4517263d08db080eb14740658031003a00bc39984990946127c3508dab1b4e36a42c48b9b00ea386421a8da519da36c46088bdd0d62432c3a582f7198a1722399c0670a3a030c0c181331b2a026406591bd2196417c3998da30eba33b408588291b2d1d7606181331b2a0264065818301e600c43ae8da70b2a23223aec3531fa2162421a90808e6703cc06f82db1b3a0824106871d1b4d030e0c180f301be04cc6ca80cb004600a406180d3039606fc0e48daf1b2e368c5d3810b18520b7c6d98ced1b3e366c12f871d1b4e1fac2f4843522da36aa38ec011139a36c238ccda90b1214ba384cd9b0dcf10cc6d8418383061b466d1832b1b41060e0c186e7026636541be8135005e1b440e4812306a2061a219c01104c2098c6cf8e2719d9060e0c18699026636540e48d8d1b36019c04c8137026a032c5de8bbb110e10cc24a84931b4e36a42cf852e886700c409a813703061abc0998d95039202640658d8d1b36019c34c88870052008c008849101ea1c246d7871d1b5632b441f81191b2e367c2198cec8e132ef45dd8497094236ac6d3811f0b3e421471d8d9e8d33008c014801101ee031407a84ad1b55060e0998d9503920df409a8123004600a401780111b661a6407b80c501ea36ac25484a71b4e36a40c1875f0f7a1b463318d9c83071b9c0c146bf8b1a36c2350c4a3093e391a34ccdb3026636540e4837d1b1a366c0338099026a032c091802f0cc6367410483510d3209ec2e78da90d3a00c424884888d33048c38486e7030d198e144908f050516962ce85a50c7110ae1a78288867b36ac656811f0232365c6cf8ced02da11243ec40cf805e095a065c0cb019e36cc167874e82c310ac0b040cf8246033c25684b7097212cc6d58da71b5e36a42e3833d1b2613cc022842b9f9a02a219ec0cb177a2eec0998137067a0cdc6d190310855171e2218df119d90c6660b8d92819f)))) (q (q (ReplayFast.packedGroup 6 0x31401983d307d236a42498f8b225a36742418db2805b12d487683891b4a0d4c297803f005a36a46d881fd1b3e09ac38641fd8022061c96741f1832239346cf851d004625246d183af03e236841978331064e364c70b845519d507c66d18d9d014236548f58351101d06460b68e08830f046c6cb811f030b36ac0b7cda1065e0ca46c983831b4504ee15f915522e21ba2093c4bd04be0afc28e85891a6236a46998db081d7364c0e68d1e819f11ac26240cb810633b2063c0230309020e0808d970a3a367c0628dab002236841e3914a80ef004403780c11b3a1ac486586a90eb6018c00d80f5259e0b8416f8d9f1b66368c28e826b093e30d40ae8381188d01d608f80828057365c6768075005636d203ac01b002201d416b883e805701bc01540759b2e33b46cf80750922004407a879f1b3609dc24880110a8901d6170802b8f3e366a011c031018e369c03b8d9500461244250849b024e36ba011c0cf1b3605bc6d780c71b4e0044011851d030e367c07982d705a214fc6d98d9d0b2a3a0c863813a8047031c6d380751b26033c6cd816f1b5e01dc6ca8023005200ac0e081cd1b2e368c08583d919da36cc0658c191b5617a46cf8ccd077e420a065c0df01e60a7c7dd8399032207f2015c0c71b4e033c6cd816f1b5e00ac0f88db301d612e46f580cb019e366c01486e7119107c601580cf1b3605bc6d780771b2a031c6d380751b26019406580230b2a0bac88688c9220e45c46af82511b3e005410286a3083a36646d5844303ee33b2015c16f1b5e01dc6ca803101e600ac04e8127841636a2015c1271b3e037c0678d9b00ea364c03280cb003a44348b881f11b660b740158d9c83e3031c6d380cb0b2a357c1274127819e366c0638da700ea364c03280cb05ae0b446d98d9d0b2a026c82c8e82819f05bc6d780cf05b236741708db30136032c1698d9f0a3a01d46c9806505be368c0e686c7024e04ec07980110a7d04ee03b8d95018e369c29087bd1b51033e0b78daf00ea364c06581230022061c09d80cf1b6603ac25c9159039a06be4dd8da2819f04ec0f880c71b4e01d46c98123040233b422180cf0b1210843a98fcb1f7e1d3a09dc1f102de36bc03b8d95018e369c03a8d93019600bc20d8159027636cc1008ced02da365c19e8da9035e0bd209dc0771b2a04ec09c802f177a2eec2d7441b83e205bc6d7818700ea364c0658123083633b40858d97038208046d980eb1fe908060638da700ea00bc6d8820105f2367a20dc0751b2605bc6d781870196048c1758821039a1d3a1ecc4b91a5d0cf625888a485d705bc6d780771b2a00c404e8da90962082e29092d883e305bc6d7818700ee365403a8d930196048c0118029002236ac60c84ab1b2e03d40e0811919da05b429f85211b5202744104187804600a400880f7018a03d42558daa82df05bc6cd818705be01d46c981cf018e369c27980771b2a032c09181f122b2026c7198d9c83e300bc0f8418782de366c01781870a3a367c16981f183e206be2c48256830f368c0c380c71b4e048c03a8d93008a436c0b78d9b039e13cc03b8d950272019406591591c4a367416c80eb1b660d0c32a86791175061e0638da7024601d46c980450db21d5c86d816f1b36073c27980650196061c8ac8e250d55061e03b8d9502762ef45dd851d1b3e0b4c3e5858903e105be0b78d9f018e369c0c38db30b2a06bc03a8d93039e13cc065812303e239448ac41af818e369c03a8d9302460b446ce87330089061e0b78d9f00ea364c0e780c71b4e13cc065812305ae1a648ac80eb80ee3654018802f013602746ce80eb1b5105be03a8d93039e031c6d384f300ca032c091801d0a3a061c676810b1b2e082c6d981af192a1b1c0b787571b5a107c81d41af805e026c6ce81af0fc1082e28e80751b26073c0638da709e6032c061c5951abe030a0d7c0771b2a031c6d380751b26048c1a783611b4601141758c12830f147403a8d93039e031c6d384f30196097c6f580c281d712cc144819925b1030e61b84f1084501de03b80c3035e01d40bf8a93018e369c075849b1b52346c2d640eb813206bc6cd80751b26071c03b8d9f0a3a030c2c480cb1abe232203bc0771b6601d46c981c70132031c6d380cb0246008c014801105ae1a6407580f51c4e046c08f8ced1b2e36ac0b684951fe903ae03b8db300ea364c0e38099018e369c03280cb092212cc25c84ad0d8e36a46d78dab0eae0f6427985c70835030e6cf80c3035e366c0638da700ea364c01180290022082c6d1833d09221254075818701e90cf66cf820b1b46147403b8db300ea364c0e38099018e369c0658123004600a48ac84f31b5e41fc5d3420b818614740d78d9b005e082c19e869d08563672105c0c71b4e01d46c9802300520044248849501ea36ac08c8187995a33b43cf8d96818701dc6d981af1b3601d46c981c70196048c17182dd1b4636741a880c3030d01de03b8d9f0a3a13da03bc20b018e369c0d78d9b00ea364c0e3812305a20b546ce8da306a201dc3db44f7818e369c25180751b26071c065809900ca1b1c3ab91bd20be06bc6cd859502463fd446482511abe00541028d9f083a366421a807b0e6e33b2105c0c71b4e128c0d78d9b0b2a01d40bf8d93038e026403280cb0246008c0148011062e04f426381f1237a1b1c7fa91591192) (q (ReplayFast.packedGroup 6 0x61c6d540e9a042095a06bc00f19da112401e8491184a02046d486a909621d346d78c851c1103060128db3001e33b400882cd0126318c6ce80cb21e2427435480c11b4e128c03a40c1801e33b472f800f19da0214040803f018e369465c83e108c210b2049c2cd0036003c676801101e6124403580751b4e1e8c25a84af1b5636bc6d484591a62139c0e581d1041236546d18d9d06c2330c1028d9880eb112477f406b801e032a012c01b001e33b4008807505ae36ac07a80c5092212dc25984b91b4e36a46d79291013a1d54883905f004a0124612803d1b3233a46cd8cd721e2368c6ce8cc305420d841af87a68093003c676826304d2366c6748d98804b004400d80751b56003c67684b31b5212dc6d392910eae1acc3aa905f097236bc2488459018a00946cd85a10092363403f8d931b4201867ad820c8093003c6768023177a2eec001803f007a36946cc820f19260cd418c4025801e0fe4676400f802201ac00d80251b66018400780491b3e0b5c2f980f48093003c03085890092369c0128db31b62006c03580230022024c6d584ad205e03d46d282e105ba10ec6cd8d9d0c2209846d686bd09d1024e00780251b66006c035801101260b8413b80f4801f04646d5800f05d6364a007c061004a36cc08c8dab022e367c07b80e10b1201246d38db10216365c00885511b5e003c16081ae801f0704220849500d203043a6877b001e1072060c441092a4052030c0491b4e36c400d810b1b2e01846cd858f0182037c07080f7022e04642198d9f1b560afc24a844105d642c427a40c180c200946d9801b0216365c03580110126367c03a82d71b56094407a40939b3601240128db31b62006c035801104c2024c07a84ad049e36aa049cdb104c201246d3858f004a36cc0858d9705ba0b8c6ce8da3012643c2059c0511f6501860128db30216365c1708f8b225a337c7268d9d003e36647d9809b0092369c0348db101ee045c08c8d9f1b560af41468267092a4122024c049004a36cc03084b71c6210c2024cdb1004a36cc0748d9f00c204646d5851d003601ac01185890b46366c15f826100921c6c39091710ed6092c10182051b32013c01a83e107d236946d4844b049901260598d9d004a36cc0748d9f1b62168c6cd8261057e162403081191b5614740858d9705ea0bdc6c9828b1c8603046cc80491c55030602791e8816700946d980e91b3e36c42d18d9b04c20afc2c480610a3a43c48b8871b07a236640278e31207501860128db301d2367c25b8db10036042c6cb806b002203d415d82e105ba0b8c6cd8d9d1b46098410480610b12092c049d1710e3620a2030c10b1b2e00946d982e31b46070c16e8d9d013603a46cf8db105c2366c1308067057614740308dab10521c5c3bd84931b520fa435d40259b62006c0358023004a16242c6858b1b36369c7c58d9d00c236ac062849901663664027820f19be00d406f83d307d2024c6d48435090502ce6d880250b16369c2c68d9b0b1202cc06f821b04ad02ce6d880250b12162c6d380611b5616346cd810b1b2e38b4049c08d190e1d9a030c11919e900966d8802500c236ac81786111b5a02cc6cd80931b32097421c409380c236ac0128da7094636c48178da508760f5420e875520be024c0598d9b023201ac00882431b3e03046ce8d1521e103062608c62816702cc44d8093004a369c2518db100c236ac8178da508760f5420e8757023201a400d810b1b2e00447c58d9d05923934363851d0faa367a059c0250bbe006c03580230b5602cc027820f006a15a432b85a68167177c01285ab012601846d5902f023201ac008913b0166130406040b39b6201846d5902f119e024c08c801b00221f544e5409380c201e46d54061804a369c6d882f91b3e26340498dad004a369c6d882f91b3e1104062810b1b2e11bc6d282d10aa2441c6d7876902ee0182049c10b0aae365a030c24d1b510096012810b1b2e12d46d784a90aa236aa012cdb1003601ac011802500c2367c13082671b363664027820f006a0f841f685ee80c3009400d8011022e4b3c68a8d9a804b006c00880251b3601846cf8117259d01868d881191601009600d80250216365c0308daf038a024c6d180b31b3e147406b8828816701846d780931b4619e40858d97038a129400d802500d6004408b8c631b3a43c43b086fd018a1cf46d583210b9e38646d44093894a36c400d810b1b2e004468e8d9f05aa389a030c01b004a042c6cb806101a6070c0df8da301663652030cdb1003600940858d970126367c28e80d710520bd46d18d9316fa12644ab8dab1b5a119c03040d780ce006c03580230e361c5c8b88c350496421c6d482031b320fa402780348127006c012806b0022045c6318e271b3a0b546d190f10df2485437a9245022e008c00880d7069e0604049838a869f43c437a912304120dfc628827a81af008c00880d7070e024e6ca834f19ca14846d4849f0126202217ac10b1b2e20a436842eb8216365c011855123f636ba168c495086e278a13bc10b1b2e094625c8d78849f369c6cd82bf018a12443c48db3097236bc2e384fb1bd613d2105cd9f0a3a12dc2578db31b52095c10782171b3236741338ca68403073c0e88e02830f33a46cc803d030e12bc6d48db108b209a43864187830e004481f402d896a0d4c0168dad08ae) (ReplayFast.packedGroup 6 0x18c00884a900da36c400d80f505ba367404d8075221a1d848aa8589182215046d2407580da009c6d380710952004400d80f505c60862036c075004e369c054806d1b5236cc0138da7095200440388075018201dc6508d9d0b9e000c6cd803b004a0afc0078ced04be0bbc87840c180da36a404e8093004e369c03a80a98b121f7a049c03b004a000c6cd82bf001e33b412f851d119101de6d184a9002207446d78ba50f36151203acdb3004e369c254803b004a000c6cd82bf001e33b412f851d002210d409d85c91b621c6c3cc858d139a05742f683811b4501b600180271b4e00946d9806d1b4600ec6cd800f19da147403a84350b9234d47f04075804e0f5a036c0271b4e12a401d800f19da00940018d9b04be1c7201dc0271b4e01c401280031b360afc0078ced04be14740088491018e00ec0758cb91b4632846ce806d1b5601d403b8db30a82369401f807d0d5236c484e858d21e101b60368daf004a000c6cd82bf0a3a003c676825f018e00ec0758da3004e369c0388499092636cc6d480a5174d01de00880271b4e01c403a8db3093e36a424880250006366c15f851d001e33b412f80c7007603ac6d18ca11b3a16248788739213a1aa436b407580da36bc01280031b360afc28e800f19da097c063803b01d6368c0138da700e2006c5d3406d804a000c6cd82bf0a3a003c676825f018e00ec0758da3004e369c0388011092e129424e8dab1b6636a417190408077009c6d380710022255c6d9803b1b5e125c24e8dab1b52119482085f518e500ee4ab8db3018e364c06980271b4e009428e800f21da369401d8dab08ca00ac6908cc88077003c67680d3004e369c01280031b36124c2268da9024e14ba013c023002200ec069802680d7008c008815909d100ee0018d9b1bd6003c676802504be0afc28e80751b61009e0b2806b1b5600940018d9b057e003c676825f0a3a364c6d080270b1200ec6d98db100ea230c2508da91b5e00ac0358dab067a2be40dc8fae8077009c2c4800f19da00940018d9b1b2601ac6d582bf04be147400887eb0946030c01d876109e636746d784ab0a8a32843cd4027804a000c6cd82bf001e33b412f851d004e36cc2ca84a311362322013cd9300d636ac01280031b360afc0078ced04be14740088db1095a163c224889b0286230c4368da91b5e00ac0138d9d21e242743548085182232e40678da4804f1ff4013925a80d700940018d9b057e003c676825f0a3a110c24a8deb1dfd0056031910d016e45c42cf400380060b8401291ab000600940078ced00d6020c15d82e11b660b646ce82df1b4601b428e801100ee005438b882905f6365c1d6914a802b026c28e800f19da018c38187490eb61dec2f581d1039219dc1c28daf1b2a09ec07d801512aa36a203bc2bb05c236cc16c8d9d05be368c036800f19da128c24f84a51b4e36a46d7845f1b62369460886a90d62432c4148d97176e0cf46ca406d801e33b428e84350136018c2e78da90d92369401f80810d5236841978d93039a1dec251917d1b4d01ae00182d91b3a0b846d980250a3a003c6768db104d601ac6cc820717b2173c38d8da922aa1b246088da480d700940018db1001e33b413582bb01e601bc28e8023041e01ac0ab8da518221ac486582f7051640cc244406b841e00940078ced04d6000c16c8d9d05c236cc15d80f301ca01bc0118da90b9e01dc6088da500ba00d41f08da708922802001c06f0022000c6d590411b5201b40358da6810709ac6d8406d800636ac0378011095201b2035c0031b5601bc008806b1b5e12ac036c01b01e901ae0018dab00de36c4012800f19da004400d80f5095a36cc2c582c309f6230a001c06f004a0b9c0078ced002236c400d826b08b203d4035820b1b4e0be46d984b9096636bc6d482011c1213cc0b080a900061d5c359804880d736c401284bd05ce01ac3af8da680d716240078ced004a09ac28e801105f236cc25c84b31b5e36a49488755219615446cb81ff075a190417e8d9d05160fda012cd9f004a36c2030c16f1b2d01262218dce804b003c676801b004a162402480611b3607f4674806b1b3200f40368da70b1611246d98081096612e43548da91b5e1d340548da109e6381a036c2d3001e33b40c386e480c3009400d80110b1a163c6d98da705ae0aca012c00f19da00940378d9b04c6209c0078ced004a01c40378d9b04c601b446a8657068a01b46c9800f19da004403087cc804b006c0078ced004600445de8bbb004a024c13182690092366c6cc8da1259e083c198832909220c9c0418c931b4a114c0608da7181a06447ad8d968183368c6d984b5084e36bc3478c96812700946d9801b001e33b400880c1018a366c2d582cd0126318c07a8d9d01960b5404d90f11b4645c484e86a901ae02140638d93197207344ab875c81af003c676845308b636946d690ed12ae335c6d740c58182009400d8011259e12440858da7127a03146d584a70956322c6d48daf001e33b404e84490402020c65a40c5801e33b4224801b00462ef45dd80c501ae3664107865719263694168803f0eae1acc6e7410b804612d421484271b5e042c01b82531f91042e0078ced05a6006c00887a31b5611646e786b10e96172c32c854d0a3236b2060c01b001e33b400880c11b3607f41698ce91b3201ac06b8da70f46))) (q (ReplayFast.packedGroup 6 0x191c50f407f806200840a5407d8a1e2d8203bc0a50962332a002c0051bb2371c1468dd080eb24e449d40718202384a037c1df24ed01b61898c9880d72fbc0358de902ea3432035c17102d633e2031c6290c6e0d0a030c305079101261bb836f033501166138342807f074c0fc402580de009201ec7d31a0900ee1898022805b17742c2402386e6008a015c4df08d6138a011cc5b004621fa013c5db1029008e4169238803340bc0fb860e802b07942a2401386e619ac31f8674802318d43138340801f309c8f5400d85c6333a005c111068d001e1bb83cc800b001478a82911d950016149828f1d85000e4d880212309000600280111b361d3c001811f1b5600446cd800d018e364c0078ced0016365c0b6800101aa034407b82cf000e36cc03e86a900263df2008c00b1b2e000c00082cb1b460b346d980db0a6a36ac07080110aa2396a006c00301c2037c06c87090016365c000800301b2003c67680111292368c1608693030a367a005c003023600166cf80010582368c15f89491b35000600080d3018e364c00180f701c2037c06c800f19da00146cd86a1000200146cd800b097a000c06d800f1c460482005c0c71b26000c0078ced1b5632b408f8d970f3e367a002c0d3018e364c00180f7001e33b40028d99001636ac656811f1b2e367c0b68265007e438c0f88c9b2196000c0058dab023e367c6568d97105238cc6d1400b8016369c0078ced092e12646d78db30b4600b2002c00301be002c6d38db1000a083c063800f19da095c2d18db30932255c6d58dad1972116c26188fe8017031c6c98003001e125425184a11b5632b46d9802b1b5d0016107800301be003c6768257000a020c6cf40058006037c008811f08da36ac6d984950b46369a000c0011b3625240054001803200046cc820514ee00046cc800f19da00f400c80c71b26000c07b80e100fa32e40b68d97195a01d402480151b49000600c80c71b26000c06d800f19da008c000816d1b2e32b400686a900ea369400286fd22e2417c3ab8027013602746ce888d1b51009e0078ced0006031c6c9816d1b2e32b403a8da5197203dc031910d20d201ac6d790ed1b4e110c5c68048800b006400180c71b26003c676800102da365c656800d0d5201d46d2805d0492003c67680751b4a000c06d80d90046080c002803500920f846d3400d8016003c67680c71b26006400180f700c62ef45dd909d001a1dec0e382490fd236541018d9d19060a841528674801b003412440018032000c07b80271b3e00ec1d688a10032000c07b800f19da01f40368001008900ee0138d9f0032002c0638d930006037c0078ced002200ec02281c7039e07046ca8daf1b2e32b403686a9213a01846d385e91b661a141d587e9048d018600180c71b2607046cb8cad039e36bc0e38d950032038406d80d9001e33b4011806100e20cec6d2407180ba0f8401a82030496162457a40618006031c6c981c11b2e32b40e78daf001e33b4226845700c23692036c003018e364c0e08d97195a073c6d780f7001e33b460580851b4a36dc22b8da700c343b46d64045804e367c00c80c71b26000c07b80e1001e33b4031877b221a42cc80486a922e20014042824b086a10542c484311b4d00ee0638d93000603dc0078ced019241b2013c019018e364c00180f7001e33b408d8d97038241b200cc00301c2037c06c86e6802b30b46d3400b818e364c6d181cd000603dc06d800f19da008c00a8d9b004e026c04e800b1b3a36a410b803b1b4a055c6cc80191b5632b408f8d971b3e05b401f40198046026c6ce8217013a36a400180db02ae366404c8d95001600040638d93039a03dc070800f19da12f400c8d9f024200fc65c80610d5242b46168da7008a0cf46d74061801e33b4132800301ee0e24040403f82b641ac39f403b804e002c00080c71b26073400180f7001e33b401d8d9f023e046c6d58d97089a05b4675807e8077009c04e8da90136367400180f7001e33b401d86b1219636c413582f7051643ea01dc00f0305009e0638d93039a000c07b800f19da018c3bd86a90dd600ec00c8027026a367a01dc0c71b260734001800f19da36ac656811f1b2e367c1d78d00804f031c6c981cd001e33b400180f701b603640118bbd177600646cf8da1064e0cc40128d99007a09941c480b6804b083c64940198006003c676811b00c100560638d931b46073400180f7001e33b400a81051fa900560638d931b46073400180f701c2003c6768cb902da365c656811b1b3e097c0128da5185a369c22180150002003453b8018804b00fc03a844d016e1aa40068a428007009c6d3803b000612d427d8dae800700ec0138da700e2000c6cd8025001e33b400880c71b2607340e08da31b2e32846ce86ad10bd00ee0368dab0076009c6d380250006366c15f800f19da097c28e80771b4a00fc22680b717ce027438c407781523674051803b004e369c03880250006366c15f800f19da097c28e806300220f8403b910d013a36a425780f505ba36cc049858917ce10d439c40938006366c35f889a80ef009c6d380771fa201dc0138da7095e36a404e842f0b12024a054c03b004a000c6cd800f19da097c28e8bc680ef003c67680250006366c21a813a80eb00fc2268dce80db00ec0138da700e200940018d9b057e003c676825f0a3a) (q (ReplayFast.packedGroup 6 0x1f60e7812500f9062e1c8836906de171c0f98179031510661c88369000e0be435081f3083217a434446a187220da400382f903e617a47f1868d0956225227dc39109f6489234ec1110179115e2db918a802f005c22b4439802e10e2217c017085d10ae00b842a885b005c216434f802e0d3a123c017048d0fae00b83ea86a7005c1a94219802e0862006c0170019040600b810082df005c0b7410b802e042a03bc01700ed0ba600b82e8826b005c09a4699802e410234ac017192509c600b82708d27005c94a4691802e3132347c0171d8119e600b88068c83005c437423f802e08fa0f5c01703d5187e00b88828bdf005c3fe45ed802e35f22f5c0171be917a600b8c448347005c0d1418f802e063a2e5c0171be5172600b8a528b8f005c92f45af802e271a2d1c017221d168600b90108b3f005c631458f802e33322bec017185115d600b8c488ab3005c6194557802e30622a7c017175d153600b883e8a97005c7fc4541802e3f0207ac01701e900d600b80348a6b005c7c645218bb60a8228ec6550742460424d84fb991a1a220d2c1a50f0913de79291f9017913d60f6892689e30a243f082db0d1110ce7d884330f0913ae2e085b313fd13a600b865520ee2ebc34343d9845e264a1ebc3d907ad139e28c8c64895f29940dd43a384a60e8a252ce5702c9128e73b8ed50aa23b42250c3970691096e5d98e7d1a5a096c743449b86e6439a249c5dd10c1120e0f6855888ff06d460e81b288df09946a6446d88da11bc5c885c3165111be2de85b7164511b65018a350b6a28e217dc2fb1b1239047b9432185b60c8217dccdd05f63602230cf8b2149116e314851118b1115e31f812f09b2091a22ac567041e1602226c4b503ca0b6221cc0a1223910ce38a8296885340143044365851a37020afc4eb0852057a036c06d010633920b0c37106c901f6279816080eb01f403a442f8cd218e4216c4d309a200d2215c4250d5e00d21a7c633069d108e0278fb301be337c211820f0856166c2f7442b885a013c7d980df0856337a216c04f1f66037c66f8423041e16742f74423884615f400c442b841e395411e442989463552211c04f08fd108602a823c8107020c1b6441f8966122220ec36f06c9106e8fd834887f31f8c625405180a2103a1f8c4b90c150fb64a5800087d71a2441b868a87b32494283892c86a717741a9883b20210f5e49289430a1a2c5a1eac1df096240ac01892da87a318ac31a85a88733312c244838b80fe44421c4c5b724f90e1e32285bb0cb90e0e4ca85bb12bd05c6165817086a70d4c2bf4381870217042e28ad68703467c4f74353989a08d42c3434f827a0ba21a3cdff21c238d219ec8bf1ffa066a19dc30f045a49f2198ce631cba3984710879f1a3105ae1a6816a865f07b44c043218c56188c31886370ee10c7e31a862b0c6218dc67387f4863b18d431585a906661a2218cc0f70a51068609c81a0860748c47ff400d823a0032051c31701450bf60f28e1e85f7110450d42f986ee487a17bc5c110e10bd6471882285df19ac40e42b3805e0aca175c37706050a86150879a81a7187c06942e385464032066d09b01990b6604f92de85af085434842d1860a0c7213dc5db04f50b3604b869483b7076c82942cb822630aa161c62d0c4a169c336860708ce199c5f28669228614f438f860915121bb4232854f0e250af62ed90e885770c5c92642b78bb60ada159c01d252d0a961ba8b6e8543341c944427980ce09e213dc3751a5109de18a920884a316fc519424f87c20fac271424d962614c458f424b821e30aa124c10f21f101be290806e848f016480742438c523d8a0e8c1d10cf24a0210dc5f3084e3952069c6270c6a18b406942198292051c174421787c232da106c8f703da262a105ca1d0b822db2104c5db10c1081e31b8629244a147c3ca420384ae33a42b3858084030c240ffc5d9110907f62f890a083e314e45ed41338bb60c140998d28838f11ec57a8478838b131c708806283870ddc40a41af880613820c8d09923ae41720c3c2530441061609f9126830718f486c400d895a00320c0d207158901861ba806082ef19541a08857068905c615c82af06e21f820b7c8890c1d029e0538cf11b7105ae1a1834505be03a2080c1010d150576810912c82b708bc3bf9019063e15d20acc37f18ae09bc3d9854b0e8e0eca0abc0110b51050e1bf91a6827706ec0d9837313cd04d67fc8006826708e411e85db23e901067028e7d1b8e010471f41278d0a079425c854482371a1425c8a90821718d418b83152022433a082c07f0ada3fdc830410187960f2441b868881ef066c0d081df0a45029e0538cf11c720a4c72240eb814e0a3c6f640db97d23f42013c375004d035e096819c81ab074c0ce40d397d210ba068ca050b822c92067c41703f63a42065c4b320f503262ed9024818f14f4062c1e50f35030e1f8848c818308b4187913e816f02dc7868ee904b6364205bc95d1aa609a475d40a9815202dc5cc80c10aa234ea060ceb704c634fa05bcb9504d209746a785511a9502a60548e7d1dce154477040a9815202dc12d8e870aa23c2a05bcd2d0aa2363a054d0af1e09028e8d08c7b071a04cc7c583488127176c182860e81032ddc323864511622dcc45980811d822dc2040c8410101021661383f710e5020e7c283648103) (ReplayFast.packedGroup 6 0x3ccc72481cd0f3601c42d385df0c06393c6ac85ae80e33a44724846708be35a401e80711e6d005632c851700ea0edc03281cf07a60aec129865700360d346578cb11e9218e4227801503ca17c41d082ab0a7e18347a983ef089a10bc87a8f451bb600dc2408f16889f195c3cd86fe87a719641db825500ca073c32b801b0986097407a81e323110ede03286570cb209d400a81e50be20c7429f85a9044e309c30b42758f3615140f1868284bb00540f281d1874e03d20e5d05108e901960e786570cb2145c03284c10be6109c37382bb0b4d040e28586b11f2e0dfc55d85c113ad019681c854f0cb201d432f87b30e8e1ea43b68517069a3d3c0818f49092e32bc0e78589003609740e58313063e0cd41998f171c923ccc04d82c700ca07340e88cd308f245e479f86f10b92376c1e9827483a33ccc7a78f49092e18347a9929b05ce07442d78109076d072e6588caf0cae072c669847322f225f420741cb8cae32c465782bb0c72131c7a48f4f0036169c3068413039615f42a88e90857716742cd847922f23f94306425d8cb2145c1a6810300ea3d246588caf1e9e40e432b825d0b520aec2fa8851062615447488b81067e075459c425d9df2195c31986350ad200441a28c2703c212240b2852b20fa3b4c12e8a1687b719cc304439d873a1c42164d29b019d082e0948070839740e42a7865706864a6c0aa84fd0a15040e81c865900ea145c1a68f4f039e130c21a865700361c340e5810304aa43d407a8f170416334c79f82c9066a0ccc7248f3309e6142c358837f15650b2632c80750a2e0d346588caf0c723e6c59684d1230a149a13cd13316d5082e7a985a722fa3d142e7820a8207130c21a86570b12006c2d48a7f1df217d4301846722fa03d47908d6915da3d140de8103057e127422741cb8b1218d42b491851e8a12740e590f50b3a166c78b8f3f1ea60b242e783db0d99072e32b858906820d1477c8c2703c21b047358be118a63d4c0e58f2104f23c5a386c6570e1a09540228711873e03d2386c31306820d141ce8bd68ce34a141ae86710c1d1c2626884d3091205060a085268a9f190c2a7404586260112358c9eb0b822bba2d7c9f50b822bf22a7c6470a172dec2e08a2689eb268c2df898e8703153c30341cf8dd20e042ef85f10be6034427a8637062e0c540e7852d0a7a151472781df0a021bac26e91910a51073e27a830d070217c406886430be6177c37481cf0a02393c1268c4b1fba04fc88844f5870217c406885df0b5e14b44928e4e839f0e042f885df0dd203440e7824d1c9e142c58385c113f50e06374863f070213d431b831307a224f419983270e721e6c18f86b1096a1c0e29e854503be14a2358c0d11896093479a86b906fe2a842e289de89eb1ba432b86590b5e146431f865900360d3449284f519621c0c35885a68e0718cc10c84de8b5f40e4374863f0cb2006c1a68519124a1c0c27a8cb1049a2d6c2658c750dd616ba07cc0f904d23092381c659069a14644928f4e8dff0d341a181e325da1292126c0d1049a16fc8b04045808a0b1237ec5ab0b5212d479846f98562108415a46f58292138c02b86b30dea12bc0dd8c4b2106122237ac67306f2442a27ac1fb1d220e0447485c10b8a13d2068c0d10b8a16fc51b46eb9002137a374c6e9161e17044fc46e98b8a16fc50c4247848e138a373c5f3084e16aa372c5050a1e251236ccc271ae9060626581808daf079407a46d1a05212e485046cb8c6e17242018c4e8d8f051c12346bf8292172a35ecc2706911abe1298a7e84ef18fc33484cb04ee138c20183fb056600d20c0c63f0cd20602352c39501e9191629885051c9d0d8e265872482df05bc809836287170e2c92d436382de1934581836305320e848c0879b08660c4c1d0864d0c7e199c91b84cb23663fdc0b2855786921f2c1a144338626078c0ef82c506910e2689a834886c72c0c0b7864d06c6132c2ab863f03e21914352843307111a9632686670be21e6c18e8ff106521af2219c6c70d4a10cc2db8a61164e08bc3c082ed0e220a5a219c6af04560bb42198b270d7e24aa352c9c311fe2804187822f03da09cc352878106fa1e4c36f85df25051b1e4ea8a41122a2a7c35fc1ed03210d8e0b786450d7e0d8a1c4ca8b15b227948ee8adb061e0e221b1c36315351afe2f890390f36031c7f88329249214fa1b1c9fb163616dc1b146bd81b616aa357c33b14c519162ab8ad7153a297c4fe82ed124e07b41db8741203249fa2abc667160608244c743d9a07223d4150436393f60cec58e431187220dbc32a902906c642820b7c16f1332155c188436386c631ea0b7cb070622155c188816f072e1e6c4cb896f132a0f642d986450d5e196a2abd0a10bee0e5c581863f0cce0ddc5fc800703e6006c2e3416fa14217e41cb90290bb63e440bc855702dd142631f8ff286230c44284892c8d67082405d46b1896a036a284c311124e210447f43d78b762c82188c98f1606199c1048b0701762c2c333820907ae146418886b10d661d043d58509233a2c543cd837d0e4e2b52359d0191fcd1ac654c822f0c8e45cc9068a9a8623296c5208311241a2972357c9990a1e23b2356c27318711a8e68886a28d570efc1f546a38d461a2a257c4af03711aa6345922f0d111a8e625929e8d4308bc4e141cfa306312a092cc270af1))))) (q (q (q (ReplayFast.packedGroup 6 0x195c015833f150e0d0c031825319a618c418b81750a52140472780450b46105c90386151ced011600d86cb04ee0fec86484748057003432c81cf002a00ec2f8854f0bea17cc1a6865700360edc29e81e303be132c1a18529061a1b24888835118e9003632c81cf002a00ec2f8854f0bea17cc2ef834d0c7e195c00d802b06fa0034022807304a6166c199808703ae07740818535080645e423a850109ae1bc432f8f9703660132081c01b05560d745e2848f0de207dc5ef40878c7e006c1d580f50cd618e429a8403010e11d2039c0450036005432c803b0bea00ac1be85f10a9e177c1a68a7f208618cc2b5856903c205941d5801d0256063c03984de808b006c32b81cf002a196401d85f30bea0034015837d0be2153c2ef834d084a334c2cc804524562f5c1a282430d9617240ab80738a02197c7cb804d8f6616bc20b8984808b19ac1898852801b00ac1be8659039e005401d85f10bea17cc2ef834d0c7e195c2c4801b098600341db8bd7037a07746848bd10416410c129859b0666011431c85350806013428080719f2e2d2a026c47721921392022ccab196632a461088b9180900ae01d85f3002a18fc32b807104a6166c02686690996312c31c8317005648d42d18021091100ae32c81cf002a00ec2f88657069a01c4022859b19a600ac02684cb0cd205d4280863f0c720c34684801b0a9e22fc8e38276809b006c32b81cf002a196401d802b069a01c40228cd30b36094c2f8854f0bbe18fc026862f099a14d403184a5089e100c8bc8155184e11d428084d700e61bc432f810303661ea43d8876d0d4e07140e68877082e05ea026c657039e005432c803b0be600ac038834d008a334c2cd85f10bbe01341a1863102be05d631f801b08e645e41fd8692809b18fc19a835d1006123c48484e2805700ec2fa85f3002a073c00d83b70056132c91a83988057006c0e7803b0bea0edc2ff86570cb200541a68071008a334c2cd8bd1011601341a180630056079c22783fb07e500ae31f81a119e600aa026c03b039e2f44045807104a6195c32c8015069a011466985f10bbe18fc00d833506ba14d4026815f8a02040c0e68b4a809b100c026847680e319640e78015007617c42a785df069a195c00d8341067e1fb485288d502aa104c21285c9080601c40ab85010cbe040c3d587a920321db490e84fc82af100c164847a80e31194375403b8cb20d340e780150cae006c038815f0c1a0b9c0ab837d03ca0b545f881750b56169c19b86330576140401d82a10742176c3be830b022e14fc23a822709b605fc13b878d04ba3874478425d8f561ecc39787470762273c489403b86fa14b413781e517c214f401d89a882eb0b0c31f8657084a109c2a2853f09960c7424485a50a52309c1a241578cb20d3403886570f36055c49e85a7068618cc61381e324c214f20abc659069a055c12981cf002a1e6c2a78071058618fc32b801b084a109c2ce84990dfe100c31b830d0a7a31d41a884e282bf195c00d84c1098609743cd82750a7a151412984cb03c62a1c1a185a7062e109423286eb006901c60e7807101e6038426091ee80e319640e780152072153c1a6865702ea0df41e8815f0c1a0b9c16c85a70576140432f87b30e8e01c4137853107621ac216cc659003618340e78015069a0f44199825304aa0b0c31f84250b3a169424c83d30806006c713857505b211ec11c84d700bd057e0ba81cf002a19641a6903907a20ccc19b82550a9e195c00d84c3076e0e740de81d703ba342410585a70c66057c280846b09c6119e09f81af9fb62a9a0afcd09037a10d42c481af219200f443b8e4b1e823d540af8f4e835f18cc0d7834e8417119c232845f007a21dc7258d6b1e7239b41058e9287a3195c00d85a90b560f44319856b068a309c0f08165025612045f6860d17c215d45da4481a146117c27041758cb2073c00a90390a9e0d3432b801b02ae05d45f6860d05ce120449e85a706860aec61380450a02342432f87b30e8e12ec4d48aa7181e2b8225dc2190af1120632c834d02ae09540ba860d07a6120224cc63f0a6a1a4a24bc40308f6013602684e48903006c32b81cf002a19641a682c302ae05d4212859d20720954306854f0c7e389c2ba82d9094a08e41a1830d0b92100c23d805f06a314048e341758cb20d340ab825304aa073c00a90390586195c00d83b702ea24f42d383430c6615a461381630912342484a803508061bd427187af169619641a684971bad0b2602684e082eb40e432c81cf00360d340ab8255076e094c00a8657084a119c232845f18ea3f8402290f5089e12041648175068606840f34175984e1b946eb84991c1a12ec78c8d6b1e6a1ae4736817506a2247225dc50f10ed12663d78497934626cc2b8855c89031afc272444f83f60754365834282af195c0ab444d8efa15021e9c0dd11950ede26084c301e90aae338860c839b14c472740c38be6109c0e680c30b4d04260848b70839b17cc21384ba8213170450f4071876216ba032cf250472017a00ac1cf0cae196400a84c10be6109c37385a70a2e0aea00ac0650a5a073c32b865900360edc03a8517002a18d419a8327066639243cd854501ba07640ef8e6b013204a40388f4913d20c9c748810906663ccc19a8e49039a109466985c91ea612641678ff5007a059c0268e0e80e3) (q (ReplayFast.packedGroup 6 0x126006804900c600dc81686590a322494043915308122c0c5cd8450810f0034031865703fa034401b801b015e08640a480870b4e0e8c10b81ea80c7130426181030bb600fa024c06300922c0c2e28a06810f177c2f985f51f2e152c07a837d05f101260318925001a07f40498037205a196428c87130472006c05782190292012429e824d1f06362c771845904d227ea024c63f03fa195c00d84cb009231d4349854507c2021a057c08902a60d8a031c00d006e1964031814f0a2e01b400e812d033e11ec37891cd1f66206c039c3090c1d01b6636853308f5018e01b800d03fa195c00d80630a8a14f42f984270962132c2d3852904322afa031c00d03fa195c01b801b0092030c2a5860d16fe177c2fa80f500da0454031800d0c1e19b43068093047207f401b813f00e2140423d84790b32017a038c54f035d01b600681fd079a018e1be806500e1012632b801b099604c46258d0902ca45f40a982190386169c53f8601015e01b201fc01b0a9621ec07a4037806e0124006808506de31ec1c683130036437c2ed806304fe05e430f84c303e600fa01bc0cd009200dc00681fd0cae196403a80730d9e2fd44ce86cf00362cb408489750c3e12a425385a70c66148a084c4090266012c0898b9708a22c0a031c6cf00c501ce01b80731659040e00d804d0282040a039c00d009200dc0398109028207cc4ce4141803601342608657076e152c30f825505ca16a42b5828682130034024801b009a040c0848377031a06d2084c0371339040e260801b076e152c2fa842880e7006c02684c3060a437c1ba85db02f2187c0f980730c460c5418f86f8810b0c4c1c691a1010a31ea024c037165a00340498657009201468d08c7b03320fdc084404980920334028800d006e07f432c80750a5a267459b8e4f0bbe183418086e9003611cc23d84270de2163c0994049806e1ba401b800d020645f4066805108f6109c378804902662672024c6f10126006c08a8fb3003e0074143814106ee06e40f98049087104ce1bb81ba82070334028803708e61ba2028c037165a00dc00681fd019a0144204865900ea03e44f48425084e118c207854503c607640ef8cff163223ba07cc0dd24b901460668037033e1024006865700360144212842722fa118c207805701f2042408183950726152c07a812103ea1c242914109a342065c90b4103806e03340288409084e03e4212840f22fa067c0818c2702ca075458c899c8207195c1a486370a4503e6006917d006e006c669860d0a96149c0c6899c80a3102423c805109a20f8c29140cd8cb200dc28b40af86660aaa036cb7f21a20f2419382aa80c7033418283750bb6007c09981131de500de01b806309c901262a5839304aa17d4172403b86ea04ca01bc06d001a00ec0fe80d10cf600dc255852d00361b3c2a189750a96132c632850104de1b241be852900920f3201bc03b109201b400681fd0b121b3c0578063019a08e452884872112006c26f86dd049a249429a8f771bc63b8c7c08d8b006e03e2066c01b060a437c1ba85db0df217d42f58553071a05e2031c03b00c502be3648c4a810f17cc2d3406d8076249401d808700d902264c885c50b7e258a036c67b109200340fe80d118ae1ea47c980930c8602242ef85f50cfa0a0c63d84f506ee12bc1be926717fa03740364089801a024c33d884917da1834184830117fa0a0c63d84af09e9021e01d8c6500c7196428c403b807600340fe853d003609dc4d185c112c100ee031803b09c901ce0bc803f03f2075412988728077006c006803b009a018c6328bd101160fec201845f00e629fc129849880e7018c31984de80cb143c282893f0b82240a031c01b001a00ec026863f0cae1194238846b18c22f4404580630b4e29fc2ff82530a12138c29a867506ea0192031c03b08d61f5a026c39507260eda01fc30521be1be40bc85f5007e198a01dc00d0036024c11c803b009a0e34031824109be125c31b81870a69018e81c800d009a024c11c803b00c63184280839506fa195c00d80c30a9618342ef807080c70e5431f801b07f6100c26a90570d262f9496d90630a960bba026c03b001a024c11c8657009a319406191430116139402fc65700360fec20185c90932094c1d182210692211c61391a0809b00ec0268c612072195c061804d18c2138c2a78b4b099e18dc0268c612286022c280800d0126006c02f83770d6612bc031817f136e06d405781f323e203d412a887280c7315c3d5872f0f522a9c5a3806306b6023c72740638e5e2a9c5a38bff0b9a310202fc00d0126318411c80730126195c00d860d0746169c184853508d202f402f404d8c7e195c00d83fb080613542e4863917ca200a01dd039009a003401d83950cae006c061854b0c1a177c0318b4a807718cc01d84e280e7177c031403b8c66137c2018657009a030c280800d00360ba41fa809300e6309c0b1854b16fe499c01d4073801a006c17486350c66024c439834f0556152c0c4803ba072156c01d40638c8a042201dc03b169501362ad8633001a024c81c801b18ca09dc271850107ea26a401dcc570f561dfc408803a808b0ea41d383b6807715dc4d1402b8c7e19a42658638802b0224066400d807617c42f9800d0a8a079400a803b0be219640e7800d0be615140ec853d03be078c29685df069a) (ReplayFast.packedGroup 6 0x6be1af832083470da40d141a186ee171a060c5c10181067e1ba82bc831f0b4c10140eb85ce03aa0c6d0630ef1054e4c381ed11e5018e7b68f7b087a363a02fc05f091203c40a98062831318e44be84d91bf500de06e803682ef1004928416b8cd61aca0afc5db0c11032606e839b03e6032400381df0c021a32039c4c300e504c62ec863d1fe504be1db860c82471b3c2f54109860a1062083c1310561040e2f68a9081af3fec11240d1821e0ad2026c04d1de501ae02f8c64809b044c15a402b87be33446b9844b1af500368fe8d6708923cf2005c04d00160034035802a80fb03bc913406b8802006c2ec868f02d6042c92885650d7649cc02281068057013400586550cce003431e86590036035c01585dd107608d42b280610b9200d429a86390412053c2bd815f0256318403e40618ac6006c2b2857f241e094c035402b81ae002c00685d9009a195432c8c2f042600ac03e85d90caa199c31e801b11520d34030802502ed01f600d800b001a1a3c081804d0bb2159439686550cb2146449280d1069a07ec084807c81a317640b585f700361a3c32a839720523f5c06840d7801a013409785d90246196431e800b0dee18d4319856702d644b40af812b24a2101c2b2801b0a3231942e580d6828318f42bd8140805700ac2bd8060830f0de40c1417b8d762eac343414d9f1605320bac655083640a202ac05500b206ea0b8c56321520f84907410780361a3c32a86670c7a17640b585f724e2055c345817102ea078c24583b7020e07fa0bac63d0cce19542bd801b021618e40ab868f0d1605c409b91fa82e3337c1a4416b8036181c2748608809b0034005801b0d1e01320afc6550cce12840b54157874e17e483b406b87fe01aa0a6c25705a60ac2097c5630cae006c2c0913b0cda101c1ff9211093101ae2b18407093101862b2863d003615fc319862d0c4e091a01fc83b02e2161a005c061001a176431e801b00d600fc005840121ee1594319862d0c4e1b1c271400b8016013659885bb140d00fe035800b0cb2003403085d90b0e10041fe812f056600fc29e804d069a145c13c8f4e809b17642c383fd080204bc15985810ace189c31684050036042c31e8201029e145c7d9804d0982181c25b89e8809b006c6bb804d0692058c2a581350c1220ac0d885ef04f62efc4e4406b8016018400685d90cb2267420090f70aca4944319862d0c4e01ac0a684e280d7006c085863d00d605aa0a7c257225a26d2097c5d90036161c2cb85a080d7006c08585d901a201f402683bb18dd00fe2828b5f0b762852005c00d00c21764811865724ae053c20285632126006c085863d0cb2055c005834d091e2c44428851700ea094c012842f025e04dc29e806b10ee3d3a005c5d90436495c849820106ee00fc1ca81f3000e05e40058c2f194a06ea0abc00d00c2424c4ce41558cae17d412a85a8829f118c21190a88283135431c406180c21964006822502820e0a084c109029b04ac0a58059024505062e285b912c904ce92d87e282632b2415a40d782622642068c01b01a2433c02e85c901ae0d22068c5d90c6a0342067c635019d04c62e285b91455048e00d85870b02101c34840cd8c6a0332084cd691c1e05cc74841058e5a42242c34103820616ec2e28928820723fc2dc890681af176422a912d21be08da068c567069244b46748608819f189c03e40cd8426160203ec34500fa0d0a061c2d30f9501f622a8aea80c3196400685d90036195c67e92570ac6017428c892500c21594907825308461c4c24c40618cb200342ec822519fa495c492851900c201742b186571312102c1f28feb20760f840a687132152395458885df064e0cd40678f3f1e8a35a47078e491c9e112403e406199fa495c02e85630cae16242ec801b00c2159490785c904a6108c0158499006a14f48628be510061c1c091871f1fa20cdc3828c170dc5018667e925700ba195c2ec840b07ca144c92183e12152108c3898b1106660c9c0308212815f2d345358b4f0bc2158464085d304e62aa2044c5df20ed021e2558606810b0fec2e540718066008411d406d895a180c26184390799018e68484b100bd00360068063169a16ec5054065820a1f22031c5b30b82283201bc1f306ee063401b405b811619d2024c25109d609441eb89fc806f2f2c3e3400d806e0034024838d00c601b4032801b21be05e402d861e80db024c032c0bb029d018e006804923420e3403181d302f20212031c00d006e012433586b32342035c013808480b70e540bc81f3029d012600680370092016c0a7837703e62cb48a9814f05660634937405b8092016c367800d072a018c31f837703e6001c30182c31781018e006805b006e07f409f807f230a017c032807080b7016c374863f001a016c01b804921920e5407886570cb2006c28c89250e26018c1bb821903e6001c5fc83cb0b52169c19380da80c701fc044848900bf132c031405b806e0124864865900b6145c036819f08f5016e006809300920e5407880dd0cae00dc00d863f00b60ddc10c81f30292001c89e81b7031a450c0458bf90b52169c1d1842a80b700340498239009200dc02d8501010d016e1ca80f100fe2e2c04990c9003611ec02d805f0296172415d812b10e5021e01b804901e2003403f848909ae018c0fe854f08cd018e18c812d0a51))) (q (ReplayFast.packedGroup 6 0x196433383ad108e00dc44b81a10192077c0f1850900ea145c72c911f1ce63d7c78f8129058e47b2057c011168500de1bb803703423eb47f640a384f60e5c81486d102ae028c0bc4051801600440288b531082284a028c1b100a2176c18280af0412009c7f4808b06fa46fc7cc40af8306067c057418380a206c42ed818302d62cb2057c0510362070c05780271411070e028827b0de206c42ed8305002219648a28a1916c6053428b8bb1193e099462f41b1802206660cc89a2833f2a8c17b8a06815f0c14168827b041205ac87a86f1048e1bea028c051015e002c426884113a506664208960815f0144005801110820662028c01116a6002c00891cb0f5640640578a6b00a2070c00591cb0f5640640cf8a0a80a329ac32b800b23961eac80c8963135e49fc0288aa8815f004453580af002206c400591cb0f5640640e1ca0b24fe05ac55440af802229ac00591cb0f523e4c3d587912032258c909927f061a2aa41b780ae8363002c8e587ab2032004450589ab033f2d8c949927f156d066650588171389060e0c98621029a14b431190eb06fa164a0a8c841165d05361bb880a80bf0de40c14011802205dc928814d0caa0044202805f0dee165c3198635165a18f40188aff05dd0536008840500be1bdc2cb86350c4e2cb431e803112d20bba008c9250cb200441a6800b033d04ae18986bd06cd017e4ce865902ee268428c84cb18ca017c63a86eb029604260cc81d6819f19541b883a108c24572016c5e10419004692b802d02ee0042021c6330386138a008c14d00220cd40848597047500460a68377005a004402183bb077e3e9c1bb85d9040249442cb80cf17fa168409581ba8023010c0a6802d06ee176437b820124a2165c008814f0c6a189c5fe83c7069205440dd4043805a002c32c851700ea0eb42ec820124a2165c0a78f2d1e123b945fe80431bc905360168177133901ae32c80748023176437b8597029e0042016c9250059017e0358c6518ea0f8c02f405b98862a22016c65900b60ddc199802d060a016c0d8802d06ee495c2cb8309029a49441e38bfd1e1e06ea0d8c05b0cb2089202dc00b005a267402d8659033f14647a8405b8bb218f41dd83c1102a310c02d414d872e428489680110ded02c69278242805b495c016409f863e3182016c659013e0d0405885dd06ea0ac415c802d072e428481486d1079a0b74051c1d90ab100b601685dd06ea0ae4125819f003e090c05c82cb22ed00b62ee83750572028c313802d059645dc61540b1813e1964058828303620e5c81486d1079e0e2c0ec82710a7d02f62a28bf507e102c604f863d0cb217643b1814d04ee06c4333815720521b4410b83c304e2146429f8fd903c602f40488bbf05d202c43e5825709b2090a10bc6d10caa0e5c2ec881505660f320d8c5d90c7a053413b8659042e06c213bc285108e3e82138c51900d5092e0fc8fd312ea09da0d8c519177e25c20a6c36f071a46841e6831103a626b40fc8fd304ed02c667f88ea813f19640588377013e177415c85dd05d618f4048851b0b2e0cd438981b0813f02c405d86590a3617642cb8225050e055c1cb86552052095c17c800703b209c4048809e816302c42ee837505620ae413f838d0146189c016824b02f102c632c80b10506144c2cb814d02ae0e5c32a902904ae0c065c291fb067d0a0e1b7838d079102c6058831306de0e3463d91a105f6309c1a486270b06493c15e828284ff165c0cf81f90511033e0678580829b165c14385d9029902c62ec86590a36165c14380b1017e161a0a6c21701632efc4b940a398f609fc2ee80a306de0dac1c683130c7a0534180834905de02c47db81788243422409041018caa04021a0c3770665078631481e0866b495c19a82d0866f19a4098433382ee035a0d8c1b106650cd686f8093095a0bca199c19f072205e2190c11705710c7e03f805e863b077c07a43158656022a180c389211d0bee7c59262842f02f48e484f682c719540b140ed805611d40b7409f813e085c07642ef8d2210ba076cbbf01d907461d481d082c70ea40b1834885d32efc10b8958852b4a3c14a41cf8bb6073a129c2531aad0b963338ce709e10b662ed80df05fe0b6c08342d38a1e141448142c99cfa38fc0b68d408587047c26242bd83f20f3215dc0f103350ace1de8fbb0d15071e53881c685570ed48554241908e090434442a187da3802128c0a702d222ba126c251049a340a13cccc90fbe181a13bc5fd0c1509d6625887684df008401980a5085e450a136c97708b243746bf425d8ee20aba0e0c669149506fe0df81c10da6413437142559d4e110c75142539e2a097c7754251868e05cc3e2424da1c2345a123d1690de5090e2ec85670b09082e10582428427084c6a4858b1aa5090e79f8f791ad108ee16887e121bd088618083bb0506107210bc2171aba34f412f8ec8842f3bc42378eb48427163446e41f981be03bc0fc4203853a331a015c02b05f5003600682028417082c6b3843f1ac9082e2238f64840735b47a684431e8507fe5d28cc92345079e380826c830719a40c141e1899e1a8a0ebc4cb039a0f8c29441d58bb63f120e7c96b0aea219407a41af8c561f840d78688839b132c94c8d08838b0244025902d24f5070e0a481470d2106f63338208836b0e7c2194049809211b2018c0310565) (q (ReplayFast.packedGroup 6 0xaac0b442bda3ea0ae214ec29d20f20af4144423d8bb60c141b141f3a3fe08f2003c1f3000d083e107842087a7445c375915b09bd0f2628185071245017602e8b9c803b0074010804f89120c6201dc6f1009e00ea127c24f1fa10cfe2be83ea839f143c0e7431791d607b44b642b585fe17e4304426d80620dea0b8c00b0cb904164c1900080c70ca437e403580d614442ec806302e20ad408289f7202600d42c3857f0c6618b42b3826d04121e5c271426d83f623a40a0c33f079100d60318a1300c605c42ec81410ace053c2038c770aca21ac00d8641006a058c136832b184e073491b426d8c6a19441a4811b07a5050626a840718ee194428885d9056a04144fb85650c761bdc13686670282172419288f884db20c451d85c9082a1c1431c41718bb20f6450940638bb218ec33b853100c633f492b864f0ac6017403590930aca13544fb810502e20c5c1368cd30c0d018e03585310cee404c2ec851113ee0ad408283d70afe00ac367802b22962fd4031801b067e010c47443d78bb2144408282b513ee1594298867709aa09b43678bf50d920f4e6258a0884db1764303826d24b612e438143178d9e2fd438f86391f8e0c5c2e48fc901b213121cfc669073d0f462b586ae80ab1874845866d0cde31fc02a82a912a207743348a5480c3195c030431f8016472a175c72d063d099e0ab835302c6099a167c1b50a7d0a5e2ec82eb0449032606481a083930e841898765180e457a023c22f0abe0c3c13991a51c2a32ec3948723008e14dc3c7914d217e0a5c2e985d506aa03f4167849f039244521e7c63d0d2d0f2e11181b0856f194480f4057951e015c15b41e7845a0bb40ad81e6809b0dd4182804d01250f267518e9b087a34b2138c0e304e106962ec82ea826f19341d08313026e1b7c36c8348826f46cc1d08313184604dc0d243c5854e18221e1c4cb07c90f0669283bf82ce343a1dad0730b010eae8848606874f291c008433984224462141d0ff146e08a4542426585060992135c33901d1039e07880e101ce1502096c0f101c203cc073844c80a7014c09681a90295020e1d08313010503fe81780fe84d30c2c5e2859e849718cc2bd84e282570e84095415182a2472a0d7c3050bb60dd41cb86d1205219540ab817903b206bc12541518f5640640a84267876e15d46374265921e08a4482425193a228f44f0838b25390576415815d04a2099c6c882651dd1099e13582671a8509467978d6304d23b320efc0e303be094401a436186c241e2055c495015503fe63787370ded02ae07f84bf01550e8e1518c3e834b195420d908c826308bc0d28c7880d701ac0988add140e0a2c4ce80bb16660d9c551413187462cb4334806b133a04c41c18b2e8747404c59a4383801621320a8c383234901ae4ce83a3074e2cd4596806b1f3a126c59b837d21d614b462d8d45220101ae55183a3074e01ac0a887aa80d72cd4035866082a3406459a91a5044600440a843a780162cd2177c42d1f3e00d20f4c00b21d506163df81e9030908ce119823505dd0e8e533899d18d219a4596401581160054194848e837f06fc376439f8cd644dc815439d949619d213dc3b7012504a617580d68193032409441afa1ea055c0d786d1205213c4120834903c608440bc855904f50e6e0a280ba854312ac36b42518c6618d409e400184a200041504255803e2f3a0fac25503ea11242208d2683eb3a7422c8d24826b04d40fa80f480ab015411b438ba3c60e2a1ccc51921ee145a1c5ca3504522a0a1c4c7f902850e0e111803686af09cc1ab91ae86cf0bb41b3436b8f56088c7dc42fb86260bec09543698016205a1b3c229052e178c93f4263846a08cc01a40fb81f61f8a12ac2551a5909862ec8af10c0e411c2599223219d097e131825f1b0209846a4425f84d6097c78142639e4e356c1318eee86bf176489c835e86c705e41ba80d086bf122492d84b30d190b8617087cb064e0d721adc1ed23ba2d9c1148a4e86a3002c1a7c3450cd218fc208884d10822712142c0bb05090d1e11686a0868b2104504433f867e10ec2298d248687078c252434197d205ea19fce950892348a19ec6030cf10cd683291848667420c4ba43219fb245b218fc5db063d0ba60dd82e903710c7e37883210121037e06f8bb882d337e469381691c5d0c464978953082a2512186cba519921a1a17cc3171ff90bde07380e30cce19a42a388d30e3d0126024800485d71004021857e81a3034408342e983a62fc202dc5d90c7a0f14334805a848b195c122426d84da4882168c4cb0cd218fc9039196858f0a4478842b581a640d42bf42b38f86469a067c4f9019d0a1e324864b1445000600083ed0526382a141c22f045a23ea127c07f049d09fe2528ff702c909de832848c84e31b4429f90288497156415a41eb8caa07aa123c1df17e905460a88a06848703bc07885fc83d70e848524085810a07aa0c2d0190e5e061211dc6250c3508760199124830b46bc0c289ce842f08e401b420da2de0bc20e7c5051261070e0b78b0c831717dc0c541af843a06ba0d0c6670a11058e18b8162833f116c80f4183a1160cf2030d05500c105d6258838a807f177401f41298bee068203ac39702e901460dd812d253d00de02881b106ee0e5c3688157006e05e40f981ce806f014400581b10da24284814818b072e) (ReplayFast.packedGroup 6 0x3bcc0f189bd043e1bdc2b381df09b62f3410541239f5a09c203ac0751f5a0e5c35440758d56182430785f90245009620085d90cce18f431986370786133c2c08271004a01d213bc5d9232a0ee41af425380b2087a119c5d90b0e15fc12585670f2d087e333919681af0de406b421d8e5a42242c2421193c2276c1c189be8007000c866420f8006412a106cb5714da09cc55742038f1a24d20fec22d13ed0776339858124ae159c0a7403d807a24d400581cf1ea106a61b88ffa834f08a494e41a589720a7a0c5c6c91aed05c6159835482b3243452640eb8f363fbc1948158818b031481c40c7818e48dc33b8097086a3fc419480eb02b3193481c85f10df903ae33b8047012e03ac50440c78cee025c0638a09008e03ae11680eb0f0a1cac3e0410f898a45b489840eba4ea2d12063c0c72071025e5a5809701d605bc0878b4882ab21a485d41458caa06d48c0410f8c9a0352075cb0501d619345a440eb912e03545b481a51341035680f806a819f20ec2ec821f0fc20bfc30440a3829e099a04bc097014622a44d040af870625c2051c9a1013b40a4850818b006e026e0d78238812f025c553809b0103020411180ae8103469439587b3010205c204dc00b109a0bc411181b114d202660de806a812f025c5828099074219542ec917f24b20b3a04ccb430016083204bc659069a033a04ac3731535022614782931d7d01de6f680eb05223b12038cfc724d501be6a88d810b2a3642027d033185e013a023c651074246040da9236807712ac18e4031808e000e44e80310006002c03b8c3c8063000c01d80710132026c03788e5063e1eac397835910ce0c4c46b863d0016025400888c70ffe064c24d8031017639bc196823280e3000c005807100ef1e4c3d6815880e301c444d88990006195c005809d012e026c31e856324ae0554044866b062601dc13b8f1d07463782044c0030016027404d909704c23c7203bc6690bb2158c1da8cfd24ae18f400186570016025404e809b062625f4217813304223c72038c09d013601da037c09d0136069c3d5872f0f2201bc44d8071074206a403bc5610ba901c6037889b034e1eac3c8872f00ee06a4044807080ef01bc44d81a70f561e4432a917f20ee06d42ef851d0ffe01c604e809b03b901be0d387ab0e5e02543cd83a10d1e0bb201dc03b0006002c03b806f00e2043c18f80a311c901de03b803a814707f40a2403b800601bc18f800b007601c406a88da80ef088c116822f000601bc18f8071105e028c402403b80de000c04a820300ee00ec0378003063e2342101c03b103d07e61939264828b43f444d403b80de000c01d831f028a224c7c7882e828b000c005806f00e203560fe81cf206e226a01dc81900e2000c01b800b01aa08e4182821d0006002c04d90df0076051410782e304a5051604e8097083e378206ac09d012e18f410085d9029a2b241308de080ef1a3c1c3889a80df01c43d5807701aa1c3c04b809b028a009c0fc884300de0a6a0fcc7910e1e025c04d8c3d059905163c8872f115630f410192930ffd03563d581f901aa0a5404e809718f60b8c11c821d02662f4c0a240d58f5622f4001800b03f21e443978c3d0352056c33591a1108a41f4152820901a90bb662e8862859b42fc42242958e5e080e62e885483f300dc001407780ee18f4001839b0512004463d820303f230fa144c63d23420e341cd85d9060a05e40e989ad0c1d01de3d580770bb20a241ba885b102a2152144c003002220d438780970136088c14d41dd8ac2175a03bc0770f5506a662e886680e306a40ee807110f907761118011000506a600188810016043c43e81a70f561cbc1b085d900061fc432c809506e604a443a41a7800606360058159839e1982087cfb118e230f2038c22d102501be114882480071fcc4518159051202ec03880030512026404d810f00de0d641bf872f0e820ec41d9818d05da07b43e8418d8e4e1f3a037c099013601bc425410f851220d404b809b122e20340f682ed04520a5482e4071851220e44278099013601c203bc72f18b901c670a8229102501be943882e80070a24326818d247e01bc001908d1e2609041d4809501ea026404d82cd1cca1564086811106560ca4198400380de063414480990136069c16681a907de000c73286f11a3201c472e810f14fa01da038c09b0132399c36f82cd247e199c31d85f923a6398c1d7860f0bb21e6c3e58813091201c417a41a980de0a240c681a703ca48fc32686670a7e089c1f7863b0132026c31c83251cc9069e326824080df19341448241031a069c037923f0c9a199c31d8097013642346e483252351069e91f81a9222201aa0c6c64d051218ec04e809b07260f541eb81a9034e077403589e709c60634528839f1d150f5e144864d0132027404d83d687ab0a243268099013a026c1ea83d7848239a21eac6df211a0a241c9809d013606a40d38d11108e01ac74584e314a20e7e2aa8f1a8727193404e8097013609046e6438f841201aa1b0cc5d109d0ace39882b2851331a404e8097013619ac3348c1b05122f241c78bd48513306c63f86690cd6466c1c983610512022c07991428727306c04e809b19122f8c1ea8c8e871f455c1cf4159a026228a09ac1590a9233da003c007026907e61c781f9216d0d8e1c986a4841700f4105892282d3)))) (q (q (ReplayFast.packedGroup 6 0x158c0a7803f033e124c06981fb006a00b4183825f182a13b42c88415065e248a016c02d003218b40cf85dd00863bca016c035003218b4249888f004a067c01f8627200207ec30880cf107617742b1814f0b0e0b2c15783070c06043c12d80b7082e00b42c84035803218b42498627006a4002012c0190c5a011c03e80250bba161c41d83790926015a012c0190c4e01f401285dd18de021c023883b0ac6053c800803f03f602a401ac035133d01f60cf806a808f00643168c6f00870a9c71b4019808617742c08019054e16c43378047076a18f432891b90c7215940ca85c8808f18a408240438bba160400c82a70c1e3b3c2d840198bba0ed441d8043008e006432890010a2a1fdc31e810b085d006602380430bba0ed42d885810ca2400400c91b908d647cc6378b890196229c00a4047808617742c085b10aca067c90c881501fe08ec5c490010cca18c417b908b091a136c13183150279010e44785dd03de16041da85b1107600fc00c922d00d615940cf800d0b96124c919853d0e3e1b84092848d10ee1b8c04581670f0e1bb201ec88f031a00443d582231f7225ea012c0250a7a010c071883b01de07940f180f1007a011c03e82570692308c31385b10d921c0a03ec83b0bba18f403e4047804a14f402180e3107600f42ee863d008e01f62b183b50cae10ba023c025008617740788d76808700942ee854517ea039a014c4ab025900967fd888f007e17741bc80cf0052495c41e85870c66189c03e802505960abc18386030086038c05c40258bba00a441e8627007e495c2c3863300fa077401e8b7f060e0094021c04710f2010a03ec07d01e212ac09680bc80fb062c38140298bba0a9c3078609095601f42b1907504c21774153860f095601f42b18029014620ec0a7803d0c4e18cc304812706f2223c190852918120d2203ec5dd054e183c25586090cde00f431e85b10d9201f431c86810e0501f62ee82a70c1e00a42558609046a19bc01e883b0c7a18a421686950a7a01f429f85f104ae058a014c5dd054e1824093803d107603943da85f10d02095c07180292089028e41d85dd014500f601e80b30d1e177431580b9023620ec31a82b504ae0ed401f80f70b920c042b291b9069903de41d85dd056a1a3c12b862b008e099a059c62b007a177402380e30a7e3eb402f87f6807b1ed42ee8635076a16c401f863d01f203dc0598107007a0d3408585c90aca46e201ec6350c5619941cc803c820f18d43158631068503de0ec81a517ea47ca06cc21b0c9e1cec61685ac818705ac03540b98c121a241c08686804b195401240b18a7645fa026c1070fc2007c05c82bc807f01341ba8f910bba18f404990df095a00fc1008363073900fe14490df012620ec80983cf060a0dd411280c3053a00fa026c3751f22017c06c82d9009a0e5413d404d8bba013402f837501b20b640138289016103661ba805f047a05e41e78f9101b20d4c130809321be134c16e806d034a14aa06cc05f02f23f4c4ba80928187177402640b1a0f2425c058400d837a0032055c2b700d501c61e780128087011c07a85e90c120b54344402587521cd48bf401787561822009c06b001b176432a800d002605dc30485f921ee18d482a8043004a30bc66f834d158d004e0068043004a17642b291950026132c40a85290a32132c63a86eb09be03dc0d5814a802700342ec860f1de6046430485f10bbe010c32a86670c7a004c37b80110c66057451740138bb20ce4006860f1de6044c06e8655008e25d401286670c7a30bc5fd8013080e15ec0c4821f02763fec041837a802717640068c2f1de603642bf863323fe1a42006c6550bb21594023800d20aa10040bb817b24e6180c08f86890d0e079416a88e7054100362ec85650caa011c2448043001a004c2658529189614641e94013934200362ec86550aca199c0068149028e006c34886f7002e15fa006c0c30bb2004c00681b280272eb40888bfd0b0d003632a80430bb2011c2b284890586030c038801b015604a427380131fa206b40ed81e1001a080c4de923a8157176432a8047008615947e880710bb2195402382c30d3a269c006c01100161cdc0068f431e9a377465f80aa8187176432a804700360cfa043c737137a161a038c02500860d32023c5f7010e2f6a021c655004a1764333863d203e0f644358ff103fe40042b2804700861bdc2c386330ace101c26d8aab0c820bbc2fb807101860cfc4c6833d1fe22f1491b853f0656048c05489008247042405489f6821305a412681f508b211041df8cfa80e319548008047004a1764021858709b62aac37b85670aca21ac20382ef002609047f8901f1de6183c06e8113023a046423f923703b60ca4415890100022712021cffb0caa407c31e8043080e486410f40438bb215fc2b38043049603648778ef2808f17643338b890caa00942ec83d9203e3fc4333863d06f6048c90c8071008e030c09b40478dee101c2ec8ef301b21a44084804680e318f4038419581b23bca091c6550bb218f42bf85870c66094c12540f7821209b203ac5d90439009632a8233004a17640d083ff0cce18f4091868f00ea20540e681f1207a09dc60480f7032a152c62581390c12183c2fc82fd0aad01d61cb82330802048c34790350bb201d401283ff080e199c31e86890d1617dc7ec83210a7e) (q (ReplayFast.packedGroup 6 0x19a034c0690016472c3d48f930f561dfc033808b1f62088c1a781b081172cf40a18aac80d3002c0338069011607a42968c4b069e2682045c067007201a48e587ab0efe0df4848808b1f62088c0d881930069022e01a8fa5134901a601c867700d20df407d909080d307a429687e280cf002c0c687ab0efe01a4111806680d300d401c81b106f2033a033cfb1166501562918034809f342401a4039814602ba001c0030cda0ddc18282b90de2000c3368377060a0ac48ed82b9016a0a2c1d686fb091e1bbc3798067057e45a41028039037e45048bd820f119a1a6a01cc669075a0ef4124808b0da6450c9349149118212441074003800607dc334866b06ee08c41e686f1009d000e24783ad015a1b14045800306ee0f1c1548055036d000e23e803900d219a414586fb058245248a1926909221a7c00140ad8cd219b4335828b075a0ef402783bb06520cac0df82a30df602b48c6917b2282049c38f8fe90006127438340cf8bb6033a08fc0170471046e2ed8094821f00ac0384077801a0a5a032c07700c9042e03b81c8820f01dc869410580ee0572080c07704d503fe03b82e081f301dc1a040f780ee0cd2074c07705f1039e03b827e81cb01dc07440db80ee053206cc07705c9035e03b826e81a701dc12e40cf80ee202a065c0770305031e03b80da817b01dc14040b780ee3242059c077179902ae03b903c813701dc5f4409980ee25f204bc0771f8d025603b8674810301dc31c403180620d5a010c01f004215b201bc309198100d601a9013006e00d404d8081006e01c44d089ed15ee170c19d806b02d62a32040c0ab006900de01b8099126607b40408097006a08bc5ae806b016641743a0815b0b86025204cc93303da020404b8037045e2d7404c8191142e0204499803703da025c1178b5d01320644059c9a102d6276204cc9a116ca05ac5614081934202041bc80970cee00d429e8099006e02dc11680bd19c202ca05bc0b71266025c0f68b5d157219ac4d0808106f222b401a40b78132025c33b853d010214c405e80b700e102f601a851100d502de4d08379006a10d4059cc69038a1c7a04cd0d50069023e28680708103020404b867712660eb44d08a7b02b214f453a808f0a0e0e245398a4506e602648b782391dc502664d08a7b006a14448b7823913920714038807b1a7d025e01a8b4b018e00da04ac7a500e100de01b89a1010229ec04a8099169502560408035012a251c01a89a103da0e245b1816b012d020600b8034806f00d400b8a29051626845c183670176025a01ac9a1006a2d2c035800d016500d65a4803706d219dc4d0803500d6006c14b4035806e2d1c04082731692002c01a900715e5020601b828b134202ec5534037806e2a9c05b8081169102de05b8b47169206343d5877f001615cc1fa855f0f52190c5ff806a816f2a9c01bc037111e02ce5a183451691028e1a8806a806f268401b80bb148900de01a8a4d169206343d48f93011e33da01acb49006a06343d5877f001600dc1118fb1168d00d65a480351696002c0a88b49006a2d0c01f89a10176217414b8ab4813b01dc759409b802e2bca04bc0171581025600b8b70810f01ac1d0917f20ee19540da85f7036214fc03b8eb3030101f639c870280ef18fc035407180ee01c48098ad28047132c011407780fa025c03b8a9f00d605ac4ca407780e2005c04d89f7160e248c0f6809700d601dc3c0874320ba021c54b407780d601dc038862f09962e2404a8990813701dc1118d850135025e187806b00ee01c400b816f160e27dc4458923045a1ca480c81ed0f1e1d041d9925305ce182459585df0abe32ec2e8809713360fd423e86d51029026e0fe8b0680fb01f404d809d014625e40388c690cd22a6a051c071002e2c1c18789f708ae08b43c1409d80e2005c5838a41061e27dc1a3878308ad026e03e80878cd601dc038863b1d662e241b9896e80fb01c400b8b0713ee42643c2872b04560a2c03b927f064608e4043807d15160d2c62a8b8906ee25e203ec5b700f9021e0388017160e42643c2872b04560c8c2db80770cd646d45c48373130201f60f3819102e6248a03bc6730cda01c403b856f038601f4569808714b208bc5848b75152e02ec4c740878ce601c433688ac80fb404c0384077a4362c1a038c071160e01dc06b898e80ef01c45838b0b031a1eac80c898f017600445238a9680e32c2c005806b069e263a037c03d0025015e4bf83cb2349010e6f6807706ca374a01ac035007e010a028c68b09721a22027c37700a21f1a01ac09d006a026c0d84035842e00d418281550caa13ea023c391034642ec0aa85ee806b00d40d7804380e2085a01ac3910636081c1b786590cce1954080868900160c4c17d812b039e0d7431f851719c500b62659033185e013c15d81cc802f404c00b4025842601ba00cc901021227da00bc0250032176400b818f08aa09148119257080a08da00bc0190bb2005c12290230ac6036200bc651003217640668025178a004c0168c2f02ca0d2416a86b52392005a016c6512002009400c830b0026176401682c31aed00b62ec858708d635da012d0d50032004c2ec860f0c1212b4066802508d6161c67e857f185e189c10a8a91048605940a78348804b006412280190026342a00cc06b003218b43139001111e0094308883b0bba) (ReplayFast.packedGroup 6 0x4354288901300a2000400b894d17262bec0f68389159605ac4dc4081801a137a038c45d00e101ee21b807080ef11040384073887e01c2036c44300e101a622c807080cb11240384063888a01c202fc07b00e1015e2de807080a3170c038404d889601c2024c43b00e1011622980708087105403840358a4a00d2020c529006900ee0cb80348073121401a40338a7200d2017c669006900ae00b807680430004895401f8002022a00ec0010449004e02280131b960a346ea401381120b1a007c06f02620302000c0010069001e0a080708003003c0ab86550086199c0f8806b09963eb401d80dd0042001c00082e70c060cfc713854b060e04440c080e5005e0d3480082b701ce01c418680ed09b6006408482650082170c2de894c800f005c009805f00450006007806b0caa199c0218007099607c400082090632007403291108003003c03580210caa199c0218007006600ac00f8000805745fc7d684cb019205d418c401f801e195403581811f5a00ec06e80210bbe132c06c80430cce130c08e8113023201c43ef8105138a22bc00280e712021124053816d003d0006007806b0996010c7d6803b16fe00040eb85290a5e03b40868115036e027a000cb7f001e19540ab866700d6132c02180e51f5a00ec06e81810042177c06c81f102fe032c01c834d20020adc0e28071061a04140158901138a309c26d80010ab2006201cc66504b2048a019c00f0caa01ac0108fad007603740f886670d0a34246258489208e444406b904f18020c9404a85ff00650086007806b099619547d680d90076055c02186670d1202e485086730bb617640c0800700421834261811d0226046403887df020220ac01c90010cca0c9448080f7063206ec26d814106b607b402b88af13810086007865500d63eb405c85d90bb619cc85086870d1200ec06e84cb03e2055c021866705ce15347138111020200bc19280f9010203b4010822707ce103406581cb05d100ee32a81f102ae01a201cc049007100ce11c866501b6128a017c2390cca30ec108801101b6237c01c400f8076003c2ed80630c0e183c2fb81450ae9007e6df80891d19003e01d80bb0086199c32a815700260e84189918120ee06d4085867316fe003c017801f07ee0b14072851f0105007e01d88c502ae19541d08051230206d407a8033003e045c83b80430cce07ac35d80ed1092103c80f8106801f19541d0803b02ae0c4c02182570f76003c1a4403b8086199c01d809d0caa055c00983a10626460416280bb036a013428f80e48077027403680730076460434081b480770e9406e80ef01c61a341ed803b060501ce03683a50c061a3430280e3017218ac06e80ef00760db43ca826880db01b432a829880db027403688c500e60cf405d811f10562582026c19d0ea204e402640738176008a036c8c5076e04642f4916d17d5018e0d4837103a9015e02b8449087a3b7202bcedb08a63b7a026cff70101011e04b81f2808717c402388d902be006c02140459d7e370c1478ec68087011c329879b018a17c411c80451fde036c021812f05320b7c16d82591d7a004401c827300ad010e02280711fde036c0058239008e40e42f8860d22da037c0898ed70b8600e4067828500850116023879b0ca640e42f8860d008a018a023c653008e035400d852100221a3c17380db09f2030446f806e808f0b9c062903900361a3c01a85390aea03ac06d80110182008c46f80c300dd001e26780e880070dd42ed80270006490c28d82eb0e260252001d0df000e0c142ed860f06ea3e4418285db0982130c081817900060344026827d008e0bca001c37500060252003c5db00e6437c2fa8f910126130407a830506ea0e54003806d23420132045c08701160de405880ad015e01bc1bf8143030a0e22005c00b16a104a6005820c824f002c10141238016094207dc00b16a9036e005838a819f002c4b340c1801629b2058c00b167d02be0058ae68147002c44f408780162d62037c00b155d015e00589e0807f002c508403d8016289201cc00b13a100b62da80708047002c4d3401180162d5a006c4cb0069002e005800d00220cdc01a401180d6002c0068035004631ec0089207007e47a2011c00b001a00fc01a800d002200b4035400b8cb20034005806b003601da005c18d0f56002c006803d0022088c819806b1f7225ec4d081cd032e132c09983f90e062fd425c8612801b0664005800d00720c4c0358023168500360c687a91f26015c005800d0bb6036c01a40578176085c0c687a91f26002c006c03916a62aa409a8ae28017002c035800d00dd002e035800b037a015a034c1d1016203d202bc087007206343d5901900ad002e009800b00d202ec0c687ab203200e4554927f14d501a632a803500d60b440d8400b80d2028c447800a8147002c05d896080d300e4505400b8072282c005818d0f5640641d3895a801701ac32c80110446002c16986610f5640648d2880f00ed019e6308034807301a405181b10016063411187ab0efe3ec457280670072009e0138034815b0c4c01180348117000c104406980ce01a405680690116002c0338039154a06f432381b1039e088c32d8aac815b00e42b781bd010d01a604580691562019c1898035004626a2045c069015a022c5a086470182284a056c1b106d60632045c039037a))) (q (ReplayFast.packedGroup 6 0x340ba804080330184009c16b0005004607080908007000401a80028013003439c801f00a9001600280131ee201a46bf40059f0e363c0368f7a8007007400d8003005e00340048037000a008c0278055184e1ce405084db0056006448b8011004e00f401880a9011a015c1bf805c804f008c02a8739009e00dc00280a107c6122439c80a101e2066c005867a804700140068023000a00dc006801f07ba0282011c703005212e4306401f896a01f2002ca3f002e0b0c02a8017003e0014010c07f0911007e02a80078d92019a002c0550e72013c613817f006e0034017801d0036000c26d8053000e002c06f80470412007c05e8027015e0014008891706fe014200dc0a700c2006c04184311d1e0294011801b00420824044402b805602c40b44057810a015c2a88f6100263d6202bcf571eba01946b7402b810a01c415540258bc2283c00585e10b12177c04c805700b61b0c012805f129e08b404389410086016476f40258bbe178401585890132016c02b800b010e36040128043010202347c58b791ae2079c1bf8a7902c22af202dc091131a01e404a4059801608e42ed83c5023500ae01585e100b100ae2f0805b013200ac02180570b12177c02f801d010e3604308898d0c19021e3ef843104f218342ed8086813300d4035401583f20052046c3290029020619380148037006c04080a700de01aa040c015014a02cc66d8b7f002a02940598cdb0c1e0054030808d00ea19b4040809f064e026c04c80a188ea043a04fc5690002006c04180750b5a0a7c21283e900aa1452040c01b00c202340408075016a027c035806f0432483a04fc061011a02d405c801b00c2000404180a100d601bc04f8fd121a102e605980bb00c1023637891cd011a074c0dc40b5802a0c9c33680b30036029466d808300ea01ac03780c7021e135407f860c81670184059866b071d02ce0308083000202841bc81c1023502c6058807700d233ea058cd0300da386a009c07700ca361a002c013000902be8a78916815b17ec25a8bea803f099400f835a8157007c2c840a7803e0cca052c01f14f9028e00f83168053007c01440a1803e1e1a04fc01f0249025e00f81528127007c277408f803e105a046c01f173d022e00f84ec8113007c8014087803e0c2a041c01f2105020600f922c8007194400140758c9e000a037c5110005018600f81fa80bb007c48f405b803e248202cc01f13e5014600f890a808b1e94001403fa002000a015c01f15bd005663b80028023004400a401781e2038407984ab0055005601a801f001a002c00b84dd0102003c01b87af03f6105c00a40178006007c28881fb082e00dc00b806700fe001c39c8ba100a9005e001801f0a2200dc20b81fb001a00bc509800f002e193c0238015810a005430a8e7c802f021400a8d2d1d46017c188400f9746003a008c0030022005c0408511001608e4141806720ae284c49b805f1a8201445a9403d800600bc4308187001a020403390570a22199402e803d016a0ab4206882b064e026201ec01f06f206ec1748a7d01a5005e001802f18d2052405d8937027e00f401a8003142640ec02f81ed002e007c5098a57045208e457e80511a8100f60018a13007a067c141801f14de2ba48db905c807b00f402f817d0db61a9c80c8745007e417400f8a94807f46bc524403d811e0f244a24037a11240b40334035856e000a018cc2f012e08fa015c69900a9009e1648089008a012469c402380c21b0a00fd0130005007686a800280371cec001400b802e000e011806b001a00240158002801302840494003804601ac00880c10046007c001801b001608bc004806e803700040434011805e0822007c73900a9000e00180ae801301ac8d287231f260c3c1bf87e718fa05fc01e864b0cfe14b402740038002008c03580270006036c00580110abe007c0078087007e028c058806f025200c4325927f061e237c0d3809f02e2179c2f287290e46186407e83850f1e132400486ac8007000c035802721260912007c06b004e0302001c003001e01ac00d801d1f4630bc02c802b02950076007806b02ee0074011401b806a003c000806b0bb2020c200803f080e033437b8567006e053c0468ef31876088400d4035801e01ac2ec808308020b5c03a80ab0037003c03580010bb2006c0418401003a00dc77986c300d617642b2800d006a016c0598c09024d020e033806a803703ec035801b00ce01ac200808a803701ac00d802b04aa1e5c0bb808a80ab003402a400f80d6009c07d800b001e020c07d400f801e007c011409fa4fe08a435b40358082496c01a409580022e1a049c0a50081022673c8d3702da38f200fc0bb003e01aa038c071049902160428e9d1d4e01946934085810a01b403b8d2c810b34940348ea280e301a403b83c080c31c1403b870a802722bc0328012802b005400092190d9201041238054802b008c038801508d6100c22f801b07a2021200ac0150016014401f401580e2424c00e82cb0bb240bc364801500c101c603880fb0112022e02b803e811301c407d84010016020e2db803e80e3020c25e83f50002005c3289013056e400401680570a02288451b89ef12020a1c021853109061dd43bb90190eb21dbc03884ff1f121f72041d0131676020c00089f1147624040f6838913ba05ac4b240839676) (q (ReplayFast.packedGroup 4 0x1c02280f100023f44001800d016d0006004800501e2001c022800d00021b3c05092230021002600280dd000e01140484005802e006c0058009000e011400c800d0006138c04e88b7000a003c30685f30bea048407a400f8ce6001c02280030c02005400785aa800b001c00b80450016003400484e30cf6059400080130032183c303898d0be6093c2a29223005609d4002401b8026000c00d809d017d006e0048066802f000c0008bf50fc60152004c0130012000c006807f000204cc008c70300a90026003804501c23b6400b8007008a01d401f84db014202b40044007802200d4003801d131a006a00ec1190989006e00380350e5a012c00884310036000c00f808b015600740218edf1bbe3c9c149809d0145007e01a80110862001c00c801f00423a7403180491d4a415c74b40218032013403b90891d29007e00c8ea71d4601cc03d8eab20ae3a6a00ec02d0016025a008c0350022001a00dc035000e000c1b981c4800f006c02a852f000e01bc23b83fb230a11e2003c01b00aa004c00e801f0042001a00fc001003601542978019010a004c04780930009007600d8055000600e4099401b8026006400d84b5002e00cc25c801d010a022c04780ab008600947bf8f7500d2360a00ec06f038d006e001801b007600042a2401b8026) (ReplayFast.packedGroup 0 0x6b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43134 : (runProg 6 (evenMask 217) (s43134,get4 s43134 0) p43134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s43134 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4114 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5134 u84 84) u117 117),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1752,Z6188,Z1752,Z1752⟩,⟨(R u120 Z2908 120),Z7083,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z164,(R Z4455 u117 117),Z164,Z164⟩,⟨Z1070,(R Z5290 u45 45),Z1070,Z1070⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6456 u28 28),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z3254,Z7416,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z5649 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z6745,Z2242,Z2242⟩,⟨Z3509,Z7615,Z3509,Z3509⟩⟩,⟨⟨(R Z620 u14 14),(R Z4979 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1563,(R Z5823 u45 45),Z1563,Z1563⟩,⟨(R Z2608 u116 116),(R Z6867 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3778,Z7837,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4160 u45 45) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z5159 u84 84) u107 107),Z859,Z859⟩,⟨Z1790,(R Z6256 u28 28),Z1790,Z1790⟩,⟨(R u121 Z2952 121),Z7176,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4546 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5528 u117 117),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z6524,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,Z7471,Z3327,Z3327⟩⟩,⟨⟨Z386,(R (R Z4834 u76 76) u117 117),Z386,Z386⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5693,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6783 u28 28),Z2336,Z2336⟩,⟨Z3551,(R Z7693 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z650,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z650,Z650⟩,⟨(R u91 Z1592 91),Z5980,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2657,(R Z6891 u28 28),Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4230,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5223,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z6324,Z1824,Z1824⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z302 7),(R Z4632 u45 45),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5560 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2062 120),Z6588,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u91 Z1389 91),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6804 u116 116),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3615,(R Z7751 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R Z5060 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,Z6040,Z1643,Z1643⟩,⟨Z2681,(R Z6949 u28 28),Z2681,Z2681⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4398,Z88,Z88⟩,⟨Z977,Z5253,Z977,Z977⟩,⟨Z1846,Z6392,Z1846,Z1846⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7320,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4707,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6688,Z2186,Z2186⟩,⟨Z3441,(R Z7559 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R (R Z4910 u14 14) u38 38) u84 84) u102 102),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1487,(R (R Z5759 u42 42) u107 107),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z6837 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,(R Z7794 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z748 71),(R Z5113 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z6108,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2836,(R Z7025 u116 116),Z2836,Z2836⟩,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4133 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5140 u38 38) u45 45) u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u102 102),Z6208,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7104,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4478 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R Z5308 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6472,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z3259 u128 128),Z7427,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4770 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2252,Z6751,Z2252,Z2252⟩,⟨Z3522,(R Z7628 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z626,(R Z4986 u14 14),Z626,Z626⟩,⟨(R Z1578 u27 27),(R Z5831 u45 45),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2613,(R Z6876 u116 116),Z2613,Z2613⟩,⟨Z3795,(R Z7852 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4171 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z875 26),(R (R Z5166 u45 45) u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1803,Z6272,Z1803,Z1803⟩,⟨(R u121 Z2956 121),(R Z7192 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4566 u42 42),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R (R Z5536 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z6544 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,Z7483,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R Z4844 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1372 91),Z5700,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u110 110),Z6789,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3568,(R Z7725 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z683,(R (R (R Z5011 u14 14) u38 38) u102 102),Z683,Z683⟩,⟨(R u91 Z1598 91),Z5996,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2661 u116 116),Z6895,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4250,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u27 27),Z5234,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1828,Z6340,Z1828,Z1828⟩,⟨(R u57 Z3029 57),(R Z7253 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4636 u45 45) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5565 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z6620,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7518,Z3412,Z3412⟩⟩,⟨⟨Z484,(R (R (R Z4879 u45 45) u76 76) u117 117),Z484,Z484⟩,⟨(R u91 Z1393 91),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u48 (R u46 Z2455 46) 48),Z6811,(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,⟨Z3620,(R Z7759 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5065 u45 45) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),Z6056,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2689 u56 56),(R Z6972 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4414,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R (R (R Z5260 u38 38) u45 45) u102 102),Z986,Z986⟩,⟨Z1853,Z6408,Z1853,Z1853⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7337,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R (R Z5607 u38 38) u102 102),Z1184,Z1184⟩,⟨Z2196,Z6708,Z2196,Z2196⟩,⟨Z3447,(R Z7566 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z548,(R (R Z4920 u14 14) u84 84),Z548,Z548⟩,⟨Z1497,(R (R Z5766 u42 42) u45 45),Z1497,Z1497⟩,⟨(R u121 Z2547 121),(R Z6844 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R Z7810 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z758,(R (R Z5117 u42 42) u84 84),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6124,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2848 u56 56),(R Z7043 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4138 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u102 102),Z6224,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2939 57),(R Z7134 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4510,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1082,(R Z5517 u117 117),Z1082,Z1082⟩,⟨Z1977,(R Z6488 u116 116),Z1977,Z1977⟩,⟨Z3317,(R Z7449 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4780 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5667 u42 42),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2282,Z6759,Z2282,Z2282⟩,⟨Z3530,Z7636,Z3530,Z3530⟩⟩,⟨⟨Z632,(R (R Z4994 u14 14) u45 45),Z632,Z632⟩,⟨Z1583,Z5855,Z1583,Z1583⟩,⟨Z2625,(R Z6883 u116 116),Z2625,Z2625⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4188 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R (R Z5171 u45 45) u84 84),Z887,Z887⟩,⟨(R Z1816 u107 107),Z6292,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2960 121),Z7198,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z285,(R (R Z4590 u45 45) u107 107),Z285,Z285⟩,⟨Z1124,(R (R Z5541 u38 38) u102 102),Z1124,Z1124⟩,⟨(R u71 Z2018 71),(R Z6556 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R (R (R Z5712 u38 38) u42 42) u102 102),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u48 Z2407 48),Z6794,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3596,(R Z7733 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z692,(R (R Z5031 u14 14) u45 45),Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6014,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6899 u116 116),Z2665,Z2665⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4374,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z943 u27 27),Z5242,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1833,Z6356,Z1833,Z1833⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7275,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4647 u45 45),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5583 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6648 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5741 u38 38) u102 102),Z1461,Z1461⟩,⟨(R u48 Z2463 48),(R Z6816 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3645,(R (R Z7764 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R Z5071 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u128 128),Z6076,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6980 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4426 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R (R Z5268 u42 42) u107 107),Z1027,Z1027⟩,⟨Z1862,Z6424,Z1862,Z1862⟩,⟨(R u126 Z3204 126),Z7392,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R (R Z5621 u107 107) u117 117),Z1196,Z1196⟩,⟨Z2206,Z6719,Z2206,Z2206⟩,⟨Z3488,Z7584,Z3488,Z3488⟩⟩,⟨⟨Z555,(R (R (R Z4926 u14 14) u38 38) u102 102),Z555,Z555⟩,⟨(R u126 Z1535 126),(R (R Z5790 u45 45) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2576,(R Z6854 u116 116),Z2576,Z2576⟩,⟨Z3754,Z7824,Z3754,Z3754⟩⟩,⟨⟨(R Z779 u14 14),(R Z5122 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1704 65),Z6144,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2856 120),(R Z7051 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5151 u42 42) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6240,Z1782,Z1782⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7155,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4531 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5523 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,Z7465,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4818 u45 45) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5679 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6767,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3546,(R Z7649 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z644,(R Z5000 u14 14),Z644,Z644⟩,⟨Z1588,Z5964,Z1588,Z1588⟩,⟨Z2651,Z6887,Z2651,Z2651⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5185 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,Z6308,Z1820,Z1820⟩,⟨(R u121 Z2964 121),Z7203,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4618 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1128,(R (R Z5551 u45 45) u107 107),Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z6572,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,(R Z7499 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4859 u42 42) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1385 91),(R (R (R (R Z5717 u38 38) u45 45) u102 102) u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2441,Z6799,Z2441,Z2441⟩,⟨Z3610,(R Z7745 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z703 u110 110),(R Z5042 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1634,Z6028,Z1634,Z1634⟩,⟨Z2674,Z6905,Z2674,Z2674⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4390 u45 45),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z5247 u38 38) u102 102),Z971,Z971⟩,⟨Z1837,Z6376,Z1837,Z1837⟩,⟨Z3071,(R Z7288 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),Z4690,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5593,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z6668 u116 116),Z2171,Z2171⟩,⟨Z3430,(R Z7530 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z500,(R (R Z4904 u14 14) u84 84),Z500,Z500⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5752 u38 38) u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6829 u28 28),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3654,Z7779,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5107 u45 45) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z6092,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6990 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z4006 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z159,(R Z4438 u45 45),Z159,Z159⟩,⟨Z1046,(R (R Z5281 u107 107) u117 117),Z1046,Z1046⟩,⟨(R Z1869 u116 116),Z6440,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3231,Z7403,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4750 u14 14) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R Z5631 u45 45),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2210,(R Z6738 u28 28),Z2210,Z2210⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z569 u28 28),(R Z4967 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1546 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6861 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3762,(R Z7828 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5128 u42 42) u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1736 u42 42),Z6172,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2860 120),Z7077,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4122 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5136 u84 84),Z811,Z811⟩,⟨Z1753,Z6192,Z1753,Z1753⟩,⟨(R u120 Z2914 120),Z7084,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z165,Z4462,Z165,Z165⟩,⟨(R Z1072 u117 117),Z5301,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1897 u45 45),Z6460,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3256,Z7418,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z5653 u38 38) u42 42) u102 102),Z1222,Z1222⟩,⟨(R u48 Z2247 48),(R Z6746 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3517,(R Z7616 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4982 u14 14) u107 107),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1568,(R (R Z5824 u45 45) u117 117),Z1568,Z1568⟩,⟨(R Z2610 u116 116),Z6868,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3780,Z7843,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4166 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5160 u84 84) u107 107),Z864,Z864⟩,⟨Z1791,Z6260,Z1791,Z1791⟩,⟨(R u121 Z2953 121),Z7188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4547 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R (R Z5532 u38 38) u42 42) u102 102),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z6528 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,(R Z7472 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z387,(R (R (R Z4838 u38 38) u76 76) u102 102),Z387,Z387⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5696,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),Z6785,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3563,(R (R Z7695 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z651,(R (R (R Z5006 u14 14) u38 38) u102 102),Z651,Z651⟩,⟨Z1594,Z5984,Z1594,Z1594⟩,⟨Z2658,Z6892,Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5224 u38 38) u102 102),Z917,Z917⟩,⟨Z1825,Z6328,Z1825,Z1825⟩,⟨(R u57 Z3019 57),Z7224,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4633 u45 45) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5561 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2075 120),Z6592,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3386,(R Z7510 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4874 u76 76) u107 107),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u91 Z1390 91),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2451 u112 112),Z6805,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3616,(R (R Z7752 u28 28) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R Z5061 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,Z6044,Z1644,Z1644⟩,⟨Z2682,Z6952,Z2682,Z2682⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4399,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z5254 u117 117),Z980,Z980⟩,⟨Z1848,(R Z6396 u116 116),Z1848,Z1848⟩,⟨(R (R Z3118 u116 116) u128 128),Z7332,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4714 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5602 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),(R Z6694 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3443,Z7561,Z3443,Z3443⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4915 u14 14) u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1490,(R (R Z5762 u42 42) u45 45),Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z6838,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7798,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z749 71),(R Z5114 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6112,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2837,Z7031,Z2837,Z2837⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4134 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u102 102),Z6212,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7107,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),Z4490,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,Z5509,Z1076,Z1076⟩,⟨(R (R Z1921 u102 102) u117 117),Z6476,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z3260 u128 128),Z7428,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4771 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5661 u38 38) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2259 48),Z6753,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3524,(R Z7630 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z628,(R (R Z4987 u14 14) u117 117),Z628,Z628⟩,⟨(R Z1579 u27 27),(R (R Z5833 u45 45) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2619,Z6878,Z2619,Z2619⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R (R Z5167 u45 45) u84 84),Z877,Z877⟩,⟨(R Z1813 u107 107),Z6276,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2957 121),Z7193,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4567 u42 42),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1115,(R (R Z5537 u38 38) u102 102),Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R Z6548 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3352,(R Z7484 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4845 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1373 91),(R Z5704 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2347,Z6790,Z2347,Z2347⟩,⟨Z3570,Z7727,Z3570,Z3570⟩⟩,⟨⟨Z684,(R (R Z5015 u14 14) u42 42),Z684,Z684⟩,⟨Z1603,Z6004,Z1603,Z1603⟩,⟨(R Z2662 u116 116),Z6896,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4251,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R (R Z5236 u38 38) u102 102),Z940,Z940⟩,⟨Z1830,(R Z6344 u116 116),Z1830,Z1830⟩,⟨(R u57 Z3030 57),(R Z7254 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4642 u45 45),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5572,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6632,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7520 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4882 u45 45) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1427 91),(R (R (R Z5731 u38 38) u45 45) u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z6813,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3633,(R Z7760 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u128 128),Z6060,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2691 u56 56),Z6975,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4418,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z5262 u38 38) u102 102),Z989,Z989⟩,⟨Z1855,(R Z6412 u28 28),Z1855,Z1855⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7358 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4734 u14 14) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1187,(R (R Z5608 u42 42) u107 107),Z1187,Z1187⟩,⟨Z2198,(R Z6712 u116 116),Z2198,Z2198⟩,⟨Z3469,(R Z7576 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z550,(R Z4923 u14 14),Z550,Z550⟩,⟨Z1498,(R (R Z5767 u42 42) u45 45),Z1498,Z1498⟩,⟨(R u121 Z2548 121),(R Z6845 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,(R Z7813 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z775,(R (R Z5118 u84 84) u107 107),Z775,Z775⟩,⟨(R u65 Z1700 65),Z6128,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2849 u56 56),Z7048,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4139 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z6228 u116 116),Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4511,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,Z5519,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,(R Z7450 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),(R Z4813 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5672 u45 45) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6760,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3531,Z7639,Z3531,Z3531⟩⟩,⟨⟨Z635,(R Z4996 u14 14),Z635,Z635⟩,⟨(R u91 Z1584 91),Z5856,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2629,Z6884,Z2629,Z2629⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4197,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5178 u84 84),Z897,Z897⟩,⟨(R Z1817 u107 107),Z6296,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2961 121),Z7199,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,(R (R Z4592 u45 45) u107 107),Z287,Z287⟩,⟨Z1125,(R (R Z5542 u42 42) u107 107),Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z6560 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3359,Z7496,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4851 u38 38) u45 45) u76 76) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),(R (R (R (R Z5713 u38 38) u42 42) u102 102) u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2408 48),Z6795,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3606,(R Z7737 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5032 u14 14) u45 45) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6016,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2668,Z6900,Z2668,Z2668⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4382 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z958 91),(R Z5243 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1834,Z6360,Z1834,Z1834⟩,⟨(R u121 Z3055 121),(R Z7276 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4648 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5587 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6652,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R Z7527 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4897 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1464,(R (R Z5742 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u48 (R u46 Z2467 46) 48),Z6817,(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,⟨Z3647,(R Z7765 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z733 71),(R Z5072 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6982 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4430 u42 42),Z141,Z141⟩,⟨Z1032,(R (R Z5269 u42 42) u45 45),Z1032,Z1032⟩,⟨(R Z1865 u116 116),Z6428,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 Z3208 126),(R Z7393 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4745 u14 14) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R Z5626 u45 45),Z1199,Z1199⟩,⟨Z2207,Z6720,Z2207,Z2207⟩,⟨Z3498,Z7585,Z3498,Z3498⟩⟩,⟨⟨Z557,(R (R Z4927 u14 14) u42 42),Z557,Z557⟩,⟨(R u126 Z1536 126),(R (R Z5791 u45 45) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6856,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3756,(R Z7825 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z787,(R (R Z5123 u84 84) u117 117),Z787,Z787⟩,⟨Z1706,Z6148,Z1706,Z1706⟩,⟨(R u120 Z2857 120),Z7069,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R (R Z4079 u14 14) u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4150 u42 42) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z5152 u42 42) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z6244,Z1787,Z1787⟩,⟨(R u121 Z2949 121),(R Z7156 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4535 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5524 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7466 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R Z4821 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5682 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6779,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3547,Z7673,Z3547,Z3547⟩⟩,⟨⟨Z646,(R Z5001 u14 14),Z646,Z646⟩,⟨Z1589,Z5968,Z1589,Z1589⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z5186 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,(R Z6312 u28 28),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7204,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4619 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1129,(R Z5553 u107 107),Z1129,Z1129⟩,⟨Z2024,Z6576,Z2024,Z2024⟩,⟨Z3380,Z7500,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4866 u42 42) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1386 91),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2443,Z6801,Z2443,Z2443⟩,⟨Z3611,(R Z7747 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5043 u14 14) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1637,Z6030,Z1637,Z1637⟩,⟨Z2675,Z6906,Z2675,Z2675⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4391 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5249 u107 107),Z973,Z973⟩,⟨Z1838,Z6380,Z1838,Z1838⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7290 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4691,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5594 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6672,Z2177,Z2177⟩,⟨Z3433,Z7539,Z3433,Z3433⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4907 u14 14) u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5753 u42 42) u45 45) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z6832,Z2507,Z2507⟩,⟨Z3661,(R Z7780 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),(R Z5109 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z6096 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6997 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4010 u42 42) u76 76)⟩⟩,⟨⟨⟨Z161,Z4446,Z161,Z161⟩,⟨Z1049,(R Z5286 u45 45),Z1049,Z1049⟩,⟨(R Z1870 u116 116),(R Z6444 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7404,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4751 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u56 56),Z5638,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2212,Z6741,Z2212,Z2212⟩,⟨Z3505,(R Z7594 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4968 u14 14) u38 38) u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1547 u90 90),(R Z5806 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2596,Z6864,Z2596,Z2596⟩,⟨Z3763,(R Z7830 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5130 u45 45) u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1740,Z6176,Z1740,Z1740⟩,⟨Z2868,Z7078,Z2868,Z2868⟩,(R (R Z4092 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4123 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5137 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R Z6196 u28 28),Z1754,Z1754⟩,⟨(R u120 Z2920 120),(R Z7093 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z166,Z4466,Z166,Z166⟩,⟨(R Z1073 u117 117),Z5302,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1908,Z6464,Z1908,Z1908⟩,⟨Z3257,Z7420,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4762 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2248 48),Z6749,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3519,(R Z7625 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z4983 u14 14) u45 45),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1569,(R Z5827 u45 45),Z1569,Z1569⟩,⟨Z2611,Z6874,Z2611,Z2611⟩,⟨Z3783,(R Z7844 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4167 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z866 26),(R (R Z5163 u84 84) u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1794,Z6264,Z1794,Z1794⟩,⟨(R u121 Z2954 121),Z7189,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4550 u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,(R (R (R Z5533 u38 38) u102 102) u107 107),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6532,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,Z7479,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4840 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),Z5697,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2344 u110 110),Z6786,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3564,Z7713,Z3564,Z3564⟩⟩,⟨⟨Z679,(R (R (R (R Z5008 u14 14) u38 38) u102 102) u117 117),Z679,Z679⟩,⟨Z1595,Z5988,Z1595,Z1595⟩,⟨Z2659,Z6893,Z2659,Z2659⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4239 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,(R Z5227 u45 45),Z921,Z921⟩,⟨Z1826,Z6332,Z1826,Z1826⟩,⟨(R u57 Z3020 57),Z7227,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4634 u45 45) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5562 u45 45) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6596 u116 116),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4875 u76 76) u107 107),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1391 91),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6807,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3618,(R Z7755 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,Z6048,Z1646,Z1646⟩,⟨Z2686,Z6955,Z2686,Z2686⟩,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4402,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z5256,Z982,Z982⟩,⟨Z1849,Z6400,Z1849,Z1849⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7333 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4719 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1177,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1177,Z1177⟩,⟨(R Z2188 u110 110),Z6700,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3445,(R Z7562 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4916 u14 14) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1495,(R (R Z5763 u42 42) u45 45),Z1495,Z1495⟩,⟨(R u121 Z2541 121),(R Z6841 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7799,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),(R Z5115 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6116,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2839,(R Z7032 u116 116),Z2839,Z2839⟩,(R (R Z4033 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4135 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u102 102),Z6216,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7128 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z4494,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R Z5513 u45 45),Z1077,Z1077⟩,⟨(R (R Z1922 u102 102) u117 117),Z6480,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z3261 u128 128),Z7437,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4776 u45 45) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5662 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u48 Z2260 48),(R Z6754 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3525,(R Z7632 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z629,(R Z4990 u14 14),Z629,Z629⟩,⟨(R u91 Z1580 91),(R (R Z5834 u45 45) u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2620,(R Z6879 u116 116),Z2620,Z2620⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4186 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z879 26),(R (R (R Z5168 u45 45) u84 84) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1814,Z6284,Z1814,Z1814⟩,⟨(R u121 Z2958 121),Z7195,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4570 u42 42),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1118,(R (R (R Z5538 u38 38) u102 102) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R Z6552 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3353,(R Z7486 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z4847 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1374 91),(R (R (R (R Z5709 u38 38) u42 42) u45 45) u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2401,(R Z6791 u116 116),Z2401,Z2401⟩,⟨Z3589,(R Z7728 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z686,(R (R (R Z5017 u14 14) u42 42) u117 117),Z686,Z686⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨(R Z2663 u116 116),Z6897,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4370,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u27 27),(R Z5239 u45 45),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1831,Z6348,Z1831,Z1831⟩,⟨(R u121 Z3045 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4645 u45 45),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1148 7),(R Z5577 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6636,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,Z7521,Z3417,Z3417⟩⟩,⟨⟨(R Z488 u76 76),(R Z4889 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5738 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2459 48),Z6814,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3642,(R (R Z7761 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R Z5068 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u128 128),(R Z6064 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2732,Z6976,Z2732,Z2732⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4420,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z996 u28 28),(R (R Z5266 u38 38) u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1857,Z6416,Z1857,Z1857⟩,⟨(R u126 Z3197 126),(R Z7359 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4739 u14 14) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z5613 u42 42) u117 117),Z1193,Z1193⟩,⟨Z2200,Z6713,Z2200,Z2200⟩,⟨Z3471,(R Z7578 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z551,(R Z4924 u14 14),Z551,Z551⟩,⟨Z1499,(R (R Z5775 u42 42) u117 117),Z1499,Z1499⟩,⟨(R Z2556 u117 117),(R (R Z6846 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,(R Z7815 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u48 Z777 48),(R (R Z5119 u45 45) u84 84),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u65 Z1701 65),(R Z6132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2850 u56 56),Z7049,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4142 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z6232,Z1773,Z1773⟩,⟨(R u57 Z2946 57),(R Z7136 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z194,(R (R (R Z4518 u38 38) u102 102) u107 107),Z194,Z194⟩,⟨(R Z1097 u30 30),Z5520,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R Z6496 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),(R Z4814 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5675 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6761,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3534,(R Z7641 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z638,(R Z4997 u14 14),Z638,Z638⟩,⟨(R u91 Z1585 91),Z5956,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,Z6885,Z2632,Z2632⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R Z5181 u84 84),Z909,Z909⟩,⟨Z1818,Z6300,Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z7200 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4598 u107 107),Z290,Z290⟩,⟨Z1126,(R (R Z5543 u42 42) u45 45),Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R (R Z6564 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,Z7497,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z5715 u38 38) u42 42) u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2411 48),(R Z6796 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3608,(R Z7738 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5034 u14 14) u45 45),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6020,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2669,Z6902,Z2669,Z2669⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4383 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z961 91),Z5245,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1835,(R Z6364 u28 28),Z1835,Z1835⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7285 u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4674,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5589 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,Z6656,Z2164,Z2164⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4899 u76 76) u117 117),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5745 u38 38) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u48 (R u46 Z2469 46) 48),Z6818,(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3649,(R Z7767 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z736 71),(R Z5103 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z6080,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6985,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4431 u42 42),Z155,Z155⟩,⟨Z1038,(R (R Z5277 u45 45) u107 107),Z1038,Z1038⟩,⟨(R Z1867 u116 116),Z6432,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7398,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4746 u14 14) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5627 u45 45),Z1203,Z1203⟩,⟨Z2208,Z6733,Z2208,Z2208⟩,⟨Z3500,(R Z7586 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z561,(R (R Z4929 u14 14) u45 45),Z561,Z561⟩,⟨(R u126 Z1541 126),(R (R (R Z5792 u45 45) u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6858,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3759,Z7826,Z3759,Z3759⟩⟩,⟨⟨Z798,(R Z5126 u84 84),Z798,Z798⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R u120 Z2858 120),(R Z7072 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4082 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5153 u42 42) u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6248,Z1788,Z1788⟩,⟨(R u121 Z2950 121),(R Z7165 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5526,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3324,Z7469,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4822 u76 76) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u26 Z1296 26),(R (R Z5683 u45 45) u117 117),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2332,Z6780,Z2332,Z2332⟩,⟨Z3548,(R Z7676 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z647,(R (R (R (R Z5002 u14 14) u38 38) u42 42) u102 102),Z647,Z647⟩,⟨(R u91 Z1590 91),Z5972,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2655,Z6889,Z2655,Z2655⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4214 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z6316,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7207,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4627 u45 45),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5555 u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6580,Z2030,Z2030⟩,⟨Z3382,(R Z7502 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z436,(R (R (R Z4868 u45 45) u76 76) u107 107),Z436,Z436⟩,⟨(R u91 Z1387 91),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6802,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3613,(R Z7749 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z5046 u14 14),Z705,Z705⟩,⟨Z1638,Z6032,Z1638,Z1638⟩,⟨Z2676,Z6920,Z2676,Z2676⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R Z5250 u45 45),Z974,Z974⟩,⟨Z1840,Z6384,Z1840,Z1840⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7295,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4702,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5598 u38 38) u42 42) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u110 110),Z6680,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3434,(R Z7544 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z515,(R (R Z4908 u14 14) u84 84),Z515,Z515⟩,⟨Z1475,(R (R Z5755 u42 42) u107 107),Z1475,Z1475⟩,⟨(R u57 Z2509 57),Z6835,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7789 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R Z5110 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1677 1),Z6100,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2816 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z162,Z4447,Z162,Z162⟩,⟨Z1051,(R Z5287 u45 45),Z1051,Z1051⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7409 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4754 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1208 u56 56),Z5642,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2213,Z6743,Z2213,Z2213⟩,⟨Z3506,(R (R Z7595 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4971 u14 14) u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1553,(R Z5810 u107 107),Z1553,Z1553⟩,⟨Z2605,Z6865,Z2605,Z2605⟩,⟨Z3764,Z7831,Z3764,Z3764⟩⟩,⟨⟨(R Z808 u112 112),(R Z5132 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1741,Z6180,Z1741,Z1741⟩,⟨(R Z2877 u117 117),Z7079,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4098 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R (R (R Z5138 u38 38) u42 42) u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6200,Z1758,Z1758⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7100,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z180,Z4467,Z180,Z180⟩,⟨(R Z1074 u117 117),Z5305,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1919 u102 102),Z6468,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3258 u128 128),(R Z7421 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4763 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),(R (R Z5657 u38 38) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2249 48),Z6750,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3521,Z7627,Z3521,Z3521⟩⟩,⟨⟨(R Z625 u45 45),(R Z4985 u14 14),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1574 u27 27),(R (R Z5828 u45 45) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2612 u116 116),Z6875,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3787,(R Z7846 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4170 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z873 26),(R (R Z5164 u84 84) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1797,Z6268,Z1797,Z1797⟩,⟨(R u121 Z2955 121),Z7191,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4554 u42 42) u107 107),Z247,Z247⟩,⟨Z1113,(R (R (R Z5534 u38 38) u45 45) u102 102),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z6536 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3337,(R Z7481 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),(R Z5698 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2345 u110 110),Z6788,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3566,(R Z7716 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z680,(R (R (R Z5010 u14 14) u38 38) u102 102),Z680,Z680⟩,⟨(R u91 Z1597 91),(R Z5992 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2660 u116 116),Z6894,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,Z5233,Z924,Z924⟩,⟨Z1827,Z6336,Z1827,Z1827⟩,⟨(R u57 Z3021 57),Z7245,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4635 u45 45) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5564 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨Z473,(R (R Z4877 u45 45) u76 76),Z473,Z473⟩,⟨(R u91 Z1392 91),(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2453 u107 107),(R Z6808 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3619,(R Z7756 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5064 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z6052,Z1649,Z1649⟩,⟨(R Z2687 u56 56),(R Z6957 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R (R Z5258 u38 38) u42 42) u102 102),Z983,Z983⟩,⟨Z1851,Z6404,Z1851,Z1851⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7334,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4730,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5606 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2194,(R Z6704 u116 116),Z2194,Z2194⟩,⟨Z3446,(R Z7564 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z547,(R (R Z4919 u14 14) u84 84),Z547,Z547⟩,⟨Z1496,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1496,Z1496⟩,⟨(R u121 Z2542 121),(R Z6843 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7801 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z754,(R (R (R Z5116 u38 38) u84 84) u102 102),Z754,Z754⟩,⟨(R u65 Z1695 65),Z6120,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2840,Z7040,Z2840,Z2840⟩,(R (R Z4035 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4136 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u102 102),Z6220,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7133 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4506,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1079,Z5516,Z1079,Z1079⟩,⟨(R Z1923 u117 117),Z6484,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3263,(R Z7442 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u71 Z362 71),(R Z4778 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5666 u42 42),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2261 48),Z6757,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3528,(R Z7633 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z631,(R (R (R Z4991 u14 14) u38 38) u102 102),Z631,Z631⟩,⟨Z1581,(R Z5837 u45 45),Z1581,Z1581⟩,⟨Z2623,(R Z6881 u116 116),Z2623,Z2623⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4187 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),(R (R Z5170 u45 45) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1815 u107 107),(R Z6288 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2959 121),Z7197,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z284,(R Z4586 u42 42),Z284,Z284⟩,⟨Z1123,(R (R Z5540 u38 38) u102 102),Z1123,Z1123⟩,⟨(R u71 Z2016 71),(R Z6554 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3355,Z7490,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R Z4848 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R (R Z5711 u38 38) u42 42) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2406 48),Z6793,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3591,(R Z7732 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z689,(R (R Z5030 u14 14) u45 45),Z689,Z689⟩,⟨Z1614,Z6012,Z1614,Z1614⟩,⟨(R Z2664 u116 116),Z6898,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4371,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u27 27),Z5241,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨(R u121 Z3046 121),Z7273,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4646 u45 45),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),Z5580,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6644,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,(R Z7525 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4890 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,(R (R (R Z5739 u38 38) u102 102) u117 117),Z1447,Z1447⟩,⟨(R u48 Z2461 48),Z6815,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3644,(R Z7763 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5069 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),Z6068,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2735,Z6978,Z2735,Z2735⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R Z5267 u38 38) u102 102),Z1023,Z1023⟩,⟨Z1859,Z6420,Z1859,Z1859⟩,⟨(R u126 Z3199 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4741 u14 14) u42 42) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1194,(R Z5619 u107 107),Z1194,Z1194⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨Z3472,Z7581,Z3472,Z3472⟩⟩,⟨⟨Z553,(R Z4925 u14 14),Z553,Z553⟩,⟨(R u126 Z1530 126),(R Z5778 u42 42),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z6851,Z2560,Z2560⟩,⟨Z3719,Z7823,Z3719,Z3719⟩⟩,⟨⟨(R u48 Z778 48),(R Z5121 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2851,Z7050,Z2851,Z2851⟩,(R (R Z4050 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5149 u42 42) u45 45) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z6236,Z1779,Z1779⟩,⟨(R u57 Z2947 57),Z7153,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5521 u38 38) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6500,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3320,Z7463,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4815 u38 38) u76 76) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5678 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6762 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3545,(R Z7648 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z641,(R (R Z4998 u14 14) u117 117),Z641,Z641⟩,⟨(R u91 Z1586 91),Z5960,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2635,Z6886,Z2635,Z2635⟩,Z3818⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5182 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z6304,Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z7201,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4614 u107 107),Z294,Z294⟩,⟨Z1127,(R Z5545 u42 42),Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R Z6568 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z5716 u38 38) u42 42) u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2427 u45 45),Z6798,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3609,(R Z7744 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5035 u14 14) u45 45),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6024 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2670,Z6903,Z2670,Z2670⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4386 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z5246,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1836,Z6368,Z1836,Z1836⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7287,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4679 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5592,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,Z6664,Z2166,Z2166⟩,⟨Z3428,(R (R Z7529 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z497,(R (R Z4900 u76 76) u117 117),Z497,Z497⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u48 Z2472 48),(R Z6827 u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3651,Z7777,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5106 u84 84) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z6084,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2745 u61 61),Z6988,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4434 u107 107),Z158,Z158⟩,⟨Z1044,(R Z5280 u107 107),Z1044,Z1044⟩,⟨(R Z1868 u116 116),Z6436,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3211,(R Z7401 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z334,(R (R (R Z4747 u14 14) u76 76) u117 117),Z334,Z334⟩,⟨(R Z1205 u56 56),(R (R Z5628 u45 45) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2209,Z6735,Z2209,Z2209⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z564,(R Z4931 u14 14),Z564,Z564⟩,⟨(R u126 Z1542 126),(R (R Z5795 u45 45) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6859,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3760,Z7827,Z3760,Z3760⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1735 u38 38),Z6168,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2859 120),Z7075,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4084 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4159 u45 45) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,Z6252,Z1789,Z1789⟩,⟨(R u121 Z2951 121),Z7167,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4545 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5527,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z7470,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5686 u45 45),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6782,Z2334,Z2334⟩,⟨Z3550,(R Z7683 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z649,(R (R (R (R Z5003 u14 14) u38 38) u102 102) u107 107),Z649,Z649⟩,⟨(R u91 Z1591 91),Z5976,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2656,Z6890,Z2656,Z2656⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u45 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z5222,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,Z6320,Z1823,Z1823⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7213 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4630 u45 45),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5558 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6584,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3384,Z7505,Z3384,Z3384⟩⟩,⟨⟨Z440,(R (R Z4870 u76 76) u107 107),Z440,Z440⟩,⟨(R u91 Z1388 91),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6803,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3614,(R Z7750 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R Z5059 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z6036,Z1640,Z1640⟩,⟨Z2680,Z6939,Z2680,Z2680⟩,Z3882⟩⟩,⟨⟨⟨Z87,Z4397,Z87,Z87⟩,⟨Z976,Z5252,Z976,Z976⟩,⟨Z1845,Z6386,Z1845,Z1845⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7300,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4706,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u110 110),(R Z6684 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3437,(R Z7550 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4909 u14 14) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1484,(R (R Z5756 u42 42) u107 107),Z1484,Z1484⟩,⟨(R u57 Z2512 57),Z6836,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,(R Z7792 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5111 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),Z6104,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2825,(R Z7020 u116 116),Z2825,Z2825⟩,(R (R Z4018 u45 45) u76 76)⟩⟩,⟨⟨⟨Z163,Z4450,Z163,Z163⟩,⟨Z1054,(R (R Z5288 u45 45) u117 117),Z1054,Z1054⟩,⟨(R (R Z1893 u38 38) u45 45),Z6452,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7412,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4756 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),(R Z5648 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2214,Z6744,Z2214,Z2214⟩,⟨Z3508,Z7613,Z3508,Z3508⟩⟩,⟨⟨Z599,(R Z4973 u14 14),Z599,Z599⟩,⟨Z1557,(R (R Z5813 u107 107) u117 117),Z1557,Z1557⟩,⟨(R Z2607 u116 116),Z6866,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3776,(R Z7832 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5133 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1746,Z6184,Z1746,Z1746⟩,⟨(R u120 Z2907 120),(R Z7080 u116 116),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z4107 u14 14) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43134 ok43134)
