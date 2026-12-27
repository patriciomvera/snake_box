import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s12366 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 120410282221763) (lf 3457383) (lf 14227767360)) (node (lf 14026940553) (lf 66526963769429) (lf 119856096346202) (lf 15301640288)) (node (lf 11476983971) (lf 128108608643239) (lf 109961632350236) (lf 11476983971)) (node (lf 11879678096) (lf 1693419988264583256) (lf 112161729380396) (lf 11879678096))) (node (node (lf 11074084997) (lf 13893198023) (lf 3539321) (lf 109959216627784)) (node (lf 117108525670547) (lf 120410684874907) (lf 11543085080) (lf 999881589775908886)) (node (lf 94569074278532) (lf 66527500738601) (lf 85769021292572) (lf 94569074278532)) (node (lf 11946737814) (lf 3211535) (lf 13422362676) (lf 11946737814))) (node (node (lf 221195) (lf 6107619411) (lf 196615) (lf 13691076684)) (node (lf 120407060603027) (lf 53332690001999) (lf 14227767320) (lf 999907978054975558)) (node (lf 102815948431523) (lf 7315497005) (lf 954875276826345512) (lf 102815948431523)) (node (lf 1564831) (lf 3391797) (lf 14630469684) (lf 1564831))) (node (node (lf 1187979) (lf 14295908500) (lf 12482723851) (lf 119853881704534)) (node (lf 10537304204) (lf 15504007363) (lf 954848888546983964) (lf 10537304204)) (node (lf 11879702699) (lf 811059) (lf 14630469672) (lf 11879702699)) (node (lf 1035941177349128326) (lf 3424597) (lf 116560715481146) (lf 1035941177349128326)))) (node (node (node (lf 1335429) (lf 59928820162635) (lf 3285391) (lf 786496)) (node (lf 10403094675) (lf 53332287234073) (lf 786443) (lf 126459138850916)) (node (lf 15235113123) (lf 127008828350631) (lf 8412634117704157593628) (lf 15235113123)) (node (lf 1532083) (lf 1007675) (lf 119858310889516) (lf 1532083))) (node (node (lf 188423) (lf 53331750412365) (lf 3391869) (lf 13422755912)) (node (lf 1237015) (lf 6510321755) (lf 12482723864) (lf 122054918258720)) (node (lf 1368103) (lf 15638249700) (lf 10469851164) (lf 1368103)) (node (lf 11585104749883086422042) (lf 3162391) (lf 112157300195380) (lf 11585104749883086422042))) (node (node (lf 1269899) (lf 14295916691) (lf 9060679704) (lf 14227783764)) (node (lf 8043492070650799079562) (lf 122610177917086) (lf 8053768216) (lf 9932374036)) (node (lf 1417261) (lf 16040911055) (lf 13690830888) (lf 1417261)) (node (lf 13624729795) (lf 3522869) (lf 125352379449396) (lf 13624729795))) (node (node (lf 1433739) (lf 103367511432038939215151126) (lf 524299) (lf 786518)) (node (lf 10671579287) (lf 59930430971941) (lf 10469310492) (lf 10671579287)) (node (lf 11745452199) (lf 1859763) (lf 15435874344) (lf 11745452199)) (node (lf 48933703852103) (lf 3359067) (lf 981886980462428218) (lf 48933703852103)))) (node (node (node (lf 1204363) (lf 13758972044) (lf 3391859) (lf 954873077937373256)) (node (lf 14161240211) (lf 1777876) (lf 868363) (lf 15436021862)) (node (lf 29140078370853) (lf 1071984270166769830) (lf 954848890023739420) (lf 29140078370853)) (node (lf 12550824083) (lf 1711434936395595868) (lf 11543593004) (lf 12550824083))) (node (node (lf 1368199) (lf 114912858317001) (lf 3506557) (lf 13690912844)) (node (lf 18143619768341) (lf 6510321749) (lf 109956934729752) (lf 13288669254)) (node (lf 1035923583015338118) (lf 109412288176133265261609002) (lf 426024) (lf 1035923583015338118)) (node (lf 102816283967642) (lf 3490077) (lf 14227767348) (lf 102816283967642))) (node (node (lf 95118293082253) (lf 1744981) (lf 9060220980) (lf 1026937269984690260)) (node (lf 10478164982626875817996) (lf 12986944727638820388896) (lf 7114326040) (lf 11006148640)) (node (lf 96768634470564) (lf 1007735) (lf 116555346772008) (lf 96768634470564)) (node (lf 15235375299) (lf 3350935) (lf 109963645616186) (lf 15235375299))) (node (node (lf 1433759) (lf 48934106603593) (lf 13422911560) (lf 868438)) (node (lf 53328528777241) (lf 15571132642) (lf 85768349843484) (lf 53328528777241)) (node (lf 16040452263) (lf 958565) (lf 94565113954348) (lf 16040452263)) (node (lf 128106595147913) (lf 3490139) (lf 1026922976736215098) (lf 128106595147913)))) (node (node (node (lf 1597603) (lf 7449862223) (lf 3424633) (lf 13422477384)) (node (lf 46731190542357) (lf 104576584825608357357895706) (lf 10469212184) (lf 999880490264281108)) (node (lf 55528894341157) (lf 57731273498665) (lf 10469687324) (lf 55528894341157)) (node (lf 1387172460461588500) (lf 3195139) (lf 102261024309300) (lf 1387172460461588500))) (node (node (lf 109960357789828) (lf 114912656949392) (lf 102263641554968) (lf 112157300359244)) (node (lf 50031738724379) (lf 6241820701) (lf 13690830872) (lf 114358336749636)) (node (lf 1400875) (lf 7315742797) (lf 102261695397928) (lf 1400875)) (node (lf 1432179320012783646) (lf 3391789) (lf 704564) (lf 1432179320012783646))) (node (node (lf 112711552835717) (lf 102762974726246480931749908) (lf 9060679732) (lf 125358553464916)) (node (lf 86321998758028) (lf 7181492323) (lf 868376) (lf 127554758180906)) (node (lf 96768634421388) (lf 1007715) (lf 7114244136) (lf 96768634421388)) (node (lf 55531042054213) (lf 3547567) (lf 112162668904506) (lf 55531042054213))) (node (node (lf 5436219409) (lf 53332287348761) (lf 14227767303) (lf 125358956118106)) (node (lf 11208532131) (lf 15571132580) (lf 837755299040804892) (lf 11208532131)) (node (lf 35737416572945) (lf 8121147479) (lf 102266124582956) (lf 35737416572945)) (node (lf 1044949476249747592) (lf 3514795) (lf 13422362688) (lf 1044949476249747592))))) (node (node (node (node (lf 1106053) (lf 927853687049044106) (lf 3391851) (lf 6443155520)) (node (lf 14027202705) (lf 66526426865737) (lf 14630469643) (lf 15435874400)) (node (lf 12013854883) (lf 131407277777063) (lf 7822338307344378200092) (lf 12013854883)) (node (lf 1466419) (lf 1693419988130267224) (lf 954857685445673004) (lf 1466419))) (node (node (lf 10000375941) (lf 14966972619) (lf 3187075) (lf 125357748158536)) (node (lf 117108525670533) (lf 122060489244874) (lf 5771788312) (lf 1114144)) (node (lf 125355869642914) (lf 57731139051561) (lf 10469769244) (lf 125355869642914)) (node (lf 12752044182) (lf 3260687) (lf 954875276826345524) (lf 12752044182))) (node (node (lf 352267) (lf 5839151123) (lf 1105944) (lf 13691191372)) (node (lf 120409073885339) (lf 53332690001951) (lf 116556286296088) (lf 972891877848842320)) (node (lf 783720904639398026) (lf 1957999) (lf 112155958018088) (lf 783720904639398026)) (node (lf 175926223028256) (lf 3424565) (lf 786484) (lf 175926223028256))) (node (node (lf 1302673) (lf 14497259668) (lf 12483387450) (lf 14630469718)) (node (lf 2214846487) (lf 15504007331) (lf 85767678656540) (lf 2214846487)) (node (lf 11879702695) (lf 679987) (lf 786472) (lf 11879702695)) (node (lf 1646665) (lf 3490133) (lf 102261024538682) (lf 1646665)))) (node (node (node (lf 1597573) (lf 114912724082829) (lf 3309935) (lf 15301640256)) (node (lf 10403111059) (lf 66526963769369) (lf 1138784) (lf 15301689444)) (node (lf 8338730055520019054755) (lf 1071984270166999238) (lf 918820093004709916) (lf 8338730055520019054755)) (node (lf 1466531) (lf 1007725) (lf 11543511084) (lf 1466531))) (node (node (lf 581639) (lf 53331750395921) (lf 3416479) (lf 954875277631717452)) (node (lf 10256524826167014998022) (lf 6241869909) (lf 7114063896) (lf 11409621034)) (node (lf 11745419427) (lf 15638249672) (lf 10469965852) (lf 11745419427)) (node (lf 102816351084699) (lf 3277079) (lf 13690830900) (lf 102816351084699))) (node (node (lf 1400971) (lf 14698569923) (lf 10469212171) (lf 116556286312532)) (node (lf 8043618172539877081226) (lf 12986944728738600517712) (lf 119853881704472) (lf 972859988789952534)) (node (lf 59926672416805) (lf 16040911023) (lf 116554004594728) (lf 59926672416805)) (node (lf 14161600707) (lf 3391803) (lf 15435874356) (lf 14161600707))) (node (node (lf 1302663) (lf 103367511405016791359471638) (lf 9060679744) (lf 8053850198)) (node (lf 14966579355) (lf 59930162274341) (lf 918820090991247388) (lf 14966579355)) (node (lf 12819226795) (lf 1728691) (lf 868392) (lf 12819226795)) (node (lf 48933703852101) (lf 3391835) (lf 119859250413626) (lf 48933703852101)))) (node (node (node (lf 1335435) (lf 13960323212) (lf 3252619) (lf 954873078608461896)) (node (lf 1220629) (lf 1777864) (lf 983051) (lf 983146)) (node (lf 55528357437477) (lf 1071983720075411622) (lf 116558702215196) (lf 55528357437477)) (node (lf 1387172460461703204) (lf 1958111) (lf 11543707692) (lf 1387172460461703204))) (node (node (lf 1630343) (lf 114912724066449) (lf 3539325) (lf 981896876067078220)) (node (lf 10330573015638421454868) (lf 6510321741) (lf 109957605818392) (lf 14496628824)) (node (lf 26940786663461) (lf 109412288176133265261412394) (lf 8053489704) (lf 26940786663461)) (node (lf 855786745484361882) (lf 3522845) (lf 116556286296116) (lf 855786745484361882))) (node (node (lf 112710479126669) (lf 48933972254741) (lf 425991) (lf 1035944469373648980)) (node (lf 10478164980977407000588) (lf 1859683) (lf 786456) (lf 15570108448)) (node (lf 792728653582860428) (lf 974947) (lf 14227767336) (lf 792728653582860428)) (node (lf 55530236715075) (lf 3408193) (lf 8043699252721969889338) (lf 55530236715075))) (node (node (lf 1695903) (lf 66526426882133) (lf 981896878281670732) (lf 983126)) (node (lf 53330676293661) (lf 127558718603428) (lf 10469408796) (lf 53330676293661)) (node (lf 8781505959783715651750) (lf 958549) (lf 11543150636) (lf 8781505959783715651750)) (node (lf 128107668971721) (lf 3318163) (lf 125356808634426) (lf 128107668971721)))) (node (node (node (lf 7158066364012550996100) (lf 14027448523) (lf 3449251) (lf 109959216545864)) (node (lf 46732801155093) (lf 104576584816600607743361050) (lf 327704) (lf 82472499150870)) (node (lf 55528894275589) (lf 66527500755017) (lf 981870487116922908) (lf 55528894275589)) (node (lf 12819259543) (lf 3227907) (lf 102261695397940) (lf 12819259543))) (node (node (lf 109960827576454) (lf 1728595) (lf 9060220952) (lf 13690994764)) (node (lf 102815008792731) (lf 6241755165) (lf 116554004594712) (lf 118756383326276)) (node (lf 58827831877675) (lf 7315742765) (lf 12482723880) (lf 58827831877675)) (node (lf 12819325087) (lf 3457325) (lf 8053768244) (lf 12819325087))) (node (node (lf 112711552966797) (lf 119311307530389) (lf 102263641604154) (lf 126458065109076)) (node (lf 10537353364) (lf 15504023779) (lf 983064) (lf 118760812511306)) (node (lf 4228259887) (lf 1007699) (lf 704552) (lf 4228259887)) (node (lf 55531042086981) (lf 3178833) (lf 954865381355978810) (lf 55531042086981))) (node (node (lf 9731940489) (lf 66526426882121) (lf 14227767307) (lf 126458467762266)) (node (lf 11476967587) (lf 1892455) (lf 102265050841116) (lf 11476967587)) (node (lf 11215841098488869093392) (lf 7986798679) (lf 109962706092076) (lf 11215841098488869093392)) (node (lf 1663051) (lf 3391845) (lf 13690830912) (lf 1663051))))) (node (node (node (node (lf 1138821) (lf 981897982089117834) (lf 3441003) (lf 14630469696)) (node (lf 1543675923) (lf 66526426865689) (lf 14630871130) (lf 868448)) (node (lf 15235080355) (lf 128108608413863) (lf 8043699236229295472668) (lf 15235080355)) (node (lf 3959857203) (lf 1007723) (lf 116559775957036) (lf 3959857203))) (node (node (lf 11074117765) (lf 16040714443) (lf 3219847) (lf 126457259802696)) (node (lf 85771907383428) (lf 122060489244826) (lf 426008) (lf 108860778528800)) (node (lf 125355399856260) (lf 66527500509225) (lf 125354795368476) (lf 125355399856260)) (node (lf 104465551376534) (lf 3293455) (lf 981896874993221684) (lf 104465551376534))) (node (node (lf 614411) (lf 14698586323) (lf 196619) (lf 116554675699796)) (node (lf 120409073901723) (lf 14967070927) (lf 6443155480) (lf 999917873659625560)) (node (lf 837764100167843978) (lf 61030076833871) (lf 981896874993221672) (lf 837764100167843978)) (node (lf 175926222913568) (lf 3473717) (lf 8053850164) (lf 175926222913568))) (node (node (lf 1433745) (lf 48934106488855) (lf 102263642062906) (lf 126450683084886)) (node (lf 6375596055) (lf 1035953273856082082) (lf 85768349745180) (lf 6375596055)) (node (lf 12819243183) (lf 111830139851395718072385586) (lf 15301640232) (lf 12819243183)) (node (lf 44535120453701) (lf 3539285) (lf 12482953274) (lf 44535120453701)))) (node (node (node (lf 1204359) (lf 13960323274) (lf 3482023) (lf 983104)) (node (lf 14161207443) (lf 66526426767385) (lf 15301640203) (lf 15301804132)) (node (lf 1351717) (lf 1071984270166999206) (lf 112160655638556) (lf 1351717)) (node (lf 1466515) (lf 1007709) (lf 125355869110316) (lf 1466515))) (node (node (lf 1122439) (lf 53331750363153) (lf 3441021) (lf 954875278302806092)) (node (lf 10671546515) (lf 6241869901) (lf 524312) (lf 11812274224)) (node (lf 15503515811) (lf 15638233288) (lf 11543085096) (lf 15503515811)) (node (lf 104466155454634) (lf 3490073) (lf 116554004594740) (lf 104466155454634))) (node (node (lf 1663115) (lf 14698569875) (lf 10470121500) (lf 981901274113589332)) (node (lf 1286173) (lf 12986944728738600517664) (lf 14630469656) (lf 93468823470106)) (node (lf 11068532859376786292772) (lf 958563) (lf 981901273039798312) (lf 11068532859376786292772)) (node (lf 15235342531) (lf 3277119) (lf 868404) (lf 15235342531))) (node (node (lf 1433735) (lf 1777753) (lf 13422362631) (lf 15301640278)) (node (lf 12819095703) (lf 107598678076773038304280644) (lf 954848888547082268) (lf 12819095703)) (node (lf 16040452267) (lf 15168323762) (lf 983080) (lf 16040452267)) (node (lf 119311039013063) (lf 3440987) (lf 102261695709242) (lf 119311039013063)))) (node (node (node (lf 1335443) (lf 6376005711) (lf 3375481) (lf 116561655005256)) (node (lf 29139004465171) (lf 104576584825608357357961290) (lf 1138808) (lf 9933226004)) (node (lf 29139809902597) (lf 1908841) (lf 1035913683047989276) (lf 29139809902597)) (node (lf 1387172460461703188) (lf 15973728446) (lf 954865381221548084) (lf 1387172460461703188))) (node (node (lf 79174032212100) (lf 114912791199944) (lf 3383707) (lf 119860458373196)) (node (lf 1261056276323049492) (lf 6510321693) (lf 13422362648) (lf 15570370664)) (node (lf 57727649128485) (lf 109412288167125515646877738) (lf 102260353220648) (lf 57727649128485)) (node (lf 1564735) (lf 3457321) (lf 119852807929908) (lf 1564735))) (node (node (lf 112711552868493) (lf 102762974726248130400632900) (lf 425995) (lf 14227865684)) (node (lf 10478164982626875768844) (lf 7181475939) (lf 15301640216) (lf 972886377069330464)) (node (lf 96768634470540) (lf 974931) (lf 119852807929896) (lf 96768634470540)) (node (lf 46734412161093) (lf 3440961) (lf 918836585008037946) (lf 46734412161093))) (node (node (lf 1695919) (lf 48934106603545) (lf 112159514951756) (lf 119853881753690)) (node (lf 53330676293657) (lf 127558718603428) (lf 7527109337371195686940) (lf 53330676293657)) (node (lf 1450033) (lf 958517) (lf 94566053478444) (lf 1450033)) (node (lf 119311039013001) (lf 3440993) (lf 12483117114) (lf 119311039013001)))) (node (node (node (lf 2483200005) (lf 14027448519) (lf 3473785) (lf 119860189937736)) (node (lf 46732801187861) (lf 122610245066955) (lf 954857684640038936) (lf 10067443734)) (node (lf 125905692565667) (lf 66527500754985) (lf 119857237147676) (lf 125905692565667)) (node (lf 12752142502) (lf 3514795) (lf 12482723892) (lf 12752142502))) (node (node (lf 1138699) (lf 5839167571) (lf 116557292929048) (lf 125358016593996)) (node (lf 120407194837147) (lf 1826911) (lf 1026937269984591896) (lf 936857583271673926)) (node (lf 90067113590792198824411146) (lf 7315693645) (lf 524328) (lf 90067113590792198824411146)) (node (lf 1564859) (lf 3178801) (lf 119853210615860) (lf 1564859))) (node (node (lf 6346382602072256233604) (lf 14497259730) (lf 102260353220615) (lf 14227947604)) (node (lf 10537353356) (lf 15369789635) (lf 837755296490520604) (lf 10537353356)) (node (lf 7449468971) (lf 1007667) (lf 119853210615848) (lf 7449468971)) (node (lf 927851487757353094) (lf 3342673) (lf 954865382027067450) (lf 927851487757353094))) (node (node (lf 11879456909) (lf 66526426882073) (lf 14228217940) (lf 14630600794)) (node (lf 12013838499) (lf 108203214782563847118798886) (lf 85769021030428) (lf 12013838499)) (node (lf 11879694508) (lf 13872496543863466164312) (lf 8043699245025388494892) (lf 11879694508)) (node (lf 58829979623499) (lf 3424613) (lf 116554004594752) (lf 58829979623499))))) (node (node (node (node (lf 1204357) (lf 1679437) (lf 3457387) (lf 7114326080)) (node (lf 10134659219) (lf 66526963769417) (lf 1106016) (lf 983136)) (node (lf 12013887651) (lf 131407143526567) (lf 918820092333621276) (lf 12013887651)) (node (lf 3557187603) (lf 1007707) (lf 981879283209945132) (lf 3557187603))) (node (node (lf 11074183301) (lf 1712209) (lf 3375485) (lf 13422641224)) (node (lf 116558232961156) (lf 120410617757850) (lf 102261695397912) (lf 118756383326240)) (node (lf 125355869642884) (lf 128108608659657) (lf 126454307012636) (lf 125355869642884)) (node (lf 1531963) (lf 3178773) (lf 112156629106740) (lf 1531963))) (node (node (lf 1155211) (lf 14295916739) (lf 1138712) (lf 1035944469373567060)) (node (lf 6862900449933387776138) (lf 14967070879) (lf 704536) (lf 93467883945996)) (node (lf 837765199679471754) (lf 1648378493358686254) (lf 112156629106728) (lf 837765199679471754)) (node (lf 5570617411) (lf 3506485) (lf 15301640244) (lf 5570617411))) (node (node (lf 1695889) (lf 52232641372183) (lf 119855827861568) (lf 7114326102)) (node (lf 6375858207) (lf 1876069) (lf 85769020833820) (lf 6375858207)) (node (lf 16040468655) (lf 1859795) (lf 125352379449384) (lf 16040468655)) (node (lf 48933166964805) (lf 3359063) (lf 981886979791339578) (lf 48933166964805)))) (node (node (node (lf 1335431) (lf 114362968260748) (lf 3359091) (lf 112163608428616)) (node (lf 12013756563) (lf 14564360392) (lf 15435874315) (lf 15435907174)) (node (lf 29139809902627) (lf 1044962122311188646) (lf 954848889352650780) (lf 29139809902627)) (node (lf 12550824099) (lf 893021) (lf 1026915281094344748) (lf 12550824099))) (node (node (lf 1237127) (lf 12396576851988690042896) (lf 3473789) (lf 116561923440716)) (node (lf 86871553228934) (lf 6241869853) (lf 954873077803057176) (lf 1114180)) (node (lf 15503581351) (lf 109412288176133265261609034) (lf 94566053412904) (lf 15503581351)) (node (lf 104466155454618) (lf 3391773) (lf 116554675683380) (lf 104466155454618))) (node (node (lf 1155085) (lf 981901281160872082) (lf 11543085067) (lf 119860995244116)) (node (lf 10478164982626875818004) (lf 12986944728738332016672) (lf 125351037239320) (lf 118757591285786)) (node (lf 11068532857727317475340) (lf 958547) (lf 116554675683368) (lf 11068532857727317475340)) (node (lf 14161633475) (lf 3309887) (lf 983092) (lf 14161633475))) (node (node (lf 1695879) (lf 53332287348821) (lf 13422362635) (lf 15435874390)) (node (lf 35736342732825) (lf 107598678076773038304280612) (lf 85767678754844) (lf 35736342732825)) (node (lf 12819226791) (lf 991349) (lf 918828887084269612) (lf 12819226791)) (node (lf 128107132035271) (lf 3473755) (lf 12483035194) (lf 128107132035271)))) (node (node (node (lf 1597587) (lf 6375989323) (lf 3408249) (lf 109957605933128)) (node (lf 29139004497941) (lf 104576584825608357357961242) (lf 85769020735512) (lf 972858892500008980)) (node (lf 55528894308389) (lf 66527500755045) (lf 85769021210652) (lf 55528894308389)) (node (lf 11363716796102272647188) (lf 3187075) (lf 102260353220660) (lf 11363716796102272647188))) (node (node (lf 900799099506311300) (lf 114912791167120) (lf 9060122648) (lf 1026932871938179148)) (node (lf 1269787) (lf 6241820749) (lf 109959216431128) (lf 108860778528836)) (node (lf 1333122667058085924) (lf 7315742821) (lf 102261024309288) (lf 1333122667058085924)) (node (lf 35738356244511) (lf 3244331) (lf 126450683002932) (lf 35738356244511))) (node (node (lf 112710479093893) (lf 102762974726248130400632852) (lf 1138740) (lf 116556286394452)) (node (lf 86322065875085) (lf 6778806339) (lf 15435874328) (lf 96768029491236)) (node (lf 95119165653132) (lf 974899) (lf 6443155496) (lf 95119165653132)) (node (lf 55530505183301) (lf 3522881) (lf 918836585679126586) (lf 55530505183301))) (node (node (lf 7600842271574581133446) (lf 66526963769431) (lf 13690830859) (lf 14630518874)) (node (lf 2885984291) (lf 15369781412) (lf 8043618171436002656284) (lf 2885984291)) (node (lf 35737416605737) (lf 8121147495) (lf 837764095804915756) (lf 35737416605737)) (node (lf 972891882211819656) (lf 3490145) (lf 12483231802) (lf 972891882211819656)))) (node (node (node (lf 9463472261) (lf 16040730831) (lf 3506553) (lf 13422559304)) (node (lf 83418980732527781374738436) (lf 122610245001371) (lf 94564442800152) (lf 972859992011636758)) (node (lf 125905692565637) (lf 66527500738633) (lf 1026906483659112476) (lf 125905692565637)) (node (lf 12752142486) (lf 3162383) (lf 524340) (lf 12752142486))) (node (node (lf 106507) (lf 6107603027) (lf 125353386082328) (lf 126457528238156)) (node (lf 102814874558611) (lf 53332690034775) (lf 116555346771992) (lf 972886380290703430)) (node (lf 102816082665643) (lf 7315693613) (lf 13422362664) (lf 102816082665643)) (node (lf 1564847) (lf 3326257) (lf 119853881704500) (lf 1564847))) (node (node (lf 81605370723245044590002182) (lf 118761551708308) (lf 102263910383674) (lf 14228062292)) (node (lf 86321998758028) (lf 15369789603) (lf 918820090991149084) (lf 86321998758028)) (node (lf 7449600047) (lf 811091) (lf 119853881704488) (lf 7449600047)) (node (lf 1035941177416278150) (lf 3391829) (lf 954865382698156090) (lf 1035941177416278150))) (node (node (lf 14026940557) (lf 53332287332425) (lf 1106006) (lf 14630715482)) (node (lf 15235063971) (lf 108203214755541699262988326) (lf 10469507100) (lf 15235063971)) (node (lf 11879694480) (lf 1693419988264583272) (lf 918828888426643500) (lf 11879694480)) (node (lf 120410416455883) (lf 3457381) (lf 116554675683392) (lf 120410416455883))))))
set_option maxRecDepth 524288 in
private def p12366 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x104a3bdc5c7066e17323aac28b0ea91c76158871c8ea30cdc3a84037811600da055c02901550d7e1af829a8ef3010402181a88eef0e743714775812606623b9c0c30ed91dc60c4819c8e77026c39d476f8ede1a2c19e86408edf0ce419b863c86170b6c185476d848a0a923b5c0eb018d1be615786f88e4b0b8c00d41438202050a380c0910542032a361c27504f209f432b46bf8e4a0b42353c12105ed02c605886a681cb039438046bd85e21aee1b382608d6310741c141e783ce1ac235bc37907011abe1bf83db0329079e0f386ae83d71afc35e81eb0d6d1ae636181e50d7507a60f481e70d711da606187568e831d04383476786ae06523b2c2d5066e0bba196c32d06561d8e16d82f68ec30f040cc475f80b6084a3aec4170e8b0f040c946c58e8a0e0a360c23d04a90f161e2819284cb00cc017802d0d8a1a8413286c08d3b02c434e4699805e00b435086a901621a623adc3c103291d66018802f037a06240d2471d81361c723abc189035d00de07480ae803f007c01b407b83a20db201bc07b006d1d5607a843188620e0a200c05504250fbe20083ee873f00bc1cf4753882e0fec176474d867a1d323a8c1d90e9f0b54176473786aa0d5c39b474d83ae0c7c176474985b61d220aac05b02a903fe1ba80fe8e970e6c37981928e930c9c17847478e4a0b323a2c41707821c1a3a1c1950e830f242108380878b0f741e240ff81fe104239fc4170e7b0f04208429583fa0a52199c13b06651cce02680490e651cee11e827504ad1ce6159839a8e6f095c1f2c19507920f9239ac04700920372399c245054d1cc620783dd05d901a6200833080c30554034806102fd1cbe1c483d88e5b06141e1472b82d204040984107820e04241b6472981f204c2393c027014d1c961fb842c811f023c065418180ea019c0988009006d05f60c0806502f91c8e37983d48e43016c070471f8b9e14c419085c68e3b08f41378256818f0224063471b848a097238cc2a905991c5e122825e88370cdc20d4715848a0982386c05b0186037a382c40f08020cd2376c36705e11b8615e82a4897f105c1c044338866065221ac2df05ba006a068c2b501a110ce1ab8380839b0aac0e644318e1a070a069c09d01a510be139841288570e441a8838088530f8c1be41a9830a06a220dc045008607d2209c3e307010346020803f01e60342206c29707da10641c041f585aa0cd20e6c23f0535001e0038120807707d401d41cb839a072c1b64083810605fa10ec2a90735066e0cd836c83bb08740ee440787220f5c0e143fd810e02ba071c0270dd902ae07180aa86670e141994335870a0cd2198c38506610cbe1c2832e85330e1c14c4295870e0a520cbc375032d06561ba819483330dd40cc425986e6096212bc37304ad064e1ba819286ff0dbc1bf429b870e0a6a0d4c38903510e0e1b7838284ab0dcc12a42ed86e20bb2177c37105dd0fe620d83fc87b310ac21443b988560ee21d7c42b075d0006209800087af0f641eb43c987b20f221d9c3d907650fde1fc83f687e30fe41f843b187f20ec2200c40d080d0ffe206840087bb10341ff4365886a0d921e8c3d107b90e462198390885b10c41c8442988520e42207c42f07210e6e216839086cb103c1b2400187360002208c3750e090a5e1c382968287012c0a14203809a080a098c0310261051e0258146828b012c0a2403b805a00ea02ec04700b902be01780ae806f00b401b440b80921b82064c0490191031e02480c683bf00cc0ef43bb878a10341dd43f3897e166a0f0c03303c10f3e1f983ce8157021405880aa80fb055c03e817e874700b4010803680bf0e8c02f4035803e00b401a439f80ee0044057439780be0e5c1cf44098dde0c4a1d2c04b02c201da102c04d04090d1e02f83a507e6102c1a343cd80be0e8c20483cd03710e86215841106c90e66000805f07420e62389c02f015e03b40ce44038096100a388c70d03891c0e0138702852f0aa412082bf052d1c3e038870e827b010c09e43cb88560f2a387c06302fd1c3620c83d4897f12fc04b809b0a2112fe25f809d092d1c2e1bf83e38722105c2158428876b10341da439d873a0f8a11cc23905990fae21583ea8833106c20c4709874a017a1efc42b07bd1c1e1ba818503291c160c281928e0703e40904701805202aa211c37503260f6c1bf43bd877a05ea1d4c4230751109608b8572880703ec0a343a1884a0e8201ac07b0069049e21584028247048c0048126877b017c1de8423073d00e601680388dff00c40b780f902611bf600580190241109e2138390819701240654103820604141b6439d873a107a37dc05304251be605c80ce87b7105c1e0c42b07810e5e1cb83db045d1bde07a81c28deb03cc0e143c3832a03fe1c880ff07850e061b7838087c3106c1f043ad873a0eb21f4c43507d10f9e21a83e68de7106c1e1414382d2050a1fac37d059608e620c841b07e908d611a806704711bc61b98271047a0952377c04d0442072410246ed814a005409241dd806607721d5c40907551bae1c883fd01ff106c21640fd81fa03fc1b646e9805a00d2373c36f06fe0bbc20b83fb88560fea372c387055a07f414d46e386de0de413e83808dc3024406446498c92195413986688c9309dc14086488dbf091c124801a8dbb0aa41c382bf04820a521bec36f06f9) (ReplayFast.packedGroup 6 0x2c422880f507410e9e2438279057e00bc016800d00061a5c05280a7074203d422d877308cd0e86019802f074102c62438279006600bc01680b104ca11ac07a83a18d96099c36a426586f21d02128c18507120dd413b83790d6e1d0420b809307820f7c38b8411087a0434158823d085e1b041d082eb05a60bdc21f424386f202ae13687410522027e0498714803b121c017802d0d32112421b827706f21adc3ac8417082a107c21d843907820f9c1fb874108220b34121801d04ca0a44128809f074e0ea435480ab0d411a66243802d0d321f8c23546998fca121c13c8379090e00b43ac869901261d043f1845a8fcb121c01684510fc703d435447a785621e9a134c2b307b1090e042824304d11f860da81a28e5b0a2c3964365871206141b247df87820e240c2823b06c91aee35d82f68fbb016c108432f866e0cba198c33706611cee156839a87cb1cec0c283e4876f0adc1db47cb830a1cb604b87428d4707fc15142cd81e60ad416645bd8d260ce4321404d808e013410844b3896616f216ec2dd05e11a76159872c829b091412480ca821304240a3413b8276053234ac6a30d3a1a5208ac1150821179e12382608baf1f2c2f382ad0ba90d061a0833b0bad1f2e15482b30ba51a7e15882d0818303043e5401581261e22003c015000d1a5e34b80b181621a7a0b5c16b028d1c4e38981a08fb705bc09847d9840208320c8c7d506d902fe05f81908faf0444208408d834202341b647d583161f521a7c36f069d1f560c6801a8fa7016c10747d186d606723e5c24d054912ee139866284eb197c26d82750ce50a0e141828d09751f2616a874c8f4304e43d041a3815e068a3d0c1fb06690cbe16a832e869b0c7c190853e847f08fc1a6477d864214f2396c36f0ef90f161c282ad0f910bbe1e282ee8e4b09f426942e185c21c9214bc6f1052d0f761ee82ee8a9b0ac42a646b1856216c20a1c1bd0285103613b840c87bb0f7435841438312050c3b847238a8e0ab42ae46f1816e036a345c68b06760cdc2c6433185aa0cc22c2c2b10b091bae1c286ea881f0e1c1c2867c80d3103c16a80688d871bdc39181948d4f089403d82048ceb08c4396465786e21e821f2c09b07c910361bc840c8c9b07ec1064633870e0e14319464b85b60bc2322c2b30562168a2b8c22304050ede0ea86f0827b0adc31d40f7856618ba000c0f700020edc09e456f850a1eaa217c379085d13162b784c50ae1184e1c383850ce910ae16d836c882710ac1e4819306ba0d5c20944c38cba0cec2c24271870e0e14326426f8016015c3cb418f831e06b2064c0c904de02fc26186c30c95032630980c904e1184e322865704f6184a138c62104e219aa30bc01900160b7435345bf86de0f622d4c387070a16fa2d2c29304b9128e145827709450f8e1b783e2898b0d042d444b385660aa42d240bf851609dc14384b081771efc05f80ba8323064413e828d0c2d0646259827b098902ee3df87cb017602ba0c7c18f0322006a3e7c0c30f7d0f0e1ba83c28f9b09dc14584c68857108421547978f2e08423e5c189037a050c0d247c9884e0fa437247c78126147a3a2c74506720cec2c047c58cfa0cec2c4478b8d260cec2c9423b84760d8c3c547c38222064a3e0c33b0b151e2e3c58260824303f409047bf831206f40d747bd831206f40d647bb87b20f4c0e247458c820d042c846e7856a0acc285468b8d160cfc2c8451f8a3e0d441ae874286c31b9c20b83610e890f161ab83c48f73024c13687898f120e0a0b4c2b502d11ede171836c8f6b046408b852e8b7b169c15685bc8287050c0d6431386ce0c4a382c0570425147e1b78704862704b4189442986de10a20cbc51f032d1c163d2839b06ae1c1228fc09304c1142628f82b3056a142231bc2bb09c9147e31b82bb0a3d13c63da85a7057613c23dac2b3056a13aa3d9c2450f3b009c13041b3831206ca3a7c79d06f91bae375874e8f63026c12b47af87920d5c0c947ad85560ac42de47ab81361e323a5c3750e951d4618f875080f7073c03d456f86760ce42b7462b8502143e04e878c8a071ea431585030566143a315c2b5057618aa3d4c2b705620ae428347a785021e3639b878c87b70f6c1be404f809e05623bfc1170aa109663bf82588f4b0dd420947a3866e0f623d0c38505aa0cdc37582ee8437086c12e879f848e0914102479d882e0fac36e479b84ee19823ccc1f305250e063c483808f2f081410d8212892f03cc24b42f9865a0be23bec3790ef91e560b081468f2301c40398790835302dc0d44793802e002c053478b81260652396c23300ed1c46388838083eb0cdc0fa43ef83a208121afc1bd07290d3e1c282d906ee0e843c5434d847a198a14dc38906ea1cb213fc27f069a0d3c19a83ef053509fe213827f07d20d7a084c10901f60bca3c8c14700320812333c28104e6199a074c28101930a0c30f408b81d2022c064478f821a0bda3c6c3810f03105c1e083df0f011d763ae83828f17105c1bf476787b20e6c20b86f30ece0dfa06ac0f301a91e263b0841680db003c036814683b307643784787823e0bda382c6f3032909fe1c2870482d303cc0674101820205a40a3426f84fe0a04137861a8f0b14a419b85248f070cdc32c478184ae1dfe1b1819487c70f8c1c1459b87120e142cd45bb850209bc2dd477d84ee)) (q (ReplayFast.packedGroup 6 0x4d609a8680842f04b418741358b8e159409a866d06f209dc10b83a70be6105c0c287410782024c3e1858d0be60e24390863d0ede1a7210bc7bf016e030c2068678834b0ac43d5414586960d2403b41358d0214942e385650c1603cc26a828b012e1b241ac80e3026a1b42083c3850be103ae02d80dc81d3041c0a2408b831203ac0d740398116069200ec2770471003600686230a0218a430f84b5051611cc30f82b50c5200e41a6400d81d202ec2fc814901d20c243118629096a0dc42d0861f051603d41148207037a1efc3de8769016e04e430e84730c4e0aa4007822f003a0a9420386bf0e8e085c0af800c84530dc4236846f061211d4307800f05660a9420386bf0e8e056c115822901ce0ef2191c0930e4109e60c481bd0645090e154824281d300e413c829301d2098c04985d10c521b142d0407d80fa05420b8c171034503e638e839d074d000e00180f88157000c055406580060192170c00305c106460018190886b000c21a448180061f5223fc0030ce901de00180768037000c00d447d80061b7a191c3230f7d08e615f823888eb0cf430740e98c520f1c01c86150c46187c15880e9061210a4239c3370c4d0d3618483e28617016c0ab42898046098213cc27905110c261c28626860f0e1c39d430384ee08e2125c05b02b100c61398031057209cc36041038e561dc201cc039069a188c1928564807318a4081856c8043008401c418182ee164a07cc6df04c102ae1b68065849a092c00d402180421ba4032872901f20604181830701550606185818106110c2e01086e900ca1ca407c830b02490c2601086e900ca1ca407c8309015511ae13982810aad119e29483390a191196305877d0c19117e159863684eb192413a443b8876143415a863a86170c9c185406380c601cc11b445b8e7e0df222cc3a1093202742524279817e188413c84b6851302fc264861b051219aa22bc05b0f2d11460868410889b0924052444984ba0d9c17b425186e209421edc3db0e0d0f4e1b7876686b3071438883d306ae1d6a18fc31f067a0d62221c65d067218ba21fc3390b5510ce2fa83390bb10f560e183d307aa0f0420c8432887b175415a84f486c30d8426d443b85660aec291443986d202c221bc5e109f602742ce442f89aa0cdc26c43b18762181c29080ef09a1104e26984ad01e612621fcc5250b8e1964287868c87eb02dc37043d186d6051a1e3c3790c3104ee19d813a84830ab412040d38572034a1b9c373085d0f161ba8412877f062c3db4347857218aa0f5c0e7068d07a60f581e90d710b8605180a105c10ec61d880f101ea13f21d8c49709550d661b7839b08520fe41a9874c847308e435b428581f605b2085c42906fa0d643a94099825a042a034c2b901321ddc0344283840208420b7c16f04fb09ec141416f82de09f4142861082df12bc13984b08163067c0d0816f01610ea61b7870a861b07c418643a784ee1ada1d2c39b06b20bb201cc0210071007619b801c85eb0b6c19382f481670e0c05983ad083d005e00b800b01490e861d08099013613ca1d0c513012e16c21b0c52b012e173a19fc635067a19e2191c037033d095611e81db056e095218cc07f00b907c61b4819c83bf09dc14085fc830307c4182818103bd07be124826083bb07bc0ee4147820e051a0e7c223039d0c5e324856c83630e140d842ef850a0a2c32841b1870e0e242f440d986720f12053c389070a117a034c23d04e6095a002c00508ad004604b851e800b00140238049012603641774005892a001400883c7076206cc23187350e661214223844d0df203c4245401180960124383819508c6060c0d84005888e011c00880050092029c23e80d9050a026c034844c85df111c04b844c85930b2423a82a908e50b2615682b309010a961b787ba8367012c02481bd03650a761c2833905760f62036c15702b201b41d24295871e003e190800e84ff0acc15d84f884cf0b7c08e82f68437016c3af87dd0436099c3cb879905b9099e02d80c301b902560c380950329004e19f801284a30cdc37541cf839e0a74102408d833a0684076808d015d063e153876b0545004e08c806a801f045c03540098032004c0078009031d090e1bc82bf07e90906120829482db05b40a3422f870a0aa413f41c986e60ae41ec417b839205ec2b642218ace14cc08c852e83a3044408985c8839307242b283170ad1072618e83210d1105ee34683190d21040e191868c8163040c098403b810200ea055c02105e20492037c22103920782035c06b06a60bba035c36106fd01a615c878c80670afc38c4031873a1ada017c367054a0a9c0e88570805b00b424f8281093900b614582850b0500761b88068801b01e40bd822f07a20efa001c47f005a01ac037801d0592121c0018291048a1d64006824308a100360358031001a03d401784590dc610841eb87e1038500be0358031001a00bc232818504c2024c3f086c2805f1b8c21083d70fc21bda016c06b00de007416484870066000e00187590155000e017802d001a000c13c86970e36029a055c4370892094421c4033886e11243ac8379015610e200ec01d088602c424382bf074200cc07a84670eb2090e22d824308d500ce00e8033005a099c017802d0d350e86017802d08a203d434d80f5006600b4133c2670d4902c62438279074e) (ReplayFast.packedGroup 6 0xd44398410b850e0cf418f81d7021505461e9835106ba1aba04cc2e3013102b60c680ac8263057c0f540ed845e0f8a067c2d50445031e009852c80fb0b5419b83dc80a300bc3b7403783b616c2017c763005e01f408182f7006e0da416f819d037e05ac0ab815100a205fa03ec22b00f9029e08886d680fb01f43a2802f0176001405383830146105c20c83c1018e0e0c20b83c106de1c54123809303060654134407d8c9200bc0028383083202ec03e8745069603dc1f183c502220c32063c1b106de0f8c2eb84b3095e1f5c18c407d877a13142cd83e2806f01f4098402f831600bc136871b005e031c0678005087600da063c387070a1e6c309403787520de4264402f819e062c0028383005e031c01b402f800a0e0c067818b005e00de01b825e805f06240178246806f0dbc07680370b9a0e7c0d2c7c70e2903b620c829d060e19f2067c18b01da0e3c0c580050706105c1d78309034a0ddc17b836905da0b240de81af0d7602dc04984670972033c2fd42ed8706107c1d6833908ce0ec423a84d88593119c21987cb0971097e319836f07060f8c176841681db09b417b836701da097a01bc385087900be017803705910bb61a682ec820706f408187bc831700140c58503088610e41c2865c86e70e241c285de8317001432487a903160e84260838506e513062e684ab0a510e861d084c089930ddc33744c18b9a12ac28b449f847a0b5a0c5c38f031510e61d4837906ee16dc28a849f0c8d028e1b380a304c10b261b384388317110c18484ab0ade1262053c7450e66029c164409983160262063c0c70e2909a605d859b098a170c13485aa897b0e142af44af895e0acc154857c896f158c159854889630bdc05186ba869702ec1a5874506de162c39c8580895f161c183857e8957027439b878106f9127e04e83d289170a041d2443d88760f8a05cc5b5017213ba063c017018d0a7620c8307082e0e1414e848b07b10d36319834d07b101f6395812b00f900e601c81ae84ff09fc21e4341868215e2150c08305421f4a24ec5850b1506060c0856c892f11fc1094235846a15aa09ac1c1026905ce0df817283030604306431986321c8a1f7c3ef0ac9121e049807e87df0cf42a4407f8e2a01fa18cc2a905661512033c693066e1a32027c175009d01763cb802306320174106806707dd0ba6243820c84e70ba413982810bc512562f782b10bc1033e07780ce82db04040b6410b86a2042a11ac3370ac9079e16d80ec83bb079c35941cb839607720f4c23503d10bbe02682ee80ff01fc35d42ad85660ab415d851a80ff01342f38797004a000c133805d00ce01fc102820c885310a415d82ad09ed10a62e982af09e90cbe093864d065d080e125830b02c2051a037c37904ee10a2030c06f0419012e1bf841708320fec10140478096011c03041f58d76099c08f800282bb0b5418887648003106c19781f502ba0002245c2b30a350fd619d857282d30b341fa8168891316541588598890f01bc0fb4485870a0dbc3d14475812e02d2236c10d01261aea068c48901a2112a22cc0ef045105660ab879502b1028e05180a108690e9615a83e287430e141f1436588b20e842604311821a074a176c46d0a0908a627f80f50a45058e0b18228811706ec04542d786ea0d92121c2770485088e1ba87de84070dc41d240ff871203fa0e9c30b0f421f72019c1d305ae0bb2005c00b0065031e0c7820300e6031c111416d82da0c42164c2c907c50e7e373839f057618e2239c31b07b111be3c1865c88db0aa428342b788da13b415b84ea88db0ae415d85a288d7158c232c2770ab5117e22f8513056a195222fc2b10572148a21fc6670cb910de2e182810b61101e0528002861b0e241c2853885df0d9c1868434854b0bbc15243bd8c8a16bc15b85a68433117c2a382b509bd07ae10c81ea873f1b9c290439d816e03621c0c3810a1a0ab428e438185760d36157863486370e241c285f4861f044429f40f98c4e0cec2bd400581f2001418a830f0e9207c2187c005061e0c6a1a5c389070a15da1a4c37906ee16da098c72b02610c9621b8198841f0154107431d882e1adc2dc40f981f20c3c0024309887e1732070c3790b59009e012802701c1069634783390c7d04f626c833b094103de09e80f70ca904f6158813c81f30c240d280f883e30bc435e80ed86d20d9c0588087015e01c407681f081f3158c298849b0aa603e42ad41318262058c0a841a5863a135c2e5865b034a1a0a190c5630562154a18dc31b0a7e0c74312431b864a0c6c2b4422f88d608ba187c2db062a0bc2186c0a104c10c26187830904ee0c32187c28104e6199418e855683e30b7c09881f0861b194c18e854e8613191c18e854a85d3176c13b85dc83bf077c30182730bfd0b8638286fb0dd10a9626782810979041e1c4810684471db4111818f848a063a056c19d033e04bc056839e848f09141b6423981720362117c54b04ee153a09ac1bf00ed00ce02c8796803b091c12e4005800a05ea008c2a90039001609a8321000a08ac2b1855b09360ad41bc871f012e00441748380800b04d419084e90ab604d41908563093609dc1bc800508ca1b8c07a841f07ee00cc2b0822f0aa6091438a809305c21c7c1b681830e8508be09a83210ac6126c13b81a50e3d08ae3e687250cd108a60b281670619))) (q (q (ReplayFast.packedGroup 6 0xe60c4803880630ae425540118b9a0e140088309000a16ac2e182b300de16e2013c379000a090c12c82270c9900461b7845308aa170c2cf8027094600141c18417083e10841d783f707ae004427982b501e60b3421882d1038a039c0ad821500f21c241e781b90e5e16e415f85c1048a05a4243877a8023170c01384a3000a0042013c437063a017c2e08387004e02e41b7803080bf009c21b80b906de00143e783830b3a105c1c4803187b217343bd804907e9009e21b85b10172167c2e1820708a6115427980f30b720de403483a7047a00c41818711082e105420f842105820b0c1ef83e707ee0f5c12b8251038601e40ad805f072e0eac0f28076802316e42cf8011036a1d5425240118b3e004407a84a48023167c1c1842107ae107c1fb8417024e00440e285c102ea09143e78081057a0b3c11380e10df6009a040c59d072a0a8c1a180cb03f617342b983f50665008e011808901ae029203bc08504d501b602d80cd0615015e0de8770805b048c016858d00ae171a016c06d005a044c03b85730d1601aa03bc02d00da01dc089812302fa02042cf81190dad0206016806d002501de063853080db0014016405782fa047c0538564805b05f40c0812301921b5a013c02701760af4036800500ae0a7c06b820d0e2a089c05c802d0706107c1fb82cb00ca0f8c1c483850bd901963e0868480af0134163807700da015c0df8081054e0934032812b0345020602682c700ee009c05d806d00ae080410581cf01b60134240817d072603a41b68173020a1c0c097801b05ca0be40f080a105c20a440fb406d842201b414f80dc80db0374060804d017a01dc0df81710729009e026804900b61f7407580c3017a0a7c0368077004e049407d815502ce05941ca402d862e02040ef802d087e04ec1394081886e020205cc19d08be02e40a480bb092a0c8406a80b90276062a06ac65d05621a1205cc0b901ed033606f8139035102e606681eb0171033605c849d019a0ac41c785b1001e0c8205cc687093a0354066845f071e1f3c05c800f03b5035624e80cd071e0354244800f0a6d035624e80cd08be03541c785c3001e0c5c072c3230d89033622f8049019903560028218819b196415886808197092c1428154811f03c420940498e4203ac044804900b6023c185815501ca1c3c14180cb04361c9a047c72101d60224024805b019a039414187dd00f606ac3c8808e819b1c84075808900920334125816101d6030c1508146809f03cc1eb83b3038a013c06a416f855210b41f8829681f30dd439740c9844203240e887b50ae903262b381d10b1d02fe31480050c52168407c85d1017e043420883c908420f1c1bf40bf81f217442d0800d017e14043148471005e03240b784b10c2a187c19187a6819306143ae826d089203220b7c57b061e168207cc0bf0a0218a43e7861d0f7e02dc30f840d0c310336137843505ed02fe2d080cd0c5203e401b810d02de12d404b80bf0f11094e1c887af075105be002862881f318a400280f90c2a0ae40b740f98c5200141298623019a01fc04980f90c52054415a861e81f3094c31180cd0c5211c407c800504d201fc1338093033e09741368789021a0be20b7c16f095509a6314838f0c2a02740b7878c84a70b9c006417787820f7c0bb41c987be0f040e4804b8572012a0bbc19506c61ec209dc177027508a6086873c8277044409d83bb0fad047e129860a81cb047c08e801a810b021407240f1845203c422c860884bf1a9c204425984ee1d3a129c56502ee1632128c0f30d3d02660a0809884731cac3ed81ac833f0d9c3c3847c815302a40cf422f848a1ecc09042198d0e07ae158865e83b7076c2a782ab0ab9076e154854c83af045c32b419d8d62170a0c5c6090562180208cc1770ae5044e08984250a59044e08981190a6105fe38986ff0e52067c03880ae802f005c2f3416b8d0e0acc321415f87120e14253415786ce0dac04640818b8a16ec2d9401f803e0e8c04082128013050400440ed84ba113413140e1848a0b1435140d98f261e5a05cc7ad0b61027e3c28685068e1972028c11709cd00de01780370a12001402885c70a4a054404b84d4806f027c01b805101b2003c10c800f000a054404987150c6602e206cc0370b5502e600283a906f2150a04fc037000a140c05c809f070a0cdc12883e3001e05441298540813f027c28540b989d6168c2e685a7070a0cdc245409f8c5a0d1c31c404b813a06641758258806f0cf401b82b3057613c400784e4806f00dc04f81bd03120cf4002804b001e05440498715017206bc05b80d90d3a103425e40d9867a00140a880930e2a03641c383850cc1036619e800502a2024c38a800f06de0ea4213835507d21564372855481730cf4002800f037a06241b78613075206bc1aa83790cee0e742ac404b867a00142e6838507520de42dc40378a0600dc002833d001e012c0ed8551070a055a01bc2b7067a001401b804a813f001405c80d901c209fc156871b04da027c36240e181b202e419e800506de003c0a880930e2a06c41d4835506f2156429a84e30472155206cc5030172001419e800f0096076c1b980ec817300142e6859b01c213c419e800506de0ea41f1835506f209b438d85970b6a02e406c40e1867a0adc12883a903b603820abc00501d9012e1b7804b06a6) (ReplayFast.packedGroup 6 0x52040c08108fe10040a24081818a1a9a03dc1bd031206b409f81390f7e06cc01080cd082e049c0f180b906de01ec1a183310b9a02040628015070e027c1ec408188fe083c0a2407b837a06240d6813f03660d7c045847f041901960028049854a01ea020c10707b1008601080bb019a105c05c8041014e033420b83df000a02cc1f1835b06e61ec40af4041817210dc03280f904e5008613a80410092008408140498172033420b83df00821f3c040800500920f8a040c38706b60e1413885a90f62132a024c0a7085e15bc237404181720124040838b00810206066841706de11ca024c0cd082e0f0400280b9009200bc086807f015101060668417000a0dbc1ec80a70ede10bc02080e50bc101fe1848411086500fe01f82f280cb019414084c280f7149400880310cb101c61bd849e808b00140224063800a020202bc3870439014e1ab81930691001e00382db03120db403180530366015c0cf40638042014e3a4864b000e01c4046402185b61e1c00381b30312015c055874900a6008202bc11d0131014e024818906da06f43df807b0816018c10640218e9202fc01782db000e06243a4836d0dda014c1828021051e07a2029c057000f0b6c00880cd082e0f04003878f0821001e03f8053009215e400380910021001e00880070bc2033420b83c101a101fe00880cd082e0f0403f802f021a10442ec407f8022033420b83c1005e043420880070e920f7c2f085e5076e02fa029c2db0f1e001c00880cd082e0f042088324800f004416d80cd082e0f0417b810d000e014c0c981990306024c123807f019a105c1e0810d082200141a080d2800f001c029c2db05ee047400880cd082e0f04086841108c6067c16d80d506d9001e06b804d0e920044066841707820b6c17b810d01ae1bf4117800701aa09bc00d8775025a08bc37e879700a60b6c178826104be08340e58313043e08da06bc22b0022033420b83c105b60bdc08684110682035c2eb83c481af091c06ac36b0306065a069c429010103462088199013612a2040c08106a20d742114009801204c2065c0090731023616d8189011901c603880bf065a0c140948315021a00840ee826d070610741da8137004d01c62c980a7030205f401381110dae0084356406d831e1c5200ac67f04f200542f585c10cee01b419f802f021a10441e48421074e198a036c6350cee0acc07f810d005e19e4007c00f004d005613c80710b8217ac0368005002a193c065851d09760392065c3470ced00562e085eb030a198c33b837904ee099407280930a3a1cb400a407184f217042f580bf030a1d2433d800506ee1abc1bf8093082e0f04208810d0d7619f4327823f069d01b600280138b8216240098678808b08ac1f14043805e09bc17782f68083026c0bb403f85ee0ca2011c09300d9005600a82628013002424980050922106c2028419019500262468009091e035420b812707720ebc23480450086124422a80db05b2113c19a833908ee0124068400981aa105c2468023001200fa01ec141033d00260c4842b007a0fac1e583af008202ec004819f01a501060688468807f010421587d1020200fa020c18d007e04041e88071034500fe01f80430d8e00d4355402385b60f2c020803f008606f40df80d701ba051c0cd86c70d9a008c01a869481bb06fc0e081bd05b60374020804305ee053420186cc81bb06fc0e081bd092608ac002804301ba0a3c19381090db1037602080450db61c0436740d38082011401f847b08aa073406987790906112c3b4846081b700fc021833b0122053a06bc4a50ef212a206ac493019b0014065c22b07050246088802680f70db40d7807b0122093a064c0050026029a063c79d024902a61f1835d0151021604285c28167130c2b7813c8153064c0084009801202ea042c4110bdd009e042856d0a76009c04985310ac6001423286c4810b15b4298853d004e024c2b1849b051603d41ea81b50312001405480b2804f02142b180270a92156c38a8561057e15ac12083ed08320e9c2b6404f870e05ba013c56d018e013c06485610ac6009c2ad40c98e1a02ea063c56d018e14ec23584b70a6200141c483e307060fbc20b8229005d031e29d80850a6215b4002846b0706105c1e083cb0822043435d8565022601b402740858a6215b42a980b90109013e027849a81830b8c10b40bd809a07d2053c0110b9d029632581f08143013424b408983aa02fa042c56f0935013e274856d0a62025c002853d01de158c15a828b070605443c483590842052c086804f0a5902061b7825280f30cdc0ae40778b9a0e143d1406f8e361ee438a406983ce0bda00ac4db04da134c2638379000a0df420b841f075e0fdc00a849900d213341228715012605a4256406986f20df420b83eb070e009c12186dd097208241d2401584da131c269806909aa001422380a3094a0bdc08680150e2a1334378840c80d309b4263837909a600141be841f07ee01a40d38441088a12b40378499011e0ad416682d10e2210c416082c300f2056c1e6406f84da131c1bc84d3000a0df420b812707f60b9c252842f0026128426c838502ba1a7425c4069898e0de4136806f09aa01a425f406f8952131c1bc826d000a129422d846d04c901a625484c706f209b40028383082a136416a82230949017e1b5824902fd)) (q (ReplayFast.packedGroup 6 0x860008690803f00041b0401b80021e2a00bc00100cd00560008672802700043214011800214aa007c0010d25002e0008686801300042fb4007800216f2002c24500250006003800500021a02003c009002a001c005800f021a0014066841707820044042401580420024005800f021a08bc11580a7000e033420b83c100a60e0400983870e8a1e92007c01f006d002e0028009001e002c02187330961003e0d980a3007a050a005c10d019a105c1e08084800b033420b83c10012008c0058007001e00bc086801100fe00bc0868009019a1064002836f00ae00540094011823a062400b801a8017008c008800b0456033420b800500020dbc2e382790be60104072876e8017033420b83cb0782000415982a900261f3c2e3863d001617ca008c0010a4a0004004822b019a107c1fb800500220094166866d04f20de415f85f300320f6a012c0010c15008e01680cd083200241b78021005e1d1411780228043003c004401f80060be2007c00305f2007c002800706561ad2000c001067a003c008401981261c54009400184f2006400880010012033420b84150c6219041bc80ce80331764000c279006202fc00880cd082a0f9c20b812707820fec002802102920064013838f006601ac086811b004a0b540e9803500721c54036823b0456024c0fd819506ae061c0008029005609ac22e4039806a0094066841707f600c405f87510bc100d60668417002200641e0870701261c5400440258022009c002838f00d6033420b8295071a0f2c1e08021004a00d40668417078200442fa870701261c5400c402580160092013c039004e19c201cc0cd090a105a013c027019a105c1ef8031017e076413d801900220e2c0d28372804f033420b80270b7e0cdc2fa4027819a105c1e080110822045c173823501f1006600c8011019a105c1e08027082100660088039022e002401080cd082e00640d8803b0a720cdc022403b80260abc26e4039800a033420b83fb0eca17d200cc05b0032179c3cb401980b6024c3b0810d02b200643cb40358aa207242734031800600440668417004200c402d80350e42024c3b0810d061604fc01c87570376028201cc0c301b100d6010800300620044066841707960f04005812707f600142548079006a1d8404d85de806b033420b8127000a0084018801107960f0400583fb00f20092018c00306ca00440668417004e1d82012c1170a71008e02b801280430324066841707f6001408987650b210076004865e803708e40d9803d037a028c01c4017836600fc01e400b88221c1c08680228007000c005802c80071d2400180a503e6097402f84488017000c1188233001600ec0f681f3014a09e400b801b02f61ad200dc0c1004205b40aa4017809a09e40528017003a0304010802500b2006a012c0c1014a08440b6815301c61e7c130402182c6020a00ec17b011e1b4a005c71b0016007422b400b801603b2001c0250006084c01a82e9006207e419480bd00b21d7c0268267080e021c0cf8017008e02c2001c049004a084c02c820d009a1d7c00b804701da00d4377820503f201cc11280210096098418980028097096c0d0830103210126012821300aa0164026820d048a1f640ff83bf0037006c09a80ac804b0124012871500d200b2024c22f004b012c024802d0e92084c10682e9040a01d40288729004a055c1304025804a096c0904051809a0bdc35d80a300b9012e30b802c809300d4109404786d60a24240403183da0182010c3fd03de02ba00ac06f014d004e025867f0092004c02380150042078c0518030809719fc0098049045600540668417024e0fec002867d0cf20cdc3e4807d05aa0c4431a40138b82103c33f836f0f8a033420b83d9078200140248013017602e42f584510085012626680150cfe0a3428e85c1012e033420f83ad016a03bc302403f83ce1c5201ec1890f7a00f41b64027822e009a018c78700120bdc003811d065611f416e8190801b0b64038400981720014066841707820f7c004800d006200fc2e6809d0096054201fc009019a105c05c84848063008400480b900620e1403180510b9900c6010800905ce03340408416801b008400482e7019a105c05c8081070a018c3bf85cc801300140248031001200340084009814e033421083d70c0200c432a80f3038607140ad841d07fe105c1e08415000a002404a865d004e196c23c82d902f20ddc08185e1082204540db82d7021e04cc17e82ff068a071c0654031804200442898021019a105420b800902060f04018810d007e0b4c27d852700e21462018c41109f5003611580308013001c032800d00f6033420b80b906de01dc066842107ae107c1fb8417000a0194006827d05f602e404586550c02042c04680f3059a1bd41688227045a18bc23c865d00120cba046c021000a02e428881d709c1022e066841707be0fec0028065001a09f401080b903b200c43a8851680f7008413e80b907f101960108065006e04343b780cd082e02e41b783d900c70e2c1c280630b99019601080cd082e0f04045807b00ca00b2045c021019a105c024808181720dbc1ec8337013e029a03dc38906ba0e142cd83f30329012600280210091019605c8021019a105c1f5808100f60192040c1bd031206b409f87bf016e06cc0f181fb01020d7c15e829f0532) (q (ReplayFast.packedGroup 3 0x29c0048387030a000400683c308da03fa000c015002200b4007827900020dc419b801300160aa402780930055004e003800d04f2001401382028023004413c800106e2005c18d80a707361bcc004801f0e0d00360538015003a02e401283e5005d001e0178389000e004c053802306ea06143a5839b084e04341f08019003a005413a82550d82000404482f5001e003401040198052029c0178023000e0e240c28019078500a6053802f0046001c1c48375084e0fa4009802903fa003a017c279001100ae004829b014d00a600586dd0029004600882b50015009e07e80c68003000434640258002136a011c00102d5) (ReplayFast.packedGroup 1 0x340008003000d00060008005001a001c0268267033e1692002c00700120034002825d00060a4a004c01b04f20024154800a8013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12366 : (runProg 5 (evenMask 217) (s12366,get4 s12366 0) p12366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h117 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have good : Claims4 f s12366 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1902,Z3789,(R (R (R Z5614 u56 56) u96 96) u120 120)⟩,⟨(R u71 Z367 71),Z2254,(R Z4624 u112 112),(R (R (R Z5840 u56 56) u112 112) u120 120)⟩,⟨(R u65 Z849 65),Z2643,(R (R Z4999 u56 56) u120 120),(R u65 Z849 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z3094 u28 28) u64 64),(R (R Z5265 u56 56) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z2016 71),Z3864,(R (R Z5691 u112 112) u124 124)⟩,⟨Z473,Z2339,(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z6761 u4 4)⟩,⟨(R (R Z911 u84 84) u90 90),Z2681,(R (R Z5038 u112 112) u117 117),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z3384,(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2095 57),(R (R (R Z4037 u56 56) u76 76) u120 120),(R (R (R Z5747 u56 56) u117 117) u120 120)⟩,⟨Z632,Z2406,(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z6866 u4 4)⟩,⟨Z1054,(R u62 Z2792 62),(R Z5138 u84 84),Z1054⟩,⟨(R u127 (R u91 Z1598 91) 127),Z3564,(R (R (R Z5394 u56 56) u90 90) u120 120),(R u127 (R u91 Z1598 91) 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z4411 u56 56) u120 120),(R (R Z5792 u107 107) u117 117)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u121 Z2547 121),(R Z4911 u84 84),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u71 Z1158 71),(R u57 Z2946 57),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u71 Z1158 71)⟩,⟨(R Z1817 u107 107),Z3710,(R (R Z5548 u56 56) u120 120),(R Z1817 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1927,Z3823,(R (R (R (R Z5635 u56 56) u96 96) u112 112) u120 120)⟩,⟨(R u65 Z418 65),Z2260,(R (R (R Z4663 u56 56) u112 112) u120 120),(R (R Z5854 u56 56) u120 120)⟩,⟨(R u65 Z856 65),Z2655,Z5006,(R u65 Z856 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u62 (R u57 Z3131 57) 62),(R (R Z5289 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2032,Z3874,(R (R (R Z5705 u56 56) u120 120) u124 124)⟩,⟨Z493,(R u62 Z2351 62),(R (R (R Z4823 u56 56) u76 76) u120 120),(R (R Z6790 u4 4) u80 80)⟩,⟨Z917,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z5051 u56 56) u117 117) u120 120),Z917⟩,⟨(R Z1472 u30 30),Z3422,(R (R Z5369 u90 90) u117 117),(R Z1472 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2119 121),(R (R Z4042 u76 76) u124 124),(R (R (R Z5758 u56 56) u107 107) u120 120)⟩,⟨Z647,(R (R Z2449 u107 107) u112 112),(R (R (R Z4874 u76 76) u107 107) u124 124),(R (R (R Z7072 u28 28) u80 80) u92 92)⟩,⟨Z1076,(R u127 Z2868 127),(R (R (R Z5145 u56 56) u84 84) u120 120),Z1076⟩,⟨(R u65 Z1698 65),Z3570,(R (R Z5406 u90 90) u124 124),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z325 71),Z2212,(R (R (R Z4459 u56 56) u96 96) u120 120),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120)⟩,⟨(R u71 Z742 71),Z2573,(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z742 71)⟩,⟨(R u71 Z1167 71),(R u121 Z2962 121),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u71 Z1167 71)⟩,⟨Z1823,Z3733,(R Z5562 u117 117),Z1823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1975 u98 98) u110 110) u118 118),Z3835,(R Z5663 u107 107)⟩,⟨(R u65 Z431 65),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R (R Z5866 u56 56) u120 120) u124 124)⟩,⟨Z875,(R Z2664 u123 123),(R Z5017 u117 117),Z875⟩,⟨(R u121 Z1280 121),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2057,Z3878,(R (R (R Z5722 u56 56) u107 107) u120 120)⟩,⟨Z547,(R u62 Z2360 62),(R (R Z4840 u76 76) u107 107),(R (R (R Z6841 u4 4) u28 28) u92 92)⟩,⟨(R Z966 u84 84),Z2741,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z966 u84 84)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3456,(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨Z287,Z2136,(R (R Z4262 u90 90) u96 96),(R Z5768 u112 112)⟩,⟨(R Z676 u30 30),(R Z2480 u64 64),(R (R (R Z4885 u76 76) u112 112) u117 117),(R (R (R Z7401 u28 28) u80 80) u92 92)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u57 Z2938 57),(R (R Z5153 u84 84) u117 117),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u65 Z1704 65),Z3613,(R (R Z5529 u56 56) u120 120),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z330 71),Z2244,(R (R Z4504 u56 56) u120 120),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120)⟩,⟨Z771,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z4945 u90 90) u112 112),Z771⟩,⟨(R u71 Z1174 71),(R u62 (R u57 Z2970 57) 62),(R (R Z5204 u90 90) u117 117),(R u71 Z1174 71)⟩,⟨Z1854,Z3739,(R Z5573 u117 117),Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1997 7),Z3860,(R (R (R Z5677 u56 56) u107 107) u120 120)⟩,⟨Z453,Z2319,(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z6745 u4 4)⟩,⟨Z882,Z2670,(R (R (R Z5026 u56 56) u107 107) u120 120),Z882⟩,⟨(R (R Z1314 u28 28) u30 30),Z3319,(R (R Z5333 u90 90) u112 112),(R (R Z1314 u28 28) u30 30)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z2082 u112 112) u120 120),(R Z3994 u76 76),(R (R Z5734 u112 112) u117 117)⟩,⟨Z609,(R u62 Z2367 62),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R Z6858 u4 4) u98 98)⟩,⟨Z1023,(R u62 Z2780 62),(R (R Z5111 u84 84) u117 117),Z1023⟩,⟨(R (R Z1579 u27 27) u63 63),Z3528,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1579 u27 27) u63 63)⟩⟩,⟨⟨Z292,Z2161,(R (R Z4306 u90 90) u124 124),(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R Z700 u80 80) u110 110),(R u57 Z2518 57),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z7650 u28 28) u92 92)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2942 57),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1726,Z3620,(R (R Z5539 u56 56) u120 120),Z1726⟩⟩,⟨⟨(R u7 Z344 7),Z2249,(R (R Z4577 u56 56) u120 120),(R (R Z5825 u56 56) u120 120)⟩,⟨(R u65 Z840 65),(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z4972 u112 112),(R u65 Z840 65)⟩,⟨Z1199,(R u57 Z3021 57),(R (R Z5232 u56 56) u120 120),Z1199⟩,⟨(R Z1867 u98 98),Z3763,(R (R (R Z5595 u56 56) u96 96) u120 120),(R Z1867 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1920 u117 117),Z3803,(R (R (R Z5618 u96 96) u107 107) u112 112)⟩,⟨(R u71 Z370 71),Z2256,(R (R Z4639 u56 56) u120 120),(R (R (R Z5844 u56 56) u112 112) u120 120)⟩,⟨(R u65 Z851 65),Z2646,Z5002,(R u65 Z851 65)⟩,⟨Z1235,(R (R Z3097 u28 28) u64 64),(R Z5270 u112 112),Z1235⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z2018 71),Z3866,(R (R Z5695 u56 56) u120 120)⟩,⟨Z484,(R (R Z2342 u110 110) u125 125),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R (R (R Z6783 u4 4) u28 28) u80 80) u92 92)⟩,⟨(R (R Z912 u84 84) u90 90),Z2682,(R (R (R Z5039 u56 56) u112 112) u120 120),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z3386,(R Z5363 u90 90),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z2099 57),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R (R Z5750 u56 56) u120 120) u124 124)⟩,⟨Z635,Z2408,(R (R Z4866 u76 76) u124 124),(R Z6874 u4 4)⟩,⟨(R Z1072 u117 117),Z2825,(R (R Z5139 u84 84) u107 107),(R Z1072 u117 117)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3566,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z4412 u56 56) u120 120),(R (R (R Z5793 u56 56) u107 107) u120 120)⟩,⟨(R u7 Z710 7),(R u121 Z2548 121),(R (R Z4912 u84 84) u107 107),(R u7 Z710 7)⟩,⟨(R u71 Z1161 71),(R u57 Z2947 57),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u71 Z1161 71)⟩,⟨Z1818,Z3713,(R (R Z5552 u107 107) u112 112),Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1954,Z3824,(R (R (R Z5640 u56 56) u96 96) u120 120)⟩,⟨(R u65 Z424 65),Z2261,(R (R (R Z4664 u56 56) u112 112) u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120)⟩,⟨Z859,(R Z2660 u123 123),(R Z5008 u117 117),Z859⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u62 Z3181 62),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2045,Z3875,(R Z5710 u112 112)⟩,⟨(R Z514 u27 27),(R u62 Z2354 62),(R (R (R Z4834 u76 76) u96 96) u117 117),(R (R (R Z6819 u4 4) u28 28) u92 92)⟩,⟨(R u91 Z954 91),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u91 Z954 91)⟩,⟨Z1490,Z3427,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1490⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2126 121),(R (R Z4111 u56 56) u120 120),(R (R Z5759 u107 107) u124 124)⟩,⟨Z651,(R Z2475 u64 64),(R (R Z4879 u76 76) u117 117),(R Z7198 u80 80)⟩,⟨Z1089,(R u127 Z2869 127),(R (R Z5148 u84 84) u107 107),Z1089⟩,⟨(R u65 Z1700 65),Z3591,(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z327 71),Z2213,(R (R Z4462 u96 96) u124 124),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩,⟨(R u71 Z746 71),Z2579,(R Z4941 u90 90),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),(R u121 Z2963 121),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u71 Z1169 71)⟩,⟨Z1829,Z3735,(R (R Z5563 u56 56) u120 120),Z1829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1976 u98 98) u110 110) u118 118),Z3854,(R Z5665 u112 112)⟩,⟨Z440,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R Z4723 u56 56) u120 120) u124 124),(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124)⟩,⟨Z877,(R Z2665 u123 123),(R (R Z5018 u56 56) u120 120),Z877⟩,⟨(R (R Z1310 u28 28) u30 30),(R u128 (R u127 Z3245 127) 128),(R (R (R Z5310 u56 56) u120 120) u124 124),(R (R Z1310 u28 28) u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2069,Z3879,(R Z5728 u117 117)⟩,⟨(R Z569 u28 28),(R u62 Z2362 62),(R (R Z4842 u76 76) u112 112),(R (R (R Z6844 u4 4) u28 28) u92 92)⟩,⟨Z971,Z2743,(R (R (R Z5086 u84 84) u90 90) u124 124),Z971⟩,⟨(R Z1499 u125 125),Z3458,(R (R Z5380 u90 90) u124 124),(R Z1499 u125 125)⟩⟩,⟨⟨Z288,Z2151,(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z5769 u112 112)⟩,⟨(R Z677 u30 30),Z2507,(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),(R (R (R Z7451 u28 28) u80 80) u92 92)⟩,⟨(R Z1125 u118 118),(R u57 Z2939 57),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1125 u118 118)⟩,⟨Z1715,Z3615,Z5534,Z1715⟩⟩,⟨⟨(R u71 Z331 71),Z2245,Z4524,(R (R (R (R Z5814 u56 56) u107 107) u120 120) u124 124)⟩,⟨Z774,(R (R Z2608 u118 118) u122 122),(R (R (R Z4949 u56 56) u90 90) u120 120),Z774⟩,⟨Z1177,(R u62 (R u57 Z2971 57) 62),(R (R (R Z5205 u56 56) u90 90) u120 120),Z1177⟩,⟨Z1861,Z3756,(R (R Z5574 u56 56) u120 120),Z1861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u71 Z2007 71),Z3861,(R (R Z5678 u107 107) u124 124)⟩,⟨Z456,Z2320,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R (R Z6749 u4 4) u80 80)⟩,⟨Z884,Z2674,(R Z5029 u112 112),Z884⟩,⟨(R u91 Z1379 91),Z3321,(R (R Z5336 u90 90) u117 117),(R u91 Z1379 91)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z2083,(R (R Z3998 u76 76) u96 96),(R (R (R Z5735 u56 56) u112 112) u120 120)⟩,⟨Z628,(R u62 Z2368 62),(R (R Z4859 u76 76) u107 107),(R (R Z6859 u4 4) u98 98)⟩,⟨Z1032,(R u62 Z2781 62),(R (R (R Z5112 u56 56) u84 84) u120 120),Z1032⟩,⟨(R u91 Z1591 91),Z3531,(R (R (R Z5388 u90 90) u107 107) u124 124),(R u91 Z1591 91)⟩⟩,⟨⟨Z293,Z2166,(R Z4370 u96 96),(R (R Z5780 u56 56) u120 120)⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u121 Z2535 121),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R (R Z7755 u28 28) u92 92)⟩,⟨(R u7 Z1137 7),(R u57 Z2943 57),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1137 7)⟩,⟨Z1729,Z3689,(R Z5542 u107 107),Z1729⟩⟩,⟨⟨(R u71 Z361 71),Z2250,(R (R Z4579 u56 56) u120 120),(R (R Z5829 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z2613,(R (R Z4976 u56 56) u120 120),(R u65 Z843 65)⟩,⟨(R Z1205 u56 56),(R u57 Z3032 57),(R (R Z5255 u56 56) u120 120),(R Z1205 u56 56)⟩,⟨Z1871,Z3776,(R (R (R Z5605 u56 56) u96 96) u120 120),Z1871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1923 u117 117),Z3805,(R (R (R Z5629 u56 56) u96 96) u120 120)⟩,⟨(R u1 Z389 1),Z2258,(R (R Z4640 u56 56) u120 120),(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120)⟩,⟨(R u65 Z853 65),Z2649,Z5004,(R u65 Z853 65)⟩,⟨(R u57 Z1242 57),(R u62 (R u57 Z3129 57) 62),(R (R Z5274 u56 56) u120 120),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z2019 71),Z3868,(R (R Z5699 u56 56) u120 120)⟩,⟨(R (R Z487 u76 76) u90 90),(R (R Z2344 u110 110) u125 125),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R Z6786 u4 4) u80 80)⟩,⟨(R (R Z914 u84 84) u90 90),Z2686,(R (R Z5044 u56 56) u120 120),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u91 Z1393 91) u123 123),Z3388,(R Z5365 u90 90),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u121 Z2115 121),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z5754 u107 107) u112 112)⟩,⟨Z641,(R u127 Z2441 127),(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z6878 u4 4)⟩,⟨(R Z1074 u117 117),Z2837,(R Z5140 u84 84),(R Z1074 u117 117)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3568,(R (R (R Z5401 u90 90) u112 112) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z2198,(R Z4414 u124 124),(R (R Z5797 u107 107) u112 112)⟩,⟨(R u7 Z723 7),(R Z2556 u117 117),(R (R Z4914 u84 84) u112 112),(R u7 Z723 7)⟩,⟨(R u71 Z1163 71),(R u57 Z2948 57),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z1163 71)⟩,⟨Z1819,Z3715,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1971 u98 98) u110 110) u118 118),Z3830,(R (R (R (R Z5650 u56 56) u96 96) u120 120) u124 124)⟩,⟨(R u65 Z428 65),Z2262,(R (R Z4683 u56 56) u120 120),(R (R (R Z5860 u56 56) u120 120) u124 124)⟩,⟨Z864,(R Z2661 u123 123),(R (R Z5009 u56 56) u120 120),Z864⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u62 Z3182 62),(R (R Z5300 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2048,Z3876,(R Z5713 u117 117)⟩,⟨(R u91 Z531 91),(R u62 Z2356 62),(R (R (R (R Z4835 u56 56) u76 76) u96 96) u120 120),(R (R (R Z6829 u4 4) u28 28) u92 92)⟩,⟨(R u91 Z958 91),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u91 Z958 91)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3437,(R (R Z5373 u90 90) u107 107),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z2128 121),(R (R Z4112 u56 56) u120 120),(R Z5764 u117 117)⟩,⟨Z652,(R Z2477 u64 64),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R Z7333 u28 28) u92 92)⟩,⟨(R Z1098 u30 30),(R u57 Z2935 57),(R Z5149 u84 84),(R Z1098 u30 30)⟩,⟨(R u65 Z1701 65),Z3610,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z328 71),Z2242,(R (R Z4501 u56 56) u120 120),(R (R (R Z5804 u56 56) u107 107) u120 120)⟩,⟨(R u71 Z748 71),Z2581,(R Z4942 u90 90),(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u71 Z1171 71)⟩,⟨Z1849,Z3737,(R (R Z5568 u112 112) u117 117),Z1849⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1986 7),Z3858,(R (R Z5669 u56 56) u120 120)⟩,⟨Z446,Z2316,(R (R (R Z4724 u56 56) u120 120) u124 124),(R (R (R Z6738 u4 4) u28 28) u92 92)⟩,⟨Z878,Z2666,(R Z5024 u107 107),Z878⟩,⟨(R (R Z1311 u28 28) u30 30),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z5330 u90 90),(R (R Z1311 u28 28) u30 30)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z2077 u112 112) u120 120),Z3881,(R (R Z5729 u56 56) u120 120)⟩,⟨(R (R Z572 u4 4) u28 28),(R u62 Z2364 62),(R (R (R Z4846 u56 56) u76 76) u120 120),(R (R (R Z6846 u4 4) u28 28) u92 92)⟩,⟨Z983,Z2744,(R (R Z5106 u84 84) u107 107),Z983⟩,⟨Z1553,Z3512,(R (R Z5382 u90 90) u107 107),Z1553⟩⟩,⟨⟨Z289,Z2157,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z5771 u56 56) u112 112) u120 120)⟩,⟨(R Z678 u30 30),(R u57 Z2512 57),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z7470 u80 80)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u57 Z2940 57),(R (R Z5157 u84 84) u107 107),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1723,Z3616,(R Z5535 u112 112),Z1723⟩⟩,⟨⟨(R u71 Z332 71),Z2246,(R Z4528 u112 112),(R (R Z5819 u112 112) u117 117)⟩,⟨Z777,(R (R Z2610 u98 98) u122 122),Z4968,Z777⟩,⟨Z1182,(R u62 (R u57 Z2972 57) 62),(R (R Z5206 u90 90) u124 124),Z1182⟩,⟨Z1862,Z3760,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z2010 71),Z3862,(R (R Z5684 u56 56) u120 120)⟩,⟨Z459,Z2332,(R Z4774 u76 76),(R (R (R Z6754 u4 4) u28 28) u92 92)⟩,⟨Z897,Z2675,(R (R Z5033 u56 56) u120 120),Z897⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z3337,(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z194,(R u57 Z2086 57),(R Z4010 u76 76),(R (R Z5740 u56 56) u120 120)⟩,⟨Z629,Z2401,(R Z4862 u76 76),(R Z6864 u4 4)⟩,⟨Z1044,(R u62 Z2789 62),(R (R (R (R Z5124 u56 56) u84 84) u96 96) u120 120),Z1044⟩,⟨(R u127 (R u91 Z1592 91) 127),Z3545,(R (R Z5390 u90 90) u112 112),(R u127 (R u91 Z1592 91) 127)⟩⟩,⟨⟨Z294,(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z4385 u107 107),(R (R (R Z5783 u56 56) u117 117) u120 120)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u121 Z2541 121),(R Z4907 u84 84),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u7 Z1145 7),(R u57 Z2944 57),(R (R Z5165 u84 84) u112 112),(R u7 Z1145 7)⟩,⟨(R Z1813 u107 107),Z3696,(R Z5544 u112 112),(R Z1813 u107 107)⟩⟩,⟨⟨(R u71 Z363 71),Z2252,(R (R Z4580 u56 56) u120 120),(R (R (R Z5832 u56 56) u117 117) u120 120)⟩,⟨(R u65 Z845 65),Z2635,(R (R Z4987 u96 96) u117 117),(R u65 Z845 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z3092 u64 64),Z5260,(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z1879,Z3778,(R (R Z5608 u96 96) u107 107),Z1879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1924,Z3806,(R (R (R Z5634 u96 96) u112 112) u117 117)⟩,⟨(R u65 Z415 65),Z2259,(R (R (R Z4662 u56 56) u112 112) u120 120),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124)⟩,⟨(R u65 Z854 65),Z2652,(R Z5005 u112 112),(R u65 Z854 65)⟩,⟨(R u57 Z1245 57),(R u62 (R u57 Z3130 57) 62),(R Z5285 u112 112),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z69 65),Z2030,Z3873,(R (R (R Z5702 u56 56) u117 117) u120 120)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z2346 u110 110) u125 125),(R (R Z4822 u76 76) u117 117),(R (R Z6789 u4 4) u80 80)⟩,⟨(R (R Z916 u84 84) u90 90),Z2695,(R (R Z5048 u56 56) u120 120),(R (R Z916 u84 84) u90 90)⟩,⟨Z1447,Z3412,(R (R Z5366 u90 90) u112 112),Z1447⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2117 121),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z5756 u107 107)⟩,⟨Z646,(R u127 Z2443 127),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R (R Z6972 u28 28) u92 92)⟩,⟨(R Z1075 u117 117),(R (R Z2850 u56 56) u63 63),(R (R Z5141 u84 84) u112 112),(R Z1075 u117 117)⟩,⟨(R u1 Z1674 1),Z3569,(R (R (R Z5405 u56 56) u90 90) u120 120),(R u1 Z1674 1)⟩⟩,⟨⟨(R u71 Z322 71),Z2207,(R Z4438 u96 96),(R (R (R Z5798 u107 107) u112 112) u117 117)⟩,⟨(R u7 Z725 7),Z2560,(R (R Z4917 u84 84) u117 117),(R u7 Z725 7)⟩,⟨(R u71 Z1165 71),(R u121 Z2961 121),(R (R Z5181 u84 84) u124 124),(R u71 Z1165 71)⟩,⟨Z1820,Z3716,(R Z5559 u112 112),Z1820⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1974 u110 110) u118 118),Z3833,(R (R Z5660 u56 56) u120 120)⟩,⟨(R u65 Z430 65),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z4699 u56 56) u120 120),(R (R (R Z5863 u56 56) u117 117) u120 120)⟩,⟨Z866,(R Z2663 u123 123),(R Z5014 u112 112),Z866⟩,⟨(R u121 Z1279 121),(R u62 Z3191 62),(R Z5301 u124 124),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2053 u56 56),Z3877,(R (R Z5714 u56 56) u120 120)⟩,⟨(R (R Z541 u76 76) u107 107),(R u62 Z2358 62),(R Z4839 u76 76),(R (R (R (R Z6840 u4 4) u28 28) u92 92) u98 98)⟩,⟨(R u91 Z961 91),Z2740,(R (R Z5071 u84 84) u124 124),(R u91 Z961 91)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3452,(R (R Z5375 u90 90) u112 112),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨Z247,(R Z2131 u107 107),(R (R Z4243 u56 56) u120 120),(R (R Z5765 u56 56) u120 120)⟩,⟨(R Z675 u30 30),(R Z2479 u64 64),(R (R Z4883 u76 76) u112 112),(R (R Z7358 u28 28) u92 92)⟩,⟨(R Z1101 u30 30),(R u57 Z2936 57),(R (R Z5150 u84 84) u112 112),(R Z1101 u30 30)⟩,⟨(R u65 Z1703 65),Z3611,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z329 71),Z2243,(R (R Z4503 u56 56) u120 120),(R (R (R Z5808 u56 56) u107 107) u120 120)⟩,⟨Z770,Z2582,(R (R Z4943 u90 90) u107 107),Z770⟩,⟨(R u71 Z1172 71),(R u62 (R u57 Z2966 57) 62),(R Z5197 u90 90),(R u71 Z1172 71)⟩,⟨Z1850,Z3738,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1992 7),Z3859,(R (R Z5673 u107 107) u112 112)⟩,⟨Z452,Z2318,(R (R Z4747 u76 76) u117 117),(R Z6744 u4 4)⟩,⟨Z879,Z2668,(R (R Z5025 u107 107) u117 117),Z879⟩,⟨(R Z1312 u28 28),Z3318,(R (R Z5331 u90 90) u107 107),(R Z1312 u28 28)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z2081 u112 112) u120 120),(R (R Z3986 u76 76) u90 90),(R Z5732 u112 112)⟩,⟨Z599,(R u62 Z2365 62),(R (R Z4847 u76 76) u124 124),(R (R Z6856 u4 4) u98 98)⟩,⟨(R (R Z994 u4 4) u28 28),(R u62 Z2777 62),(R (R Z5108 u84 84) u112 112),(R (R Z994 u4 4) u28 28)⟩,⟨Z1556,Z3521,(R (R Z5385 u90 90) u107 107),Z1556⟩⟩,⟨⟨Z291,Z2159,(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z5772 u112 112) u124 124)⟩,⟨Z683,(R u57 Z2515 57),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z7512 u28 28) u92 92)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2941 57),(R (R (R Z5158 u84 84) u107 107) u112 112),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1724,Z3619,(R Z5538 u117 117),Z1724⟩⟩,⟨⟨(R u71 Z333 71),Z2248,(R (R Z4543 u56 56) u120 120),(R (R (R Z5820 u56 56) u112 112) u120 120)⟩,⟨(R u1 Z817 1),(R (R (R Z2611 u98 98) u118 118) u122 122),Z4971,(R u1 Z817 1)⟩,⟨Z1193,(R u57 Z3020 57),(R Z5231 u117 117),Z1193⟩,⟨(R Z1866 u98 98),Z3762,(R (R (R Z5584 u56 56) u120 120) u124 124),(R Z1866 u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z2013 71),Z3863,(R (R (R Z5690 u56 56) u112 112) u120 120)⟩,⟨Z462,Z2336,(R (R Z4777 u76 76) u112 112),(R Z6760 u4 4)⟩,⟨Z909,Z2680,(R Z5036 u112 112),Z909⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z3382,(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u57 Z2089 57),(R Z4026 u76 76),(R (R Z5744 u56 56) u120 120)⟩,⟨Z631,Z2402,(R (R Z4864 u76 76) u117 117),(R Z6865 u4 4)⟩,⟨Z1051,(R u62 Z2790 62),(R (R (R Z5135 u56 56) u84 84) u120 120),Z1051⟩,⟨(R u127 (R u91 Z1597 91) 127),Z3551,(R (R Z5393 u90 90) u117 117),(R u127 (R u91 Z1597 91) 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z2186 u98 98) u122 122),(R Z4408 u117 117),(R (R (R Z5786 u56 56) u120 120) u124 124)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2542 121),(R Z4910 u84 84),(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1149 7),(R u57 Z2945 57),(R (R Z5168 u84 84) u117 117),(R u7 Z1149 7)⟩,⟨(R Z1816 u107 107),Z3708,(R Z5547 u117 117),(R Z1816 u107 107)⟩⟩,⟨⟨(R u71 Z364 71),Z2253,(R (R (R Z4610 u56 56) u107 107) u120 120),(R (R (R Z5835 u56 56) u120 120) u124 124)⟩,⟨(R u65 Z847 65),Z2637,(R (R (R Z4988 u56 56) u96 96) u120 120),(R u65 Z847 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z3093 u28 28) u64 64),(R Z5261 u112 112),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z1899,Z3780,(R (R Z5610 u96 96) u112 112),Z1899⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12366 ok12366)
