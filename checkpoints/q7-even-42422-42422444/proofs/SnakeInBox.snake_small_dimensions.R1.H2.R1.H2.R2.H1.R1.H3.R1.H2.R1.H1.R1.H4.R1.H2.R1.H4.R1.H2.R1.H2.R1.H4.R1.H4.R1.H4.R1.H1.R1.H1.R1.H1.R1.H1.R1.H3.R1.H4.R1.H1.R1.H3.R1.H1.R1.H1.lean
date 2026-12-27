import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35268 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401204) (lf 891802896910827552) (lf 90117)) (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 1663173) (lf 1130491476795719692) (lf 1663173) (lf 1663173)) (node (lf 1007725) (lf 1044926382142177288) (lf 1007725) (lf 1007725))) (node (node (lf 106507) (lf 126453166162010) (lf 972888581193007178) (lf 106507)) (node (lf 16040583343) (lf 8633913996089433210934) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 1130500274231050272) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 7305586270103599759372) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670533) (lf 8412580074508629049372) (lf 972874282844225584) (lf 117108525670533)) (node (lf 136352328261814) (lf 105559559307328) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 1130512369932877872) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260747) (lf 1044923084412551188) (lf 3260747) (lf 3260747))) (node (node (lf 88521223397525) (lf 1117009263874179112) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 125351037239386) (lf 5033730115) (lf 5033730115)) (node (lf 1007735) (lf 5682263782215928414216) (lf 1007735) (lf 1007735)) (node (lf 3391869) (lf 891802896239738902) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335429) (lf 954863185621057590) (lf 882806692772347936) (lf 1335429)) (node (lf 1035927981061849222) (lf 105558888153140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 1130485979774369812) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 882806691161735176) (lf 3260675) (lf 3260675))) (node (node (lf 253969) (lf 15704580202) (lf 909828290939273254) (lf 253969)) (node (lf 3691421747) (lf 954863183003811894) (lf 3691421747) (lf 3691421747)) (node (lf 6510321755) (lf 16443179172) (lf 6510321755) (lf 6510321755)) (node (lf 3309867) (lf 90169349062668) (lf 3309867) (lf 3309867))) (node (node (lf 12416458903) (lf 85767947468828) (lf 127556637884486) (lf 12416458903)) (node (lf 12685107357) (lf 128655746220096) (lf 12685107357) (lf 12685107357)) (node (lf 135805324288167) (lf 1130511271360757822) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391835) (lf 972858889278406676) (lf 3391835) (lf 3391835))) (node (node (lf 8117414157133615890572) (lf 16643981352) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 15435874400) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 675614713715015688) (lf 2056439) (lf 2056439)) (node (lf 819740897712504843) (lf 891813891356016662) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 4630585349) (lf 1053944574500093959) (lf 972865486751203360) (lf 4630585349)) (node (lf 1417261) (lf 14227767348) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 137999716368406) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 882780300064096264) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 1044946175365038118) (lf 2214731785)) (node (lf 34638307680295) (lf 12214599734) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690018337) (lf 137999849701414) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 792710506539778060) (lf 3424567) (lf 3424567))) (node (node (lf 972865490509791368) (lf 126454307012636) (lf 1044943977952362558) (lf 972865490509791368)) (node (lf 106115691372719) (lf 786504) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030211084363) (lf 134705745281094) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506533) (lf 1044939577087213588) (lf 3506533) (lf 3506533))) (node (node (lf 12819095707) (lf 819749696624312364) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 1130484879457419272) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 7969687068957837836296) (lf 2007269) (lf 2007269)) (node (lf 94567060045864) (lf 891795195900248086) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 188423) (lf 589835) (lf 104465954013246) (lf 188423)) (node (lf 1433647) (lf 136347495694388) (lf 1433647) (lf 1433647)) (node (lf 65427317907527) (lf 137999716401178) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227927) (lf 5903624713299868942348) (lf 3227927) (lf 3227927))) (node (node (lf 14161207443) (lf 819740900128636956) (lf 127557845057578) (lf 14161207443)) (node (lf 135802102669479) (lf 116560715481146) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007363) (lf 1130534359494672422) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 100062001020968) (lf 1044953874094030918) (lf 102815008792731)) (node (lf 175926222913568) (lf 9150621005030519259220) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 8781623037976501747732) (lf 3359091) (lf 3359091))) (node (node (lf 2886000675) (lf 1116987273641639980) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1103490769484300296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264583256) (lf 792723703497883656) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 1138728) (lf 7231916395095520575514) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 286727) (lf 9060483124) (lf 1071946882005975072) (lf 286727)) (node (lf 56628540153895) (lf 100061329932340) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713357) (lf 1130500272888872972) (lf 13624713357) (lf 13624713357)) (node (lf 2056413) (lf 891787497708011528) (lf 2056413) (lf 2056413))) (node (node (lf 1155211) (lf 737291) (lf 1071975469576732760) (lf 1155211)) (node (lf 35737416605737) (lf 7822284278442500816950) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449987498056) (lf 1130511269347491872) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162407) (lf 7010456379322219577356) (lf 3162407) (lf 3162407))) (node (node (lf 10256777031044682629126) (lf 954848888547246108) (lf 909831590682116158) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 8486457142587358347328) (lf 32439015923739) (lf 32439015923739)) (node (lf 65428391780423) (lf 138000521216048) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 127554355888148) (lf 3391829) (lf 3391829))) (node (node (lf 103914386186389) (lf 125351037157416) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570650179) (lf 1117018059967332442) (lf 5570650179) (lf 5570650179)) (node (lf 1007715) (lf 6493920521460625080328) (lf 1007715) (lf 1007715)) (node (lf 3506557) (lf 7231871356900223533078) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335431) (lf 1026920777309929483) (lf 101165807943712) (lf 1335431)) (node (lf 162730942472230) (lf 1035933474257109044) (lf 162730942472230) (lf 162730942472230)) (node (lf 6107619411) (lf 1130494775867523092) (lf 6107619411) (lf 6107619411)) (node (lf 3416479) (lf 101164197330952) (lf 3416479) (lf 3416479))) (node (node (lf 647199) (lf 85765396955164) (lf 1071957877524906022) (lf 647199)) (node (lf 3959873587) (lf 116560447045686) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 134703329083460) (lf 6510321693) (lf 6510321693)) (node (lf 3178801) (lf 972867688861466636) (lf 3178801) (lf 3178801))) (node (node (lf 14564139159) (lf 10469687324) (lf 127556906319946) (lf 14564139159)) (node (lf 864795044787617948) (lf 1035944469373550664) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870068535266394310) (lf 138001460740158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277151) (lf 7305703368091958116372) (lf 3277151) (lf 3277151))) (node (node (lf 4228128799) (lf 94563771777068) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715013) (lf 128658162139236) (lf 55530236715013) (lf 55530236715013)) (node (lf 2056419) (lf 7305586267904576503816) (lf 2056419) (lf 2056419)) (node (lf 85770967367708) (lf 127555698081814) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 891803996690890790) (lf 9463472261)) (node (lf 1351106279510458380) (lf 126450683002932) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510330671253) (lf 138001058545686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 1044943974328483848) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 954848888547082268) (lf 8781623047872106397734) (lf 1543675923)) (node (lf 65425170161703) (lf 136351656640566) (lf 65425170161703) (lf 65425170161703)) (node (lf 1585320401323098144) (lf 1130507971215212582) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522875) (lf 7305766414088694906892) (lf 3522875) (lf 3522875))) (node (node (lf 972878685320413320) (lf 1035922479140667432) (lf 1071984267414585406) (lf 972878685320413320)) (node (lf 7084410014100092207262) (lf 16643981384) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61030076801067) (lf 138002266046538) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457383) (lf 1044942875622146068) (lf 3457383) (lf 3457383))) (node (node (lf 53330676293663) (lf 7822257251347178405932) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687899719) (lf 1103469878763061256) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147479) (lf 6493974564656153624584) (lf 8121147479) (lf 8121147479)) (node (lf 9060286504) (lf 127553415921686) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 1237127) (lf 1026937269984591883) (lf 118759605174360) (lf 1237127)) (node (lf 7449485359) (lf 1117018059967332404) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 138001058578458) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162395) (lf 6493920523659648335884) (lf 3162395) (lf 3162395))) (node (node (lf 46732801122323) (lf 9150404801462079504412) (lf 972878686393663536) (lf 46732801122323)) (node (lf 105015642742935) (lf 12482953274) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 138001863180330) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 8781325800401094754324) (lf 3211591) (lf 3211591))) (node (node (lf 837756402579759242) (lf 1116994970222805032) (lf 1044953874362466378) (lf 837756402579759242)) (node (lf 106115691389105) (lf 128649974726742) (lf 106115691389105) (lf 106115691389105)) (node (lf 13503516619794991923246) (lf 738667313829609480) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539315) (lf 7231817313704694988822) (lf 3539315) (lf 3539315))) (node (node (lf 15235063971) (lf 1053936877918961708) (lf 15235063971) (lf 15235063971)) (node (lf 1477220814650114056) (lf 972852294155173896) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136905775325369) (lf 909817293809729544) (lf 136905775325369) (lf 136905775325369)) (node (lf 94564040146955) (lf 972878684917268506) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 548875) (lf 126453166161972) (lf 7969741125347505913888) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1116992771199516724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120959836651660) (lf 1103490769752735756) (lf 120959836651660) (lf 120959836651660)) (node (lf 1810621) (lf 7010555456314998652936) (lf 1810621) (lf 1810621))) (node (node (lf 80999653353768227677749252) (lf 1106016) (lf 1071947978161602598) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 105565330604086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189211) (lf 134705744969760) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326247) (lf 6493974566855176880140) (lf 3326247) (lf 3326247))) (node (node (lf 12282159251) (lf 10469572636) (lf 909834889216999492) (lf 12282159251)) (node (lf 105016045559963) (lf 12885606464) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208400238163494748198) (lf 138001461477438) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 7231871355800711905300) (lf 3539285) (lf 3539285))) (node (node (lf 103914654638221) (lf 737320) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 15435874394) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 7969660047360073564168) (lf 811059) (lf 811059)) (node (lf 9060401163) (lf 1044926383081701398) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1597579) (lf 102259413696523) (lf 7305793446681575456800) (lf 1597579)) (node (lf 58827831877675) (lf 6443040820) (lf 58827831877675) (lf 58827831877675)) (node (lf 116562394103954) (lf 1130507970007253012) (lf 116562394103954) (lf 116562394103954)) (node (lf 3547567) (lf 7305766411889671651336) (lf 3547567) (lf 3547567))) (node (node (lf 1433739) (lf 1116978477548240924) (lf 7453367402570055188518) (lf 1433739)) (node (lf 12282388627) (lf 12214517814) (lf 12282388627) (lf 12282388627)) (node (lf 1810589) (lf 138002266619978) (lf 1810589) (lf 1810589)) (node (lf 3375413) (lf 7231871351402665394188) (lf 3375413) (lf 3375413))) (node (node (lf 12416360585) (lf 10469720092) (lf 15570763870) (lf 12416360585)) (node (lf 35738356211759) (lf 125351037157448) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266164902) (lf 1103500669115629636) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 8781442893991406600212) (lf 3440993) (lf 3440993))) (node (node (lf 6375596059) (lf 1035922479140732972) (lf 6375596059) (lf 6375596059)) (node (lf 14295802051) (lf 136355146301546) (lf 14295802051) (lf 14295802051)) (node (lf 1859763) (lf 1044917586049024008) (lf 1859763) (lf 1859763)) (node (lf 85771235835932) (lf 855766398881218582) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 10000375941) (lf 116557292929096) (lf 108862657577002) (lf 10000375941)) (node (lf 97318390243469) (lf 6443188276) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 1103490770423824406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 8781559980984648679432) (lf 3260687) (lf 3260687))) (node (node (lf 5570224147) (lf 1026906483658752028) (lf 108863999754282) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 8633941019886220738618) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778806307) (lf 1130512369261789222) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 7969885229540465754124) (lf 3309887) (lf 3309887))) (node (node (lf 50031738724379) (lf 116553870114856) (lf 972885277960503364) (lf 50031738724379)) (node (lf 864796144030826654) (lf 1117009263874195540) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 109412288167125515646877738) (lf 138003205570648) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 891794096388620308) (lf 3457387) (lf 3457387))) (node (node (lf 10625756950164884652048) (lf 105564659515436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768226848774) (lf 137997836435464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986667575) (lf 7305631303900850290696) (lf 7986667575) (lf 7986667575)) (node (lf 9060433960) (lf 7231844337501482516506) (lf 9060433960) (lf 9060433960)))) (node (node (node (lf 40134925950981) (lf 9060434006) (lf 891817190830424126) (lf 40134925950981)) (node (lf 4228243495) (lf 16643981364) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 1130514567479771162) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293467) (lf 7305577262904345001996) (lf 3293467) (lf 3293467))) (node (node (lf 10182981046450943836164) (lf 8412553052910864777244) (lf 7453367408067613327408) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 12483035194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603345245797105732) (lf 16443572266) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236565) (lf 1116998268757737512) (lf 130857453863006) (lf 18143888236565)) (node (lf 106115557171361) (lf 136347495694422) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943847) (lf 828739306377019400) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 828750302432985110) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565667) (lf 1035922479141093420) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 137997836861448) (lf 58829979639883) (lf 58829979639883)) (node (lf 1121531563521802424) (lf 6494001586253917896712) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1116987274648551468) (lf 7969876230037792391194) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 77978150488493595035746308) (lf 425995) (lf 828759099197227040) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 102260621656116) (lf 127005338427555) (lf 127005338427555)) (node (lf 6375989319) (lf 137998105296908) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7969786148149640167432) (lf 3195139) (lf 3195139))) (node (node (lf 10537246853) (lf 15301640203) (lf 7969786164642314584102) (lf 10537246853)) (node (lf 12953460911) (lf 1035927976699035702) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357961290) (lf 16443015210) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162411) (lf 7305631306099873546252) (lf 3162411) (lf 3162411))) (node (node (lf 10134659209) (lf 8486457122796149047324) (lf 1071964475802632260) (lf 10134659209)) (node (lf 1126003273486450842) (lf 12885688384) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135805726957799) (lf 16845832286) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178841) (lf 8781397857995132813332) (lf 3178841) (lf 3178841))) (node (node (lf 8117288054694580748428) (lf 1035953265466703912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 1053967664244621408) (lf 15235342531) (lf 15235342531)) (node (lf 2056437) (lf 5682272789415183171592) (lf 2056437) (lf 2056437)) (node (lf 774704900767711243) (lf 7231916392896497319958) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 7158066364012550996100) (lf 102260621656075) (lf 8781532972581023940640) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 116554675683380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632900) (lf 134705744871444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227913) (lf 1044939576281907208) (lf 3227913) (lf 3227913))) (node (node (lf 95668115947654) (lf 6862963500321660567580) (lf 7969885243834116915238) (lf 95668115947654)) (node (lf 169332575739954) (lf 12214550582) (lf 169332575739954) (lf 169332575739954)) (node (lf 53332690001999) (lf 15570600059) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 909804095509184524) (lf 3506485) (lf 3506485))) (node (node (lf 14563942537) (lf 8486529180390187106332) (lf 7969876249829001691198) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 737352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16712016103) (lf 1130534361507938372) (lf 16712016103) (lf 16712016103)) (node (lf 3375461) (lf 972878684514615316) (lf 3375461) (lf 3375461))) (node (node (lf 10805829787) (lf 6863008545114027376684) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 138001460928574) (lf 14295801989) (lf 14295801989)) (node (lf 958565) (lf 828747002958528520) (lf 958565) (lf 958565)) (node (lf 1053928084040663068) (lf 7969876227838769135638) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 13221666949) (lf 9060483144) (lf 882802294994272304) (lf 13221666949)) (node (lf 96768634421388) (lf 737332) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106488855) (lf 134705744887830) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 127552476397576) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 7084369465202851627036) (lf 972885277557686314) (lf 12013707411)) (node (lf 105015777091751) (lf 12482838586) (lf 105015777091751) (lf 105015777091751)) (node (lf 15772459235) (lf 972868787232243750) (lf 15772459235) (lf 15772459235)) (node (lf 3408193) (lf 127552744833036) (lf 3408193) (lf 3408193))) (node (node (lf 85232590831888008332066826) (lf 136347495333928) (lf 1071984267817238596) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 1117009263874277460) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 137454927306954) (lf 16846225502) (lf 137454927306954) (lf 137454927306954)) (node (lf 3285391) (lf 1044946174157078548) (lf 3285391) (lf 3285391))) (node (node (lf 12953329823) (lf 8486457131592242069548) (lf 12953329823) (lf 12953329823)) (node (lf 126457193447558) (lf 138001058430984) (lf 126457193447558) (lf 126457193447558)) (node (lf 136356019617974) (lf 1044923083607244808) (lf 136356019617974) (lf 136356019617974)) (node (lf 126452897726504) (lf 828753601236353050) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 79791760605864921497911300) (lf 1106006) (lf 972886382169751622) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 837769592020877366) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1130534358689366042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 1044916486805815308) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 7822284264148849655836) (lf 7969885249331675054128) (lf 117108525670547)) (node (lf 12953526455) (lf 128655343566906) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 1130507971886301232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 7010483405318030360596) (lf 3490121) (lf 3490121))) (node (node (lf 10478164982626875818004) (lf 589864) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 869299194305052832) (lf 15301640278) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040927409) (lf 7969624018563054534664) (lf 16040927409) (lf 16040927409)) (node (lf 3539321) (lf 1044923084546768918) (lf 3539321) (lf 3539321))) (node (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328519692063694858) (lf 1103463281961631756) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1007707) (lf 7305658325498614562824) (lf 1007707) (lf 1007707)) (node (lf 9060286516) (lf 90170691239968) (lf 9060286516) (lf 9060286516)))))) (node (node (node (node (node (lf 155653) (lf 5771788299) (lf 972867690203643936) (lf 155653)) (node (lf 30239321546787) (lf 837769590141796404) (lf 30239321546787) (lf 30239321546787)) (node (lf 1810635) (lf 137999716286476) (lf 1810635) (lf 1810635)) (node (lf 1007709) (lf 8781397851398063046664) (lf 1007709) (lf 1007709))) (node (node (lf 221195) (lf 128652189450330) (lf 127556906156106) (lf 221195)) (node (lf 1071961176731410598) (lf 9150422830154240180278) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 66526963769417) (lf 138001058627616) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 1044917586317459468) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 8486367050803601473564) (lf 1044953872617635888) (lf 954848892909928580)) (node (lf 1531963) (lf 1035933474257174592) (lf 1531963) (lf 1531963)) (node (lf 1099005867796758692) (lf 1130514568956166192) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293515) (lf 8781370836397368541204) (lf 3293515) (lf 3293515))) (node (node (lf 88521223397517) (lf 14227767336) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 128649974775898) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 5903624711100845686792) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 972867689532555286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597573) (lf 954863182198259723) (lf 891813892027105312) (lf 1597573)) (node (lf 1035927981531652230) (lf 105559156588596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 891813890416492552) (lf 3285391) (lf 3285391))) (node (node (lf 647185) (lf 15704342539) (lf 972878685722574886) (lf 647185)) (node (lf 3959857203) (lf 8486457137089800208438) (lf 3959857203) (lf 3959857203)) (node (lf 6241869909) (lf 12349374587) (lf 6241869909) (lf 6241869909)) (node (lf 3326251) (lf 792723703766319116) (lf 3326251) (lf 3326251))) (node (node (lf 14563942551) (lf 1026906483659030556) (lf 1071965575314260038) (lf 14563942551)) (node (lf 12953559213) (lf 136352327729216) (lf 12953559213) (lf 12953559213)) (node (lf 128108608413863) (lf 1130512370872401982) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 127553281277972) (lf 3440987) (lf 3440987))) (node (node (lf 1302559) (lf 819749693805723692) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 15704342624) (lf 46734143692867) (lf 46734143692867)) (node (lf 2023651) (lf 6493929528659879837704) (lf 2023651) (lf 2023651)) (node (lf 837755301926486044) (lf 909828289865531414) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1409392645) (lf 1053944574500093963) (lf 127554087010336) (lf 1409392645)) (node (lf 26941055131661) (lf 6040502324) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1130494776001740822) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 8633850931400998748188) (lf 8781559997477323096102) (lf 3288473609)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (node (lf 1585320401457348696) (lf 1130500274633703462) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522871) (lf 1044931879968833548) (lf 3522871) (lf 3522871))) (node (node (lf 972878685320429716) (lf 128653330300956) (lf 972881979425620030) (lf 972878685320429716)) (node (lf 106115691372703) (lf 15301640264) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030211084331) (lf 138004280164422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539301) (lf 7305793440084505690132) (lf 3539301) (lf 3539301))) (node (node (lf 12819095703) (lf 8486322023603420708908) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 1103464381204840456) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007253) (lf 738678308946051080) (lf 2007253) (lf 2007253)) (node (lf 9060122664) (lf 1044943975268007958) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 319495) (lf 116557292945492) (lf 107764488896580) (lf 319495)) (node (lf 3288719403) (lf 786484) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 1130494776270176282) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 738671712144621580) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 819740900531290140) (lf 855785096081817648) (lf 14161240211)) (node (lf 135802102669463) (lf 102260621885498) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007331) (lf 138000520839210) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 7453160227091591118868) (lf 3178821) (lf 3178821))) (node (node (lf 102814874558611) (lf 12214255656) (lf 8781623065464292442182) (lf 102814874558611)) (node (lf 106115691421881) (lf 126458065109076) (lf 106115691421881) (lf 106115691421881)) (node (lf 1639370194860933164) (lf 5534653800828964536328) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391859) (lf 127553281703956) (lf 3391859) (lf 3391859))) (node (node (lf 10699552943005631823907) (lf 11543429164) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 48933166964745) (lf 1130512367248523272) (lf 48933166964745) (lf 48933166964745)) (node (lf 206716307144792) (lf 101166076723208) (lf 206716307144792) (lf 206716307144792)) (node (lf 94561490010123) (lf 882806692369694746) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 548871) (lf 9328918580) (lf 828753601639006240) (lf 548871)) (node (lf 30239724199971) (lf 100061598367796) (lf 30239724199971) (lf 30239724199971)) (node (lf 1810629) (lf 138001058463756) (lf 1810629) (lf 1810629)) (node (lf 2056381) (lf 909801896485928968) (lf 2056381) (lf 2056381))) (node (node (lf 1269899) (lf 1138778) (lf 15570600030) (lf 1269899)) (node (lf 26941055115281) (lf 864791189785149494) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711885013) (lf 1130512368859136032) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 7231817308207136849932) (lf 3227943) (lf 3227943))) (node (node (lf 10256777044238822162438) (lf 85768350007324) (lf 972881985465417790) (lf 10256777044238822162438)) (node (lf 11585104751532957909034) (lf 116561118134336) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 61029808136231) (lf 134705745100848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 747678904822841364) (lf 3424597) (lf 3424597))) (node (node (lf 103914386186381) (lf 136347495612456) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644392003) (lf 15301640282) (lf 6644392003) (lf 6644392003)) (node (lf 1007699) (lf 828743704423596040) (lf 1007699) (lf 1007699)) (node (lf 3539325) (lf 7305658333195195957270) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597575) (lf 1035927978913873974) (lf 127555698163744) (lf 1597575)) (node (lf 162730472685576) (lf 12885426228) (lf 162730472685576) (lf 162730472685576)) (node (lf 6107586627) (lf 137998641741844) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 127555697967112) (lf 3449251) (lf 3449251))) (node (node (lf 647215) (lf 85767678656540) (lf 7305766428382346068006) (lf 647215)) (node (lf 3691405347) (lf 100062001283126) (lf 3691405347) (lf 3691405347)) (node (lf 6241820701) (lf 138001863966788) (lf 6241820701) (lf 6241820701)) (node (lf 3244337) (lf 127554355822604) (lf 3244337) (lf 3244337))) (node (node (lf 10805747849) (lf 85768350154780) (lf 118759604600920) (lf 10805747849)) (node (lf 1564735) (lf 1117009263874179144) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 138004280098878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 7453277320681902964756) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 94564040212524) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 136354743648356) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056403) (lf 7453160220494521352200) (lf 2056403) (lf 2056403)) (node (lf 85767678558219) (lf 1071957876451164182) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 10000343173) (lf 105562176667712) (lf 972868789983707174) (lf 10000343173)) (node (lf 1351139265060642858) (lf 128649974693940) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 9003002018649834406084) (lf 1130507970141470742) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 8781541966586139164680) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 85767678754844) (lf 127554489663526) (lf 1812111379)) (node (lf 65425170161687) (lf 864793387868880954) (lf 65425170161687) (lf 65425170161687)) (node (lf 1859683) (lf 1103489671985922086) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 1044939576550342668) (lf 3162431) (lf 3162431))) (node (node (lf 1269787) (lf 11543085096) (lf 7969885260326791331908) (lf 1269787)) (node (lf 864796144299327662) (lf 116554675699796) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61030076604459) (lf 138004280197194) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539303) (lf 8781532965983954173972) (lf 3539303) (lf 3539303))) (node (node (lf 53330676293661) (lf 837764094731173932) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 1130491476527284232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147447) (lf 828750301493461000) (lf 8121147447) (lf 8121147447)) (node (lf 116557292929064) (lf 6125039693076896153626) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1368199) (lf 1035944471588290644) (lf 12349374558) (lf 1368199)) (node (lf 3154468903) (lf 15301640244) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 1130507970409906202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 828743704692031500) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 100066027552796) (lf 127555698294832) (lf 46732801187861)) (node (lf 135802505322647) (lf 1035930175722438714) (lf 135802505322647) (lf 135802505322647)) (node (lf 59930162520133) (lf 138001997414442) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 828747003763834900) (lf 3227975) (lf 3227975))) (node (node (lf 837755303000948874) (lf 12482723880) (lf 1071984268219891786) (lf 837755303000948874)) (node (lf 106115691389089) (lf 737366) (lf 106115691389089) (lf 106115691389089)) (node (lf 1648378493627121710) (lf 6124949611188743929864) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3252619) (lf 7305604289999667413014) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 1116987273641672748) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188665352) (lf 1103500665089097736) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 136904835801273) (lf 972867688593031176) (lf 136904835801273) (lf 136904835801273)) (node (lf 1035922481624170540) (lf 101165405290522) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 286739) (lf 136348502523956) (lf 1044926383752790048) (lf 286739)) (node (lf 88859811120682653817520134) (lf 12214255668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1130512367516958732) (lf 5302214727) (lf 5302214727)) (node (lf 137455329837244) (lf 7231916385199915925512) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 9887580933094851559428) (lf 786443) (lf 828759099599880230) (lf 9887580933094851559428)) (node (lf 11215908654132681342992) (lf 954863182198407222) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905995) (lf 138004279853088) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408169) (lf 828750301761896460) (lf 3408169) (lf 3408169))) (node (node (lf 12282224791) (lf 954848888681562140) (lf 972885284000301124) (lf 12282224791)) (node (lf 1126004373065261234) (lf 1053947873035239488) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407277777123) (lf 134703463465030) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359063) (lf 7305658332095684329492) (lf 3359063) (lf 3359063))) (node (node (lf 103914386137229) (lf 126450683084840) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 15704342618) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 666607517949919240) (lf 679987) (lf 679987)) (node (lf 9060483083) (lf 101165136429078) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 1335443) (lf 954865381221548043) (lf 7453367399271520305184) (lf 1335443)) (node (lf 32438747488291) (lf 126450682888244) (lf 32438747488291) (lf 32438747488291)) (node (lf 1744981) (lf 1103489670777962516) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 7453340364479616499720) (lf 3383707) (lf 3383707))) (node (node (lf 1302663) (lf 10469310492) (lf 7969876236634862157862) (lf 1302663)) (node (lf 12550824099) (lf 100062001315894) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 134704671260760) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 7305658327697637818380) (lf 3391797) (lf 3391797))) (node (node (lf 14563844233) (lf 1035913683048071196) (lf 130854232637534) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 136347495612488) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870067985174806694) (lf 138001863393348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 882806691967041556) (lf 3490145) (lf 3490145))) (node (node (lf 4228112407) (lf 1053936877918650412) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 137999045009434) (lf 15369543875) (lf 15369543875)) (node (lf 1728691) (lf 8781325793804024987656) (lf 1728691) (lf 1728691)) (node (lf 1026906486007955484) (lf 1044939577221431318) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 11074117765) (lf 116553870278667) (lf 111061680865322) (lf 11074117765)) (node (lf 103915728511117) (lf 126450683035700) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834291348) (lf 1130512368188047382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 972852292611670024) (lf 3293455) (lf 3293455))) (node (node (lf 5570256915) (lf 1035913683047710748) (lf 118759604551722) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 105565599039546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 1130514568285077542) (lf 7181492323) (lf 7181492323)) (node (lf 3326271) (lf 1044943974596919308) (lf 3326271) (lf 3326271))) (node (node (lf 50031738740763) (lf 5771788328) (lf 1044953873959813188) (lf 50031738740763)) (node (lf 860289795624386718) (lf 14227783764) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 109412288176132714901618730) (lf 134705745428568) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342701) (lf 1044943975133790228) (lf 3342701) (lf 3342701))) (node (node (lf 10625756967207516225552) (lf 1035922479140896812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 1103478674856214536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130791) (lf 7453205256490795139080) (lf 16712130791) (lf 16712130791)) (node (lf 6040125451) (lf 7305631313796454940698) (lf 6040125451) (lf 6040125451)))) (node (node (node (lf 40134926016521) (lf 9060483158) (lf 972885282658123844) (lf 40134926016521)) (node (lf 7449468967) (lf 7084387493895012302902) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603593) (lf 1130522264061280282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 7453151215494289850380) (lf 3326235) (lf 3326235))) (node (node (lf 10182981059645083369476) (lf 8633913981795782049820) (lf 7969876242132420296752) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 125356808634426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603345246266892356) (lf 16846225450) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3375433) (lf 6125039689778361270292) (lf 3375433) (lf 3375433))) (node (node (lf 18143888236557) (lf 12885426216) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 786518) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 7231844335302459260950) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 11543511084) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 134705744773128) (lf 58829979607107) (lf 58829979607107)) (node (lf 1121530463204868280) (lf 828753600028393480) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 11543830572) (lf 7969885237237047148570) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1106053) (lf 1138740) (lf 7231916398394055458848) (lf 1106053)) (node (lf 127005875298467) (lf 102261024309300) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 134705744805900) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 1044931879700398088) (lf 3219847) (lf 3219847))) (node (node (lf 11610988677) (lf 1117019160485757030) (lf 855785095410728998) (lf 11610988677)) (node (lf 12953460909) (lf 1116992771199664182) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961242) (lf 16845668394) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 7453205258689818394636) (lf 3195179) (lf 3195179))) (node (node (lf 12416376981) (lf 8634031075386093895708) (lf 909835988728627270) (lf 12416376981)) (node (lf 1126004372998078618) (lf 8486529200181396406336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 131407277777095) (lf 16443572408) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 792714901499232276) (lf 3277145) (lf 3277145))) (node (node (lf 8117414157133615939732) (lf 15301640232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 1117018059967332448) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 5903633718300100444168) (lf 2007267) (lf 2007267)) (node (lf 774704907143184412) (lf 7305703369191469744150) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1089541) (lf 102263910252602) (lf 7969885240535582031904) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1026937269984591924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 1130534358286712852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260681) (lf 8781505937789120135176) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 7822194192156302082076) (lf 891803991993270310) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1026920777310273590) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12913153249393756454942) (lf 16846225572) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 828759097855049740) (lf 3522869) (lf 3522869))) (node (node (lf 14564139169) (lf 8634103132980131954716) (lf 1044942878440718398) (lf 14564139169)) (node (lf 106115691405495) (lf 125351037239368) (lf 106115691405495) (lf 106115691405495)) (node (lf 16712016101) (lf 1130514570432561222) (lf 16712016101) (lf 16712016101)) (node (lf 3391845) (lf 101165002637332) (lf 3391845) (lf 3391845))) (node (node (lf 10805829783) (lf 7084369473998944649260) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 138002266234954) (lf 15369543813) (lf 15369543813)) (node (lf 958549) (lf 7231817306008113594376) (lf 958549) (lf 958549)) (node (lf 1116978478555529244) (lf 1044942875756363798) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 13221798021) (lf 126452897726536) (lf 891809494249029680) (lf 13221798021)) (node (lf 103365905588364) (lf 125351037239348) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232641470535) (lf 138004279771158) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227925) (lf 1071984263790706696) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 819740898920677404) (lf 127556502716458) (lf 14161191059)) (node (lf 105015777091735) (lf 8412670162993851039802) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 137999850127398) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 6124994653782087483412) (lf 3440961) (lf 3440961))) (node (node (lf 85232590957989897477251082) (lf 426024) (lf 7969903275824812474438) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 14227865684) (lf 175926223028272) (lf 175926223028272)) (node (lf 137454725906634) (lf 138004682096734) (lf 137454725906634) (lf 137454725906634)) (node (lf 3309935) (lf 8781559987581718446100) (lf 3309935) (lf 3309935))) (node (node (lf 12953329821) (lf 116559775957036) (lf 12953329821) (lf 12953329821)) (node (lf 15436669062) (lf 1130507969201946632) (lf 15436669062) (lf 15436669062)) (node (lf 2039929) (lf 8781370829800298774536) (lf 2039929) (lf 2039929)) (node (lf 128651921014824) (lf 7231871359099246788634) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 9740205152083120300038) (lf 704523) (lf 108862657773638) (lf 9740205152083120300038)) (node (lf 16040468655) (lf 837769592289312822) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 137999716450336) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 8781316788803793485836) (lf 3490077) (lf 3490077))) (node (node (lf 10537312389) (lf 864776896133988380) (lf 891809489551409200) (lf 10537312389)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108474179749) (lf 1103489672657010736) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 7231844334202947633172) (lf 3162443) (lf 3162443))) (node (node (lf 10478164982626875817996) (lf 116554004594728) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869298094524989600) (lf 15435874390) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1958065) (lf 630578720930889736) (lf 1958065) (lf 1958065)) (node (lf 3187075) (lf 747687708163620886) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 126455380754476) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1130484879725854732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007675) (lf 7453232278088559411208) (lf 1007675) (lf 1007675)) (node (lf 4832264203) (lf 792723705108496416) (lf 4832264203) (lf 4832264203)))))) (node (node (node (node (node (lf 286725) (lf 6040223755) (lf 90170691665952) (lf 286725)) (node (lf 30239724216359) (lf 864791188308672564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663117) (lf 1130494775330652172) (lf 1663117) (lf 1663117)) (node (lf 893021) (lf 792708304429465608) (lf 893021) (lf 893021))) (node (node (lf 352267) (lf 136348502523994) (lf 118758262423640) (lf 352267)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565960) (lf 1130507970812559392) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277089) (lf 693631311247785996) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 9150449837458353291292) (lf 882809992917844030) (lf 1237015)) (node (lf 34638576115739) (lf 12885491776) (lf 34638576115739) (lf 34638576115739)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 101166076821524) (lf 3342667) (lf 3342667))) (node (node (lf 103914654638235) (lf 6040502312) (lf 103914654638235) (lf 103914654638235)) (node (lf 5570617411) (lf 136347495694426) (lf 5570617411) (lf 5570617411)) (node (lf 974931) (lf 738671711876186120) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 127554355904534) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138823) (lf 100064618528822) (lf 909828290536620064) (lf 1138823)) (node (lf 8486322024707295297670) (lf 105559559241780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933443) (lf 1130491477332590612) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 909828288926007304) (lf 3293443) (lf 3293443))) (node (node (lf 253963) (lf 15704612970) (lf 101166210596902) (lf 253963)) (node (lf 3557187619) (lf 8634031089679745056822) (lf 3557187619) (lf 3557187619)) (node (lf 6241869853) (lf 16845832356) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 101166076755980) (lf 3391789) (lf 3391789))) (node (node (lf 12416376969) (lf 1035913683047989276) (lf 972888582535184458) (lf 12416376969)) (node (lf 12953559197) (lf 116554004594760) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 1130514569895690302) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 828759098391920660) (lf 3490139) (lf 3490139))) (node (node (lf 2214846491) (lf 94562832252972) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 16643981408) (lf 55530236715075) (lf 55530236715075)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635)) (node (lf 954848891969896476) (lf 972878684648833046) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 4630618117) (lf 12483354682) (lf 1071984265401319456) (lf 4630618117)) (node (lf 59926672416811) (lf 6443155508) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112149942421) (lf 137998775959574) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7969885227341442498568) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 94568469331996) (lf 972868785286086694) (lf 3288604689)) (node (lf 30239992635415) (lf 126456051843126) (lf 30239992635415) (lf 30239992635415)) (node (lf 12986944728738600517664) (lf 134702523793446) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 891813890684928012) (lf 3359035) (lf 3359035))) (node (node (lf 972878684649324680) (lf 136349911810076) (lf 1044953873557159998) (lf 972878684649324680)) (node (lf 105015911309487) (lf 15435874376) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930564976683) (lf 1130534361642156102) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359079) (lf 7453367392674450538516) (lf 3359079) (lf 3359079))) (node (node (lf 855771900802187414) (lf 100067101294636) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 47834058006599) (lf 1130485978969063432) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023543) (lf 6125039683181291503624) (lf 2023543) (lf 2023543)) (node (lf 100064618266664) (lf 972859989193064470) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 581639) (lf 116554004594699) (lf 108864000524358) (lf 581639)) (node (lf 3288719399) (lf 1035953265466703924) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907479) (lf 137999044395034) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 8486322014807327686684) (lf 882806693846089776) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1026922976333447226) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772442819) (lf 16845832234) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 675621314274443284) (lf 3195205) (lf 3195205))) (node (node (lf 6862900449933387776138) (lf 102260353220648) (lf 127556637147206) (lf 6862900449933387776138)) (node (lf 106115691421873) (lf 128657088397396) (lf 106115691421873) (lf 106115691421873)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 1071984264596013076) (lf 3424627) (lf 3424627))) (node (node (lf 11208532131) (lf 94564443177004) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1103492968507588616) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905775456473) (lf 855774098281185288) (lf 136905775456473) (lf 136905775456473)) (node (lf 837764092583575563) (lf 891813891624452122) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 155659) (lf 125351036878859) (lf 7231871362397781671968) (lf 155659)) (node (lf 56628540137507) (lf 100062001020980) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613965) (lf 1130507969470382092) (lf 1613965) (lf 1613965)) (node (lf 2007261) (lf 972852292208640008) (lf 2007261) (lf 2007261))) (node (node (lf 1663115) (lf 126452897726560) (lf 130857454305390) (lf 1663115)) (node (lf 35737416572945) (lf 8486367065097252634678) (lf 35737416572945) (lf 35737416572945)) (node (lf 16644776148) (lf 1130514567882424352) (lf 16644776148) (lf 16644776148)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044239291965446) (lf 1035913683047874588) (lf 127556101013566) (lf 10256777044239291965446)) (node (lf 11585104751532957909018) (lf 105559559422016) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13208400242012121219142) (lf 138004279984176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 6494001592850987663380) (lf 3473749) (lf 3473749))) (node (node (lf 121506572230797) (lf 704552) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 1053968763756265562) (lf 13356277955) (lf 13356277955)) (node (lf 1007667) (lf 7305577260705321746440) (lf 1007667) (lf 1007667)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 1116992772206690358) (lf 1071957877122252832) (lf 1204363)) (node (lf 162730942472200) (lf 116553870278708) (lf 162730942472200) (lf 162730942472200)) (node (lf 14295916739) (lf 1130500273425743892) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023))) (node (node (lf 81605370723245044590002182) (lf 85768349745180) (lf 1044939578295173158) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 1026920777310191670) (lf 12550856883) (lf 12550856883)) (node (lf 1810645) (lf 138001998184518) (lf 1810645) (lf 1810645)) (node (lf 3260721) (lf 6494001588452941152268) (lf 3260721) (lf 3260721))) (node (node (lf 12416458901) (lf 1053928081825939484) (lf 127557845844056) (lf 12416458901)) (node (lf 35738356244535) (lf 14227767368) (lf 35738356244535) (lf 35738356244535)) (node (lf 8781695141208057757862) (lf 1130534361105285182) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 7969786154746709934100) (lf 3375457) (lf 3375457))) (node (node (lf 2080595991) (lf 94564442865708) (lf 2080595991) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 128658296356966) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056371) (lf 7969669054559328321544) (lf 2056371) (lf 2056371)) (node (lf 85770967400476) (lf 7305766419586253045782) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 11074084997) (lf 1116998269764829248) (lf 127554490236966) (lf 11074084997)) (node (lf 1351139264859291660) (lf 136347495612468) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9003002018649834406036) (lf 1103489670912180246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 7969903241739952013320) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 85767947190300) (lf 101166881308714) (lf 1812127763)) (node (lf 65424633159703) (lf 864793389076840506) (lf 65424633159703) (lf 65424633159703)) (node (lf 6913040483) (lf 1130511269750145062) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 7305793435686459179020) (lf 3244351) (lf 3244351))) (node (node (lf 32437539397651) (lf 102258474123304) (lf 1044943978355015748) (lf 32437539397651)) (node (lf 864796144299327646) (lf 1026937269984608340) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 58830516477995) (lf 1130534361910591562) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 7453376399873705295892) (lf 3391851) (lf 3391851))) (node (node (lf 53330676293649) (lf 9150422824656682041388) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 137999716253704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 7010483398720960593928) (lf 7986798679) (lf 7986798679)) (node (lf 116553870016523) (lf 828750302701420570) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 15570763940) (lf 1630343)) (node (lf 4228243499) (lf 15435874356) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 1130511268944838682) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 7010429357724455305228) (lf 3244315) (lf 3244315))) (node (node (lf 46732801122309) (lf 7822257242551085383708) (lf 1044939578966261808) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 1053944574500356154) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134604257418382426180) (lf 138002265882666) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260743) (lf 7010456383720266088468) (lf 3260743) (lf 3260743))) (node (node (lf 837756402512576650) (lf 105558888153128) (lf 127557845106776) (lf 837756402512576650)) (node (lf 106115691323553) (lf 125351037239382) (lf 106115691323553) (lf 106115691323553)) (node (lf 1648378493358686254) (lf 630578717441228808) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3375481) (lf 693636812295585814) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 11543461932) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188648968) (lf 972852294557827080) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1121531563521933528) (lf 90169081053192) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 1053936879865249836) (lf 855768597904474138) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 548883) (lf 425991) (lf 891800691847544864) (lf 548883)) (node (lf 88859811120685952419553286) (lf 954865381221548084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 1130514566540247052) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 7305703361494888349704) (lf 3162371) (lf 3162371))) (node (node (lf 9887652990688889487364) (lf 1035953267681312868) (lf 7231916401692590342182) (lf 9887652990688889487364)) (node (lf 11215908654132681310224) (lf 100061330079798) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909905947) (lf 1130534359092019232) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457321) (lf 7010483400919983849484) (lf 3457321) (lf 3457321))) (node (node (lf 819742003734659206) (lf 954848888949997596) (lf 107764488323140) (lf 819742003734659206)) (node (lf 9224227824150620029082) (lf 12885639232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608643271) (lf 138001998348358) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 7453232284685629177876) (lf 3424599) (lf 3424599))) (node (node (lf 121506572181645) (lf 136347495694376) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 16643981402) (lf 13624729795) (lf 13624729795)) (node (lf 111830139851395718072385586) (lf 1044916486537379848) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 136348502523915) (lf 882787994900447254) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1597587) (lf 102263641784378) (lf 7969876233336327274528) (lf 1597587)) (node (lf 58827026554915) (lf 589876) (lf 58827026554915) (lf 58827026554915)) (node (lf 46734814781461) (lf 1130514567077117972) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 7969849198544423469064) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 774704901304713244) (lf 1044942876830105638) (lf 1433735)) (node (lf 12550824083) (lf 1026920777310224438) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034767) (lf 16845668446) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 7453232280287582666764) (lf 3424565) (lf 3424565))) (node (node (lf 14564139157) (lf 1116978477548699676) (lf 130857454469230) (lf 14564139157)) (node (lf 11732417495893935505438) (lf 704584) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15638257893) (lf 134705745264708) (lf 15638257893) (lf 15638257893)) (node (lf 3514795) (lf 891813891221798932) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1116987273641361452) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 137999850315814) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224480056518695862450) (lf 5903651732698609958920) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1026906483658555403) (lf 7305793441184017317910) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 13221601413) (lf 9060401224) (lf 118758262374442) (lf 13221601413)) (node (lf 103915460010125) (lf 128649974726708) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 1130514567211335702) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 1044953869933281288) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 10469408796) (lf 12348801066) (lf 10134659219)) (node (lf 101717107957927) (lf 954865381221662778) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913024067) (lf 972868786829590566) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 972854491634925580) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 6040223784) (lf 8781623064364780814404) (lf 50031738707987)) (node (lf 1581121) (lf 14227816532) (lf 1581121) (lf 1581121)) (node (lf 1126030764498763978) (lf 138004280311896) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3162479) (lf 8781541973183208931348) (lf 3162479) (lf 3162479))) (node (node (lf 10805829789) (lf 11543314476) (lf 10805829789) (lf 10805829789)) (node (lf 13356253318) (lf 1130500272620437512) (lf 13356253318) (lf 13356253318)) (node (lf 16712130743) (lf 7969714090555602108424) (lf 16712130743) (lf 16712130743)) (node (lf 9060483112) (lf 101166076870682) (lf 9060483112) (lf 9060483112)))) (node (node (node (lf 9740061023700435124228) (lf 126452897726550) (lf 127556503502916) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 837769591081353270) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 137999044821018) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389))) (node (node (lf 10537312403) (lf 102265050841116) (lf 1044942877501194288) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8634112156672061128762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474425541) (lf 138004682096682) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408201) (lf 720657307058569236) (lf 3408201) (lf 3408201))) (node (node (lf 15944730714125) (lf 6443040808) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118384) (lf 1035953265466703958) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407344877742) (lf 7305541231908302716936) (lf 131407344877742) (lf 131407344877742)) (node (lf 3473785) (lf 7305631311597431685142) (lf 3473785) (lf 3473785))) (node (node (lf 94569074278532) (lf 8486529189186280128556) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 138004279656456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056315) (lf 7010510420318724866056) (lf 2056315) (lf 2056315)) (node (lf 11543085067) (lf 972862188216320026) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1138821) (lf 864791188308672523) (lf 7305703374689027883040) (lf 1138821)) (node (lf 819750800901554310) (lf 1035930175722176564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 138004279689228) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 8781442887394336833544) (lf 3227907) (lf 3227907))) (node (node (lf 11611119757) (lf 15436144742) (lf 882806693175001126) (lf 11611119757)) (node (lf 105564995961004) (lf 12214403126) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584816600607743361050) (lf 134701986906160) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244331) (lf 1044923083875680268) (lf 3244331) (lf 3244331))) (node (node (lf 14563860629) (lf 9150539909450900865052) (lf 972886383511928902) (lf 14563860629)) (node (lf 12953559227) (lf 125357211287616) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777063) (lf 16846225592) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 101165002211348) (lf 3342681) (lf 3342681))) (node (node (lf 8117414157133615939724) (lf 15435874344) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 15301640288) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 738672811387830280) (lf 2007251) (lf 2007251)) (node (lf 85770967089180) (lf 1044931880639922198) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 872488965) (lf 102263641866298) (lf 891800693458386976) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1035944469373550644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726246480931749908) (lf 1130488178931875862) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 2214731789) (lf 774704903854850076) (lf 1044943976341749798) (lf 2214731789)) (node (lf 169332575739924) (lf 1035927976699232310) (lf 169332575739924) (lf 169332575739924)) (node (lf 12913148743045081579550) (lf 134706147655790) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359031) (lf 7231916387398939181068) (lf 3359031) (lf 3359031))) (node (node (lf 14564139145) (lf 125354795368476) (lf 7969885257028256448574) (lf 14564139145)) (node (lf 106115691405487) (lf 126450683084872) (lf 106115691405487) (lf 106115691405487)) (node (lf 136355080093924) (lf 1103500669249847366) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424613) (lf 127555698065428) (lf 3424613) (lf 3424613))) (node (node (lf 12819112095) (lf 7822239236948668891180) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1103458883646619656) (lf 125908377182341) (lf 125908377182341)) (node (lf 958517) (lf 7305604282303086018568) (lf 958517) (lf 958517)) (node (lf 10469212167) (lf 8781532967083465801750) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 1105927) (lf 136348502523976) (lf 972874287541846064) (lf 1105927)) (node (lf 103365704188044) (lf 126450683084852) (lf 103365704188044) (lf 103365704188044)) (node (lf 52232641470487) (lf 1130534358420930582) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162391) (lf 5534689831825006821388) (lf 3162391) (lf 3162391))) (node (node (lf 10403111059) (lf 7822239228152575868956) (lf 972886377069330474) (lf 10403111059)) (node (lf 135802505339063) (lf 8486457139288823463994) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 134705745018918) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 675621310784782356) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897410068490) (lf 837769590141796392) (lf 1044946177512521798) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 8486529211176512684116) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315742821) (lf 134706148212846) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 972858889681436692) (lf 3342703) (lf 3342703))) (node (node (lf 105563922088092) (lf 94564443144236) (lf 105563922088092) (lf 105563922088092)) (node (lf 126457193447558) (lf 1103489669972656136) (lf 126457193447558) (lf 126457193447558)) (node (lf 1693419988264583256) (lf 747687707224096776) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 136348502523944) (lf 909811792090578970) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 9195012228) (lf 125351037190155) (lf 127556637720646) (lf 9195012228)) (node (lf 12819226791) (lf 837769592691966006) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 1130494776672829472) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 738672811656265740) (lf 3522845) (lf 3522845))) (node (node (lf 14295474325) (lf 864776896402423836) (lf 1044943977012838448) (lf 14295474325)) (node (lf 16711622839) (lf 105558888218688) (lf 16711622839) (lf 16711622839)) (node (lf 1099005867797004484) (lf 1130511270421233712) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195211) (lf 7305631310497920057364) (lf 3195211) (lf 3195211))) (node (node (lf 10478164980977407000588) (lf 116554675683368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 15704342614) (lf 1597507) (lf 1597507)) (node (lf 1908913) (lf 1044912088490803208) (lf 1908913) (lf 1908913)) (node (lf 3219847) (lf 792723704437407766) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 9150638997438796218412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246211) (lf 1130485979237498892) (lf 15772246211) (lf 15772246211)) (node (lf 2056427) (lf 7969741112153366380552) (lf 2056427) (lf 2056427)) (node (lf 116557292929076) (lf 101166076919840) (lf 116557292929076) (lf 116557292929076)))))) (node (node (node (node (node (lf 548869) (lf 9328869428) (lf 127554355986464) (lf 548869)) (node (lf 56628003282983) (lf 954863182198259764) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832722117) (lf 137998104870924) (lf 14832722117) (lf 14832722117)) (node (lf 1711434936395595868) (lf 101164196904968) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 614411) (lf 737287) (lf 127557845680216) (lf 614411)) (node (lf 35737416622121) (lf 864791188845625398) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900403601495457864) (lf 1103489671583268896) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3359011) (lf 828747003226963980) (lf 3359011) (lf 3359011))) (node (node (lf 10256632915856606773254) (lf 105563585773596) (lf 891817192172601406) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 954868680561950784) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808365639) (lf 1130522265537675312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 90169886359572) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 6443155496) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 786522) (lf 6644359235) (lf 6644359235)) (node (lf 974899) (lf 6124985639985762959368) (lf 974899) (lf 974899)) (node (lf 3473789) (lf 828753600967917590) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204359) (lf 100064618610742) (lf 972878685319921696) (lf 1204359)) (node (lf 26940786663433) (lf 1026926274868150324) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933395) (lf 137999716352020) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 972878683709308936) (lf 3318163) (lf 3318163))) (node (node (lf 385055) (lf 16643981323) (lf 127555698212902) (lf 385055)) (node (lf 3557187603) (lf 9150539923744552026166) (lf 3557187603) (lf 3557187603)) (node (lf 6510321749) (lf 138001461313598) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 891802895568650252) (lf 3457325) (lf 3457325))) (node (node (lf 14563860617) (lf 1116978477548617756) (lf 111063023206474) (lf 14563860617)) (node (lf 12684992669) (lf 116554675683400) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 1130522266477199422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 7231916391796985692180) (lf 3539291) (lf 3539291))) (node (node (lf 2214846487) (lf 954857684640104492) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603)) (node (lf 954848888546885643) (lf 101165136855062) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 4630683653) (lf 12482723851) (lf 101166211170342) (lf 4630683653)) (node (lf 59926672416781) (lf 125351037157428) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307415701) (lf 1130500273559961622) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 891787499318853640) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 819740897712701468) (lf 1044953871946547238) (lf 1204243)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315872) (lf 138001058676774) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 127555697999884) (lf 3391803) (lf 3391803))) (node (node (lf 972878685320429704) (lf 94563771711528) (lf 127556100276286) (lf 972878685320429704)) (node (lf 105015911309471) (lf 15704342600) (lf 105015911309471) (lf 105015911309471)) (node (lf 61030076801099) (lf 1103500669518282826) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408231) (lf 7969876226739257507860) (lf 3408231) (lf 3408231))) (node (node (lf 1318945) (lf 7084387488397454164012) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 1130488177992351752) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147495) (lf 720650709988802568) (lf 8121147495) (lf 8121147495)) (node (lf 102263641554984) (lf 1044953870872805398) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 1122439) (lf 116554273030155) (lf 111063023779914) (lf 1122439)) (node (lf 4228259887) (lf 1053967664244621364) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 1130500273828397082) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326231) (lf 666609713483513868) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 8633895967397272535068) (lf 891813893100847152) (lf 1220629)) (node (lf 105015642841239) (lf 1116994970223034426) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442787) (lf 138001460477994) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 1044917586854330388) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 102260621656104) (lf 972888576495386698) (lf 711654513434574986)) (node (lf 106115691421857) (lf 136353669906516) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076833871) (lf 5903588682303826657288) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506547) (lf 7010456384819777716246) (lf 3506547) (lf 3506547))) (node (node (lf 12013838499) (lf 1035922479141044268) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061188665412) (lf 1130514566271811592) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 136905775456441) (lf 891802895300214792) (lf 136905775456441) (lf 136905775456441)) (node (lf 954857684640038923) (lf 909828290133966874) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 286731) (lf 126452897726516) (lf 7305658338692754096160) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1035927976698888244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1810573) (lf 1130511268005314572) (lf 1810573) (lf 1810573)) (node (lf 2007229) (lf 828759097586614280) (lf 2007229) (lf 2007229))) (node (node (lf 1155085) (lf 136348502524000) (lf 101166210170918) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 9150449851752004452406) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52233044189259) (lf 137999447474208) (lf 52233044189259) (lf 52233044189259)) (node (lf 3309863) (lf 738678309214486540) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279781031942) (lf 1116978477548503068) (lf 891820490707484740) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 1035933474257289280) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13208400242012121219110) (lf 1130534360165761072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 828753600833699860) (lf 3490133) (lf 3490133))) (node (node (lf 103914654638229) (lf 136347495645224) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1117019159478976602) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 7453151213295266594824) (lf 811091) (lf 811091)) (node (lf 85770966892555) (lf 747680007824130070) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1335435) (lf 12214919222) (lf 1044939577892519968) (lf 1335435)) (node (lf 58827026571307) (lf 5771952180) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 138001058529300) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 7231979435594699227144) (lf 3514795) (lf 3514795))) (node (node (lf 1302667) (lf 1026906483658653724) (lf 7305793449980110340134) (lf 1302667)) (node (lf 12282388643) (lf 1116992771199778870) (lf 12282388643) (lf 12282388643)) (node (lf 14832803997) (lf 134703731736650) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 828753600296828940) (lf 3309873) (lf 3309873))) (node (node (lf 14563942549) (lf 1116978477548650524) (lf 1071975470918910040) (lf 14563942549)) (node (lf 35738356244527) (lf 6443155528) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076843046387410583718) (lf 1103490773510832196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 1044931880505704468) (lf 3408225) (lf 3408225))) (node (node (lf 4228112411) (lf 1026915279751774252) (lf 4228112411) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 136354877866086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859795) (lf 675614717204676616) (lf 1859795) (lf 1859795)) (node (lf 85767946993675) (lf 7969849206241004863510) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 12349374506) (lf 13221568645)) (node (lf 103915728511141) (lf 704564) (lf 103915728511141) (lf 103915728511141)) (node (lf 9002984002601856041108) (lf 1130511268676403222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 1044946173351772168) (lf 3244303) (lf 3244303))) (node (node (lf 3422740499) (lf 85768349843484) (lf 107764488110122) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 8486367067296275890234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181475939) (lf 1103490771497566246) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 1044942875085275148) (lf 3277119) (lf 3277119))) (node (node (lf 50029725442067) (lf 105557411659816) (lf 1044946177378304068) (lf 50029725442067)) (node (lf 864796144299262110) (lf 1035944469373567060) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 109412288176133265261609034) (lf 134704670687320) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 7969885233938512265236) (lf 3441003) (lf 3441003))) (node (node (lf 10625612834976808796176) (lf 102266124582956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821732469624815622) (lf 1130494775062216712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798647) (lf 7231844327605877866504) (lf 7986798647) (lf 7986798647)) (node (lf 9060401192) (lf 7010483408616565243930) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1122313) (lf 14228185172) (lf 130854233079918) (lf 1122313)) (node (lf 7449468971) (lf 15704342580) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 1130512368456482842) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7231790286609372577804) (lf 3277083) (lf 3277083))) (node (node (lf 10182836931262867980292) (lf 837755298638151708) (lf 7305793455477668479024) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 12482986042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603345246266892386) (lf 16845094954) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3293511) (lf 7231817312605183361044) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 105559156588584) (lf 1071984269159415896) (lf 1286173)) (node (lf 106115557171377) (lf 128649974775894) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503516619794991923246) (lf 6493884492663606050824) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 738678309885575190) (lf 3408249) (lf 3408249))) (node (node (lf 1017911383462019235) (lf 1026915279752134700) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1663051) (lf 1130522262853320712) (lf 1663051) (lf 1663051)) (node (lf 1121531563521933496) (lf 127554355789832) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 1053936880133685292) (lf 7305793443383040573466) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 548899) (lf 1105972) (lf 127554086584352) (lf 548899)) (node (lf 88859811120685952352403462) (lf 102260353220660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1103500665357533196) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 7453277314084833198088) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 15301927012) (lf 7305703377987562766374) (lf 95118293049477)) (node (lf 11879702701) (lf 100062001168438) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 137999850700838) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 7231844329804901122060) (lf 3522857) (lf 3522857))) (node (node (lf 10805764245) (lf 8412670146501176623132) (lf 127556503666756) (lf 10805764245)) (node (lf 1126004373065261210) (lf 1035933474257371200) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 128108608643239) (lf 138002266783818) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 1044926382947483668) (lf 3490135) (lf 3490135))) (node (node (lf 6936696433977169445004) (lf 786472) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 1035953265466703968) (lf 14161600707) (lf 14161600707)) (node (lf 2023669) (lf 8781316786604770230280) (lf 2023669) (lf 2023669)) (node (lf 85770966990876) (lf 828759098526138390) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1597603) (lf 102260353220619) (lf 1044942876427452448) (lf 1597603)) (node (lf 58827831894059) (lf 116554004594740) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 137998642167828) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 855758702299824136) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 6715389547731715719196) (lf 8781532975879558823974) (lf 1433759)) (node (lf 837769598262853778) (lf 1116992771199811638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332690034719) (lf 16443572388) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473717) (lf 1044926382410612748) (lf 3473717) (lf 3473717))) (node (node (lf 12416458889) (lf 10469769244) (lf 7305793463174249873470) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 6443188296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904835916005) (lf 138004280148036) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539297) (lf 909828289731313684) (lf 3539297) (lf 3539297))) (node (node (lf 6375858207) (lf 11543150636) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 16845283370) (lf 15369674949) (lf 15369674949)) (node (lf 991349) (lf 738675010411118600) (lf 991349) (lf 991349)) (node (lf 1035913685262712860) (lf 7453367393773962166294) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 11074183301) (lf 9060433992) (lf 101166882258992) (lf 11074183301)) (node (lf 103365905588388) (lf 136347495645236) (lf 103365905588388) (lf 103365905588388)) (node (lf 52232775720983) (lf 137998776385558) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 8781623031379431981064) (lf 3178773) (lf 3178773))) (node (node (lf 10403094675) (lf 6863008536317934354460) (lf 15570763818) (lf 10403094675)) (node (lf 101717107957911) (lf 102261024423994) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504023779) (lf 1103500667102363686) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 1044953870201716748) (lf 3375425) (lf 3375425))) (node (node (lf 85231410240267290920763402) (lf 6442876968) (lf 127556502929476) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1026937269984690260) (lf 35738356162593) (lf 35738356162593)) (node (lf 137454927306978) (lf 1130534362850115672) (lf 137454927306978) (lf 137454927306978)) (node (lf 3244399) (lf 7969903248337021779988) (lf 3244399) (lf 3244399))) (node (node (lf 106113677910173) (lf 954857684774584364) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457193447558) (lf 134702523547656) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781943) (lf 720650713478463496) (lf 16577781943) (lf 16577781943)) (node (lf 125353386082344) (lf 891802896508174362) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523990) (lf 909835987386449990) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 7822257256844736544822) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 138004279803930) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391773) (lf 666609716973174796) (lf 3391773) (lf 3391773))) (node (node (lf 14295408787) (lf 864776895194464284) (lf 8781532981377116962864) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 126456320278586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425509) (lf 138001058758704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457353) (lf 828750302298767380) (lf 3457353) (lf 3457353))) (node (node (lf 18143888187405) (lf 136347495497768) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118368) (lf 1117018059967332438) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1958121) (lf 7453115184498247565320) (lf 1958121) (lf 1958121)) (node (lf 3506553) (lf 7969714098252183502870) (lf 3506553) (lf 3506553))) (node (node (lf 125355869642914) (lf 9150611975841031946284) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175328513094792527882) (lf 1130534357481406472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1007723) (lf 7231871349203642138632) (lf 1007723) (lf 1007723)) (node (lf 100064618266676) (lf 747687708834709536) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 1204357) (lf 100064618414134) (lf 1044931881311010848) (lf 1204357)) (node (lf 1035923583015338118) (lf 12482723892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 855785093397463048) (lf 3252619) (lf 3252619))) (node (node (lf 774704907278172292) (lf 15435874315) (lf 891813892429758502) (lf 774704907278172292)) (node (lf 1466419) (lf 954863182332723254) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 138000521789488) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 747687707492532236) (lf 3260715) (lf 3260715))) (node (node (lf 10805764233) (lf 116558702215196) (lf 108863999950918) (lf 10805764233)) (node (lf 12685107373) (lf 126456722931776) (lf 12685107373) (lf 12685107373)) (node (lf 135805324288199) (lf 138004682702958) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359067) (lf 882786895388819476) (lf 3359067) (lf 3359067))) (node (node (lf 8117414155484147122316) (lf 15704342568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 1117019159478976608) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007219) (lf 6124994647185017716744) (lf 2007219) (lf 2007219)) (node (lf 819740903148535836) (lf 882806692101259286) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 1044943975939096608) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1117009263874179124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400518164) (lf 1130491477466808342) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 774704904257503260) (lf 7969903258232626429990) (lf 3288473613)) (node (lf 1499191) (lf 1116992771199860790) (lf 1499191) (lf 1499191)) (node (lf 53332690051105) (lf 138004682539118) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 7305703363693911605260) (lf 3408183) (lf 3408183))) (node (node (lf 828750302433935496) (lf 8634112140179386712092) (lf 891817186132803646) (lf 828750302433935496)) (node (lf 106115691405471) (lf 136347495694408) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925227) (lf 138001997611078) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 1071957876316946452) (lf 3457381) (lf 3457381))) (node (node (lf 10671579287) (lf 819749695953223724) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1130480481410842632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053)) (node (lf 10469212171) (lf 7969885235038023893014) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 73735) (lf 1105992) (lf 127555161325616) (lf 73735)) (node (lf 846773498580074636) (lf 128649974775860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 47834326425623) (lf 1130491477735243802) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 5682263784414951669772) (lf 3211543) (lf 3211543))) (node (node (lf 12013723795) (lf 819740899860201500) (lf 127556636950570) (lf 12013723795)) (node (lf 101717107859607) (lf 8634031091878768312378) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772475619) (lf 138004279902246) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 828744804740546580) (lf 3522881) (lf 3522881))) (node (node (lf 87421711769747) (lf 100061329932328) (lf 972886377472131142) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 125358553464916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7315742765) (lf 138004683096174) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 1044953870738587668) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 1035922479141011500) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 1130511267736879112) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161204) (lf 90169080627208) (lf 206716307161204) (lf 206716307161204)) (node (lf 1105960) (lf 828759098794573850) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1138699) (lf 126452897726554) (lf 1071965573972082758) (lf 1138699)) (node (lf 16040452263) (lf 8486340043499488362550) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 137999447048224) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 7231799293808627335180) (lf 3178785) (lf 3178785))) (node (node (lf 14295408773) (lf 864776896805077020) (lf 7969903263730184568880) (lf 14295408773)) (node (lf 16711688377) (lf 105559156654144) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 1103490772168654896) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244363) (lf 7453205263087864905748) (lf 3244363) (lf 3244363))) (node (node (lf 10478164982626875768844) (lf 1035944469373550632) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4765294659) (lf 16643981398) (lf 4765294659) (lf 4765294659)) (node (lf 15973810352) (lf 5534689829625983565832) (lf 15973810352) (lf 15973810352)) (node (lf 3375485) (lf 101166076837910) (lf 3375485) (lf 3375485))) (node (node (lf 125355869642884) (lf 128654404042796) (lf 125355869642884) (lf 125355869642884)) (node (lf 128656485138570) (lf 1130488178260787212) (lf 128656485138570) (lf 128656485138570)) (node (lf 2056379) (lf 747672311242735624) (lf 2056379) (lf 2056379)) (node (lf 116553870114827) (lf 855774099891798048) (lf 116553870114827) (lf 116553870114827)))))))
set_option maxRecDepth 524288 in
private def p35268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484c67a8263010a17fc1a58355039e19fc30b864b015a48ce9018d5aa46308dc3168cf5243e09f467082511a1e098c2ff834d06960d54919434d846e18b41288d0f044e33d40f08263057e48c41a652438ef61a2290fc1c7046e18b4128860b0bfe0d4c1a782f906f508de11b80af243d08de60f862d248e48ec64a80bd04f20204305860919ea490c90f80b3038607046ad8c5d18f206740b980cd00c2480c90985fd0f7202b41358ce1043a0afc083865f0c3619ac0ab82371285487e316924704f217fc90f52438c5a491c13c85ff2486487e90f834ea487307c316924724763254019923518f205cc67a860b04ba0794670826b00c600dc05e9213010217f40e183ff1ab631746a69203019a125c92152498efa19aa923c60b04b549163bd86e6a4870564056866b0e031df4326400b82b219ac337861b0c46193438080ad00160fd291dc1bd0bfe09e41b6834e8c5b18b468f47b9819a018491d47a38c1618242ff85fd0112022c0ce87b904621e8a920c1cf015a482433f523f8bfe48e60458168a40f481c0b98089183d48b61a9827906f547f62d685a100d201ac17991fc8c5b48b491b862d1a1e0da414e52378bfe06f41b5834e8c5b33d43168cbf0486307c0298089245a325491b8bf7247205bc04f523980be03149098263010a48e40e181c11ab6317463c9203247b0334056923b8c96193432786170c36187c33f866b0cc207440ac84b3021148e613185ff06a60d3c16c83552466338291bc0530112182c30481f5013e00cc098819b246b07048f8522d8c5a33d430586090bfe02c405b826104fa09e46708d0f048632fc60f8053013e05bc916834b06aa0dac64a923317ee07d4098803323e2066a919c227018a484c0e786850c461ab414a522d816233d431682791a1e32fc1218c1f00a6027c13e8ce103c2098405b82bf05b648b462e523180c6083c34486170c6a030c9099231000601d2916c05303ea00cc8f88c79035a0334916923102622fda918c063044e041c107922f8cc61d64346522d98f203340d680630c16182461d819b026e2fdc01f8227018648ae083807524531974913c77b0c6948963be86588c5b18b40fb8cbea4470dac68f52218f1a1d8290fc3691a3d486e90d91f3818e03348f9521d811a0ffa90dc0610bfe0d2c1a782bf04c209f40878ce10cca078410792198c4e1a3a3a6c7830e99485e34780ad0c4e194a907c5ff241d07de0fb802103fd48562ff82db06d60d2a909c1a30bfe06940d38c7918ba4846045920e8c670784107434d869a3172316c62d23fa18ca907c0dd02d94836147920b815a1aa4904c77b0c95481e0b7817102e630ec60f920580a2027a901c5fd08321054900cd45235e35328fec5ff016602d41a94633a3fa09f413c8ce11a1e252c1138bf70c6601f28fec62d0bfe0d2c1a981c1037a47f45fb894b1a3e0da4687822719c247fe8f68cbea3fb347c64a8c791ab6182c304813d0262355c61d819b098205c445f51fb80d609f48f6c1e5043918b631685a10b3247b417e85eea3db18b48f685eb1a3d1fce035827d03ca087a316cd5f140218b42e489e28c6716a42cc804d009e1402316d1ed08de27542fe89ff0fe617743b687750c6618b43a286f70a6a252c4fd84d30a1e47ec5fb85a90b320fb41d0807d009a14028fdc2270afa343a8f6cd5f0a7647b28fcc02323ef00dc0fa51eda3da28028fac04f22ed47ce8f88c788eff1dfc30351f18bfe47be045816ca3db27546ab847b13c547ae16c8d1e869b0b6c68f434b869a02dc1a551e98bfa1b0e14085748c6318c436151c9861a1b14319876d0bbd07b68e486c483d707ac0f685b4a3cf05440bc51e58ede1ace3c186b28c571dc431586db06b5478e142835aa3c317341e48468a3bf16fc17e85f0a3bb17542df82fb0be118be399862f0dba0d728e8d1d1098946fe2df91bea3b707a401c46d78c661b5c1ae51d98dae1af63c686bca3af12bc30951d38642474a8eac3210b7e474e2ff9186a3a31c243c1872ea39f072c1ae51cd81fa066a8e5c6b506ba18ac36d51c98f1a1ac28e3c2bb233f181c8cf86b48ecb0a8410482ce8e3f1d942ca470b8ee61c2a33ac71f0f1a19d28e2c70723871e3438f51c18e3e1e343b651bf8a7217b2389c78d0e250c5e2ff8316a37b1dcc35a51bb853202e28c4c5a90b3646228dcc3250c2546de2ee84c3236b1dc43b9873089fb170427e51b38b7611cc2108438a363079c8d451af811a0e541ff51ad852246ae344877b0d510c662ff831f063146a62ff83188d971dec36551a78646184a8d2c6ed23471d6433145158a2a147c2da51a18c0e1cf48cfc7730f0907a60f381e90b69467603683d4a337036c2184ee59eba3b9422c8f50a33302cc0ee45f38b7e17ca8cbc0b703b946562fe85ff15f1464e5f3849717e10f5e036838d07ad45de033807c8c531e1431586b50f0218a43b79176a32316ac2ce918f896246361938612a31716ac2ce9189864a461e2588612a30b1264303871f23071e343bf51818b6e177c277917f8ede1cee3c1873aa2fb16dc24185e28bc316dc2e585e0a2f710b42178038a2f316dc8bbc5e10b0e0ae28bac5fb05520cb41854b0d894217e4259842909312bf657e847908f62c0257ecafd09062c3254ad175152a120c555517588f211ec54b5173841208a22eec5b70bb9) (ReplayFast.packedGroup 6 0x90c64d52b18d064a8e3b58638a48317f45f391af17c548560318227254530a611b82690c3617fc96092bb258a4ac40e18cf705b64854631834b18fa0d540d2812502362f3c614805f02e24902958c61b258a4aec62192b1036a336a962c08519814aee06292bb18f94ac630d8c432562018411b92c104d217fc056864b0c9e185c30f867f0cc233049628c7d06d60d2c15f8106a58b4ac403085ff0bfa041c08482bf06960d540e98cdb08c612cc6688b93235e152c66952c3857e0d2c1aa8294a58317f420b841b257f334c8d78cd0a57b0184056925f021d4aee0618137179d4ac606380cd25614ae62318cdaa56f0ae40f6830ca56b1e3436252b3818602fc2028bbea56348d463152af8bfa46bc2028c12a55b03140618bcaa55716f4954c2b9254f47942ef52a5826e2f42951c03f00e94a862ff85ad0b4206f491b82f306a54a7e669850b1a754a763be8642a417482c148529b880a301294cc2bf0c654a5e2fe8c6318e2142c8d78c6ea307165430391830ec148862ca92210e714a56029809ea5271df434d525da4ba1a2a948c06324f146b66698be724f2030c8d6528f834a05cc0568093251b192c3bd8640a5170224024809ea513182c304811f250f04640cd52858c161824024804b033d495620b841b1a75189e344868f0c2e189c31a86ef24a94a0e30f92818c9e02b292ad25500f149fe3b586eaa4fb1a3c39586eea4f7323c90a8d18a4f3078410852778c1617fc2d685a105e60dec1a552758706118c1e95273a49a3202938c5fd082e106c937cd03235e3402907c54b0706125c1fd4cf78116483a004c085048602fc00449e9a35e34fa30dc9e9046e186c67b8ce4a4db19840835251883a33ba918c0c7019a48d46324cf7846e27a430d827d0c1617fc0428cf724620dec1a5834f057e0ba40d181c124a149ae63791af18e149a60668622a46333dc11b89e90c36491c13e81bd2462302a933c0750006041a930c04d22ed48c60358243246202e292dc4631a2948c62fe808d0fde152c68b4cf7846e27a430d8cf6a43f023405c461ba48e09f403585ff0bfa0b6491b8353043a02bc0d181c1006e077c0f283ff2462327c030921b1936487c30d82431805487e1348c8d182a31c46a480c502e6107491e49e984fa01ac4f481e5243e08dc30585ff24b6068c0e181c1037a0dec1a582bf24c1499692f80ac8c47188c05652638ed61982930d21b19ee49461348c49190631a403080cd018a041c928925f8cc249763b5864e8c47188c328525b84fa022403580b8852702b432982930d5f189c3575259a4ae31d40da8c3ca4af06b40d88c56a4ab001c1e6400984d217f4147920d0d52002403080650c2e31146298699235e08ec2a58c54a437020c0428c6493d309f4044806b13d202e2613c77b0cb927a64f4860b04ae08dc0d181c3038206f490d808504de327c6208c6118f632d4062841d247a02240b78171013e0144613523d80c248f2904c075015a482431a525388c6043a928cc491a32018420e80aca49709f4035921f85b2087290dc27d00d6087416c8ce493d3182c0448257046e17f40108033006e48d492881a3037a027c1ff816f13d2070c90f49e9806648d4042826f2436492a337c7590cdd186e13780850bfa105c2a589e904761a6c30d864d015a031462f8497191d486e64f8c6118f632d465880cd018a486a928c60b04fa022412b85ff069e0d4c16c837b03b6027a925c27d0bfe48c41a982d905d23122918c1c31881487e90f8c44995732ac5e683e11959488e2ff823112d5487e63f8ce318ca33bc67680c504d2020c066921b883a125c00552138a0a0f4a8f9c355039d47ae2ff836905b20d2a11bc237197d30ee033862d809201f2311c6230cc6041a1a6c279017108de11b862d048217fc1288cf51a1e0214131834d0346070c0e081bd1ab6317463c8c952406018406280ad0c9e187c34591eb19c230ec90686331aaf0d5415f834a987703141138bf71a3e30ec3dc434d846e18b41288d0f19ea098c04282410bfe47cc0b7923f18f2488c1a6827d06a60d3c174835518ba487c03081ad17ee030c918434da44647cc0b7923f18f233d468f834d192a0dac90a8c5d027606b490d8d5708ae356a1a6c2370c5a0944687921317ee030c67a8ce103c2018c91191f302de48fc63c8263010a09042ff834d06960d5414786a90c2e103420286150d3234e46a6823900820e040a68018a44f489c3445231a4664832909d1f302de48fc9098c78a44747cc0b7923f18f208dc31682511a1e47ac670822717ee484e68f8c3b826e04c464a8171187547ae035827d03ca47ac10e51f3846e18b41288d0f24622fdc91191f3044e47ac67051f3846e484c64a924d18f2488c15f923117ee017c31682511a1e33d4131924b0c2e1974344863319c20ba462e91f3249f06b4083524ba44608dc31682511a1e48c45fb80c300be484c64a8cf504c609042ff85ad0b4218d4354807524960a3c01f835518760d3c096827d05e549360c1923ea447484c64a85ff24460d2a925c05f022e01d401f8c3aa463484c64a81371a3d487e11b8067011209f405c5213846e18b41288d0f2426031490f827d19c2018c9188bf724960afc68f82db027a31746ab91f3020e197430b867f03a213046ad524ba43e09f46708063046e18b41288d0f018a)) (q (ReplayFast.packedGroup 6 0x193405652df818202ec63e92df18094ce6671830719f14cde3628360a66b05bc0b992a718154cce0b781cea5634ac40e753318536096a925c1e524954b4e02b92d2a65f017c05d809100ee4cb69518644a65703340835329894210a4259849aa64f12cc5ce53258bfe0704991c279069d4c8604e825ca5f3021411c52b785120d8264fc08b0c1618242ff801f00ae014c0b5816d0372068235ac5fd14de05a435a81b9249a17f445085ff15f233dc045815f193e27fc30585ad0b4217d495b832b05ee096c977c2770171327e0dc91f1003e00cc9268cf70b5a168412081f51806327c91d82f105ee0be4973c27705391ad62fe85ff15f229bc2de82a305724b9c97c815f02d201bc99085fd05f22c8453782fd176216f467b860b0d761ad437087730ef21b6c1b082850512178c977846f04b6496c0a052e78bea4be40af816900de4c842fe85ff15f20be45908a6f256e33dc2d685a126460bdc10082a30b7a0d5c97353238bea0cac95b532199ee16b42d0813f183a0bc2363c7830d8d4c7e02f80c1034e073c08392630d054c76033804b00f92dbe2fe8b6ea63701b41c683d48c931cac324531398c24c3e128829ca617041c009823aa5ff15f463b52f18a460f5a953c08904a24a52452d23b18cd1b163b886da83ff0f84636415f82be05a62fe8b9317464c4c2598c7482bf4be43629195254e22942fe8ac719ee182c97492f10656071c1bc930f25fe057c621930b1881057e67b92ff02d2022c30592e925e20cac0e383790c1217f42ff8209175a057c0b581a1188233dc30592e925e20cac0e3837900a609440ff853518b5057e67b8c21011617f400f815f1882250c0bb8bfd04a2027a0b4ccf725fe182c97492f10656071c1bc816918814c6613b821ca62f177c98ac6070ede1e0c3c052ff858e0aa430592e925e20cac0e38379050a17f453785bd25cf0ae434ac6b70ebe1a541144c2f8ebe1a52452c6c5261e4ba4978832b0c164b9c452837918be33dc61f82c718fa4c2c63d48a5a54e1b1497492f10c16229461181b9249a2fec6178373185a4c5c61548a58bfa1b1445292e925e217fc97f9314a62f096c12192eea62b1b1495392e925e231a430485990bfa16ac0ed8943027629bc22680eb16c94c4600f8049034205aa953c6c50bfe4a9c04580d702d6060498853138bfa2df2988c60b25d24bc419583770bfa03f417f813517262d945d88b7d174611d42598d50a54f1b1419592e925e24c3461e80e718d20bfc953530f8bfa2282953c5fd158e2ecc8ca86c50bfa0aa41658a6f17624a9c15d530d8c16046c08b8376a61709dc8f65309a36a1312362c6c523294c163058609016e06e4982829ca60f17fc1b4834a8d8b17f43628ac682d3022c2ff816d02d2182c3048033003e035c98281f496df130422b8b6ea60b09440d053039852330a390c7830e411b1615485fd14de16f42fe85f5061a1b143c686b1057229ba980c5cb0bbd1b5e36b86c4a5ff06e40ed81688ee31dcc3b852fd8ca602b297dcc6b19ee312a97cc5fd133d4bde67b8c688e131e0c38452f58b7a0a8c15d52f387fe3492974c35525d24652978c5fd0bfe4ba456852ef8bfa27fa976c0630c663192975c36918d14ba62fe92e7065a2c82973c5fd158d4b9615182b8a5c7349420b8d2ca5c307041a946298c52181a96fc1b9249933de0df8cf6a4b7022c2ff925aa5bb022c2ff803d007e3034618925b81ae061c0b5428d851a252a8e4c5b7054647224e6cc650a9631c2146c285051a186c4e68cc7044e32949308bd8851b2734142860b0b5a16842ff8281051a0d4c1a7837b24b60bcc4a58cc7044e047c5ec5193a3262f1a92dc5ff05020a341a989cd0bfa0ba42ba85271892346492d89e2851b0a044e682850c1617f42ff81a30382070c0de857524360dec93b852706960afc4e88d151a32252c20c8287051a31246348463019a4af2929c26304ca3302918c06119de33ac91881b524a54afe20c8415257d4b6e2ff81c305b60d4a60ec0d72469273614289cd18520a0491b860b0c1217f496d89eb0382070c2ba8c1d033603ec1428c29050217f42ba92dd192e337c29a81fea5bb0a042fe89eb0aea02cc16c851d043a079465d52d383ca07d260ec8c5015e4b4c9028c1d25ba05cc63e851d19254b7663192d98a3a31da60ecc050a3a3072902c0af24094b4e30485990b564aa404f928b00aa0504228848ca5534aa49698bfb02e22ffa969c17702e6308a954cc2518be05d460049cd8c1618249548281246e4b6409892db13d607040cd89cd118927ae2ff92d2939b0cac2fa85ff25ba27ac4e689b502a24ade2de92b6a5bb16dc2fa85ff139e27b44db8151256d4b6e2ff82ff05fa0d2a96cd2a91296089c96bc57717e94b562fe8574a5a70d4c17c834ea5a332340d38c54a56f0a8c95b52cf834631fc0d281a718ca33dc62252c3847602b4380869aa5771dec34c52a9846e0cac2ff89cf257627141a582a905fe28044db85b70b964aa295dc5fd13fe17fc4e782850bea0bf450089b70b6e0a8c15c86bb0d6215fc370878d0e861de436285df0616160c2e3854313f613bc29a89f898074aec601461f8bfa33b48d78cea8c2f018c13480ad0c9e187c345864b0c2e1aa42ff92c30c654b36957803d01254b2e0f0850b042d4b263b5868aa58f030c05f8bbea577) (q (ReplayFast.packedGroup 6 0x52c35a81a300be02b432880cf0eb24dfc367824304620ce467c536584da098c67c422f82de4cbc0e081a300be08bc9a080cf015a09b41378c258af634b2067c6e723e606e40e08cf70346017c2d685a10c96193c328877b0ed61d6431a867f0cc201dc08380c9019e30949b281d115720bc417e8a59172a16f415d91e522f93096600925b18494d060a586b503720304600840526f23232117c16f02961ad40dc81a300be023c05d937f048208bc056864b0ef619fc9a081e5193e07d29bfc0bb265e1b9c8f981c1034602cc02f80910c8a190c3b5877d0cc2193408680ad08c609b41378d231a5a149c1ed532f8dce47cc0dc81c1034602dc057805f0bfe34a46478cef01820214136932f015a192c327877b0ed6190433f8661268a041c1aa8357018e000c0648d0902d630dc14e816f24b609040488c18a65f33bc04280af0bfa17fc9bd8d49235e0ffc69f8035071e106c0b58d331ab605bc02083e1080a30642bd932f048634229bdc0b70bfa104c20b8d3f1ab64d0e29385748dcf1b9c15f881d19b633bc0a586b5016e02cc05785fd043a356401b8c4107fe356c2a58d488dcf207437392df9982207495f91f30382332496f814b0d6a068c05b805f0bfa021413680ad0c9e1dac375934319a6152c67085750a0a49d466893758a36337a9b1c57b19854d0e40e92bf23e602bc02f85fd235e0ffc668837d071e118c1e583e119994afe2fe92be8dcf02dc2fe86e72427107420c920326c615d2373d1f30382484c37386eb0dda1dec3b587590c82193c331937519ce4d0c1378d2d188234aa9bad2130dd61dac32781b90346017c9bd8c7f01824dd46798087188202b49bec27519e94dee90986eb0ed6193c0a586b50372068c02f806f010a09b405680c1255a32049ba93798a964d3a9bbc357052932b6057805f00de17f465891af07fe32b41be838f08c632ac1e55369a3da326a909d36926e9089605b80b3015e17f469291af07fe348c01b837d08c6484c1125375857e47cc0dc81c1034602dc05980af00be17f42ff821d044600cc01b816b07fe05bc6468d2519da0304042826d015a192c3bd8d4b0cfe148c0e78d3b065a4dce2318ae8a6d30afc8f9814b0d6a02dc059805f26d2152c1118cf30a0a148c93a8ceaa3db02dc05991eca6d30afc9b491f2a3ff0afc05b80b323fd4da605b80b300be088c282927526c635142918d5ea6c7149c6208d42a6ab02dc05980af00be17f48d783ff18a600dc1be838f044a313c282934d87c20f328f9ccf718ae4d2c0e08c4b103a310c622826d037230fc06081a300be021405686530e561d6c0a586b5016e02cc05785fd23e631742a58c5507fe00dc2b693498a0a087a8f9cc5b188302dc2fe851d0ae920760a586b50372070467b81a3015e017c2d685a10bfe080417b934926c630fc6258c57018209c49a5881d269a31040568bfd0c9600f43bd8641188a47cc0b5816f012208c4542481d99ee07049b18c4b04e206e461f80c1269216b42d0820105ee017c3058379188e089c1ab881d26a94d8e0dc806f26c64da49b6c0c1255a32029b4d363269233dc0e085ad0b42080417b814b0d6a06e40d180b700be4db41138d091902338c9b49232a6db4d240d1936d04e248aa9b8c63318fd48ae02f92670e561a3c1078013000a48aa933c05f0c7a1994933536f883a480a92ed25d04294db69a48cf7038216b42d0820105ee06e402f92dd190a34a406080750c764da63ac936515714d8e0e09357016e06e49ae934919ee07042d685a104020bdc0a586b50346017c9b192330eb22ae49b481b9269e4d946ad85791ab14d3e9a78c92a6d3017c0dc935d02961ad405b81a326924d8c919875903c202142a5936926d715f46ac536984e24d2467b81c10b5a168410082f70372068c02f85fd083a02b455c864f0ed61a2c10b850b26ca4d9e64691af19154d963428663034602bc02f85ff020e043406384b302d605bc0e853638afa33ca9b0c0ad066e19449afc7590d9d4d76060857d19254d3e2bc8c94a68b068c057805f0bfe041c0e780c726894d260e0934f058e4d249adc22726b333e49abc57d1a554d3e0dc81c119ee017c3058c3f18960304138934f06f24c141138357109e4d5667b81b9187e0704625835718ae4d2c0d19353815a4d46325877b0d520a529a7ccf718822ff401e8c57269607046258271037230fc06081a300be02dc9a680ad0c961dec33f8641015e17fc8f9816b02de073c048835504820a728f9ccf7037230fc06b8c2102ee024a620ccf718ae4d2c0e08c4b04e206e461f80c10346017c9a680ad0c961dec33f925b188247cc953534d810a31129a5c5fd082a106462a91af18a54d260dc81c100be0b1c96e8c85018201d431a86370ef61df4325865d0c864d0c9a3c26b19cd4d160b7816aa68707040dc8c85018234a40d1805f0bfa4d0c61880c90212118c69191af1a4a021c20a80aca68707040dc8c85018234a40d180af00be17fc92d80d7181a05ac040816f015a105420c92cd1a494c1667c82c7188d47ce0b781b919ee068c6208c3f23e64c129a0c1a3016e182c12e8c7b23e60a72919c26b03c202142fe86510d1a02b410b85050ace15d491952e18bfe09e49704701803202b438086188d431cac350533f98f20c1c67a533d87fe340a378c6d50de14a3694680aca677) (ReplayFast.packedGroup 6 0x2dc08282130f72308c1aa865d18e630a41ac826504e63094982435998520b3416292ff019a017c1c482110d1e1cac377838b1a4a10541ac438b815e17f48d783ff1a460df4231841907a50e2605b80b30bfa14142ba8d2d0a160f6c69143599772020c0d1805f0bea194c31280ad01864c4c1ac80190db20e241c587638f061d8c2ca4c29a5fe068c02f93471852083a639c65d0426041405b85ff25420d2c15f8c73192f0994139934f190131ce02f81a326e230a6347872b0cca4caa611cd292542323a3dcc65d020a16b42d0832b058e0bdc3dc8c2312c51926324868e9847089c40ed36b1a111ee61638ab9158212cc55846ad8bfe2a1232ec213020a033c05b85ad0b4217f42ff8c6318fa4a8417b8cc919b61974346849719a646bc668846319820c1c574468d8bfe2ae41968aee8cbb33041098c7d016e04149508cc9019e318c2ff830715a602dc082821318fa4a84664826d19b64afc0eb865d19860dcc663465d819e318c04181a3015e017c06182930482090c6029295192d084e40e92df0426197434682bf260e331a346c65d103a4b7c1098cdb257e4b140678c630182068c02f932b0cc61d6432880ad198209bc2bd8ce08cbb4b7c40e8213038e0414661927718520a3e2bb8cde8427030406781a3015e017c2fe82130d1a0a3c34186850ed61d6430e86390cc21a2c32886ad0cba01d411382050406319c6848083019a02b400c841506fa4cf232ec0c10346017c0008003007a042432e8227040a34240568463082a4abc681465d8166017c32e8ce31a1209ac93c84630a0a0f6c680465d818231ca147c68d0426030402f828f0cba198c3bd87590c6a1aa432887b900ea00f40208c2318e7099414a4c239812103467e47b98182033c0d1805f044e08146338d0d010602b493885771a1d0a3e0d180c1039e074c2ff8213057e0d2c30581c70d1a0dec067828f044e319c6848171098230b409a8d06851f068c06081cf03a617fc10982bf0696182c0e3868d06f6033c02f8c23019a05cc14781090d561ee43b58c190c7201d4020840d1a65308e63a84c10f7231cc08480c9026a308a147c16f034603340b8817302121ee46848c19186e0994147824124091ee625989908d1b084c15f93071a3232940678c69010603040d1805f266a33940e787b904d61a140568759082a106432392cd1a2d084e06080cf034602dc02f869f0d1a1ad46338c6524661d643428c69039e0da40b782128d1b068c34f80c100be020c066932b263e198c0b781730eb2084c328868d19560da460592a719494d161838332a68317fc569532fa5461aaa40ec5ff06aa207415f834b25bd4c4e01e8041181a103469052ff83c2339a96fc0cf038e04140e251f783962bc240ec3550182033c0d1805f103a084c631808326561974331877b0eb2190431a865124da02b464b80c100be47dc03a803d180a4a9c9298cc2a3ef033c631808306aa030405b828719864a9c14e8c05048200f48fb526da57e336a109c0cf03461a7c10991f3a5fe319a109c1a30d3e030402f80832656198c3ac86510d1a084c655469f8182089c132922a8427017c0d1932b0cc61d6432e877b0c82084c34f80c1016e017c14e824124da47cc1398cf50af233ca936c083000a301c8fbc173012147ce3288083034602b434680b70bfa17fc10b85050aea33d42b38b9315f205444a1469f80be068c99586630eb21a7c04180c1016e0784135829d048248cc11d42138182068c05b805f23e6020c995865d0cc61dec3ac86350ca21a3434f8213044e32ac14e930f0482326c65d81e104d615e411d80ad042e159c65f4cab834602dc2fe8ce303c209ac056821724e214142ba8d0e903b0d540e380cf0c1618240ce881d23e6020c3058609038e033c0ce805f034647cc995865d0ef618d433187590d1a084c11386610ed619b4066816f1956056424b8d09016e4c3c65a42138182068c05b805f0bfa48ac03a826b04e6001410985050aea33d28f9c0c1019e068c8f9922b04d631928f9c0cf016e089c8f94cab819e068c02f85fd19561d64331932b021a31c48d78c6f1963118c63a4cab838e030431d8cb1195547ce9898c6699631a343058609038e033c0ce8405000a02dc65891f7044e47ca8fbc0c1034602dc02f85fd2456084c13882730a0a34942ba82369957182c30480cf033a066c05b805f00de01d403b8227195632c48f9d30f1a0532ae02880af0bfa46bc1ff8409195602748fb481d8c1618240e380cf033a05bc0d1805f18c6020c066932b0cc21dac33681590dce101466946e7892e336a067c81d019e4b7c66d40cf816e17f499786e72426033a373c0850102021c603822f880a33b2067c6e723e606e40e081a300be08bc6738c7f01824d04056864f019e1dac001926ca68309d41338cf50af6338a067d1f3037231fc06081c119ce4cbc37381a3016e02bc02f85ff0c96193c3bd876b0c8219fc3308107268a031c1aa835702d6338c0b7829d019e0904048422fa6821b9c8f981c10346017c117800325ba041c1369264845f4d0499786e723e607040d180b7016602bc02f85fd0bfe08bc0b58033006a031c1ff81070cc61d6432886ed015a09b4137821f1a4a34b4282852724ea348a9a0c1b900de030495680bb26823202117c1b900de08bc9b681c1045e4d940b7932f0dce)))) (q (q (ReplayFast.packedGroup 6 0x17c22d861b0afe07143dc80ad0ca21d643678c1306ae0a4c1208cab18c20d6464d4cab83ca087c29a81f69827329c68882df23d91ee69b2826719cd116e0e383898012310400480cf197634748f682df05b20712004c45b051e116c1c481bb00be00246098c8f018232ac2bd8d0906ae1ee40f08cee9827304c05b85fd08b615d428283890376033c0d1805f195646ac62f80c1241a485e90d8c6503c21972906c5fd082a106493551ab9956304c05b85fd08b615d428283890376068c02f80832356483490b865d082a10649b35217818615ec640520d83c231fa8d5c0c1010632ac0048c1308b6068c02f857b241a46ac056835726a1483605b85fd0aea105420c91f306ae1ee40f0861ea3e7343428d8d009957116c1138caaa357116c655c57b188f15dc6864009982602dc2fe845b0aea14141c481bb038600240d1805f25f6321497f8d2901060304652865d044e311a652c5fd082a10646928c97a35e348a609c45b0712070c609827104ca311e2bd8cf89827116c1c481c31992099c9b1445b8712070c22d8b13962609cc13a8cc8962733841388d2c88b72c4c1c481bb0386116c6708c951a5a356c67a80cf18f2020c0d1805f240602b4326877d0d3619ac18381e104720904903815702b6000c24b8d4d251e2ee62028c1e88b72c4c1c481c3019e17f422d8cdb1a5231d467783071772105c602c41b13d327a46a44bb999de07840678c750106068c057805f0bfa02b4326864f0efa1dac34d86eb047e152c6a491af07fe34fc1be838f0a162ed69a68d3288b72c4c1c481bb0386068c02f860b083a116c1bc8bb5180a020c056864f0ed61bac6098bb918fa33246698c4719852ee664b8bb9044e338a64bc60b038606ec1bc92ff19c631fc6768c4786ae125c58a4bb9883a068c02f8083015a193c3b5868b0c16070c0dd8379041e0afc6738c471772323424b868c988f2ee41ab8c230d192ee6041841d162a2ee4611c4971a0530163058389038606ec1bc841d019e068c6318c6b18be319c1138357109e2ee25dac389038606ec22d841d019e068c0428c0518c631ac62f8c67044e0d5c5dc445b883a2c4c06781a3015e017c2fe845b0d6a486c63289cd015a152c8d783ff0c9e4a5c637837d071e1dac63686eb2699116e1c481bb180a31fc602845b016616a42d08ceb0a570f6c2be852a88b7107458981a300be020c056864f0ed61bac6028c130ca21d64394864d0efa1bf41c481c30b5216842fa85ff078214cc6118bb51992334c24b838307f62bbc25e84bb1722134c2a0830508c2116c25f91829847142c67684971721304e057805f0bfa0fbc1ff837d071e33a46608c290c3d301620e8b130346017c04180ad0ca21d64367864f0ed61a2c375864d0efa1bf4325877b0c820e240dd81c3015e17f461191af07fe0df41c78405188e301464b8c1302e64b32602c083199a301402081730125325e041805f0a1649e41e6807107c24a3c6074c4780be31f46458c891853142c9a64c23810610740d18c231a4a309624b83f98a960fe2611c5f50bfa17fc1838aef06722be424b8495092215242a18cd317760b2616482c1230525be2fe85ff12de3212589c3890376070c06785fd0bfe030405d8c5f190a323c64a8c01080a31fc4b7cc8d060e152c24b8aec871300241c48c448cbb485c10843898012315c9a58c430712033c61e8083034602dc02f85fd04d6197462e85750a0a25bc108868f0e56194c05686cd81861b324b7c2270d9b311c2bc8c5a8cbb0024621826b18ae4d2c0678c3d0bfa197462a84970d5b152c5c9465d8712033c61e8083034602bc02f85fd235e0ffc629837d071e142c627804107c20f3437486eb0efa1dac30c864f003202b406580c1184230fc0968c48871307846224359860e0cd2109c307188900262d685a1020a084c32e835900120cac16382f707121b344b78b1301760cac08280cf038a0b1c356830719c6326c60392a703ae2a42589c1a3058e09c41c4922a92df084c32e835900120b1c08285ad0b420cac17b83890d9a25bc2ff8cef060e25724b7c05f04e20b1c1c480c312de1b3404180cf03461ab499f841d26c125be05b85fd0aea141431282148d9b09c406781a325da1a2c3b586cd066d0e26067822723e60b1c2ff838918fe0e2e1838a848713089c16386ad060e338c67283731521002632e838926b6033c1c48c6b0426321432e92ff020a02dc611835900be30a46888009071634b44b7930501861ee24b7c5fd016e15d42d485a10af225bc297438b819e31ac97f805f0bfa09cc61282110d1e1cac377838b1a4a125c5898c738a96339a612c5fd0a16348c4b7d1af1a4a125c4b74bb984e6017c06193528013033c635808325fe068c057805f03ae0dcc98280c304ca1ee4696841d241a09046738009181a4a5465347b984ca02dc2fe85750a0a0844312d1ab05290e2605b81050426308c1ac865d019e4a8462f838918e6325c0678c5f0106068c05b805f0bfa320c1b48c810186189464a85750a0a0a54355876b0d1649e463f46259902107430b8c7e8713033c62f80830346017c1138c83190231fc1c4930686b3084c08280cf016e1ee41ac8c6b2542317a1acc0830f720d5432e8213020a068c05b805f0bfe308c1ac822726b24a841a58c8118fe0e2615f935d04d64d3c20e926886b3) (ReplayFast.packedGroup 6 0x53c0698c4e829f034c2a38c6118b6053c6568bb481a7151c0698c5b0bfa071c0de8c2519ce34b41128c4b08c634942a5849716d105360a6854718c2316c067921b0346017c65f8337015a071464d8236866f151c06981ff019e002490d81a30c9a1df43358159019a0cdc6254cbf829a151c6308c5b019e486c0d1805f02aa313c0568cad819e068c057805f0bfa071411b826f188a33bc231849703be33b433183ff0eb20df41c786ed07960f846744c4f8c9e1dac330864b0ef619fc2a381ff0012033c0d1805f0bfe07148f58c83189e329e0e78d572655313e2a38c61001202dc05980af0bfa315c24b8c5507fe32ac1c78c4e8a8f034c6308c5b019e486c0d1805f038634a46738d2d04de02b4326877d0dfa08949078d24844b033c004921b18c2068c02f80d318b634b4673826f015a02dc05980af0bfa0ffc655838f1a4105360698c5b019e002490d805f0bfa05440a68547038e06ec0de8c251896339c696846304de2da42a582248a8f316c2a3823703862ed464dc26f19133114677846316d52ed62a381c303fe00248f58c61019e486c0d1805f015a193c3b586611892077c2318d188a8f05bc06981ff190a05cc60692a7194d15062ff8aef060e31146778463097912fe067921b047a32fc65a854b195911866308c5b0012033c05b80b3015e17f492883ff19560e3c63643fb98fe05c461543058a86152416141df80be0422069c0cf243631840d1805f18b6303c05686510eb21ca4326877d0dfa19ac2fa85ff176a49440ef8cf5176e33b41c18c8918fe47b464d8cef092e0fec25d8aef02b212f42a38541097e0c1406984612305326e0ff816f254e326a0efcc5b176a4944067921b18c2068c02f8c0f015a19343be869b060e077c11c824124d5077e62d8009078207fc05b80b303be16a42d09275043d49ae62d8bb524a20c1c0678009243631840d1805f181e02b432887590d9e0f040ff80b7016616a42d0926b24eb15f4294526b84460a7415f8355066549a61aa829ca4ab17fc5778ae9092e118c62a5251819e48ce35a9203939a31e28ffc54b07f547b663f80cf18ca182c3048c07033a34e60b98cef092e24c2644c1a3037631146778463092e12f2607c26d26f92ed66308c5b019e002490d81a3016e02cc057805f0bfa0fbc1ff8401080a2ed467a8ce904ea32ac0564bb5806e318406780092436068c05b80b300be09b40568bb5195631b46078307007a34e494781bb191134e62ff9373189d32ae327876b0dd60df401b805f07c24d241e64bb5819e002490d8c610346017c13680ad0c9e1dac37580b701664d245da4c9398da01041f0807698f70afc10e4c6198b6106c20c8d5a98b715ec0ff4c4187fe33b2612cd29037a323a293d1eb1a310cde8f58c4883ff00240ff833719f2149c30d4337801207fc19b92711a1e149e6208d0c88cb152c1fb43f38bfa4d0a1acc26d060e005400b815d07e608fa19bc0cf243607fc671826d0346017c05686510eb21b3c06781ff18ce00240d180b7016602bc6848ce304da0c1c2fe85ff15de0ce424b82bf1a060ffc165c037043907fe06780092436068c05b80af00be17f40ff85751882141429382cb04ce0cdc0dd8359015a193c3b586eb1a86356462d927508c6352c1e9837d07fd0d666a184191ab10cde0ff800918820d6464942cb83fe00246208359192607fc0048c41037a34aa0ffc359019e002490d81a300be186c3dc8c2503fe002430d87b90596119419b4c05860e2b4a232c41718090cde06780092436186c3dc81a300be02b432887590d9e07fc19b82bf066a4da40678009060e47b463042cb819e002490d81a300be4cfc6ad9203015a19443ac86cf23fe0cca0ffc0090c361ee41ac80cf2436068c057805f0bfa32ac0ff8c79192a4cfc0dd8c5d1ab6033490180ad0c9a193c3be876b0cd61bac0ae84971a9a46bc1ff8d4506fa0e3c23183cb07c234e20ffc05f019e00241ac861b0f7232ac90d81a3015e17f491984650a86152c2a48c05015a193c3b586eb0596317c63a8c71037646bc1ff8c3d18de0df41c7846303fe0f2a5dac0af00be17f46a491af07fe34fc1be838f176930162fe841d18090b2e18385ff15de0d6406780092436068c02f85f5015a193432786510efa1dac3ac866b0dd61b3c19c82bf24a231ec0dd82cb019a055c25282c308522ba263dd1ed18f50b2e004935518a90b0e16582c32305494605785990b5217f42ff85b917762bcc8f683ff07661402232d21b034617d42ff8c7f18ca2edc92881bb015a3114677864d0c9e1944066877d0ed61d6433586610e52117430f8463021e0cb4574445d819a125c2a3854102ba056425d84bd060a12a4232845d230548ce90d81a30bfa05a497482bf246631fc92881bb188a33bc06692bd08c62e4c24b861ea4670c1c8ca5213a35e3522655d21b034630966428c6b1a5a339c69481bb194a312c05680cd0c9a1df437e8c25044b068c65280ad0c9e1dac37585fd1a4a08948d782bf1a46118c95e445b8a964bca1acc0cf0012486c0d180b70166017c305835908b6186c2bf87b91956090412b825b03ca101410f852323560a4c1ab8d28a35749546a284131a9932ae00480b7016632ac65a4cbb8c9602b2609c4051a49271e1ab8307138d0d6600480b70bfa484c0e380cf0012486c0d180b70166)) (q (ReplayFast.packedGroup 6 0x1b366698d030c2f089c30b469d8a664a7c57b423984de00242ff8cd3047234941a9834f057e1a7211cccd303c209bc5dd81b1010617d41838239047e0ce42af854905911a7602f8633044e345c1b48d028cab4a8c34e4025804a15dc6ac4625844e1894319454786d23462119c2e926562ed20a9c5771a55009624b80250bfa054c8d784010aee08cc6a183e11a6d119602f84192506119225fc0c301763022232c05f0dd61a2c1e683e1199a33f40f082270421004e24b81b10106017c0ae8ce30c3e330467480bb007a106411383e1002602b21c4c5fd06b108ce2ff8ad883ff46ec1b491fc82ab48ec68141538aee352a067c243138d00960a8815503fe00940678281046634a2067cc57001217fc1198d2906a60d3c15f8355263e323c91b8d18804b05440a9808300be0094067826104f60a041178ce7194a33e405d803d04864a3404840cf801217f40678359811a0ffc01580b8819f15dc24b8d4a804b125c2fe8307019e00940158c4083ff07fc1198d2905024b6c68c4233860e33ba0ffc069001217f424b80cf03fe08941ac8577235e352a0ffc069019e125c0aa815102a6020c004805f0bfa0f0420c81ff06b208bc69280bb007a02341ff837d01261914321876b0efa18743268019046602b21acc5a90b4217f42ff82810aee0d4c2ba82e90a5d07fe034800919da339c0a6c08d01a70a0405c40cf860e053c183849702a2054c041800900be1064676815d011a02ec01e80b90126098494640138c9e4a8c03c4009819e004c06180bb0012319c5ff84050af64942004c1ff0bfe2bbc06981bd0026030c004830726ae4ce2004c009029a02cc67583db0a4633ca0ffc14d0026030c05d92af03fe340c2be8d4a83ff125c009815b818620720a6c0d3037a06ec00980bb0bfe056c0ff8c8907f6053211ecd5b08c631720a6c5fd1a52312c6968c0d08c610140a68b6883ff034c0dd81bd002602ec061815d03fe08bc183838906b2125c11e8d0887130e2422ec40518310e262ff937286b349546a4423d802602ec06980b7092e306465a92a703ae4c3a117cd29181a125c60941ff976a10145fe415d99de301c24b822e82b7034c0dd81bd0026030c2ff86cd02b615ec99c8d0908c62b8a0adc013018602ec2bd8c091a12101461140d38026030c06080091902034c8f58c8281a7004c06080bb1802101463f8389192a25bc64740138012033c05b85fd01a6004c63791af07e64942009c0d303fe033c004921b034602dc02f823d002606ec0de84bf0a8e02b432686510efa1d64335869b0dfa1ca423283f30bfa11948d7845d06b2056c066815d060e19521accc5d06b234b222ec5f50bfa2edc673861f188a33bc67a845d172511966298ceb1a460d66066830702b9001e003807682b7312c62a835923fd004e004801318b602dc06984bf046e09bc0ff91eb19c9004e62d800903fe034c2a3823d019e486c0d1805f015a004c8f5823702b633942fe91af019e486c0d1805f015a19343be86fd047a11948ff8d1688cb02cc232415b81a63452009c6510eb21ca4326877d0dfa1a6c335921b034617f40e2801302b6056400a8c35060e348c69691af23fe349261ac64d0efa1bf41fa861e8027068c2fe8305002612ec6918c25a35e19561fc8d24897717fc1fdc30715dd004e64a8d2d240e0c1c120815d002608e2182cc7f07f633bc25d81cb261a2c52165c655015908f606981ff019e002490d81a3016e02cc057805f0bfa08f40dd81bd044a12fc0a78547060e02b432686510efa1d64335869b0dfa1b3c62d82cb235e0cdc5da8305019a055a182c3070bea12942308d49177612548ca830506712ed662b849718a90cde6ad8497066d0b2e0a783070bfa34fc24b8d3b06720ffc15f82ca897f12fc136826f1a460fcc69644bf99ce33ac1f98c0e88cb0df41ea446186b2119211ec0d303fe033c004921b0346017c2ff814f0a8e11840e28bb5046e09bc056864b0c9e1dec3b5867f0cc208f425f8c57194e323a25fc23d0012034c0a780cf08c207145da823704de07fc2a3921b034617f424b84bf235e323491e8c54897f034c067921b0346322c91e8c52847b033c004921b03fe034c2a381a300be053c23081c5176a08dc13780ad0c9a1df434d85fd02de054425f823d1a7d12fe0a8816f019e002490d81ff01a6151c0d1805f029e11840e28bb5046e09bc056864f0ed61bac326877d0d3617f424b8c25235e323462a817102e630d460a92a7240a090425f4c25892e322c69d8173255d2ed60ff8009019e07148f580d3016e0fcc68a4461801207fc0698547029e033c90d81a300be070c112830704da02b4230864d0efa19ac34d8157002608e412080cf2436068c02f80ad0ca21d6436781ff016e49a419a45478bfa15ec9b78d3f26f6484a230c16f01a6053c0e1822504da0c1c067921b0346017c2fe80ad0c9a19443be87590d361b3c62d84611a7e356c11ecc8f235e05c40b98d49186e30642a59205048208f2230c22504da0c1c2fe8497066e0cd42308c8b235e25ba230c5ff23ed0cde2fe9200844b17f46918d29235e125c692414f8c3e125c67740d3819e486c0d1805f18b631840698c7918ca118413780ac829b152c69240d381a605342ff8aef01a6151c6308c5b019e486c0d1805f038a08dc0a780ad04de32b40668c44829f) (q (ReplayFast.packedGroup 6 0x17f413f8653184615d428e8d2a984709fc0358845800e00242ff8307107602e2329c27f0bfa15d428e8cf2897b12f4440808300be211458980ad0ca61cac3ad8c2519c233440368c22984b1ab40038bbb844e264225ec8810106017c4228b13015a193c3b5868b0d5a12f45dd830719921244113850b24f12eee0038aea897b001c42285a10b520f0429988810106017c58980ad0ca21d643948bbb097a336a5ddc007108a16842d483c10a66207467a4845908a0fe40a9484599ce220435680070106017c2d685a104ce02b4325877b0d523304113829526ee1a344228c7e977315dc67946ad83fe001c2fe8bb9184a343c5dd8bfd0d5a338a5ddc61b177530960ff8c46984715b428283da977307fc0038bb919c5304e18382c714f52ff62fe926e8d9b089c3664bbb878216842d48533198620746874bb9897633e25dbd25304d6330a0ffc1ff04ee01ac0038009111602e25b4c38323fd2bae2ff8aee93cf118c08449c79a4630942484881835e06c469443f9800e12ea0ffc3f90bfe09e4004834f000e222c0ff452ba4ba02b21fcc007001217f429583f90af64b8c43f8c9687f314ac694852b000e020c004805f0bfa06c42bd8b13092202b4326877d0dfa21fc69191af07f2349243fc491199216a42d085fd0bfe0f04285853310fe22045c68aeb0172339c14b823113cd14ae00385ff0a562bbc1838cc08a5715ec4e3806d0af616a42d0852a938f001c2d485a10a66271c40e80070bfe0fec67a44bd897a2e441e48b3895c71df437e49c78bfe2bbc1838cea92df017c056864b0ef618d403c80050cb90fe61fc8ce6909314cc40ec50b17211b8e056925f0211152617483528a8f09e41c445438bfa4872293c54b15f111962a58a8088c301ac97741558b5216842fe815482b719ac34d86fd02b50fce13f83f288bb0d5c568422f80be141432e822723e5056e0d7808308c1055613d85750af214ba012c2c72455004e13382711985001e2fe8025002605548d78d3f0a8e056c0038d29045e495c0d2927a845f356c232826f0836020c02f81e1045e142c293865c800f056c04181af000d056e05d845c800f356c13785fd235e34fc20d805f015a192c3bd8641000e342420284951831001e2fe91af02b6356c69f841b04de017c056864b0ef618d4327876b0dd6150c6ad8d3f0836017c66d850b000e0f322a3c01319dd149e1138d0882b717f48d78d3f07c2100469941558026056c0aa42338a162bd20aac0250026356c6a481551a5233bc2a5823308cb336c293861a8467004c2fe822f1a12089c4cf422f801217fc13c8547069d055601280131ab6105c041805f035e09d4056864d0efa19ac34d86fd08c233ba009c0250012055400984650466152405d822f04fa0e222a4c013004a05542328233092209bc9b781b10106017c056864b0ef619042a4861b19f21254117454982aa11942a1c00904ee0e22119c1b101060c1c11982770a8602342fe823307fe00dc13b826d26de017c05685490ca2194c3ac872b0d9e1d6c19c856d057e01ac28282208a934dbc136805f015a192c3bd86411a1e2ee424ac243058511960098155004a12543718465017608bc13c854288cb00940aa8013092a1b8c248808d0bfa0ffc1c7837d04c246bc9b781b10106017c056864f0ed61bac40e82790a92119428586cc903b0094248805f044a33246148d208dc717f413085a1235e16a4299936f0362020c02f85ff06560c1c14186e3015a02ec9578bb915ee142c94d46e384c216842d48533036217fc32887590d9e0ce457b896b041215f466f46cda606331a2a4c4911a46334430b8d00892b0554119c0090711004e01280090bfe08cc009814f19ce09f41a9834f0c360afc17483552476311463f80cd08c64c7c0a88ae8892308dc6964013846617f40aa91af004a4dbc0d8808300be33d46608ce704e6004c24a92830921004e0128cf5198209cc1198ce702aa02342fe827907fe0e3c00944918cc200242ff8353057e48c462292db19c908ce0aa808d004a4dbc0d8808300be182c2fe849104c20ffc01b802306fa0e3c1198277029e33a4671804107c2030c0ae80ad011e192c12d877b0c821b8c04a83af180613a40fc4543880a12fa119c02519ea1254119449182aa0234012936f0362020c02f85fd092a1244035814f181e02b42008ce919560ffa24ac0bb02b91246012823319e90b0e01e8094846700949b7808303620cac589805f015a194c395875b029e3304285856c82ab125c012936f0362020c6a6823319da0b0c692827d04f2055436642c3892e33b41198261004a35345dd8491092a4dbc0d8808300be17d42fe85ff060e2be42a18549103a09dc68180c3015a19443ac86cf06720cd41ab8c8d1a2e0b0c0908bb4903b009424b8d4d19da0c1c119826126de06c4041805f19a60b2405680c1191a2124163881d1769212619585ad0b4217fc542884585ee048417742c9892e334c2fe85ff060e2be42a485431776124424a81b10bea19443ac86cf05920ce211cc0ad0ca61cac3ad856c8467009424b8d4d092212549b781b10106002402f85ff19da09bc4228d2506a60afc0aa80ad0c9a193c328877d0ed61d6434d86610d161b3c119823882ab030406181551919211667685ff060e212442280b8903b048468b469d9a9a16a42d085ff0d39) (ReplayFast.packedGroup 6 0x153405643f388260fcc691454d80be193c3b5866118f6041a1ecc087000e08bc97d8c6b0bfe022c004816d01ae30c491f816f071212fc96e8cf9242a18dc3be864307b2069c642924d012630321ecc389045e33e40038c6b0bfe022c004816d01ae30c425f92150c6a1dec3258265010e017c05684151a5108be1c48007001208bc1ec845b0a9a0fe42fe91af011a001c00485ff184a17f404680090bfe1a3c1ff800700be319c61e921b18f2030c20d80ad0c9e1dac375854306fa0e3c63683e119620f2a347c00700be33dc633921b18f2030c20d80ad0c961dec31a8543071e324a2a6c06b04fe487a1ecc00707f20e2400985fd045e46bc1f7800707b22ff46378cd1018633dc2a643d9871208bc2fe808d001217fc1ec83ff82da00d41ff43d9802608f41f7800700be31e46338c63252e106c06182270a860e3c63683e112de189c0078210847b001c0048543006a47c4366422f845e1a3c60f85ff011600240b68035047a0f6469d806b07a90f66117868f183e17fc045800902da00d411e80070d6a01ac1ec854b07aa33aa1ecc06b1a8a357c29183d88d1f001c1fc8389045e08f45898c1f097e33dc3478c2d17f91a3e1178b13183e27a44b3454584820a4211ec22f0712001c35a8c1f19ee12fc5c68c0f183e17fc045800902da031c67b83c12356001c35a805f0a8a021c056864f0ed61984329868f0a9608f4084468f80be279c677465396d231722a2c05f19da31546a4808508c61b8a249cd0319c6152c687422f800e00243dc822f00d609fc1f98c6f091f022c05c422f98520e243dc848f011600242ff816d004e00d41178cd126ea0f72117c3890f72123c0458cf7001212fc2ff816d004e00d40098493044e151432983dd045e009462a4653804a314a117c1e1010a017c282822f24f210543478c570e560b1c93344938712340c680808709260f722a6cc2b18a515160128c448927338c32981e1045d123e009800718e2318c0038c6503c21ad42a2854d010e319c11380c31766017c2fa85ff07f231d4906865d015a193c3b5868b241618cc11885cf05822bbc249848f23051ee600485ff0f72022c0b68027184209fc05c4c218f7233dc6148389097e004c6108d03185b334c62a8c2b844e0092614c00707f112fe00480c1018649cc25f4c218706104c04380130bfe022c004816d018e33dc02f80ad0c961934327877b0efa1dac31a86190cc21a2c5dd8c2118864ae40844c218bfe022c004816d01ae031c67b805f03c2006401f8c2d1842089c1638632977717fc045800902da035c6718c2b242a33023dcc0070d9b15dc63b445ba6ca1ee46714389800e1ad400485fd0bfe15ec1c48c6b0922022c0b6803508b6339c1c4c57b00121b3413b862507111b3600380090bfa17fc3668bbb011a46bc612c3ff18de00d40b64bbb8d9a15ec58980090b5a168460f8cf70c4a0bdc2ff8cf7000e1ad41fc896713d2187c6698c55058e2a141188297138927a62ff808b001205b40638cf7000e1ad402f8087082e152c6608c45058e041c33187590ca202b406080bb18fe49346034967800e0fe42ff808b001205b40638cf700be33d46ad89e9010a4dbc33187590ca2259c05646cd8b4215ec2d483c10a662c4c003800900be17f41fc86cd07de02341ff803506fa0e3c8f88c6d18f24a5c1f0841b079a227c375876b0c9e02b405d840517fd1b362d0857b0b520f042998b13000e1ad42d691ab183e33dc17b86cd010a30942a5929f1a922eec62a4c258bfe022c004816d018e33dc00383f918ba08f467082c7257a259e06080bb12cd18962ff8624983f001c91949cd988a4c7c63f4389800e1ad40048c79071227325ddc46316f51b362d085a9078214cc42486cc97730b1c31149e980be31744f48ce0971b06cc62e8c5516d3152c62249e9858e041a4b3cc95249a307a424ccf50a163302366ccc1188a0b1c56246ad84e23302312c08b02da125601380b887f7491431a43f9836606dc62b8cf718e907fe66484910b5216842fe85331a46142c5c64007800e26440ff800700e62ce2147c5a90b420f0442441ff800e07fc14783f907f608dc30d86cd17764b021fdc3f9051e07fc00485ff05020d3c1a98355057e0fec2bb83890c4a02ac329849524d9194e68184151a110fee14080090712194c67643f9800e17fc1fc83fb0d5921161ab8acc8d5b0a3c356936f1a511ab61fc828f00121ab403583f304fe0e244228d2308263492356c28f0d5a329469446ad93d217fc00383f9060e1ab466d822712cd27a614786ad257e089c1fc83070bfe001c4b3468d8d1a2c524e3c35716291bf62fe89e88d9b49c468743f9851e0fe430f8653882a33ba1fcc41919dd0a3e0ff80070d5a0fe4147861b0d9a2642147c3f9001217fc14083530aee0a3c312c2d91a390a3e14786ad1772098c00483f90a8317fc25ec28106a60afc1a78355092b017c31243f98d5a07fc003808300be17f444087b9015a19343be86fd0ca612f41fc84bb138d0fe625e86531102020c02f86ad03fe1ee4056864d0efa1bf4325877b0c82001c1fc849116d23494202849518190fe61fc84bd8ca607fc25e8ce50a8233ac2bf8c2380d6148c1ed4541897a339c440808300be1ab40ff87b9015a19443ac8729000e182c611868d162a0de4090854098470b7c6444653897a))))) (q (q (q (ReplayFast.packedGroup 6 0x125c6478357018a2b441f880ad0ca21d64367934507120f62164c60b06f216b42d082c8866f16b42d08d09092e0b260ad82c90d190576047860b06f2338c63f815d138d0b2609282f6819f182c30485ff04b606741648307066e0e2c24b8c8f019e30621c5c5ff159a272c1ab824318010cde2ff8c81181234240b9849711dd0b266718c0718fe33bc0b98357092e23f2112c0070bfe2f445ea8bcb23260c1c42241c5826e056e30585ad0b420bbc1ba868c829f053c0aac57b0925053e0a78ce7029e15ec248815b1a4a05542a581c5037608920e2c1c503ff001c5ed81371a21053e2d685a1029e334c16482f718aa0b1c0ff8cec8593053c00383ff17cd08f605e928e829f16b42d0823d05ee15ec0aa83c1029e0c1c25e82c8829f330462282c7029d08f62bd81550782056c0dd821325120cdc024823c866f02cc03e423d847a0c1c25d85fd0bfe125c19b8c8f1832152c0b988f2859317f42ff8a8114f6152c19b423d980e34e463f4213800e464c25d8bd083ff17fc1c5415582aa084c692849118e605540ff84971a5108ce098819a8427084c0aa869d060e33b2109c1550b4216b411982f7059216842d48533047a15f41098cde859315f46af42338b42056c0aa860b0b5a06ec164812505de0ddc004868c84270b1c1098232847b17f42ff823d060e119225fc029060b008403e42c98b4216a42998007179e2fdc5f1919310390a3e946809482b7056c44083f918d5056e003815b0af6124c14782c9060a2f6c69284910a96344409b8225800e2f6c1e0806d0bfa089403e804b00924a14954892c860b16b42d082f70bfe0c1c1828cd318aa0b1c5424305860e16b42d082f70bfa17fc18284bf15da194c2a582c719c112fe1ec8304897b12ec1ecc497176a0b1c66d4305860e17f42ff8a7b1502125c2a58d5a85930a3c2bd84930b42001c2d485fd0bfe14cc1648bdb1a4a3324691849100ce142c2a581ff15ea054449f928500f90b262d0857b0b5214cc14784930b5a056c17b85ff060e0b246698c551a9a4a7c1638a7e85930a3c2bd8305092508ce2fe85ff058e314c62e865304650a3e2bd84930b5a16840ad82f719ce330462282c7047a0f040a7c14f157108f62d485a119d614cc4248ac4845f16b42d082f7000e17fc5e78bc517b6464c609415b847a15ec24983d9023e08f42bd8493097a0f041ec822f0bfa056c6928c85044a12442a59289051e24b40b98c0c82b70f04249921b097e056c6698c8d0dfa018c9b784bb059202b414780bd1829056e18385fd0bfe105c2a5884115da125c0ad8c8f0efa193405680bd051e306225fc3c1066e12ea25ec3d9023e16842d4853307b2182c30485fd0bfe12f46928cc91a46124443f850b0a962bd40a89287127d12f6183869d060b0c1c2fe85ff0a4e0c146ad4493a40605a21ffc1251a2d0f6600385fd0bfe2f6c5f38bf7060e152c8c98aec8713049468c4305860e125c575423d800e2f4408f8ced0af633d420b8cc100c6001c5e88c65045e486c63f823d015a02f4603828f809201a403e423d8ca21d64394864d0efa19ac67a8417198233bc24b830502b20a3c00a8c34845f08bc136826b199108be3568ce681a7345c004c4971a31001e069822f000e002430f40d3845e159c003c0090bfa17fc11e808d07fe001c6328389000e319c63182270bfa08f48d783ef045e1ad42d485a101a608dc299929724462524202924681a7034c05080a7045e00242a0423d8bfe08f4045800902da007c0198cf7071208bc00386b507b208dc24984bd249a491c14681f5180512f606980070d6a4b3c2a592d087b308bc0048cf70bfe0a041a7835325420d5415f85ff011600240b680c7247e05bc67b80d307b24c7c0da8c8e87b330fc0d58c56847b0e240038c6318ce001c06980a1014e08bc00485ff183e12f463240d381a60f6411e868b0012034c11783d90a9a08f21ecc22f00120f642a384be847b034c04680090bfa17fc1ff80d3071217f48d7822f000e017c6318c6f18ce089c132823d046e106c28592168c2f076c1bd40d3845e034c004827d00d6123c30b468b801208bc30fc27d0c49185e11780d30acf00242a6c5ff04fa0d4c16c800718d1034e11785ad0b42034c1ec8cf7097e0fce99292e106d20bca1ecc0c3018208bc00388a518bd034e11780090b5a16842ff80d304c20d3c1a98355057e0f640458cf7247e05b495082f302de031c1b48bb713990f662ff822f001209841a7800718c609949758c6681a70fcc1c4822f000e1ad402f806f0bfe034c11b84930836105c96085670c3e089c4b582312359034e2ff83d9011600240b6802701a608ba1f9c3f3010a021c67643f3800e1ad41c4822f07b20fcc1408493046e017c056864b0ef618d45dd854b0c2e334a1f9c5ff011600240b680c7247e05bc67b822f00be0d3c1a992a106aa0afc4e68085015a192c327877b0ed619fc33081cf020e30fa1ecc389000e319c6388c6307b2105463a43d9844e001c6388087045e002402f85ff015a193c60f8c650ed60a04345929906a50e261178007001216b42d085ff04f20d3c1a9836925ee0bca117c007001217f42ff822f18d6022c0b6803525e6001c11792fb18d617fc045800902da031c0138033071212fc35a808707b23324673845b0a96124413f83f30a9a06d4694454d80be) (ReplayFast.packedGroup 6 0x7122a0c0cd00c2493a0cbc1a5032d149e03593188a0716f497245018bf24ca227fc5c109fd0876035821c89ab17f42ab422180d6088210fc06b043d088e0358222862b17fc18a44bd8b7e17b2226c5c3089912ee2fe855a822b01a408a409f8112027a249c5c10a0512462e0850088a7170c229444f8b86113a225c5c3089511462e1845088cb17f42ac445d8bfa155222dc5bf0bdd10ae2df85f0863717fc18d43138bfe0c4a0b3c08b02cd0596045816482d7022c0b543db80da0f6a004c3ef00110ffe003924087f3174c8df43f3872a46721f8c00717ed0f760038bf087b3001c5f743d5800e2f9a1c5c00717c50e260038bde86d3001c5ea434d800e2f4219bc007179d0c260038bcc860b001c5e54245800e2f12119c007178108be0038bbe844b001c5e34213800e2f6a0ffc00717e9074e11380c5034a0784041826500c6032c0b8803f242a18d431b86390ef61df43b586150cd21a2434c86590d0600640cb815924f218cc11d80f103a2135421583090b9e09142539182838b4ac403a4199848207d20cbc083019605c40ab416d89ca00e20b4c6b702bf1d7c35341558c721dac355937682a7030c90a414f833218440cb40cf80da0f72056c72b0da1013e85082c71f45002600985ad0b42002467b83f2801302b40b48013009e4c1c2fe8009172502b6009804f260e31a40278013015a4c1c2ff834b19ca0a6c575823113d902b600993070011013e02780ad002616842d682f323fa004c0e18279038902b60aa860b0c12004c91d819d019e17fc13c85a10b5a013c17981c3069e053c0568153191d02b63058609033a02b40a9c4970f62046495440ad99de02b460c414f802616842d6804f05e6070c8fe834c81a71b5438240cf809e0b22056c17305361e8c3cd404f8bfe004c13c8369069e02cc0a7862d002609e41b4829d0c16498412e404d8ef619a2009c1ff1a2e004c0ff8d108027013467b81ff019e06e40a585ad0b420bc40af80130bfe022c0b680270066087413f8224802701340a585ad0b4233dc0ff82f102be013c30583750d1a0fc406781d30bfe022c0dc816d018e4934043859901a6054c009813907f217c462481070cc61d6432880ad042602fc60542139a12341c22b8a95155d07fe027804d000e033c09b8be717b6074e04381b9247e06040b7924d19ee001c5ea8bc5258e2efc5e0826700c206cc021815b0122190c3be864d045d056e003824317a1033e06781d3009a001c0ad8bda83a7033c035804d03a6001c1828be683a7033c026804f0c160de422d81d302b707fc0ad41d3810e33dc0038bd5255a2f145e5806103660d5c1098bc101922fc420a80ad0c96193c3bd876b0cfe19840e9810702120afc259868c845f02b420a8bf08427001c5e88bd50c16496c5df825b04862742067c04d000e08bc0268007019e084c5f340cf809a013c67b85ad0b420bdc305837904261a340a5815f07e2021c0098cf701a6022c00385ff179e2f549568bc517960b1c0d98357015a192c327877b0ed619fc330807d1782035c999816a80fb0324083404f819e09dc026804f03721892027c04d009e3494688800717b6339c642814b25f604f4693857b092234a42a58b6e809f033c035804d19ee052c2d685a100fa0bc4027407d819e01ac026814b0466013e0af9319004201f40274233819e01ac0268233060b07fc03e4233857e033c0268cf7000e2f9c5e58bc517a2021c0d4806104da15ec5fb84170a960be497382410ad61d5c3ae876b0daa1984351930a819f01340678cf70b5a168417b85ff011606e40b6801f0296057c11991770591054e0a98c488593001c5ec4233826e013a117c21317b50896672854b1a3d033e0268cf70b5a168417b80cf042745dc0ffc04b0116182c30485ff2621054e1638cc681a701840318c42819f052c0af804f800e2f9c2bd8bf70a962f42026c0cf009a124c13f92d925a901360278d11009e08cc026404f809a084c0278137023e16b42d082f101a61a32027c04d042607fc117404d819e01ac003860b0bfa07fc0278bdb1a4a33e467381530922152c03e804b009a0124942825718064aa4461404f8c1607fc1bc85ff009e340c6468ced06ae30120adc06b00f9039608880e4809f033c0ff860b06f2056c035807d0c120124027841082b7001c5ea92d702b507fe067857b029e01ac11282770afa07fa112c07d00460f520ffc06b0b5216842948305043d053e003857d17e9033e0a780cf18d2001c09b8bc6829f033c638814f18d6004c633860b06f2317c6358c6302d207fc1f889c683ff021c06281a900c60d5c1498c65000e2f1c03382430c5a2ffa067c0cf03fe0892119c007026e2f6a112c0cf029e34940418c85034a054c9718d1119f232140628cc900c60994056864d0efa1a6c2488ce704ca001c5ed860b0c1207842a5823b0482090c60682332515071604480b882b7001c2fe85ff17ee2f445e5854b060e1172067c14f000e033c5f3815b026e345a0adcced060e340c3058379191a0d5c9a040cf829e033c112815b038a125c09b8d18845f182c09b837482b7053c003822f232604840ad422599de125c0ad80072549033e0a7860b0bfe0de40678cc1198631f418383570dce2b320aec6510159033e031860b029e0de400981af010617f42ff8225019e057418383370592)) (q (ReplayFast.packedGroup 6 0x31163348c44989318c43bc4c4783b60dda5c6cb8d087131163bc85de98873bb40bb8e88988305c40b98e6c987f48a40834c3d84ee30aa61bc6b3057930d62af82310efe30c695a830a985b2c3423c84b30e421cbc2624c2b83ca087a614c3730539309620b83830a160f4a610c0cd0dc5307e04384150d0d306613881b72501305605f80c51acd304e0de80b88db70d7436c86db0d661dc48bc4c0fa2de431c2859160981b133c2764c0b9e42152c7b04c0984ca09a478c4c07892e0fd2602c54b07ed300e13c829c980319642f74bff817600f40ee816f01252ff684c90c90186105c37146fd808e1bf25fbc27d04392fd606480cd1cbd1b8e03086e297e3090c0f092f897df016c27d81fa97cf016c01c4be58bae16d25f1c1bf01ba04525efc1a724ca04325edc4a709861cbc39887090ee210ec2c285dc97b346f436d4bd586760ab41894bd1896202740d04bcf899a13ba5e6c42108e210ea5e5c6250e712f1e2ea853b08b52f161ca80ce9783112c2d58612977f16fc8c64bbb8b52184a5dbc4bd0b4613fa5dac71105422ece33482b8971b193c2f74b6f89421312422c55d10892da6384873b09da163c21c4b138bfa184a57ac3b708a12bb62cc86430aa12bae1db849094ff11d453f843a95a3136422e464b8c9617ba566c72f09852a0626e803894ff193c3bb85dc93d3157c2a849e78ede17724e6c10108a1272e26e84db007122062548880938f11fc21d80e70342071c264496f852e02e24b3c31f0c252106251884092931b141ae493f81fa11320bec0eb02f924b609a819a91fb17c42c085dc91df136427f430f85460c3a422c087010a2112452d3150bb92206041808110ff072c0bd48498a021c8c3b885dc908b133c2a8484188461272377c0630dde49fc90c800fa502003c108481d810e105c34347b9803e07d23d8c1a5019a125c00547a380ae07ea3cdc7a3035a1e6a3d1c7a31ece06d47f647a3836606bc0db8f6c8f3706c40d78fb080f30f341fd80788f1b010c03080bd0f1201f43c5cc270c811e260bb80908667099c1ab83328f0f17040fd4785817e011414747838f0243e41f290ee8f030f841f190f28efb1df46e980bb1d351df606080bd1aed1dee0df80dd02c91dce0d982c7020d1956061822704d6078432a476b81ae06e40c081648ed32f94309416d89ce05b21ccc399072e16d2027c04f22111a5e34b872309311d9e337864701251d8603481c301710dbe1b786128ebf136427e475d894216523adc27b05391d6613792808eaf1904049475584a6184a3a9c3510ea30ab48d4433f867e02e23a4c4df09751d161bf83ca8e7f0744049929d0d010bae17582e70b691cf626c84ba8e6b196c3224733a44a03c2368d2a30cb6498c36880768e570afc1a44729895a1132392c03703f51c7e32b867f01de073c38ec2b90d661b641ad471b821200668d180188e2f09543094715857e0c02387c5bf0c251c160848c270cad043e231810e8dfb10dc07846fb805207d232ac243007a195237cc4ad0c251bde2ad86b08dd7014c12a86e78322027a372c4fb077d194632885628dc3103c30946df819a069432286410c8e498c0268615020e055c0e782bf06060d541a446d5871a0efa32ac23b0caa01d2368c0f108e60422367c5f10cf60d721c9c393072216d2366c07524521502364c637253a024a360c4b105eb064430942ed85da169c17a46bba4fa0f3235ac41d0ad91ab60d8923c8017021c005428f81020a3a32ec0630cb914ae031852a8d57172c8e4462780ca189a353c26726ed1a9603292ca80fb069c03e469f80da02e20efc1a703bd1a760d3869e85870204161469b800e464a34cc05703e901e602f807880eb017c03a407780be01da03dc05f00f5154e2fb85528aa317dc2a8454f8bee153a24cc5f9093113c62dc84f082af020c0ab420f80c6083a04ac081012908ee042823a82b3020c0ac43cf80ca0f3a1e6c06507990246040809087ef021c1fb43cb80ca0f2a1e9c06507a50f4603283d0842f018c10b421180c6084210ac0630429043e030810e82130184084410b80c2042a086c0610219041e030810687eb021c1fa40938102024a15dc5bd05750af62de82bc887f16ec21f443d8b7610f221dc5bb08750ae62de82b8847f021411f45df8b6e177a185c5fb061512762fc849c893717e424d430f8bf60c3a186c5fb0619178e2db85e2887316ec21c44f38b7213ca276c5b909d913be2dc84ee8d2f1dcc38f468f8ee61c52346c7730d811a2e3b9873c8bdb1e0c2f646898f061a9233bc7830ced155e3b585568cb71dac32d46878ef632ea342c77b0ea919f63bd86fa8cf71b8436f466b8dc21b22334c6e10d75198e37086968cc31b8433e46598e6a1cca329c7350e49194639a87168c9f1cd4387464d8e6a1be2325c7350cf5190e3af87508c731d7c3a446338ebe1bda316c75f0e7d156e3c6855a83c71e340f146258f1a1d122acc6d50ab1188636a875c8c3f1b5438e461d8e561d6a30cc7590e3518563ac86848aab1df42aa46078efa1b922f8c78b0c0d17be3c486068bdb1e0430345998f0e181a2cac7850c0d159e3b485948ac71d9c2ca455b8ec216522acc7530ac5078e34381e28033188400c45578c3a00622aac61900310716060805f0389153618381af04da0cca2a3c05f034a030c113803f02e2) (q (ReplayFast.packedGroup 6 0x302c32a8f208fdb02cc035806900ba009c7868edb1e2a39940618c09082600f43f68241064e0c8c147816503ba06b40d38fca8fdb01ac78c8f1508ca3c2c121854b0fd934de059806b00d20174190831d03ba1df47798f0d1db63c5473280c1034e3024209803d051e090c785477d80d201743be8ee91e623c0c7ad8e7b0186089c13281a7010e104c01e92088efb01a4033805d083634ec3be8eff1dc63cac73981a7044e020401e8d369a77142c139841b00d201740438383195a152c76e8e671e363bd401e80bb044e069c69bc075254632d2695c06d00d634ac79a8f0f07c23ccc79e84010aee3cdc79f8413070609cc2858cad0a963c72695cd2b025e01b40358d371a72428c88e83e10aee444c8978401083609cc2859125070632b42a590d29a730cc46834d37a25a0f8c8904d2b80d2019c0a3833100da12342238d2b1a67445c1f091209a5701ac2be8d331a4a0f846954d3380ce01b42bb8c930afa4454696c06d00d601a402e83e10082427c7d0902321ce09cc06081a700ea18d431b863d103a4a74357911b052a10140e580931d8934ae84e8d29844e4392372c02b00361b92415c68d1055189e313801107a5349e0c9809e9a4b01b4035909f19a615f48904d23804e006c0c481029a43111c2464d1f81e23476219848c9a3313ec6684d17810200f404986450c824a8c931868700ea08140834ced82ee33b268acd151fa605d474c4d1582ee05c47464d118c2605bc0c880931da1343e2c9858708d13426129829c9a0f120c23b88769a070cc42464d0188821232610c1ad184133f6059802702ce329c8f7430b884610e438391c3256a126c0b88197039e0cbc1854cf980ce0f7267bccdf0edd33d66778d831ac205cc6c04cef99de359c0ba8db499df05dc0b88d6499db024c39ac73501e133ae03380691b4a06b40d38db91b9606148cc4ce584e6099471685791c1d01e600b800500f10ebe0208077075e181c31b4ce18ac213ca450c42123c12276191829b06f51fe629c87f8912f175417d845a912b108421c471d85421c7242dc53b077d20be22c8f7a903f01b40359048902f205c42c847310e5205e238847d10a91f1663982b8878f01b40338e570a163912198c81705fe0cc41e3806b218a01a47e28879105e205c05a80b305fa207c3e282c706a2450a40fc22722da1f262be9100878f0cc443c882f102e01b4035806910b63e3c7e083e305fa1f2440f83f9078d21be30383ac90b7205c17f806b00da21e422c90bb066220bc40b80b501660bf442d87c5058e0d4489f485b80d601b485d822722ca15f487d482f80da01a40338e531b5e1164723482585fa1f3c4128801044e0b1c413c2c50e39205e0338e29066201a4036912b223e3e9c1f1845910a91fe643a882504121f3a3ecc06900ce36bc1638e368faf432c8b2850b22e10cc619885eb00d6429419887d70bd601b42bb911f0a1644ca3ebc3310bd6122c015801b0a7214ec42d886b112a0efc1d39114866311bc245889d05fe17a417e813502761f5c198882f19c221e42e8806d00d61f6429784cb09be22444378817112e22842dd84a708420a8467243318a0a0cc4104882710421fe4412489d99d6116c2e9887910be0f2444e4ceb80da447a674c5ff063e127c3094ce7864e027412f4bd1864e2f42672c55d0bee460a428cc5725e920ae03590468d1b089c82b43c78412216a198c06b00ce0cc442d888d10d621d441584a708421744261872f0e621c24347843908d20f84700433180da01ac034885110aa21cc3c88863104a212c40084a70b9e0a848098f91217a3c5c26181cd039203241e387310dc61a3419882ce90a3339442c88510ff3129c3fc84c299cb01b403583c921791fe6210872f0e621acc34791e1103e1fe4671c2a105713386446886b1056203c25382a109861cbc66fc6b305711f66036806b19b51f5e036806b0faa1f3c3e487cb094e1084261872f0e621c2434791b323c20e9c3ec87d719b7135c2974cd380da019c711822721cd334600d802903f519462e6865123c11e1e3078786866706a4199462784ca1bba108c627042133368ec835c99930ab4661c31f062933061bf83df079532fe13982109977407c11390128a9309f42a44cb584d202fc9404cb183d60872656c3f70ad218743814cab813e329e190918698d706dc13a8338842f09ac10b428b80ca142c043854b03c20a2c1088bd597aa1a42145c28b04761a8c5eac6210ad10a2e1458c6b0ad1190e4a485e28a9f1664321854e8ceb0c745ea417b8cea05ea652c5ff063a184a64dc3a7181916162c2858718b92da61d38b68992f136426a4c95864e027412d4c93a23238b41f09122991f16f46344c8d9be642741f0909e9917039c15d4c898b2a46f415c4c7d811a31f2642c26b0d0d320e2e9845a9903158c63fc64f087131f62d184ba98f73bdc77581731cd5314e0448c5298f3022412d4c7589de31ce31686b698970c8c6254c7185420aea637c089011612bc07e819e98db039c0cf4c6b8c3a4bf2634d19f0a05319e2e0861298cb1dbc631c6b30a05318626784ee98bf108c21d4c5d8876316e15d8c578cd21c4200ec01d005e07d2289c5130b691e1e3c3825c98ab166431684ec98a70974627c01d005e07ea625c0892661310e2fd85ec9883310c6208ef902ea3a52621cc431f9d) (ReplayFast.packedGroup 6 0x447420583e122250e1e2e485dc859b063c0348067081612b425883870d5a0b340a082ff23311ab603680671b223d3c1f08f46870f1bdc0c742cd902e21b4431418f97ba03440c7838705991a762ef91e505750e1e00380b5016601b40358069070e1f3c2bb88751e9e43e469e8fbf2172458c061822704ca184c0da841d025a40ec34e8025057e44f41b18349063e0c4460490dd1fe63b4404281730d5921d63e78387000e0f84695864910ea2fa40358029216633548254be987c201a401483c71f7233547c1487580da00a43c18cd520b91fe6061822704ca1a1c3718635000601d23e7c38700d601a43e79103218e0f1c7e347cf870e01b4035806900ba43e47df90b91a72030c0da822704ca1004206915b1da2307c01e87918c6a01d21c3c06d07c60e1c439879109823d4c096903e870f0f8c036806b00d2115c23b8f9b070e3e2a3c8c06d00d621cc69384c11e2604b480742cd831e01b45ee80d100d601a4166911d1f4a428c87483c788c6089c3e742cd80da0344035806907c63e8484f8cd308ae1f3a0c7c0d100da01ac0338d43059a0b247118df31c4e2f5c22a8e2b00d2019c4398613028e120c0c78877233247743fc42cd9a862f74068806b00ce0b3409683c708aa35144398d27098237121e3c06d00d2019c6a642cd80da01a40338e191c8a36b420c81b508c639543c8806717d201ac6fe8bed00d236b40368e4500ba15dc0968e57078e375443a80c507f20b3443b4d4980da019c1c586129a870344036806b00d2019c6c68d8b1afe361c6c884631b2a349e439848310ee0bf43fc4bdd80ce2f74693857d1b29349e5ee8d2707c615f47af4d2780da15f47a94bdd81a22f746a1806d00d601a40148d270afa15ec2968d4907c6431c7e3916f08c6142c43a4d4980da41f26a1c06d00d2019c6a1812d0afa15ec6a48e451a9b36a46e88457098221ca6a4c06b00da14b403480671a8a36b46fe83c708c621d26a2c06708aa21cc2608dd89a87019c2be8e2a9a7345341f2916097bb01b469c888d17ba15f469d8d3f9a7a0f946974d3b87c20f8c8a94d398a62184a69bc46310e513ce2b082bd18e613ca695c88d1a6134a613592909a4f093c34c4d218afa1e0a436c47b08e621b2683c227103d33e60d9802498bf0c7c0b24c098036349a5eec06d00ce2fac5f083df17b92f6e31983ec911b00ac00d85c30b820efa298c06b00ce00ac2a1800980120f52283c4a318bd03460688c090a0e33e4446450781a214c460485071a0e2f6c0338d210a6a33446f14d218a0e04d42984d0797b6019c09a8e2a97b70cc40368bdb026a34846994bdb8056006c5ed84470a6a0efa5edc3e100d61f5409a909d0afa34a2283cc0901a214c45ed83e319b2141c69b4bdb80ce2f6c7294cf9879221ca66cc3e100d6454c859857d070e1e02604cd070a6233e42378cd901a20cc4447806d00d601a409a812f1a66427c7d0902310e620242be85c921ce1774604869c9a0f14c467c806d00ce04d47114cf980da2f6c8af450780d600a466a85070fa933660688331111e0e845ed83e70dea18cc35987750bba2024619c58705752f6e068833117b6223a604c76f0d6631c25edc47b10e51eee3b78709087d14c62988f630f760f8c1f080d10caa019c119806b0c9215f47878f25070f089c3ea43858102021c6b084091b1d0b362858273250249fc1e98015070e0e1495e82cd058a17742ad876c8f77019c6c940d180ce03443dd8d92913701a40338d7f034e01ac6c3806d1b1a01742be85771b12365c60480c50836142c3fe83d30022005437147fd8dda49fc8d19281001a04223ddcd3901a201b403387bb1c4604d472247bb8662341c3dd47ed8d6e30bc11547bb8662034403580670f7637cc6f18e2b0aee38b428587ed0a6a33423ddc0d100ce04d4729479d899e1574277477d89ae13fa37bc027003612b425881028c9b19343bb41c58f76072c42640d18efa034409a8d2a81a31df40e283e301a22f6c2f1876f0eee1acc32c84c309520af43fe80fd0f391426138802481a307141f183e118661df4695833100d600a437b889b01a22ff42848cd589f61e8a5fec57722a91bde03580290a6a1e8c284c7dd0a0f412c113857d20b9034620d856506621e541f183e100d60f2428585070a1242cc2be8401213242fc134881300d6426406180691f1a335466c805d025a40440d38bdf17fa0a8406886f7057507161988d07186633e4198806d00d642e42bb857d22c643e413982270fba01b403590b90afa43e411380c300d23efc69e80b50166178c3b787750eee1acc319865907ce131c2618041034e1a7424f84a9004a0afc1628613038a44f415d835506920c843ce4d3787c645b2619c77d1a5630cc1988d0700da04d48b04c3387c634ac3be813522d91fb644d8bdb0bc621ac3bb80fd0cb21edc25484c28efb1df47b1453180da3d42296c5310b4614b23bec3310efa341c036857d1e5201ac78982270fd9302e2028e708fdb1f742f187770cb2130c25087d08efb34ac67c83e107c6192432ac02b0036170c2e083bf186519262bb865500d63c447a5850b04e6106c3248f45070632b42a58f1e8c9301ac788857d1e4e089c0618f4b04e610147378f1f04864a4432482c28cab15f4200840d0816184c69b87ed0caa3d5c09d877c8cab1df409d8f2d1cea)))) (q (q (ReplayFast.packedGroup 6 0x34bc60881a1019205dc67683a70f651a06036840d081e35242e185bf1a5e0f942468d3c83a702840368067071603440358ccf03a61b8475941d380d201b40358f8b0192333c060803f00ce0e2c0bb870519da1914323843324c61b4430a81df2172074424683310966184c25887ac838b028406880c1007e02d4059806d00d601a402e801b0052071434081d30afa1c547c58eb3212e05dc382881f039e19141aa835724c607d4855807d063e1caa38ac57d00da01a43e38d25044e1f5475f8f9b0f82334412083230a761c543c647c7818200fc05a80b300da01a402e80750c6a18dc31e8c27009a4a7435787051d023afc03e86a704ca0a5415f8ec906aa0d2418883030f8d074e036806b03a642f23e1cc572365074e0e280a101a21f0c0e947c7832e3a323e1c06d1a4a089c3e090fd049e41f23e0c6110c1e01b4033838b0df61f4482d41d3818200fc03680750c6e4a743828ed2838b028406880c1007e0714409863b0c2a073c1aa81c501ce01b4035801b0052205c41a879717a20c840c587c103ea1f1c3e590490bf61f0c2de806d1fae414411881d2906b1844307806d00ce0e2c31987d4902f02d468448138c22183c0368067071602d403a8d250c661f541b78d088fab341c3e5c06d20b51a0605080d1018200fc34192a300ea1a0494e806d00ce0e2c30786110f961e241208d250fa21bec683905a8df7006c37d47d1816a0dbc14e47cb80da01ac75981531d7e15f476941c582de006c04f8171016601b40138255063e05947eb40a180ce01b40348da901a2388c0e280a11ba2069c06481090cbe019c0368dd10f96010c0238d75081a38f23e5d29d00ce01b40348da9019201ac6fc805d0e0a35d42068e3d080a1f2c721470582ee1c123e5c3811c121e5604281e10aa91cfe0218705817a024a050c06d00ce028409d8e448143205c033806d00d211bc07380b3004e02846ba87051b7a059c0c181408e0b019c03680a11aea2f841c5801b0e0a027c3d4840f10e205444b388348e0b019c0368069014235d423780e70282019c0368be107161b02050c06700da01a46d480c9014236f40d687050e7d0286021806700da01a46d480c9016a02cc013816702de03c432b865b184e191408480a1034e02446e88e090482090c6148e148e7f010c0ba80f08e2f03c4336c65b0cd91bce0598027030a0c440b2465582ee1cfa319c01b00521c5c0fa43eb808608ce05e8cec838b0344033806d00d236a4064806b1bf2388c5f0838b00ba08cc722813b1ba2069c44887cb0bd615dc2be83eb091a392c70a86f50de618cc2568273018a1acc38987750c26178c3ca81c5057e188c409841d1a1e0ae20e2c06b00da019c6fc80691b5202d4059882d058e38c41b1865503891f2e033806d1c910e1627e82cb8b5e1142145c3b70c9108ce22b818f88ee11ec198888e81a301b403380d1031e0e1411987cb0516019c09a8d94851701a4033813b026a35fc6c18463113508ce1c2823301a201b4035806900ce01747118df31b4a388420c8e2b036a118c1bf85770afa33946498e0f0a160f4c37882cb1ae21014712828b1c0d0b2e0408265017e0b2a3e5c1351b191e4e13287928f7702cc03480670056009c122854323e2118c34d88708f2709ac7024385831e01b403583850f26427c09a8f128f270e140c787930f7601b409d81351df91eee1c2818f00da3cd409790228f271f2c02083850466063c068806d00ba071c06081ab0f7634cc69285770afa01d48918d2d0c6a107413987930d0d1eee0d580c100da017409a8f530f7615dc2be8f551e52107411380750c6a307c3438f4d0102302a3e5c06d04660e14887818f026a3d0a32ac3210691192626b84fc8c4f1dd42f143c784ca08f21c2c3e101a21064119818f00da01ac033805d070a06d423183c71a6642742bb857d1926439428580c3044e189c3fc43c7831e08cc1f0846f026a001c32a86491e910e160348f9f026a3b82166c57d21c908ce166818f026a019c11983c7059a22341d0818f08de0344034838508c635fc3248ee6870b019c11980d1078e0b3444683a1031e11bc1c286490f951f3e05a836f0eaa0a720fcc4fb03f11f2e1c2841900d601a402e8f171dce100420681b51eb239e404387cb184a3d942bd87f91e5d1f2e05d808700d63c5c02e927f250209ac791438580ce10640348d7f070a100420681b51b1e35846ca806700d6361c02e85770afa365c6c48c2524fe32d23ddc06b00da3c4c13282731e5215e47aa46ad8166009c8f7864d8642059a1e3c18f01a20b34036813508023d341e3888d09160e8423786ad110a178c32683e68d5b01b4033838b092e33f477843c7826a123403685eb1ea50b3644680d100da019c164840b059a10041e38f350d5a01b4692911b1fca125c3e846e58cd20af21e3c2cd078e019c71586e51bc51ab66918612878f034420c840d080201ac034805d078e44a47d490a71d8e021c0da846301761ab43fc90ea8d5b01ac85380691f521004894805d0af644d413987fd18490f1e015801b059a0efc1d0818f08de1b9429d857d10561f2c3ee87d50bc6129c3dd42cd80ce063c068806d00d601a42238d8b1e6a3b7c7878f3d0afa0f1c792418f831e0b34356840b00da019c37bc6f71c460f9488746f787c60f7c71046ad859a063c03680671c4e) (ReplayFast.packedGroup 6 0x20b2166c1c701660dc442681dd064e1fc495b87dc841b223c69b83308417025408583e307c234ac0688007009e039c059806900ce082c66c81410816184c1b881dd0642178c4048c651079082e04a810b07c60344064806b00ba178c3bb8659041634ec8638401081a45a476b8413070602ec05084c7099206d42548d1684170344085809507c20f8c035857d04161e048598bfd02a6099420d850b0c6a1a142b6420b812a042c1f185e30eee1964068806b00ba103410583c308c60f148628ed50142131a105c0d10216025401f83e30192039c034806710e6178c0a08777038e196426384c9038a129c25487330cbd042e085809508b221e20fec4051ae5042e06880e700d2019c0a0806717d601ac6fe83d9009e0344085836b06e238d430982c705f2076c25688210f3e03ac3fb410b80ce02cc0ee878f021635e40b781c71ca6034402180c9012a118c0e288731096197c94e9225012603c405f84a703f30d8426486590db9042e0338beb07b20bd2052c3d90c25013e027810b03f2199c378809500ce38841bf8e2b00d236940358df300da15dc649841b0a1602941e941f9812a019c036810b009e38ac36885771926106c2be8e0f00d637cc67280691b4a034406487731c3e38840238bd7059202cc02e81fd1ae202040fc80bf0806184c1b38ceb03ba1a1c0b7875683fb103c309819106ce46620fcc09500ce013c7128413010e03440858e21008e0dfc71580691b4a03240358df317ae0b2402e81f919ca15f467e8e0f1b7202fc0d6933a821703440338069009e3694064806b1be62f5c164809500ba10346b880430802102c7128413070602846e581f90cbe1dcc0858e1f035a36e4379861283f301ac0338df300ba1e54703410b809e019c06880691b4a02540648109014b118c71440a18086020406481a70e0a02f4322864124c6155c343820b020d013e036804f01760284699840d1d8d028602780c3017602541f0857d21ca103475d404f81a2013c04a83e100da01ac0508d33213a054c16640a181a200fc0278075014215f468c882a8143223405084012251028604a804f01a201ac853815321d601a47d480c9007e01d403382c900ba021c20983830142197c3b9910d014a40ac03e81a70e56081494040a5816a02cc1b681dd0f1e463414e40a180d6429c02e80a0809f0254068803f00da01ac034805d0c6e013c69990a71f5203242009129070602863ca90d6809f028436886350d0a02540358069009e3e1c2bb84010afa3eac7d18f970836142c13485690a963e4a027c88d0c6e489431a8c2701a200fc04a8067059201ac03480c903f215dc200840b0afa184c0fe81090216029405481ad041a3f9c379804e841b18d4922863700ce0b24035805d07060f4c2aa820d19fa3f620fec0d10192025401f801b0052118c198848d08660edc078816f23320c8c0fe846510561f6c89991270a9643520fcc06701a2039c0348144838b06d42318108814302541f0806b213a18d4921806d00ce15dc2be8c9321ca142c13482272522433a04ac0d1016601b403580670716028401f81c5012a344c84f81f91a6615dc692857d2246439c13480c302a618dc31e929d0d5e0a541aa81dd0f1e05bc309809303223b120fcc06d012a448406880950142071401f806d016610342bb8ec51a4a15f489180bb00ea439c13486370c7a4a74357829506aa2ffa04ac1c500da0dcc2a2809521fa01b468c905a812b15140e280d1014210340fc80c9016601b403580951da642f40a986350c6e309c94e877322820dac5ff409586e6025468c87d4812b030c01f806d00ea18dc94e8d191d4e01b404a87a5848641420fcc0c3007e01b40358069003600a47c5822700ea3f0c31b929d081a3a0404a824103f23e022a2c1c5014215140684797874e11cc8a5454586e615141b5806d00d601a409d878301861e941f28fb5215e1e5c89b47a5818601b403580691f7e42e489e8797844e099467c454586e600fc036806b02761e0c0618d3f0a8a42e40a98637253a01b4033838b23321e3c6884545818600fc0368067071601ac1f290af02a618dc94e91990f1e05bc309809303223b321b9c3730afa151237dc24f0df50dce1b9878f00da019c1c580b30c26077419380b518511e3e05984b103b915160368d40838b01b40e28545203a01b42be903e8a8b034403681c500d6403c05080b3004e054c132863525761e3c0b785451d3234540b2901506062fc22a2c0d101420714036878f02de01ac80781530c7a1abc13282270186006c2a2809e8f1f01b40348f75019201ac80781530c6e489494e80c3007e0174078878f20620e8c3ca90148f1f01b420680931d311b7e0d380c9018200fc02e86350c6e18ec6138687244a18540ef80f103a210cc25c8d028da30344073806900ce04fa340c0b3004e006c0c58c5f013d074e188834e838b07140d3806900da06947b5806900da3144033838b19f9071605080d1018200fc059806d004e07140e986810da2352425684b10816059c68a878f0f4a1b7c1d187ad0c8a1c14769857d1d7e089c3cb47ad818200fc036806900ba4a8c03a81530e563f0c2be8f9a8e57498c064807d0406155a36fc0b5016601b40348ecd1f6a3fbc38280c90dbe191489b92630ee51c56382932d02a51b46073806d00d21704306888d18a2)) (q (ReplayFast.packedGroup 6 0x191494e9263040a042405583c3014102ce00780f1009e04ec06880c9012a01ac033805d03be08d414880b3034e10140e98df71c2635cc13280c502ee1cfc94e820483a71014023837f00d6019c02e81d308c60f146bd80a11bfd074e0d380c900d6019c084865f253a1c146b58d6f1af6099420c8330816707f40338dcf008e019c5e48dd904160d8c05a80b30aee10146ed841b03a60832105c02b0a86094a0fec0c900ce01740fe837f04ce02ac05480a308360f1410581090cca02b41b6836f059a37642bb8dda86df019c70d85771c390b360358067059a38042bb8e0286db019c71c85771c750b360598067004e0d5c1638333039e0c0c0b7817702e205942028d6483fb0324035806700ba37dc6e78e131c5e09940d380c506ae082c0e7817703f90a4604a80f1001e08d40ef804f02760344064806b00ce017414882cd08260e0c1338df71b9e384c7178265034e03145dc4267819201ac033805d008e099c6e28dcd0ee6197c1a4c7951b8d099e02380c900d6019c02e82671c2237c43b9865f0f2a3812133c0c900d6019c1a48df504ce0cc42318dfe869303140d380c900ba0994311833108c61f62166c06b00ce01746e98dfb1c2e38cc0d380c504ca0b1c7278623083615dc7284291812a03c4007823503be013c09d80d1019201ac033805d0522374c6fd8e3f1c2e069c1bf8047018a099410287951c150a460278291012a03c4007823503be04ec06880c9016a02cc033805d07060b34307861106c60db4340836f008e0dc41a482bf0c660dcc32f807d0a8236d21b9c06b00ce01742aa837303c237721b9c0671bbd0dc6307801b063e32aa1b7c41300d6019c6fb8dcf1c2636ec062826502e21ec4720436d8c221042198c1a7018a1b8a17ac1f509210b3604a804f052203c4007813b01a2019c16684110c1a12c42568cfd19de0bd419884630f510bd624680f0841b019c677806b00ba37146e48dd91b6a305413285eb035a0832166c40f0c260aae2e185bf09190a4605a80b313d6004a11ac0670056021c11a854307a908d61488235010e019c20784050ed10a4611a80870102019c5de822f1aee094e2018612846b020404280671ada020c04380670d0210146df42058cbe081499d420d81921a1c32b8d1e84171a0c33f92630d0e08161e2810883bf003c078804f012a077c0684203a34a0f4a0efc531027601b403580670afa2fcc2bd852d1cb6077c67e84b1081e33bc3db850b1c01077e033857d17e615ec035806d0a5a04ec0cc853101ce184c0ef848b06620834231820b0fa22f4407587a883bf14c40338bf306de1f44033824104a60c0415f878d1af90666033857d1bb1003e078804f0276025406883e1001e0664206903703be15f480d41df80d6001c206900d190e0174061815304ca18d42bb840f080a184c81c90330d0220740d68fd08333003c04a83e101e2013c09d806b0332404c8068d191fed0666007809507c203c4027813b0332077c2be903683bf001c09d888d081615f48038613049e1f420ccc00f01e2013c09d80d10332077c05d80c31d21077e09d81df203e34647fd41df82a6089c132863d0d5e0a440ef8e9d1a323a3a0efc2431ff2346480b4199801e02541f080f1009e04ec80d82270fbd003e04a83e101a200fc064805d0182069c0cc840b081e100c102800f046a3af487881770826345a0ccc0c1012a0f84068803f000e03c4027805d0406003c0cc840d080a077c2be857b229e456420983830a1609cc656854b21b5077e202840d034e0344064809500ba43d467d90f10aee184c043841321ee1a041398fe10c461a1c0b882c7058a1c7a0ccc05d001e0f840ef82351d7a066482c4235834e0304064857d0af63b3c8ac81770836345a0efc05d001e00fc003888d03be197c94e8705046a15f430987d1049e3aaa11acec31a323a8a0efc05d001e03240e281df07860f140508ed90afa3b02101c09507c20344078804f034e030401f846f019201ac02e8203040a10041b682cd1d6e43040bb870519da104c1c186450c82191c9318557009a19f43438615038a01f415583f707ea074411a84a106150b3620081a7018200fc064806b0bd615dc2be8371059a3ab468e8cec859b01ac1b682f505990dc620d841321850db604080871d690bd6035826904c64242166c0c1007e01ac02e933b253a1c1468c8e9e840b01ac02e90b51d6215dc2be80810e0a42dc84a8641083609a43434203834e030401f8007019201ac02e840d080a42d466590b10bd615dc3e78613010e104c85b90950d0209a47ed933b02e20bd2007c1a7018203240a9822704ca18d49518c272486077c1e483c5001d06660bb8081018200fc02e801b00520b3403a82030cbe4a740cc80908407069c060803f019201f40ef820504060f0c1e2870085eb489468f42cd82ee02040d380c1007e032402e86350c6e18ec36f8c27244a1854132827100fa03bc41381ce841b218c1e4886a841720041e4880e821710c42da40f181a2042c04a83e1007e0f8c064804f01ce02cc035806900ce00ac00d820b041a118c0e2865f10ee050491282ff03ba212c0b780f1104a10cc863885b2165083604a820b041a042c1f180d1009e039c0348067066205040e384c70e6e19ec166833107c60f8469580070c2601ac3c7840b06d60be48599139058e) (q (ReplayFast.packedGroup 6 0xe7601b8023073a0e3c17a49eb88fe27360758584938f27344e38b5a939b129c2558936938f12a448f46cf83961b3a32acc73057516162c2865486bf198433d81cb063e0c64189814b065621fc1af808f050a096a4b3c4d70a6a13fa31ec63d08791ece29c87b2913716f4452482d880620b23a9c1670ea522461568347062520b6416831f1122070444d4891863e2244189482d863e20b444dd1a91123167c439482d905a059a447c3130382059a42cc00b10b122362fb84cf0aba22168d084ee90f30a8467b454f8bee133c2ae854e90ef1ea42ee4875895a170c439c5ff12cd21c62e58ab090db13148da85dc90d72de46168b8a90bb0e3c42e4863895a0ee44e6485f86461c3a42ec48b0895216e2db85b914d12136200845090970cb4382483d8016217a41ac00b10b915262e48548905b00d490e482b8e422b32413c09d064e12c45e8819d01ce052c15d85930939209699b85dc904311e45a6481f88ea2db23fbc47f0fee17742e48b78903b052c4204817813a0c9c5d1881388fe1fdc2f1480f83aa02e2404c4b1064e17fc6334801873a48723fbc4b10ede1ddc3848659138d1f3e2fb84d30b8e1d8c3e747f18c9e1d023efc1bf01ba059a3eec47f114919562ee876f0d661c2432a47db98ae10ea3eccb0d238a0d8a3eaccf70bc51f460b38cc28f9f1dbc2ef47cb8bda16543b791bd1866177a3e3c53709ae1eca3e0c1cb02fd192629b86488f6f1edc3bf47bb8bd6372a3dbd1c3161a2df23d9c5d30a511ec635882b88f5b11e42418b248f5330dc3b7478f94561e3c531479581d61e523cfc4231082471421c478f94b22354527878f14e11e560e58c7117b20d82362c3610d8a177a399c4210e651cb68e1872c8f1f072c6164789804607ea395c4210e550c3e26491b50bc507b618781ed0a051dce1e4850c8ed314ec27f475781d60d8a39fc3a7236502d605a80388e6703ac395c5c914fd1c7e388866918e11c560e587059292178237dc3bb0de707cc24846df8b6e16ec51f46dd8802124a368c06117bd1abe07586ad887e1aae62b82bc8c6716e43194179839605e2353d177027d1a9623e8471145d1a1606b81028d0311f423f84711665195e0dc81dc8c6717dc2ae86328cab10ec31ec593057518ce2678aec8c1b4c542f145698b96284a2aac5f714dd152623c88a4846b072c11a4545882e32b2298c5fb0d55006e05e801a88db018c60c41fd8b9207f21e7c55d19350f1e021878887870314353437384de1a921b8c0430e090dbe2ae8c0c86db070c2a44363894e2f3203ec06100f90b0e05d82c2869317fc0b580350bfa48e490e81c10025019e033806d07161eec1ee430b8a1601e2166c083010a0c3a148c1e50439099e2d284bc848b15845e7423d84ee088a119c033003e07ea10bc1e5044108462d982f2841b0dfc1e7407980f20842105c1e1042d081602b810283fb11d4210846c83bf175c26b852883a712948f341998b6a0e4c0c7c4e3007103461a98351063a46a2059c51b019d0256824822720b5017627283fd08b9013e01f80c300e9003e2858cbe801701a404a804f001e002c02e83e307c23ee47e38d191f050176034806700d636b46cf8db11a4e11540c7400b80d2019c007804f012a002c02e80b30276366a059c3e103a601a409d840b1ee50176005806900ce003c122809501a202cc01f83e10332077c309819900d2019c122806b00ba33f420584031f123eec73f8f691f6e15f40408413078e3e620efc40f03a70f840cc81de81670344007806900ce02cc6b18043010201ac6cf8bc30016091404a805d03a6100c67e8dab1b32104c0fe41d380ce01a45e181d282a712c40d040b3801e002c033806917860914370400b801e013c04a80d100d601a4033813b02a60f840238d9f1b3636c42be85771b4636cc0628265083602cc34084051b3236ac0658171034a002c24b8dae8167019c034806b1b3e15f46d182651b3602cc02e8d63047a1ab46cc4153809e04ec0348067001e0254068806b00ba054c6cf8d9b0166369c20684011ac636ac02184130d5a36640fec23d04d636820a9c069027607f40a98f791a323dba0a9c069081a00fc03582051d063e4438286452546054c7c286fb1f390816206857d1a3200fc03580691cfa3dec38a8f7c83fb01a40358f891f7615f42bb8f991f7a089c13281530a1618d492192911f29077e034806703a70914309419980d2223462640f1844e099490440b380d2019c0428da0814312b4228402b8946108c21c401b80861952007c0f101a2013c04a800f0166074c09d81fd03be006c01583bf086603240358067008602841198dc48143023c033805d0142374c1c1820b0332372460a8205036a375a105c26504e637242bd8dda83fb07f41d0813b00ce01741db820b0afa08340508dd8846b3004264420d80d6019c700420b8086020423780c900d6019c02e820b1b8a37c46fd81a702ee02f438284130706195467686450c82191c253865b24c6155c026867d0d0e185407781c5054a0fd4131830a8417023c033805d014237246e98c1504ca0e0c10281b51a05081602e80a100860204064806706920812050c043010203240d380bd01421c120fec13b03bf03240358067081a35dc6b38d6b010e104c0ef8d6f04ca0cc42318d7a83bf019c206857d1af9074e20080b28143) (ReplayFast.packedGroup 6 0xd6a59fcaa109022a5a340cb3f0d021eb4667479f89461e7a5a5c2b506252cfe5a58bcd167d2d2e5a58b5908f62c9a668d19d0a592cfe59f847316e1333e5a884771655332e2e585c715890bd601b802309b60bd2517c479145d330e52c8cbf8966293a65ac1bd033532b62db860c862f022c18b42b585660ad401c4ca58b9617245454c8b8b7a471a47ec77911f931fe90e841098db17242e58aaa98bf122c17f85f2936712bc4d94bc988f2120c59a482b896620ac586467181fa19c25c4c46f08a52e1620f85931495299e14f82b894bf169422084bc94af46742974a558b82474a525cc8b08a127de0a5849c9367122c530489b8bf22e4a0afc5bd0b2a16648de815f057609340478c6c8fef1b641b0417f839627dc0bf47b78b92226a3d4c5c717911dfe8c0876f0b22337a1cdc5870f8908d63d485e281d308d407485c307de12b41cd87f70f6e295452f8a6710b61dfc43989b28eff12842fc85610efe470c5868a4a8f6f1edc43a80e88f6f1fdc11a85bd07de2e4c5d18a570bf212843db4a6181fa114a52bc9ff0ac22ea24fbc5bd0cf219848de85f10b1a0aea49dcc73179d05e6254817890bb24ec2b088c2861f120c1874235846a03a41cdc4ad243a0e6c42e49b58baa122c8ef45ef84ee15fa11ac0e9095a170c43985ef046a29842fb89b50abe295c25083ef184a216c3bf91c3161a293211ac0e90b86474c11a492f8bae138c2da423581d217bc4fb8c5f16ee16f42ae85f70b2a1a2c11a83a106dd08d643584ad089611bc5bb85f70efe470c1f78b23174a08d44978b0d124d27de074887513ed2dde5bb8b85094a24d25bbc4a1095224ba4fbc5bd0bde17dc1f78c2517122e6c4fb84a10abe1dfc8e18b0d16ed31362e191d2986716bc2d28c7e8f1f0ab462680d7235117be07485ef095a100490e839b192517be2f783ef01d221ac3c788cd919a233c2528a50919b128425488cc8bdf03a443585ee956b2aec2508ab490d7170c2568ca48bdf30cc074886b0b86474c2f74cab8b922daa2f7ccab0bee15742db85950ee246f48bc85ef126d32ae49b84a1126130ce0748875186632aa598c483166132ae2db85f707de1fdc5ce8b8b13f2157c3bf91c3161a2de2643c5c70b922dea619cc330942321a64dc4ad192703f42284c878fee2e2a63fc21b0a6530ce3fb8b9c979316dc452486b81d221ac5e4855d0bee12b462f84011865317e216921c986716dc2ca91bd0896114423780e71866226a362c1cb0d8921ae07485c3095a21cc4354c0d8b620c4a435cbc907de309458e8b9d039621aa5e4c4a5178712a45c34bbd89ae14d427e4b838952298a5bec47b148924ae2ae855f118120b62af89f8904f0ab41a283128bdf11e449441998bae0662074c0e90bde2d9240bc5bf0bfe0ab42ea85b49013157c2f6462b8c56177a2f7c5ef0fef1704201921d10e60e722f7c0e90fee20245aa83ef0bde12845ad45ef8aba17dc5ad85bd0bde194c5868b52901303a45af47f781d229023ecc7d918190f3e1d383cf0fb331fc3a04751a3423032338c1db034103a607486710fb216fc3fb467181d21f6433887510b821fde8e989428ea32ea4314c7510b762e4c53789ff17622e8c2fc856108fe18a23eec669103919c60748751105a2e4c3388bb08ea3128c2538b828ce3108c40b463388fa0e9c21c40e981d21f643198c250b7e474c49e8bc90946129c495463381d216fc43984b11059153e02d83be81d303a461280e9101220b20abc1db033503a63fb87d907de1f744138c510bee16ec074894517560c842ae85950efe46f48e18ce310821d4456440e9884631442fb85bb06062df42ae854f0c662f0c2ca877f04de03a43b891c30932210420e81b102ae19c430e8aed0ad92df62fb85bb127a27e45ce83210abe11fc3bf889b2386172c4208ac30ea3052c3a8482798a217dc2dd8b87172a2e2c23f855d0c5120762c382b88fbb31442fb85bb11aa26bc52c8a7106421f743bf82ad238620723fbc7f70536325441647f78bee16ec1f78b7d18a220b43fb8c9517562c8c5ca82850aba16542f6877f237a1b648e18bbd104d314625184a7170d1fde18f85bb105a02743fb888d17391fde2dd847f0fee15742fb86288fef2e2c21187f696fb0c7c3ec88d514b229c453184a30846027440947d996fa30943ec84ab16fa29bc07585bb17262ea44ff85f90ac21b925bec16f10591f660b7882d184a2df407587d909562f223ecc3ef17162e743ec8b7894ff12ac53f4bc38bee16ec5e14c4d855a46a44488166985b165c2cd8528903b20748d44c298abe26da5bec5f7095616ec5be8c288ea7059c3a94c2982de20b45358c25873a48723a9c753062d30667388c1588c639da608c5bd1911302e62d843e981300842934c01894e238a5ffc6250ed92fc615085cf0ab526be2ae855f135d2fb62e38a0e9503124c27f83bb15012fa619591e2904320845ab4be1880213f238fc71f06c52f7e1b18b1097bb10843edc7db18e12f5e17e8bc6979b11d42408b2e971b16ec5c64bc98b762232592c5d51649178643c85e08fbb16ec5098a630b96129c3ee4bc38aba1f2a40fc0eb095627ac40f8584977b071c1b04bb98b7e32925bec55d0b2a1a2c1e78a34966714e4592c2fd08b52bb62e385de959b10dc1b746e58dca17c253fc9eb13e529a623a847f16d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c06b8c1d00b2004c141c38f0071097e5b3879f172906462b586210da5061e064810882af0a6c12f400b801617041928157095e184c61d82c903220dac8e685ab095e061c57a41918b820c942578613080a004a0abc00b02ae12c41928c3b0b820c24309418d8a9608ea0abc00b064a30ec2e08157032a184c16481350d020f620abc00b0962014c19285c10c26055c04e81f482af0c940ab8183806e00cc91a815f8a86004a005c40d02be0a0c2578321031a025c044818303e2324c2d9917b2352002c41a814b10aa21620afc283081a06440c1815f0b66326a0c1c4af0b822eec248415f813a014c0c88283095e10345de85c103ea00cc01b84dd03ca0cfc0c184d502bd060e2578c3b0306061c8f7845108a607040df85a505ee04fa0afc5c1081a0a0c44d8bbd0322057c1958b3b065627f43b786b31535057e44d84af05de2e9453882f515f62ec45008b950546157c250815e85df014c0fa81e5006e12bc61d80cf13fa1dbc3bc86b30d8e19ec6b98d7b167e03f449684510336107c2d281c713fe0bbc95b86e712d52cfe2578bc0867f34fc2a1861283230a0c257840d177a062c0c98191064e114422985a50b5e16cc216842f092213f419f8b218aee135219fc0cf11360cfc590832b16772e945388afb176228045ca84a10b7a0a8c61a4b2180a607d40f28c3b05ee0bd45a490cf1c0e0f84868433f88de178c3b786b3067e0cac54dcd7b1ae50cfe23785e30ede1acc02981f503ca30ec17b813f05de045405b930f1ae60cfc2818b9885ef0bdc1804857967e120c54d47a9a3960ae2141c40d050602740c646eb9c4e43a411390a2831b17fc2e0832109c21364248805303ea46c40c686128dbf16f436f46e79ade434470390cf07c234ca17bc12905ed151e13e821e85eb358c500428385ea014c2a3809d081a2ef42e081f509ba13f402981f503ca00a4258889b187602243408c510f5235fc19585770afa101414180130172184c0c986eb091a349c5d9457995f60cb4564433f96420cfa17ac4b10b82103424885a90132027426e82f51876022430981930dce123442b8d5b0071151e04e840d177a170426c849109fa12c402985fd187602240fa802909aa15cc2bc86130172062c0c986eb0a8e0cac6bf8b3b145535fe3408d7b0bc628044d08a7115f62f345ec85029af71dbc3bc86b30cf60d6c590850312d60a244e74b2192b60a244db454783ca123469386810a8d0bd604e840d05e91ea659089d116462c7c2af87a890af01a40a045479e723fa471390e92146409c5d9854690ab2154314885695372a4c54b847f153525de4bb898108fa26526bcc5a514ad35de2eb8d490b691ab653886ad16cd35d601f80769ae728ac2818ad29ae3152c2a24d6f865a08c45634d6d92c625ac19689729ad7378c34690469acf0a241244d17851208a2628cd1718a135965208a63146a293c25391b29ac72ec41188afa9a930abc6a44d3f9a7e184a6afc9db13fe10844f14d5b82920c046abc111028127fe4e78a0113fe26dc4fd82a30f9f16dc3e74d4d93e627b425989e29a930ac401c4d45a1da38e411390ac9a8709fc10f4d3fa3d2004a69cc0b70ae91fe603187f89a6f349c0a44d3395b245d454e4d2d9c5643ac11390a68d4b1a9451b8477145931360d0819f03aa47ba3d6cc4d0f59349e18081130281333e5708503148132266678aa6989b120423f8b409767442c8748357204d036e56c8ae923662b8206cc0d901b616d25cfc4b108212e6e15182a114f92e666718a84970317041938b578bfa461a59dcb2315a6140c33487790bbe171c58f4acd932a08245cf49fd990e177a38ec32d0e390cfe866909321c63f7c1838a1d129a0824501433d867a0cfa4f7d0552102152c844498588422612446c27906a120b62fb8b648f6f2ecc388468b8c9e2252270cc4d09c21a2c52a87b716ae128c5c047b789c21a2c52a87b723aa2e6c5b6847b16751ede2708a550d162e642fb89ef0abe47545cd8a5b0f6e2db2345ca5509c22ea42708a550d1612845c5468b911a17dc2708a55105a2de42a4c5b70a9118362dc8c8887370e6c27744e1989a18320c7c4e1031d18363068ba313fa349c306855d0bee16e45ad89f318a216548de868b159934ae2e584ce9a4f18345314c6187621142452c5b91149133e267855d23011836626860c911b31344fe48498aba3182314c479109118364fe91d511362234314855d0c19223668b85b7111a2d924fec9fd23aa29545d549fda3aa2e948ea8bb123aa349c4fe85b919ca129c2cc862d06de0e9c5a449fd8ac215744fe4d27a3aa2d9a566c5b90ac20af456688a48c1b11fc25385b90c19349633e86408c4f18b43134c618bba45fc6304d238e261db268fc5d30a72116a68ec5d116e533b667686b098a331445ad4d198132054a68bc4a709422d52623c2ff188d2cce2e98b329a2712c43874d1181fa122c22647518bee1d42684c47d074e00aa683cce318e631823e2c7c518c1340e104850e99fb0e640674cf98b72223267bc27f196133be27e805b03e921262e4884899db470c24d4ceb806600dc218492d827624b2672c5f71761336613f821c97cb0e845de48fd8b82135c5f2489b8bee226a452c8fd0cd20ae42c68587114933562c682b899a7172c2e38aa28f5b1eb45ad4ccf957e11f454d4bcd8512) (ReplayFast.packedGroup 6 0x2fcc9308c3b04b938fe2df83011a351e1e01b80230f0d38f609e8d1a80ab01546eb41f9895207e23fec6e30ffa00541e54e3b863207041894dab9d8636ac6be4cbb99763762719cf2f1b2a089c78b4e2d95522b841968b0a9c3b2ba4558832d16211e7e3cf85730afd386e17e82ec8fdf008401b83be8fd715742b087ef0d321faa70cc42108ea10ea70bc4ad076e2eea70ac26d0c45384e2d385b10a511b3e25486ce910710a424d483b907608c44414db181160ab418c4d159a2a36c2708c08d0975383e0b981d09c1702c41fc85748fdb1fb415d4e09895a0edc1654d078aba341a6bccf771af23dc2583cb07095223e2703c60507352f0e5e189309c0b023439e46f3877a1bca701c4dd03e22baa6ffc4a90bd937c62e08df09bf7048c1784cdf8e76337c2c884f0993b15f464e4df58b7e170c3404c458b963114671472580b61c941df4df184a207da6efc4f10e97164415c46318c621d2a38cd2450e310fee1fd8d809bbb15841cd4ddba44213b25acd29d06e11d462ae8750926b24d40758b589baf17042e186d49ba703ac4564ae395c60fd23c5c0470f1537462568d8e9a07173c6814dcf8efe08f42bf4dcda14e3ea4163910c9b93170c19391d685cb16d429981eb04fa0b9410e4dc784fa0b646584dc5895a0edc2254d5f8412357a6d4cdef209a089c82f402f80be01840328da8805300dc017802900420c845a54daf8b9212cc8db469989be1a626d6cdc51b5a36ba6e2c1771b5d0c2e20d830a9a67173c1048d329b7f12b42294dbda1824574285916a9b7736ec0ba81711d2d36ee74581771fa136c66d88e709b6b467401191769b673bbc0b98efa9b633bf40b98ef09b5f3a4c0b88e869b5b05d47e64dab844e3ada084cdef07c641f2066c0cd02111e8e0f487a29b4f0c940ce4da59ec6118c7a94da38a2e16d2112c3490449368601e8076861b0aa41864d9f810a020c74246558caa33826cdc8e3115a08244994d998022005c32e4d97883a130a00cc2d31b22018400c477f84fe088a1cdc77f0b060e6a3bfc77f0bbd161607584ab0b092dbe2598b6e9b27086c0fa4d91859e0b4c0d981089b1f17f43874d8d8a164482247c1b9091d36260dc81649b0f06d422b81869b07106466040f38cbe48940794d8188260e0c1e54d7f819606940ac436786ce184a087c1b5021d1e2e1bf83df086e0eb203ec3710f1601f26b1cd630db135ee97a8c5706c535e62f58f789ae70c8418a493f895e24fa6b1c6c71ac535be0a885009acb03ac6384d6385460c326afc2a9059d356e255843e9a7f17ec151855a97972f2c2884d3385520cb41674d27853615fa688c31f06250b2e165849099df303426a4cd1813a2e7a649c4af1a21322618f8256878f02f41e3485b8b7a216a35ac2750d6931a62db93008c47018431147fd80c21ff261ac1a7030d30860418c20983b1b943fbc247186e1fda607d1bd05792f8607592f4929325242ef4bc1839612a42624bbb811202342084bb385ba16d259fc4db076a13f205ac0b101692cee91d801294ab492431b4857884610f206dc5d70a5d029642b8c888017036c193800b014a0edc52a825d24c20b2419384af18cd298621791ee94ab12bc07e81a10276114a4ffc32d0f5127a626e81f109fd15e62bc8b22906b06f40a740a581b6002c41a85c124c212c4193848d0d02029241ac32704b9203e164812d1899092e118824a81b7036c23784b10d020edc530415b86d2056c11742f587922dfa06dc4b10016203c06d82f4905717ec2fb8af8901f136406d8b2109f91b7e250882a81b70edc06d46dd8bf217ec57746ad876a10b4228439d876e2ef217ac411073a31fa12fc08b2351036e06d86df04be13846728bb114e228045b38ba515f6157c2538c6884bf036c41a800b09b20bd439e84fd07de02341d084d50ae63144356825f01ce052c407814e85eb036c17a800b164629c45008b67174a2684253828914aa2cec57d83ef0a062e5435886b90d66108c8e1864f0db2210421d83610296039c5d9428387c20eba0ccc08d0505036e17a85c101b61b745de896709ae0ecc1dd833f03ce07d401781e523ea20f40ff81988dbb036c59f86dd001627a45dd41999af206624f4c48d22063b5c12190e081b72cfc258800b0bc61dbc359870913d210441d084e101b635924f4cb3f09c2178c3b786b30e9a14d41f789e91776140c15c8af915c22bc4574858d13fd036e1d0850315c22bc425380da977713846af4bb3838e053a5cccea90486415259fc4d915362f8439e4b3b8aee2b4257ac50315e12a6e2bb8c9690ab129c26447b981620a7236ec85505ea12c400586dd053a09dc130841107ae15f43ad848d22d24584870916f218e0e0c2a5850b0a891b762f182f50afa1ee45e283ef09c21d6c3b786b30e9a1b7461e89e90a062bdc2468c0e93d3287c5368a6f136e134c11889e893ff129c2af854890b30cb45094855977a259c29a83b3077607d40f2857b19a106660cc8301091a44b23dcc2f509b20a743cfc27b09a91b9e26c86998ae213522b5c05b09f90f6605b829c82b7056c14642f5864a002c2e082f50962184c1ec829b248d0f660ed8325033a06840c1869883cf16c40f38cee86d707048f7433f80661ee217bd0bf1c9a089c87f42f5864a002c2e084b10c2616a424881db05df019c0ce81a10116)) (q (ReplayFast.packedGroup 6 0x39ea055c26d010a0ba406082bf00d6017c00780011cd639e473180ad03ca02ac0d88077021e39bc02d8198836301ac007803b008239bc0ccc19925e239cc2098e7081570d5c31a80ab0d960c0c199410f87c204366118e708157003c00086350c761b2c30a854d192202ac72f40259cba06cc01240b3883639d4134800307c6399c04280b31cca33c418540b39cea0f8c92582171cda0b7c72e845903661ff203dc4d90921009e0d58c1e802b00c40468e731cf2104c0598e70801f0054738810d1cee003c73281b1000639a413b8494801f082c73480151ce2009c73d850b092a0054738800f1cba031c13c8e671cda0b1c03d810e804f082c0138e6882ab142c67881548417000c0d8ce45001e39741e881b5002a39c423180c70dc505563778d9907a5009e013802d0002080a086c4191ced01ee917820a802b00d48ce400f806a04342918495001e39ec13d8e6904fe399400a82811cda000c1e88e6b024a358465b812100f605547304015844e0052086c00f1cf6038406f8bfb17f2144c73c400f892a038406f8bfb17f2003c7348277036239e408685151ce106c611f8495001e39a413b8e6500c6037472f81b101060f44284933b0a3239ac6b080c105c508fe06e8e5f092a003c73482791cda399c18382771cca07841e88035252608fc29f854b243a39ca007c00f1cca00cc06f80e117f62fe473c8e6b05be004611085211b45003e6788035001e106c008400f800606c403180dd1cbe020c1e89281006a46747388cbd001d06c606e8e5f036239da291c0cf1ce1142620d84171c8112fe30e856e892b009c016800101710f46000802d04c212521e1c2af186624ba1cac41b082e39c4739808d0d3d0b8e0908e60840709ec05c418d80820dfc20d83df0a0a0f34378863f05c639a40618076821b0f042b2857d0a59005e137818c802b14646b04011a33a39c2000c001002d00369308e62800300047328063034639e40068e6d037a07047308e5f1cee030404180151ce200442be931b1cd239bc132822700824822008c41d082a39ec0088e72802b003473681c11cbe020c73b81c31cba39e40008e650346106423187f91c95003673c800d1c9500461ca80b2801b003472e81bb1cc203040df8e5f010639dc73c80011cca089c0008e6504e2018c0d18577078639ec2cb86a8801b00047328e79001a089c725400d8002399473c81a30a12030c7254003818a030c7308dad1ac1000605b8e4f1c2a003472e8001000500366b88014800739840de8e6d1cee06e472f80b71c9a087c10e8e570a0a0afc73d85410cca187435a4001800239ec7268e568003358406081a31a36395400680010006188a006c0111caa03040d1810d00ea003461f410d80be00440d180c11caa1b349048e5f04ea07047364015802a36b45fd8bf902860b54170820f1b5a39d472e8015057e398473884591872199c3788e7708321e4200ac0b7097e0872008c0151cba14640084015821a0054008410d816e087401091770021005600a8e790a3a148c73d8e7108360afc6d68e61040639b472380c51c95005605b84bf043d004605b80111856398a008ce791ac2017c0d185050a3a148c73d8e710836004472e81c3037e06ec7368e5f1cc209d404180c10471004673c851d1cf6148c738841b1ac2394473b8e7108c639ec28281a3057e043433386f107a20f4c0398011002a188e72186229caf02dc10f851d1cf10f4623183d09cab0afc728c0b71c9f0874726c1e51cc5392e2be8e689c8f09d420d8c150da239160428e669c8709bc733462183860452101c27d1b5a39840d391f522ee39bc0108e7706fe087c2318505040604322b6c6210ad902b61ab86870cfe4bf405682bf05be0ccc2a68e5d0606397c3118c91018e02aa174c1a7035239741748e6c9c8339cc5e28e709c7739a4171c57d1cf10b5e29180ce815705bc0b24069815601a40908e6a815704a47354069822601a415f8e7517f62fe428c8d6102920b7c17182d71cca02ac738820f87324672055c0a301560f8c209841b1ce639ec04680b904f6399c73481e1044e083c913807a97cf0e4c5f3479199821e4270ac2df1cd5302660491769baf0fcc7384791a3ea39ba295c1ab1ced085610a852b248600043c84dad826e39aa678c227002f33c4731400f8a16106c93f92c9079a005c0074d71827a39aa6aec5771cf1346e20d84171ce20fcc7394cf1a4c23582012c0251cb933761908152997b39ac65bc125025235841f18e748a33049473545138a32144a63dcdad18f532be58f8af7065a2b12654cac3163a0cb45794c9993a2271419689ce992303040e74c59863e38ea61cc1a708b2043260dd1770046033a3c3c0c90c451aee0428e148c1f069c0864597883a1a1a294c1bd03b90dce02c810280ab306c2be857b0b36165c02a85050a5217048ce8037004607ec6548cbd0c1e097464c826f080a32bc1c08d7080ab15f402a8c3d196d015660d857d00aa15ec14b829b196e4c3c3c380cf1a6a38fc6ae8cdd19e2350415f837f08360dcc28586ba9837103462c4055983634d402a91f50b7e170c2468c3898b3170430785c304ba1e1c2a74c3997e635041f18d5280ab306c3078d351bae015402d825c98370a6c1208e4107ca354c71f82bf1a3604a409a813b18b230e4648878d1836094465b4e418c1e) (q (ReplayFast.packedGroup 6 0x5b641e816c8c5f18bc2644d498bf24612691c3b10a31346e41e809d19ce0a5c2588d0d97a2123c0cf4d0386fe0eb2680ccbb02ee36aa67ecbc71f6124be150892e99ef13341054cf38ba610aa678d065208e142c83745ad978e3eba297c5b10b4e16b42d9852f19ee384a676d0570bd641721c2c3b7095a0e12666c4af08a5312626e81e509fd2bb61968d5f18922bb265eccc314c532de7e490431db21e347b14c5b8c36004a3bec77d077d14ae29580eb18b5324608691ee90e317244384c81a2f611425e3cbc708c6115c89e4bc7a27e11648a14901a08a40fc285901291f311148cd48f7840a0dcc24847f98ff22ccc48147f985fa26d447c88f7178e24043fc88fb874e1334386862d09e11fe647c87f911ee1cfc47d4c7780a607ea632c5fb15f508ee0f0826b047529560dc8a550c95318627384d4987f0c7c12d410d821a0c6a54bca97157a0f24555483b907623d261cc4cd09e130ce2598b34983f13942738762983331942ee4c158b861be2609c31d0625301e0d581b51ef111d6527847514812ece6a48bb2980b4694066464b807e030403a417982f212a43254bfb88aa115c7d64bf9813a31fa5fac93b0a0514ce10785328ca3052c51342b188ee10a4259865081cb0ac407245098a120d725f7cc570a0d1b5e0e581510dad0c360a8830c97ab333469947518b721d4236bc32d0dae0c32583c90b094a2cda3e5c5b70f952b2649b847f123d289e6b1835c93d7103412c49b3855224be15d86690ef231a247fc08904b1234601a80230205233e43f82bc912f054467692f4815b02b413e821090ff287c47a80eb15c11b5602d84fb0da920ee41d890690a32144283485990b2287a186c32d061920ee19688ea906b129c46740ab8b6202aa40fc2a30d991ff62dd85bd12a11fe658384ab094e23fa3ecca5b11a2072c51347c781920faa3e2cb5f103e24f23c8c0df0c4111a62e484290966177469184688ecf1744564476381ee03fc01c469f834a1a7a319c4a70c65092e2af824a82fb12ac0be474b895221fa0c7c59b031d1cb62fe885e8e3312b4630415ba48e056a377c0bb1b410d6622a8d82837305c46bf4181830206e2146c0811b3d022e0df921080cf17f40de828106b215dc03380251a96022c63b8d59092e17fc91d8d0d0c16022412d828d107633ca368c5bb19011b362ae87c48d7715743ec42ef8c160bba35ac5610499055e19181568d5f12ac4f546a980ae476a34fc0bd1c1d03360d680cc80c301840d992fc842316941084239836e08e20c7c5a30b6216a467e4101820203e40c7466584fa088a0fcc1cb03f119368c88c928c7f0edc4d9463b8ba20f2426682090a2118c62e78d5e8c4714ec44b461d8a720bfc6414387a6120e1a148c5d30f8e336c3be827f0521165e25485948ae7086c0f7456f853e1d8a2b3c4cd1a051536196830d02e21c122a0c209217901e619180788a5703ac6ad4523961603ac4834519895a112a28ac0852585144e19f820481570bc4179827d015514268ec82ce892b172c242c5b7262d1186349822a887f17ec154876287a316f42cc85f10c5a19a41e843d38ac21cec35983d18e9613ba1e6c479070d0f2e5a48b4108f22cd21cad1bb001d0cce0b684ba861713342e68566860f14743bf42e98b8e4aaa001c4170005090e121904e85c712ac35742e18832130422a83cb0e321212051c6e90c6e0f2c051807685af0cb458242d5882a301a078c05f01e109ee2ca858909d909de6af86311a0509b63618312847f035c0b341b981ae06e40b34219898a1cb424c42158976102412e420b821e0af20d8cffb1b86089c7fb4159808a02f40b9876702b1066618f825c831b15cc05c4155877202820a6c5892301043e63984f0821b193418940b3863a0dda056c5a50b660bc203cc29b06e901b6192831d02c901ae25580eb10a210fa034c4af01320ee420840258502304a00ad2a7096246e4987400f864a0de2006c1c11069000e1c08c04800335740358e71001e000c7398e7b1cce152c00a8e65000238ec132800d1ac2089c5ea8d28801f14141ed400380d6375a000ce771c7600547328265000600346b08227001e0094736806b1ce201b4000841d082a39ec0a68e72801f003c000806880d7003c0008079015201ac034c069022901e600a8e65015a00346b08e3b044e0994059800300f20f8c73a852b1cc2048c72e81b51ced02ce00a8e65015a38ec132800d1ac2089c001800f000201ac08a82bf042902b628580ac80d701ac056cd5d1cf501ae71d80151cca39741328003083630540aa40159cf204340568015042e398a00ac00d1ac202b4035827f1cf6399c13e8e6d1c7600547308e631cd604ec05940ad80d609fc73d8e67010a09f473682611c7608640878e73080239bc1bf80ac821f39ec7338085070602b6282841b000600346b0805f1cc639ac5f78e6f07c206341e68e7524fe04a494081b31cb901ae0358e3b000600346b0805f00022fec5fc921f1ce6021c0568e7108260e0c73c8d5d1cc639ac73d8c2b24960a4416f82d505c209a428285171cda39742da81b3250249fc1e683e307c239d473785eb1a0102b60358001017200c416b8e78815707ac10f40159cd602ac734827704da021417480c1057e000416f8e5d002a1b4435d8bf501161a7c60c401584ee00041ca8461002a) (ReplayFast.packedGroup 6 0x270470182cb01ce08d221fc2c10bc61ddc32c85f70fb232b42af85db087e26ec00588cd116d10fe16085e30ede1acc3b68e17076e12b4701884912320b2c073893f046a2822165c43f059524fe2e480e710ee231c0e58387141524662e182c1140a32945c28bbd151a134c69f887314e521261db84ad01fa3344356921c8fb30b042fb88490fb22aec2ae8c6d09091f6623c87d90aba2ab2424c2c10bee32b42ae8ac28fb316dc2fb85950ee221c42ef427b8bbe1dbc3b8873b04f513ae38484ea887b163c21e42c18582172c2ef876f0d661f3e6718a6e8e2b11fc42a47059c120edc701843f83e620f2163cc3b1be50b1639d879c85830b046228a2f09062df2160c43f0fb221241608c450b96177c3b787090bee20d424a855f1c9626a41628be511290b06424843f0fb2172c51085df0eee19643b787090bb6311441a848d060244b429a893f222641a40f9821721460b1c38284350582297446981cb10a90b063e782090582255c38a88a88e0b25441048a3c858f176c246883514723ce4468810301aa033c7d2911d058e246438283631b4524fe1d083d7223a290c48cca37145a0f2451e4909909623360e584c89097244c48c83c91211212651287d8858b172c2ef876d0e261dd431c855f1c9626c416289a4887f31143ec8a210bb6002c46684ad0b8217dc2e588d5090a157c21f8a451352072c4258873142d10fe1db8bbd095a17042e585df0eee19643b785b7109226b452e8a5109a610a421f8e7290932f040e584b3109626ac4398a188fb324fc3ec8c4508e91f6649f85cb0bbe1ddc32c8849188a20d46ff8a5b0fb2215451d4849909224fc6228a5b148e28ec2108a1b144626ba50dca5b094e39ba50aca15094e286a49fc5db060239c4598846f01fa24fc666842f23ea35fa739c873143539c62e585df0ede1acc4248e6399c629aa598cb31188a23346ff4b319cc62cc45b64e6388f62d0a6ffc5f70aba12526d6ce171c0636b46e24afd8bee37fa512c5db0015288e193809d1025288657e8a250b9617743bb86590bc2288c51084b31cc539be2e585f7090939b60f884909cd71acc6714e69841228a2733c22721c521262e588489c570f8471542c58842172c26987cf0792144416281fc8b2f231c2cb8a0c9bff157c6ff4d83819e0e5c2254d3f8b7a34fa68dc3271a352bb62e38aec8ecf17243b3446988f211a20a6c5810299336e23c8d82981b0c7c60648f9872223e2177c60905dd1e4626d8cda85cf0b9c3c84719885a1c62732d285003e0d2430586090bfe01240258c4c9cc712842614813894e204a60ec5bd183909ee2dc827a84ef173c13b4c8f80be48221afc4a906bd03c606180f08433128410c42918a6e0a42185c5b906150536300814c969717ec6474317862e2d2a299c5a50a6539668ab916507c23962730d1411c720f8489d4e5f88f612045a94bc3978612842528936948700ac44a8a4293ef0e844fb4e5d828e39743104e1981d6386272ec14901aa051a534cc5912dd14be2cf852e904329a44104bed8b962fb272dd1f5092528962f08a2498032b0423f8aa89257300455084a911b908e620e823890bb24ac42e4d0d863a343272bc5f7128539560e592b69ca312a42644e4f881a114409a85189c8f391c4b14e4d948217845544e4b94de157c4d34c0189563002723c5e112b53916097813506ed390e1db84929473291470c8a3899b70ecc27e41a180a6015c0d048c989ae336c1c68a56906b20d446484a914710ef61da83bc9c830edc27e4dd78bee267a1dec4d7077a375a71dc48d028910e671d843893d727ac24945ef843e350c2f74e3b8846108471d8a4286870be41a1811305d938ee2c98423084214ac49041e78b62079a540c49307662a020f3c1e709fd38562598ba09c2749840a24d279a4e009403c4dd3967e0edc1c284fd09ba1d8a338c3250ce125f66e9897c9c1f00240ad42db82820b6c0a44dd78b86357c6b14345868a0d1c05c4daf895a36b4226844b07621d8a6d6c4ad085a357c3b183b908a5369625785af0202113263bc25718ee096a6d1c1cb119520d62558834870f12841c34897894a225a059c33b01651cce255873298bb10840758c5c99df0c7c6774d0d867a2d2a565c4b11a190f2e1e58b48950f12b41918b1289d7108c27543cb953a0f2c2f08a3493ef12c44fb42d79b462a1c6d182d71595368e56c832d1539368612d81e918ed367e2dc8c549b330c8c60a4d8f895212121c3c479070d05ee0bd849c97130e840738b889b0712846d74a2f945e28c26bfc149028a075408a4d77864e4c82299c5af0b6614ca65ac1c1196932066398c388cc7091414487430cc645ca41ec83d1901307e41e8c1e8d5320f43544763907a1d8a5d9c83d1765040641e8100866720f41994395907a0e520c6c83d031935c641e921e97cf20f45f34203907a080a012c83d0049358e41e8d76939720f44e54b4b907a2d2a247c83d091d0cf641e833c856b20f415a4a81907a2a024b7c83d12dd358641e91ba817320f405c4039907a00e26afc83d22f50e1e25983869a2736947734d0d907a0274686435b86b60a1464a4bf1864a344a3d8c4cd05422fc43d84d5d8a0631cc12249f7864e0274668819f07de27da6adc3250962363a275c43f09d600aa6acc5f91671303660684ba8c5f072c3174d4b8b6a)))) (q (q (ReplayFast.packedGroup 6 0xe568c48e1107291a8610a91891c2212c43508a2106a6075c0e08da68d4308548c48e1109620c94589800f0d42075c6b046a189d207dc10a832502a639143d68cb28ad32a5469e4531806e1e2224ac9e5142511d639d86b30f3a1f3c56343878ac22212186d1410a1642b211dc6a1047508565988475061a08540fe85c3095a0c7c589430d89d20854598830d092a14c42b48c4503962ae4542838702a238745134569988a23aa298cb151522241c56981510c52387429844959582270449b8af1170e0544298430d83fa15a42ef87790cf60c3418f8c531372298c51588d503960d7c1b082b5050a026c61f430d8ad2177c3b786c71456296450f88d5061a284a23ac215166207f423a86991996177c3b78779092a31144e6456f83322b4404d82b4892b08540fe8699199616e45318a591456290446a8a6d0bf2108c1af84cd0add11d64e382150dba21c42ef84850ede1b1c38484750f5a273424a8835171224bc2a68ae088eb085443885df0eee196465e8a2b14c6235423a8bc0939b24ac4e6483596322c2c52d8bde8d3b27cc46289d1039612a447b84c889d70a845504495959213aa10ac215092a20d42ae85f7095a2f0c34e4835892a15742fb8a6311aa15a46c74215892a2a1c24a85f70aba2d4410a85cb106a12125a8c4951a56231a543c55d0735085650384ab0429125624a8b6114dd125624a85c3150e2cc224acb3116a212545b0cc45158d1256625829b16c21b744e389cd0b962df424a49cd91d630044e68aa896fb271c2ef876f0d662df45c48c011aca2b225c4c9cd09d52df63598cce89d716e447a891f11d613ac4984b51966229bc625829b106a15a45098a4114c611fc2ef876f16a2287c5b0cc3f1372026c6864b518b72310c2758a5896632cc462289e49663298c46a8569136e1f2c2548561090929fe4628a7f13b527966ee89c4917f0cf468848bd917a128425288be917b279425488bc96570e9c52141ef856607ba34eccad04f62e2434e4ad19a222fa46444acb81d60af255ac32b19dd09ee2db827b0b06160462a4a21816e28823e5c5f914b11a763e585810b1a1a72559c2a315411426266850883df139c0f74957876e255a271c32715950abe27182ae9413170c50449b989ca26e2556c42d1a451a5e2fc869682f712940bd42b18bf20ac211cc27504712a862558c5c8f6316f43d84159834a056200acdf100292a561f08d30951708c46184a898902273250dc2a1054625720a6c14d1436121253ecc7319c129ee8fa813108a5003e0ed800e94bb008411046c585121b1252dc5231455294604a8de68c2f0c9417c8616815716bc2d480aa91ef2f245288b408ce312bc338457381b223da157c2af0ae5294623d8b728bf717e42fd8a7a948f17ec4b542158ad212120ddc31f0429052670e82d7079232ba0a2c149028a06ec08a4a458aee10045684a43890200aa3cfc79f053928ee2fe8d4a8a13173c1048bcb04890aa6154850894730fbc39e4a37852e2486207825a922b248448984291229261621189849243108c21089208a830f242a04a2f827604f44d54a2d89622fe217ac2f51691288e5a88b6107922caa000cdbb1b660002085c393021528860c684d49437160c4424a19899a143a11fd1a9141a08fa50bc31306a2283618981c1235128262568b12937f283450489be941b44dc71783e3227128261f283df1c6127065788b19065a2b024d7c9af174122162dc8884937f38d41f0913c93774c9c5c549b987fa12ea10cc429043126be5c884b316f526b65d28b9509662dfa4d5cd011c6526a668a8cf507c236ec00089a902e63bba079c0c901e6061a4d4cefb07c23bf24d2c035077d236646c889c93470c1c64b47f38fe630f41ba49578a32385c6af4733895a104237bc6f70e6525466fc83df1bed24fe34c8c970a79246626a8465011a05b2470d04b1bd6089c82e48db80b20efa03ac26500e923666258d26916f0f8485e439987b60e648ce451f87ca0f8c88742958a3e37f203ac0c3044e0a549978074909339741bb47838f06089c28fd0b307c242e21ccc51f07311f6659c87bb98662d02399c73322251c1e31287068a6f14dc64147339c4e0f8488e472b8b720e9c2108dda8d5b1a4c11645bb8b76166431683a709da163c5c644cf9bb21eec6ea443f97fe177a160ce091c2e0edc25686ad18fe014c41e8e03013d07f60fe82c1158d0b2e240858483fb0b0454a81fd058217dc21f82cb144a24aa165c2c10bc61dbc359849f0c0a16dc16584cf0b2f165c47184a51565165e25484a111c103de70b8e0915d603dc07f89ca899f138426784a1141a140c53e44cf9416140c53d42cb9c2e0edc3b786b30ee2380c42482cb01ce0af42cb443f83fa0b04302843f099e2ad221fc5c90ad20e6c55641fd887e1f6416085f70bb630042f18cad0ede1db4384872b03fa2a845068aab0e66002c471472b8abe0b0421f8c010fb226f44d189bf0e66108444a85c9116e0e842708bbd1372270c2698d3e83fb30042f187770cb2236451281fd140e231c38ac1cb0e2907f651281fd153e1abc46f41fd944a30042f1876d0e261dbc38485db15521ccc395889501ce0e845de830111ca123446d90690792384c08281fc91b328145448a8b0d5e108451188d8887f0b0454a82c10fb2385c1db84ad0bee32b42af843f141a) (ReplayFast.packedGroup 6 0x10347574147a2ee37ca08cc2370232427c98d8cc5198e14642d285b3041d046611b8aad2146046412e909c823306048058237214610cc20090a10706051c08c8df307c60b84852426b87c609aa0a3c181046e47d40a34181846e428c0c0840d08023abc850812b022e37cc7c383e308b209ae1fd86ee8303428c84e8181022e42947ec8f8708ae30141ac4237888e42740998df3008210cc08e812f1f0e402c0d380c1046e3234853919d07e60f6c28d90a10a6a42a42be80870a62105c8498d6b04d2323a12ed19d213e0f7c59a823b88aa429211bc0c1008201dc31b86071a060eb484f837d233908960938f8683ab312466c419f85461f5204cc09907761042062c6030c0a1caa033c4731141004e2d486fb00ce13fc27e840d22ee10040098e0f24960b22033c5a90c16019c12e840d0921019e305819f09f603d412092a7018a10149308013071208941a683d507ba019c30d838105aa08dc19b87030a9608ea062c0f504824a9c2029261002608941a68369060a0f542bb81a5018a0fc430d854b082e09ac19b419f8afa096a07ac5c1013a03d48c785a905de145427e40f59702002c29d836b033e03d4435419f89620c9c2e0808d18f22cec30940f586d6002c0ea81d7013a12c419380f5033e058c4968a2d0802004c387436b813a12c419385c1006a0ecc26d849124c2184c2ff880e86b714ec00542cf813a055a149c32716250a065f086b1238628e4420427f85420b3a11cc32d0472039c97a86b30db20d6a11cc4b1013a0c9c5e8819f038e1942117c3231411084e327843c812b025447041ff93ca16b20d0c45507be0d643768619091100f601e80bb034107861c081a185aa349404941919f8617ac7df415b88820efa018c0850eb1005e13a841d032231aa004c1a103e9000e0118035006200dc2ff800722ee09fc19b806302b6004c1ea800906960dac043836906aa0d343c9830903c214c48fc824100060a04012876107ba496495684150525000e120834d07e215fc00b84fb0d460e24069800282b70cdc03183ef07fe10140ff822f0afa15dc040836902b60fc495982130a1608e213fc22117ee149c10e834d0a0a084c009836904fe02141f792b307e20ffc032823984720f72324c5f10fba1212059c5d505f602cc8ee41bb89b206ec03d42918c924c6c148469599c60a2434a477d8d662b2a0b4c28902d10a2e18e829b18ee0acc45f424b8bae135c3c8828b09fa0eec52b8d930ef905a612581690a051fae6f0905b07c6417239ac48b07f1189e51a850315b112561e48100878707cc0f8803884f70ad418d421b997626ac7198dab00861cd41e34101a1fa392411390bc81b701940438413250101a634c80db0bae01a206dc00f03f901a634c850500d216bc26580db1b4a040405083a108de189c27840db895e2eec63783a1064e0c843f5882b0436367a034c4af09d2141403480db078612545dd83a1189e35dc13d449590c6170c6b180fa87870ec464d40db90c645dc0ff85770afa036c2008c9a81b7004c62d8e0f013a07dc1844069885a16cc2d58699095e170c2748505041e487403480db1abe2eec1d08445189e346c13dc7eb04f6086e1cd849481b7170c07d83c3043615dc06d4a5b9c4a38a424b8db8931f2e3c55b8209131d26ee4dd8b7894770c642d884ba946307c425689b90ec61c12513cc810a05285e18f84d9192e1bec4dc8317056a0a0450b4a218696004a372c5bd0dc927ce26685108a37146c1ed49e7810a3212417cceb03d102564f380951bce11646ce4095812a089c41749e7a0b611647be49e597f633f24e8ce0d21ba0f8486c46a193361a844c149cd847a09624d2c01f1349099e133844e938f017c0328e2292cf107420d911e8a03033c88e405180a21402497d09f08324292135c06304d524b6991825a8a2b15f464a426b83c209ac28a490b8a8e0c4a442c61104aa1042438c44b076a1d8a435c9e9007207cc54044dd89ba39b2379c5af0de6357a41ac4ab1c31202e04f801f00a62a0202dc5d7177a14d44b388c900b6364a403c18f07ae13f23f8c93d14d603ac5af4219896608623e7c4291a911e2661c87f10e7d1a864c6833b133d1a5e5d081cb128119c64858b2f14622b5c5598b268b3f10a434b433b884211cc1e740b3855a0cec6fd80b282c30c940ed816089db0ab4688437786ee13b22c5c053013d0dde2c583770e81140604f873285eb0bd45d7449590161284403447582e214021bbc64f0c6503ee10a84b106ee027407d8c3f00aa21ca07dc21506ee0c9c258800f03fa17f427480fb1c7e184a07dc09d064e12c42bb857d18c2339c11981fb01f6313222ec055231d0dde1bb800f0bb613a4180839583ee41b21bbc5db001e1e240fe419b827604d45e84153864a054c6d380f506d503f69168376801f08540ed819b001e08541928c152316004c07e86710812028219ecd5f1475066e007886b042a0c94258800f01fa066c65a867114c21034228400f842a003c0ebc29b1929003e00787ad092a172c23a89e682c303ec68c400f842a003c0ed91891c220cf425883251626167c6b981610729003e10a91891c220c94350800f14420d4c0eb87cf08ba0dea3e7c00f042a46247088a2106a6070419284b11626176c49687ad1aa61e262bb893e801f08548c486a1001e11762bd840508b9)) (q (ReplayFast.packedGroup 6 0x2e6a12ecacd157d06ee29a853b074213d427d825d0036098c0dd8abf04122eba0ddc1fd15d606ec5ad80f515e2366c03580eb13660292131c26301ea366a131c99512ea2bac11b425d881a273211dc3230026319c14d8323124108de6288a8916b50896104820d80f2199400d41e1868a13b20e8c7490ae2137c1f987b2839f17343b941cd863e0a5c12d41bf81d62d6a0dcc4ad0e0906d614483d30d5906867a9903f0c9639220cad03f206e0f846ec419385462a0a007c675001d062e8fd82568313498472d418794d215fa0c0c56b09fd05d65518ce3147905ce127801318cd054622b9164828f32bc70e8d6d092a0b5a0a1c1ff0233451408c8b34823f136c24840b1816215d208cce3907c6450208bc1510501040e7338e1e81b711bc25e868081a72c8c5d280cd83962512065c1cd10a902ee0a88bc103961d2c25a84b706ba0d8419782470f0902a604f8c7e8147082400d409788021d7a049c9270792243a048c5c7087e143a045d177003e012c310814280ef025c12d4059982a153a026c4070975011e6e7904c807b15e48864027808e363489a401b804e006c8524027804e46741cb83db009a42740238df3007a0f9485390a30142032a00dc027233a008c01e8f0f008e37cc00d900b198a331c02c8d750dde030c7579093081e1b043aa809e80b3024c8508415009a42741c086350cfa1eec1fa404da636009a023d261208d009e023801b2016009c04990a1213e0e0c01e8f0f023e37cc091803f214609ac1f18eaf01461034303878b2139011e84f80470476428a023c01b2016048c013c0271f0e427c852801b201600f47878139214607440664027808e009c6f98f870126428484f8413214e00f478780c90036402c04990a1010e3314663840d0816184c02c8eaf01761b8c61081b31fb2426c0c283670cad011e7c38117213d009e01e8f0f1f0e032404990a1213e104c84e8c8d030e429200dc08b012242940d58093214200f47878119008e3abc05e83710036191432084b324c6009c61a805f02ea3e1a023c08b0122013485281ab0126428401e8f0f00ee427c05480db008e498c0818c8c80ef051c0694047812200f4787804d213a011c85281ab0126428405480db24fe4a8c03b411981a6024c850804d213a0e0401e8f0f214a10540c08eaf028e427c571817280ef01dc6c081191be5051e6628cc7028d06061c083711a4a0fd20a3d19d004600d420786130316051a0b9c0910126428485284150356021c03280a92675034e04990a1009a42741c090a5007a3c3c7ec8497037219cc06982d4828f05ac439809e8207049c0b981be819714e4246408b81264284026909d214a071c01e8f0f198a331c85180cb1fb2040c3ef808b06421b840ca40cb819605c424b86fd0cda06e208cc173214902460489093211e09bc2bd90a88123098c84740598afa15dc08c404d838e00f402691f5027d01366628cc723ea01347ec87df194e022a026cdf3018200f4787803f00be051c04990a1214a10540d58087198e125c52a81b90cde0134323815d0cfe09840e78355050e424c2be829d00b209040488eae82eb049c6f94147807a3c3c0bb8180820700f40e38142819b47d484e40a9817a03041638eae81270fcc2028eaf0206402c01e8f0f02ee100484e8047015203346f98c8d0125040e0818401015204e40a383f31919051e01e80a908023c3c0a38fd902ea04e46f9909d008e024a0a3c081015200f478781231f0e032485281b5091e09841f9909f125e118c37180bb028d061e0e284630cce1bc43a240f3819605c438b81968153040c054900b03124292054c0a907de068485240a987e6064c84f90a3023e3e1c1ef909f06fe00f4787843700ca010c04080c908b20784660820d0152061c079871b0cce0a9430f82e9090d078621b804310de1ba20e8cd87234a0d620c4c03d1e1e428c05e81ab02ee13040e884010d06427493f8359031106866f980bb2142428c6f9803d1e1e00fc6628cc7080a100c2008eaf213a0f9403b80930c6a05bc0bb81750d96309c8058fd91b0e123c32b8f8704c20d541b3877b21360c0c0db8334832b1f7c66e808a82b330d45ac865e819b0fbc2008405032a427475786450c8e4a7404080bd24c618540668fd907e60682066c03d1e1e11bc065869f02b21b7c0668224837f30d47c341a1a13e019401e8f0f214a24bc0d581732676061c1308f87037e35c20cac03d1e1e10141b88eae8327100484e418987e6427a0b9c45508c608948514147827237ca095c17303c1046685482692125024e37780bb0d91016600a906c807b016401e812f201500f60498059026600f408c88d1023a3e1c8ce909f191a2cd408bc4632149040e2028eae8127040c02c8cc7026637cc0608093032606543874093807a427402c81331be601040b781031d5e024c32292a30dde429c6468539178a2e7a081c0590232123202cd0a302321a0485285db214600f484e8059201613040d083f907b6427a02cc12b022e37cc7c383e508ae2cd201ec0592636427c01e90a3214a11540a3403da636427c20090a107061034757840b023204cc6f9823700b2331466390a50c26040c0b78189007a3f6211bc119134a03547c3931b213e01646628cc7046e428c246825d01b213d422d425d8bca429a11bc459028f2cd41f181468303) (q (ReplayFast.packedGroup 6 0x10a4259863300ce0d4c406437f86761c8c347870b106620dc4188423096618cc033883f06a714dc44f433b8106021c4208b0d10c90ac628e8d42851706940d58fea829b18a4586814b07de28ea034c14d051637745318a4f146a01a453683c908d229620a6c14d1bba2352145cc510ac21eb44528c510ac2298c52787cb0a9105366ee85611706053212bc38914c509162ff8a20847b368412b42318572298a112c9711162072c4ca420d95ea298a0c5d0e7220e0d5c811416f8ece2dfa095c12b126d016617f8058811729f4671405980b2293c02c895b0be614ec02c823119e6477451a8a1314d60f241048509041a26da03cc3db22bd01662f9853b046233cc8ee80791586266c11285f30a7607dc2f9853b00f22d0c02c823102de477456182a104120fd43f683e520c501e621585a500b20dfc2f9853b046205bc2d08cf323ba022c63e80790516062c12287410e86193c3348c71153a2ac439f823c831727140c589d485170ac44b14079864601e444e885f051606f451b8352856316f44bc82a1099a26344cb82b11321022e21585a500b20dfc2f9853b02de4774045833b0a321a8219dd1dd19e610ac0b782310b4a01641bf808b03162b1c558833b047b1464554418b854208241ee87ed07b6147a045cb470f3a1d0c3348c711539016621585a123ba17cc8fa853b06d2051404583730892217c02c89bb03ee41aa02cc3b509d210ac2d091dd23ea08f419180790536062c4b18d6b0a62016211eccf30be60f5c8ee91f5076a08c426684e9074205bc21585c503ee13c439c87430c4a19a497a83bb063a08f41fd8d6b12c50fee2be85f2877729d44ae8a79079215f4288868d1bcd0ed61508231099a0e840b7810f05750a561928c46847f0a544a883e507c642ba118c5f30a7610ac2d283b506fe08c40b78cf323ba08fc12081f7158a2e9c15085611946322a1bfc49f0896314211fccf323ba2b146798ba1046205bc63886b90c9e0ed421585a70b4a33cc1dd836313f62d8c1918c93089e25044d7837f172208fc44b8af6877733cc5bd43b5846205bc2f98cf323ba0e841da853b077607dc1fd89df13a611dc83443fb84620ed42f9853b03ee4774679816f07420eec2798b4320d211dc5ba43f187c641921ddcabd172e27c41508654876b10ac2d08cf30b7e0ed41dd83f1231e26bc1b9823320d50fc61dd83b523ea47744d28144877714ec2f943b5885616846cc437596f62b145b18941168a108425584730fb508c66798a6c82df05bc2158cf304620ed451e881106ea17cc2d0853b146629941d3808b11a612ac8d9870d0c5a33844d88323113a01e43878a37037a02e21daccf302de08c404583ad928203ac5b141bf837e24ca1bac16f01ce33cc1ba83bb169d0dd6679816f149203ac0458924846310ac07383b482df10ac07385a50e520dd40b783f1075a10ac2d38cf30be647744c1820900360c1c3328217044208f4609802100660c8c43f891913b6413c1188b6486eb022c1f883ad0856039c2d28cf323ba247c459844d0412184400d823d8cca08f41ba43f187e203ac1fd808b12510fee1f880eb07f611c4045893687f70fc407583ad07ea022c45943f599e647741ee43f1875a17cc5278a6312b6108429d8a3514d618ec383863287bb082400d83d5842e41a2045d1dd064a076c623808b10910eee21583b58b4a1ca21d6c42b01ce16842d291dd14261ca455480eb17e223aa0afc53d0ae224fa07fc00302bd02a62568aad05820edc07f80a8872f11ec5bc4389a5ea2bc2095c4b312610116022812a870f2f6c386437f972210a45bd436b8f2214c21b4c033005a36bc4d24367899a0e1a1acc47516dd0d362668c7519c50bee17d82c8842703ac105c2bd0416084c35c434589b239020d0cbd70916314429d829112f2201c1a2895b0a7613f42d1845b027a04d4094813b0ffa0a4423789630a7613f42d1845b09961d7c6eb82a10ba2373c67186b10d72156c32c8421099206844bf4345874211bc4b1898312b60cbe5da889483430f240d08191217a392431a81a70182437c72c84b9065d0cde3558362866b2fbc63842e98b3a0ba203bc32700ed0266258809883ab0c1c0ea415b8722056a197c06313cd0c1610b89cc8157168c05541b98946215a0c1ce17037105ce70b8dd280130d2430586090306002464f817303f50bbe09a8a2e85d316ac29942e1827a29ea055c59b01550ace54586b084ef16dc324426f968224443578b2c84c70acc63b41bb8466059a06dc291174206ec11d8a6301b6098c6288b5b04de17342e78aaa84df2bc41ed8b9b13d20884170834b04de0c3413b426f899613f463183a10d7e140c13786310d7211bc345898684ef0ba413b898685d3108469f86b10a050b8654b834b2281098e531823b0376098c18082d5891636b2137c2d10c622f1c4c340db847606ec06d849309fa07cc26d826e858f2484633426f8656270418f831681b708ec53181bb04c60c0419589c101b61da42d88d1081b7270418f83a1065607cc6888317053e169c1da8b5b01b61edc0158b8684c727a4110801b04c6097422d85a704de0a048868d1113810a061a5831f04da097c0c3426f84d60d2c4e0910c84d7381450b41bb8476298c29d8535060206ec26e822100360974131c1fd1c0a311455e85c70bbe1dbc35982b9142e) (ReplayFast.packedGroup 6 0x38406f83e11a6234ec003806f0066004416f86f682bb01bc1f089bf00ca06bc0ae91a3018e07148a841af835e06cc7f880dd1f710cc67f98ff107c2370201ac0350f0d018601a806081e300d4078431d806a323a00cc03500310b3601a8700851b00d4198424d806a11b2124c0350dc5057601a815c848700d499d4231806a1a1a0f7c0350aad07b601a865c83bf445c7159120816b02d410f41cf8b821be20ddc6f310e211320d4c0eb17de0aea0becb0908fa2c5a0b6c48b00b105562b083d0813f0e9c2c4860106ed021e15e8605127502163168bce81072ce40428083172a178c3b787790d6619ec0488b8b010e2ae452c8c370a060f4c0738aef13da0ab4007831909da2c5462c832b15a206ec36d40918122021e0418b95010a178c043876e812326440418b95010a178c3b786b314b2140c57780911722171c55c8675162a21dc04f80e7051227b400589310b0a060c5aa409f806a26440418b95010a178c3ba8c2f0452081c11680730ede1acc28185c70eda1c4c31c88870faa209431585910b2606a419c935f16d605740e7841d23c1024655c853509ae175c4c88083172a02142f18775185e1dbc359888b09fe024458a8a590a061f54577829f0bfe23f404f8b55085e10b452b83c30402345c4f6409f81062e540428a590b0a002c498409181062e5404285e30ede1acc52c85030cea2bba041c091013e122c5aa8b330522020c5c5409f87f202460428b9101222e2c04f8ab905fa2dac1e4815509162ab4280415596aa31440aa409f932202445c58b9114b239ac3a3809e82ab23ec39f40f9841239ac230409f8c762daa048cb91132214ec5928dcf15722dac4038540810f39ac52c4085970e11dc5b5408394b210cc0418c510109020e52c8433172a020c1cd856113da0c9c04e8b3909022e1c3ea85931025021659c83a7010a2ae45998b910f122daa042cce31a0e1adc5c9862d03a230e45c8408396aa24c452c8b951956177c3be876e8103090c82b407fa206089c8634067a4c241b202eca63173608c201ccaaf0146262a01ac067006a1dbc18e4035806a1acc03385df103a206201ac8190d8e0b3401a83fb006a05f436382cd00ce10cc39086b30106021c15e82b901ce16442c9858707760ffc8c0860507e900d635981ed006a0ae42c983890d120204042803900ba09243f4405d8e421a2404180870102021424e8605094a09343cc403980ce176c00581f6806b05f425681df0712170c3598035077201ec5c291d30e421a2404180870102021402e86b50fd200e43cc405d8106021c43e87b50073129424e403580fe1acc0be815503be170c01c8037006a10b402e83fd09ca0ec41cf833d0a4a0f6a01cc17d07120ed4150859103be01fc0f780f9013e0a3406b816d00722bac04883dc81f3077c03f8083010e02147ee84bb01ae05b204fc1df00fe102403d83dd012200e407c809e87bb100c03341ef85421644256806700fe38240f783dd081220f4048840381f620a21eec087010a414a0f7c081010a3a82048c06703be07bc27382af09aa080444f856501210ed6033817d0eea18e435981df00fe0aec0738e09076a16bc6af84d503de159410083dd055e227c2e38a1911310f7603380fb11310ed60be84ad0d660aec0738451081a020404380851d721acc15d80e7095a21320aac5b3053e0aec073871902aa0ad21c4c1ed02fa1de433d86b303be01fc4dc856f063e07b419d82bd0572039c14f83191a222834195835d0377071c5e881ba86770af4073818282fb19dc0f68067067605f41c4886901ea1ffc3d38853110208da1c4c17d10ce1ffc39086b300ce020c04382b90736164c302849c82fb0cec390867703be17f40418087010221041c4817d0f5e0dfe22e8c9486770cec1bf808701061c84420868903da0204042824984920a243e9433b8d1207b4040808506761f9a1bfc08701061c841da433b9ace1f320efc1df00ce228c19d884483bf228c03381df06771d3c3b8817a83bf019c19d889f0106021c0ef85830b1e16442ef876f0d661c8444c839d18a2127415c880483bf0cec44f8087010a154c2b2889900ce07b41aa81fd0a6a2ef498d81de8677019c0f68087010a171c26985df0aa222643b7855f0cee1fd444980f511021efa0f6c1ed00ce0c76430917d112507b6427833b0ede1d3439086c7063a0f741ff884503da0dfa1ffc80d059a20fa1eec7210d8e020c043838907fe0b341ee41ed94121b1c3448081010a0c8c35a81ec87ff1c843638833059a0e2218ec067001e0c742ff8083010e21f44208c1510d10cee19d867507fe289403343ff863a17fc60a876f0e421acc33b838919c6020c04087a102fa208a1fdc7e50e421acc3448083010e0204042824d057218142c983f5893a20e219dc76f0d8e0cec42343dd908220e21c4c083010e0e221ddc18310650ed642087e887131ffc420880486ff29bc166884283db019c00787e5059a1f8a0bdc8f70bc5019e44981ed0f7e019c04180870102222442781cb02f610a443d41ed914e47544238083010a07b440c4353895e2efa19dc2cd1031019e44988a71112016424582ff0b7e020c040833b0e4e19843358067059a0dfc1a9886502fa474c3d54353896610a417f805909160cec391868f08de347c44f91e110c1019e19d87230d1e1c2c40187fb0ffe))))) (q (q (q (ReplayFast.packedGroup 6 0xef45f380d901c6038418d924b1a3e38ea060c1a1034a01e405380910f2a22aa05dc1c514d9029e0d0896c814b135c18f85b104da097c0028186814711bc048807905c6041c4554079814e298a020cf5d20823b543c68fc4800b0014020805d89ee2c82020c05d0a6a08ec47b8005008203d427d80d503e213a470b81830de6371493083db01ce08d40978763026a32f41be8e292052445488f80c105050106020805d02f61dbc35980f50026001427d853b0a6a08ec274831f055a03a447b9261031e01e40e7848c80f301e465e82bd01ce0ab469b82db1aae1f4203cce5322ce454482080c107020ebc1f0807880bb010407a8013000a07c429d85350476017418f82ad039e242c340848d135a49840c790411ca6431411282270f91017629d8a710a762bec29d823b164614ec5d2853b000a140c35c865901ea07c40f9805d16ee028c4d684c4814711bc4ab868080bb14ec07a80cc808303d429d823b000a14d410b83010036010402e81fd175e08fc12e80a3151e2a0c15185790f51028e10482a112e227fc4b4405d808203d411d85350146017405280bb14c6283c5298a1d0dae234a05dc23b0a6a041400240a5951a2b3c5148b03162e172c2418c1880bb028c07a80050476010429a82170a760c0400d84e90482171c2ef876f0d660174052815d129d029605282b880bb08ec00281f303e20104051853b01ea171c2ef876f0d6601740c987790cf61ddc32c86c70cee381429a82170602006c03181a9146217ec359805d0e1219dc2db8c510bda02ec46b8a770b0a280a05dc503140e231c05d8a0a835331141048955115225340e5854d03a5064e237847f0906255c585897915262bb456a40a58b8e14fc2c682a11736286c151859714ea081c53988d7090a120c0e5855910da252436981b70671028e07a80050476010429a82170a760c0400d8baf131e097405280a30542064a052c0051c0a28c2020c23b04d6010414f831f000a14d410b853b04760c0400d80f5002607f45d7898f04ba073c051c265014623a405281a9154d09964bb88b10352260212eca1104122562020c31f000a14d410b853b04760c0400d80f5002613ec0f9825f142e07f411f81cf01d201048d487df0d0a092e93081dd027d010618f825f034634e4930818f14d240b46e59021204a406420b804101e108fe11f8224831f0c7c8cb848f235102262be8258800b15f412c8535081a12440c780f7081a026c0448491139630ec29d824b0d0209746f5800520f1097634087d92109092e07b848c847f2ebc12e8209151e072c47440b19c0a02c206ac17b0ef219ec3bb86590ede1c24359867718a2013c0418ccf01aa298c5158a1f11aa205423f80bb817600aa101c9a10906391a0fccc3b02ad04165628b1f16f617441508ce30d621acc35e86d915ee1c7419682d106ba04140fc8b810d2d07e6142832d042e2dec0fe8baf0a7626741a58d451b9a04f460d81fe83db338c5ec92b6835f17e43ae417d850a03940d78b0b14522c3c0be8a8d09d6240a0d7c1af038a1a9453141af850a06bc0e2c3ad06e906be53181f911a506b6186899c834f451c260902e832f065c5468bcd1385065e62885d1034e28a40cb827e834f2f344d8832f13b105d63598709112a05d20d2c95f034225820cbc20905422c0c5878b090f860ae20aece691409041e0d088ac81cb2a644868a3316522cf43ca8b02814f06844a9409f853a15fa048cb5b034225ea02dd0b5116e3802028c2c100a21cca003c0a70bfe170426b85d7055a16d4003805b1b620394379400780b623dc05384d70bae027c2ed848d001609bc003809081cb07c41574091925216145a9400798a217fc07a80070b820ab42da841f060605ec3b687130ede1c8415f85c901220394235912b1eba126c06481ad02960be466481070a460cac32f86432492065a072c4b3046e04aa053c0a701ea016a053c0a7013e037e0bd876f0d66035628188ce814f016c04f817b0ede1acc26b8aeb1c2e17042eb81f10de6029c3048a670b69029e26b8aeb03e2289404f817b0ede1acc37980a7069223dc29a8bbd167e355422380e50785029e26b85c10bae0ef42da85b3053e292a04fc39d0bb612343408535225a176c531848d0d02314426b85d702f61ddc32c84ff04960dac6aa80f514ae001c16f92610282071c66184c4809f05ec3b785b70bda00b62fc8082804b11f404f85ba802309dc2c0858d2555001e2e08572800b0f040378d3b002208fc00380a70009001e1328d20800b34ec2be83c100de004411f83e107c6001c7dc80df018e1e043c18005206a0f040378011047e0f8c1f080d5005a00948aa850b0dee04b47a3804f0c6a490c69489d0800b069c146831d079200140f640df87c60cf206ac3e107c6001c7dc83c100de004411f8d3b137e09c40e2815c802301bc1e080d5002226fa06ac3e107c634ec1e0803306560ac48aa841b04ea029c003815d1f71029e0618d20802301bc0198bf705b21bda003c3c1000e0f8406a8f4700de0f0406e8331005a08fc008833d01be26fc0d780a7034a40d4012915513a2142c694856d0d2106be0e1803f07c206bc8aa8273063906be01f820301e21e0206fc3e101aa3d1c1e0806f047e004419e81af01bd0cf61f08d3b038b106c5fe40df84e200fc18e4011878234ec2be8782800f) (ReplayFast.packedGroup 6 0x2c60098096815f020c2508b408133004c5a140978132025c5a140a78582039c47b8234813302645a485b71ab205ec3b880a70b2a15745a340a7969202640bd876f058a381c53740998132244405384a91681029e5a48099122205ec0538b050eee19645a088f71199029e5a480971686003c0bd876f0d66189a04ccb49012e02644ea80a389620156193809d0526015412d409f852e325204cc17b0ede2d0c1e98a34812f2d241e5817b0ede1acc04b8a35057a002c5a4817b0ede1acc2818ad912222d240bd876f12f21de433d87210cea02640bd87770cb22cd43ec847919b62f0457f4099966e2c1c58092b7166a1f640b88882812f28d44ea8b4902f61dbc359800b067609ba048c23b04d600f2040ccd507a1004630085f7002229ba03fc13d00cd01363d88601069900d60408ea48053172c2e38cd317da23941658a98802b23cc2af88b8802700a402c807f0246188c29d8be318be004c17f845b0b461da419f84fd0b422fc41b980350532005463d804d226101fe014853b18be004c17f845b0b461da419f84fd0b422fc41b9801d006a062414c813f03b202e2014c53b164a14ec0098035050a0a446e783db0052122c03f875b012e0264048809f1c3a32bc64c8541158e2a4454281691425027e009853b03ce00d41ec888d00fe1d6c04f87b909c20c6c8cb880b021a035c19f8eab200e028c02681771e11028e01a80130a760a4403f87b909c2202c0f383d9111a1d6c04f91971b9e043419f90071d560c6c06b83db0fae3c1c0bb894081330b5c27080e50fb21f5a04bc091006a004c29d82910eb600a4245846f07b60f6444681891b9e451c3ec8c511cc245241d0830d16f605d435f86d9032d024601a80130a760a443ad83db1b9e0f644468091035a4522048c029006a004c03f848b050a35b427080c1132d01fe01a801309b214ec3cf4029806a004c1ec853b176e0cfc08a84bd0b4606040fa84fd05220f6c6e7888d0f721d6c03c802902920b5c1db8e2d138211f48b04029976e47e4014809704f501e60ff8b7b061a4522026c12b125100d601a80130a7615fc5928291016207540f3804d09c21b0c69c80e904da0c6c308809708de122c628880b0822226c08683a123ea0cfc3b48da90996267403c81a501220a8403f4097976e0cfc0b3404d8a76010e04b873c806b14ec2bf8b250522075401a82ff18be016422d8c5108de1b742d185c509fa47d41d084011a5a1cf44ce8079133e024450d84d3009900d629d8b250afe07541ed804308021cf401a40438696124c93081471a8a39844bc4035802620ac29d857f1a722c941a5804301fe319c194863f07b6079c0ea85c1013245dc051833f03ea029c08a834b192220bc2f480350285029e1a58d2d1ada4432051cc510a7615fc59281d5176e1da42498da908de132c1d0899d00f206940488a1b00ff173c026c9850da1010e29d84b1081605cc27e840f09261d7c2d1845b0a7612f4237857f002634e40ee833f02ca144c1ed8b2506960754930804d0086261c4c980af0ce100d64e0807f1c39004e2e08013006a16a48c74035806a004c26c8005100216a44f584f9110a0b1a01ac0050026168c25e845b026a2c94051823b09b6135c06782d513d217bc2bd834b006a423405391470fae32ba053c34b197a02ec1868f09107603ac7164035800a2c94051823b0026168c26c84bd08b604ec2bd834b01b60b5414280c1026a04a440084db09ae033c09e846f13d217bc12084f902fa09443eb8dbd0fb2105401a805a81470334009404d98a2116c25e846f17ae010c0d080a71ada18bc455404385de20ec6a24013800a13fc27e804d00260c9c12780430afe100491c873d17ae02dc14885748087001427f8013049e15fc27e91f52636095419386110c16013411d83a101b627a412084010e7a03845eb81d50086382c0dd80dc808715fc0ea8e41052211bc2e08c51014634b417781011b5617a409d8135109616d465d8e3308720a7c15b8043078e1c4406386450cd2196c15c80ee81c347d42bf83a10b8216942d98a5f11f212f422d810b18a22f5c23780a30276031c0ea821b05de32ec6d58e3308720f1c02187110c8a19a432d80ef0a06338c46b40dd869647d498d840101ba387408c4013800a13f420580130e1d03761a5807f1a8a4514238898280ff35b4716847100fe0bdc0418e53092e370206dc04d17ae036a026c5c110e60134066c4d90149013600284fd009a0292057c3c91a2a24da01ec23b014a0c040fe8005069600f2052c0050476029427e80cd015e23242d385d30bae0c040fe831f04be29a44d091f51a5902be052800509fe02bc1b580dc806b08241038a9d196e301c07180e11d963d0481780bd0069038e6bc81911dce3a0c1e4817711bd038665b80e11b2a35f43c68dd881c3301c039824d006a498c7808d130c1d037618f800503020c5a057c23b01ba0014052818109fa13fc1b580af06a210340e640af815e0ad414040dd800a029427e84ff0bfe170415684ed01ba2cfc1c88393102e0bac16e800b091a234470940dd868e0ab46d88005030213fc2ff823b0b820f0c18c816301c6037406b8bb304950336002831f13d2033411082ad12150336002818109fa0c7c4f480cd17ee0c4c18b838d0a5d033600284ff24c213f42ff89e90b8236c415685d711fa)) (q (ReplayFast.packedGroup 6 0xc242748061018a00bc237812f0aee17ac091848b07ce0fb46288f0520de3dfc4d2807308360324205840101fe419c1c1806500da0f24231845f098e2d6c35d854480db092461081a31faa01b40c281dc80cb09a41398228805f02148fa807d2636018406283a119be1bd4274806502fa13a4042807d0742337c37a806123ea4c6c062806506d21a4c096812105fa179c017857d23ea021498d87eb00b20c241d0840b0802103407f810514a202541f18b11050e02a2017c07d00c20bf404291f526360314090812d09d20e8466f86f500ca0da4349830904c2102c0178401081a03fc05483e30afa2942054c22d07d236146ce8de91ad211640648413017e092461081b31b6e37940c283111b1100be13091f5263600bc0428201060e09f4115822900e201cc1f1907f1f0241c40d98401081a41dc75384170f4a0a3a032c05923ea0c241d0808507ce0fb4834806500e201cc09082fd0bce02a4084919708161004206870f064206142be90811d520d2c3cd8ced08262e641474109a3ea15f447081058446041410e839100421cd41df40a984c215f467688e104d2088c28e908880c304247fe808523ea370c98d900107c6400c0948f6f00fa13a42be8ffb0aee4024134841b0a7a06c429080730a0a0c2424684410152046414f80611ffd042603e84e90aee15f429e8505263602141d08cdf0ede05ec37a869323ea0c2408483e707da01cc0c0813b0246123483790571ad63dfc220841b04d2148428b80a902860a7c83080618d9a12fc03041818a7a15dc2be8505263647d404287eb211209a42009081070627bc2a24109a63647d4042810907c626b483d410988de08ac6f18201025a1a041748728818b370c7fe90010bd60f8c801407da0da0424843807d0276401a03ec0850212421c8fa8def00e2017c836931b20fa0214200840d21063aac1c18cb9026a04a47848f8506e203240ac807d0c8a0fac0f78467054213440624109a3ea021498d81088153145c29080a882fb0fc46f14177936e256c5098a2b0cc629b20bad1152222125c7f140c5874e11cc21080c50da1025e04b839882cf025c11e4163812e094a0aec0970d51051e04b820e8287025c172412b812e1e8a08cc0971b8d036604b80d88217025c8d34107812e07aa082c0971961040604b81e881ff025c30940a9812e16d203dca7105462bea028c3cd23820532021c097162500f66d680a8805303bc2ed808500a2397c628800b005200f40218a6f0aaa32b42af807a8087397c2f1876f0d66314407f80431cae32b40808ce311cd04062af88c481ff08dc49b40438b0a010a03dc5db007a26da021c76f0b6e010c43c8a4080872a9446e8afd137900a607785db09b200a411d8005012213f434c830106960f5c8868149224100a607f80ef008614d4080807b23f2033c2ed80510016020c0428e5f005217743ba8c2f0ede1acc3b889a30b6e041c0d78203020a042c53689b714260824115822907c2091c2c58eb28217338c35788ea820f298c671823711c503fe07780430a6a176c028800b010a397c01485dd0ede1c2407f41059482338c554410181de291402140ff81fe020a021c04301dd03fe0158e4c80a303bc0288a9b0201014607780ff0bb6002c0284101812e03bc59f85db01fe002c721801d067e0d1408085af0b52168c35482c08203390407740ff81de176c01e8005068903be07d8085158629ac1cb85e08133026456140e986b2020a06ec09701b9039617d8e6522ed038e04b84b10bfe4632070c09723a503761928b5681b7158430640d7874e0212066c09710e5031e0528051984a0edc02840c1800a05ca058c09719d1026615f821518d21dbc3598e62812f026404b846f0161025e04b9261012e328409e8cb28133498404bc5c10b7e170c0608085018e0aac04b80990742100420686811a7a351c60b8419070626ec4d6806902f60b0c3b786410e7619f41b783f6813315a41f283e31a5d025e04c82ab018e021406085c10b864c6c04b8df51a62308c4dd8cd7074e089c4c14097812e354a058cdf5196502661558085018202642e18d0507c602c467f8d0b0daa3272063c5bf0b860aac3408d4e818316fc2e182ab0d022faa058c09917a60f9467d40af836e0a3a04cc57b013202142e085bf015e14f45f991f522ee34d401180cf1a820f7c71e8d52815f15f404c8c2d1b6a2fca04cc5c30b7e0214057931b0afa025c04c40af810a16fc2e1857d1a820f8c04cc48d1aa5025e1f28d34811f04cc09c8c3b18f5021604b808f05fa02145a28d1f012d023e04b808f0c3a2c1454e8b41011e025c6ac8a350542004c0e88b43168e157404c89110952304204cc097011e07445a38097153a28d415083550b7e474c16b8ad9047227541598626811f2d14042c097013228d42de808f168e02bc6ac855d010a1662047c0c1018e2c1406680d7055a0c640a580db122202c40cc8ad1011e1b6433b874b168102c606d80d701820c7c0668891104e031c05882330ea5036e06b91d5012d035e51a8ad9054602c45a18d590a0619a459a830b0852020a066ca3512f22a742e780c7160a02c45a180c119c61adc35886390d7a159c69987650aca2ad456c40c7818228d404b805908de0c8c6ad8dd11222020c59680eb10a20cd456c80b31539030604b8013015e35645a1836713a9) (q (ReplayFast.packedGroup 6 0x2e92034c00716cd01960038a7080c7001c482405b800e2512027c00713c1010e00389268053001c48e4015800e2ec2008cbe305ce070c068400f8766047a003c0070bb6002c0bd876f0d66003c02d800f15e60384003c029000e00140148007047602140088029068a00544fe876f0e121d7c1d0804316b602140088029068a00544fe87770cb21dbc3848e5f18a21d7c1eb83a10bb6010c2468b0b12124582014c02900c6013c008822f000d013e0078063009e24f40bd87770cb21dbc39087090d6619d40078065169a2b6c97a882101d22d6a032c00f106a2f845724063809e003c3e2817b0ede1acc031804f002a003c2ed8ba7127a2bcc58e8b7925ea039c38c80850a7a033c23d83c92242458409d8b9d039640fa031c06302f61de40078007055a24f458e835f1739018e0078098809f298c008800702f61dbc39080a90105010e5218082800f013c4db804f14c600a400a89fd0ef219ec00380430cea235472a8a2a8087013c00a89fd0ede1c8453180430105014649180eb1699013e02781f70bb6005429e800f1376422a027c17b0ede1acc027820d057a140c04287770cb21dbc39088f515d20194041404f8022013c0288083010a018c54d834480c7001c0bd876f0d660ae42c382bd00c603ac11b86c51615018e72f8c51000e05ec3b786b305720a9415385870b220af43bc867b0eee19643ba8639185e1c2400a8907075a1ef448f893705122f3495b80ed1486032c114822d04e207241d182cd07c2365c28640518cea00a2027c01102f61dbc359872114fe12b41db873d170a35341f78083117a126200ac699002301445128015010605ec3b787210d66004402882c101ce095c15e8042802b01a401440118052013c028817b0ede1acc62885db00c6140c008800b047605ec3b78c51010a19d400a40698cea013a00ac5b7002a17b2031c04f00a208ec0bd876f18a216dc5378555101226da027c051009e018c034807d0182298c0bd87770cb2290446a8715145501a6028804f00c601a404a800502e6018c03480de812b05ec3b786b3010a029c2818015802a0b2c4e4855f15bd01a6031804f00a201a4052817b0ede1c2404280830902141c04a88c50abe250a04ac0eb00fb30a4537406980a20294031804f02f61de433d8007018e2c2c5ad806903964adc4ed40699176157c48d4063944a0142027c5db00a2002c027805102f61dbc35987710b6e314416080c701ce095c0d7808280a3003c028893d02f61dbc031800f0b6e2ea44fc8afd1739018e02888f7001e24f45ce80ef00c6071c0e58b1d05f22272031c00f173a178c3bb86591ca1016e2818a6a802f2ea44fc8af3002e2c72028c0e111ee003c579819f14d5005e0b48a6a800f01444cb8063000e13842db899f129622cc57e8094800f256c4cb80850906016c29f80630606176c005802911660afc0bd86750eea1ddc3bc8973000e263431c86590cf61f548e7899d190e2f042c883c9002e1432028c06900c6265c0418051131901a603180a500b5018e4ad817b0ede1acc281896a80b7003c4cd400980123722007c5b702f61dbc384808500b601a40078e5f01062cac031855d16c9018e5b4882d0bd9003e0318875001d01a600780b100c701a40bd876f0d66140c0bd876f00b61cec3ce8af880b713a4034807d046614c407d817b0ede30dc07386b30a06003c04d809d00b60954930808d02d6018c578405b80b6020a031c08500d2381c0bd876f19be0e8461b80e70d66140c18781c7135223d202dc085001e03ec274806900fa08cc0bd876f186e039c66f83a101360274359850315e2120c7038531074e0ea41d2853f0eee196439085db0d32057c06782b90b260a9c152809f016e30ac930805b00c60c3c26181ef096a1bfc1fb80f30939027e627896f18ee0634630409d863e0ab444783188137027c271408d819e0fcc3a4407d801e176c03e808d09d223fc25680851372096434c815f019e026c61d8405081a0ccc0ef842f1c9d02362bd846509aa023420085af183e028203ec09d01f6003c05f80a300fa36c40f040c5864e03fa03ec085050a01a40bd87790cf61dbc38486b309d2020c5958b0b16b60d840e5850300f902fe04e800f19ce322406a409d8bfa003c1918157081e03fa034c069013a003c0418a6302f61dbc39080a9949e0534021409d801e028c034ca6f0aba05ec3b880830b6e06bc531404391aa287c6b78a4e801f010c0bd876f0d6601a4007809d139d010e0348043139e025403486b3013b140c4db40958ede05ea021c04300d205ec3bb86590d39010e25884e10642010a03ec08515e223b468488f080130b3c304832503b600240ed86090bfe0c9403e837880130944004819c80fb02740a9406180c230740bf406d820207ea032c47706b1018630287f70f82303c33c402f805e0e8466f869300fa0254030806500d901862748085074247d46f1931b20ca0f8c8348061081a3a940398071138e00bc03e80a91efe05642798f05051e111c46d8413071e419a054d1f51bc64c6c83283e320d201cc4e3811d1e0a0dc43208231083601b62bb906e80c302148fa8de3263641941f1906900e6271c01783c500c23dfc08e8f0500da02560d5906a80db090c94e8371081a3a92030d31b20ca118c835402fa63602141d08cdf0e5e1bd4349807d23ea) (ReplayFast.packedGroup 6 0x37c07784cd09de1d0c33481f70a7a037c1ed804720fa03b40478ce30161009e002800905f214f41ca400580ca009c628800501c22d2c04c4027800a02fc034807d00ca0444372858d012a016c2388aa080170424005400781de158404e4005800a03bc2b0809d021200a40038098801700a404c4007812a01a400280ef0aba005400380a300b5001e03280eb1af601f2002c005002a157c00380f50139001e034807d0016019404a860508e2001c034400b800a00542af800b001f042404e400b800a00542af802901390016246868100160014021800f011a020c030869900ca1a0406f80d1011e024c01380eb0cea0cd405840618196457a021c0690016019434080610152045c021406180ca1814003c421000e044419b4007800e013e21d8c5704ad009e3028601014e013c0218b1101d60182002c4d901ea001437384fd00ce201c340848d01be0e848b080d1011e009a08bc1170105047e88f8fe5092e446a074ce1516f5030608f8f328053019c07780e9002a157406085b901c200a40a5887500b6026c03e811102f100a643a80e1017e019c07780e9002a15740148065063e0c5414f85b9018217c43348111057503a603380ef0d32037c266802909da34440708c0d0b720a7c1f780bf01d2020a033c067005213b2088c11100d1003e8fc800e81d3032c04a80e90b3d047e6c580851e69044603280eb00b50436206814e81f3004c4cd40cb80fa12cc04a40c980fe2f02042c3e1010902f61f1808480e301c4042407380e60212050c3e5010902461ef808480ff11dc042406f8b9e1d92033c0130121011605e804480c7184451b404b8ff2018a020c0130015009e05080a90546028402186810a5500968fa800d0192306c013857722ee4984010804b00ce36fc8fa800d0082032460d80270aee15f493091770042019c042801300de009403f80f901c633b402c810d01960a2483983a71635032e06589f4821b2c2c14489d881c7038c04240f980b20f24086907908e62c2c14480f8821b0f2482d40f9937a03e44d3407f810a01fc1e4907901c711dc2398b5a80ff26644bf83a708e641ca012c00d0082032460d80270aee49848bb802100ce004c02c917700420884042807f004a2dec58880e308fa2db4555866313b9038e5a689d70cc62a7a012c08518a2251c4bd8989130e158401240cb874e41ca03fd26118362dec83c90890a16412a033c221010a01bc23785eb0916019c6788b7a80cf33c40098ba718a22d8c39f83a7070d01265bd894706ce2622013c0c900ce01fc064800d004e1dfc60d804123ea004c25e85f30b4a04c42278049010a032c930907c819717cc098926101c60434104894712f626240658952821b431c1ef90b481c72a7c7849075086e421a024c049011f0f240424079a28a11647d940498be604940648c1b22c205447e14027801a032403380270be604c48fa84bd0b4a113c2d3807918360104009808522ee007c071808f009215fc1ec810c81c7300c2bf4027983604f48bb8a5d004d03261fc813d1a3d019e033899c811f45148a083df2275019e5bd808500f20104037926100ce04f404780c908ee421a064ca6313e206d458b408f80262e9a03cc07f00b10106020807911b204f402c4079808201fc03c831f0bfe010400691f500de0fe425e85f31836373c2d285a70b4604c4227837f02c6063c04284bb024a09b404780c9135e3b94071847722d9038e0df8a62811f2c445bd808f1202072c5b940c98fae0f247e1845722c101e6020800d23ea004c8bb92611876008c025919d04b215ec03f8267181214b41a585f3009204942968078808315f4020408f91be22ac07c88ca8093021470e81491c5a1e5c654400d964a15f48bb800d0083498461d8258801b012c00981f70baa14e42bb857d18360bf4215846f024e04e4006826119da41947828f7f1ffa41ac20c80c908c60a32006c2fd0baa10ac09380ab08de26d462880850092007c01081f7043e386c17982ad09aa00d4006834f0c2e05940478083122a22ec46180411181003602580490382003404788b910ba2d2c45a40cb874e022a052d0230bd640ea04fc1950109010625183ce805321d42ff837f063e038c0848241005203bc00280a50f221cf44778e0504d61d7c1e182bf0f1e04442048681091a032c0204029810a020c195811f002a1a6406f84cd025200a427887410c9e342409081b8805304245ad8b0b0052027c0e5835d19be1b62094c3a700d1047e195853f023d04860038a62823f020c05f8109002a17dc052887501de216c2ae8595237a1c2c08f8a6316b6001c1d3863c823f216c0778d0916161b3c0144119863e098a071c1bd0232042407181dc823304640de8109264504660de8109192a0772084c1d70646041414d825b0646101420780ff06921a6c0414105a4c207e2004c29b064600240418c150692491c2028c3b0d3503ee2ae807d169603ce250808280c3072c0304007800e24d2077c007175501ee003807a81db001c12e4039800e00e2074c00702dd024e003809281a7001c06940df800e2eba06ac00705e903460038a228197001c4d640c7800e3192060c00719c902fe0038b768163001c55740a9800e2b9a053c00716e102860038a4c813f001c51f409d800e280204dc007164502660038afa812b001c5bf407d800e)))) (q (q (ReplayFast.packedGroup 6 0x32e2be809e819301ac049802300260f5437540a1a20a43941ab90208123024471180a1221d024604880bd1c41011e2598046801b13ec0954003800614a2002c00d0009031e5928004817f000c0bb40178006005a05cc003029102de0018244816b000c6b640b380062702058c0031c3902a600191968097000c02540a7800620ea052cc930009027e2f98004813b0bf4002409b80060ca204cc4bd0009025e2f38004812b179400240938baa0012046c5d3000901f6001834a80f7000c51540758bd60012035c42b000901960018b1c80c7041c05a4057800a079402b8217016a175406c4061805e245a02cc02f11b901460018b10807f00142e9800500060d2c2f3801b020620ec6548caf19ee00fa027c00508de027c2f580a5099e0214810402da10e37bc05e907c804b122c0024013805a020c004c005004a260c245898d132e12cc25080091296256c03f912b05fa258c15080db01f100260018973132e013c45981cb002600944c1898d0fc200142458daf00fe139c00484ba809f001400985fd004a0d4c4c14013800a00944c180130c9a22ca009c003000a267c009899b0aba375c012898312b616f44cb8973095a1b3c06689b51ad900964ad802501d6265c19b898c804b22cc0128007009e17d4523832101fd013e012899b009e265c253895b0b7a16548de850301c225aa012c051000600944cb84a712b625cc0e5898d08e247443ab4025931a00944cb4051896222ca027c0050ac215744a5899f0bfa2efa023c00500262e745318047009e0e84256848b136a0fe42258ac11742107c026404f800a011c5b98a6300262e7424589b507f2265c5608ba119be347404782090e8e27ca023c00514c6004c5ce8c5116b6035c023821301c224da023c00500262e745ad80d714c62bc40028013173a289c40f8ba103a22e8a020c4ad07ae360a01fc0050006004c5158a4f14d6298c0e5848b136a12b41fc895b142605dc53685d10412033450f8859055100be002800316162d6c0e5802f15522904150898303da276c0098ce30d661ea436c832b1c5a0d846888285023100be5ad8003000a2d4c03f8b0b0396175417e8b33085600945e0872f0e621cdc359868f0cf60d74195802f055a0bc40918005002613b40fb9004805f01fc520850305722b740478d0e804b12cc0414003800a0bfc012898d004a01044c18005005e00940208c51000600fc0098050807f00fc0128003008e1c443348d65116500be002803f004a0104628804700b211bc032802e807f0014012804118a20164237803f00c201945ad8961084202cc0274061807e00944b1800500c200940598003008e018c4598be112d5018e01280411305018600180250082314435c864f000e260c028c005008e01642378062807f001401280410006011c02c846f115625ec4af80b312ca01ac06b8007131100be5ee8b5a804b00140098005005e010c001804700b211bc020803f004a0e841eb89a520ca0dcc7828051011e24e41718b5c804b001401f8043004a01a201fc0430082000c0fb82330e4a14c40828205019e1fc4060402f8086000c020835500c200bc0fb82330e4a0c8c082829b040a3ccc71087f321ca00fc03a801a805f011c030802f20c50186002804300b2035c030807b027204cc61d81271ffa3c1475287c71efd01ee1d0806987b60172030c1f7189e227408281d905920184085406781ae082a028c04700820142032c003008e01044be4063912a1d5c06b88ae80c3018c05c4023804a0012000d2390001007e00f802302ca033c000c0011a2a021467a405da0ca418c0428de280730a8c1508a848023035c6054003800a0c942588bf101ca0a540ed816106f6001413c82ff000645dc0088039027d016e0038a6a808f0014023801314d5011e002804118a2011c06b805908de016c02e872d14de020c21186ba80bb001406b805908de293c44a870d0c5a26dc06b8ce080b7001453182ff008e035c041840b197e4452023c041148101163a88a6e8087347c0024039800a0d945dc870f0072020c2a1869a808305b4002401d803a05d201ec223044202dc0198114807307043b580fc805308240744027804e00a471880a1227900a604880851c69009e89c8e2f017a44da00eca5b010a047a00ac0050bd611bc0418a5b02ea021400a911b223e3b140228fe4802b372c0028085012e0292007c00520f6421405e80251bd9002e1fc8004800f004c002c08300160014003839d00820254065807d01a60f6c06a807f207a447c09d80608017002c04e800f00ca020c2fc80bf02aa03ba005c00b001f019407080ef0132003c07d8014801f0014070807b018e12b402a807d01de003c04e400b800e0194005809b012a016c28186b90cb201f404180cb0191003e07980da80130fbc10c8082800f003c0038005073a03bc2b0885b001200543a480dd07de020c05f809501961f3a004c005000e0e740778cf901e601f2003c109004e00240038057003a0cfc4e58005008239040148a9b007900a60028027003a0024930833f23f2033c96980df026a110c08e8039011e0e2c0ae80290bb100e608e8135007200a61a182ed068202e2013c00701ee0012004c005000e3824013800700ba0022013c005000e00241ad82c08013001c1c28004800f009c0028009000d009e01380050012) (q (ReplayFast.packedGroup 5 0x47d400e80b100fe12cc0139041006e3d740a08be31fea05c408680a6806f0074058807f1aa20044222800d2109009e00884ad003a01f422584530b5616cc041931d004e02c403f84b31ca64544042814722bd009e0a38026803b02cc5b9807d0066009425680990b4a02342268041003900ce03e8005002212b401b844b08a616ac2d98147006500de98d8005095a01f400f8083006b011c71b9143017a44fa00ed141003a01e2019d31d004d00a6017891a8047043c67140218bfa135418f85af0b62168c53481668003066c000401f85c2000200ec11b0001006e09b8000802b02740004011812e0002002c0750001000e000813b0015000602180070006004401f83db138e031c00080250aee15f400287ef081a004c6b5906f043e151c4b3803504c241846f1807300e23a94057906a800b00040348003800a0042000c0070002004401f853124c2009439280cf018e000c08e80c1002a15f400e87f0802b00fc008809324c20b240fb802500da46443f84001807e009427482330a6210c401f84e9002214c40499261004a1c9406780030246047408980c70afa0b240fb806d00a630fc00a836d00ee0004010804a802b004427481f70a6200fc04992610592031c0128725019e15f40368053187e00ec0018123009e0474089857708de006c00e877b003e012c010828b05ce005404183ef0046035c88c8e2121ca259c078402396b61b7c48940218316028406b884a803b01dc0fb4003802214c40498c4f24c2031c2be82c9046607dc00e813f00420404036802305da01dc0014023843e01dc0544021802202b46158210803b0044055809302ba015c10840118106004c0218011007e00f400d8be302460474093802507b6001c00e814f00b23cec0148048803b1014206801c8023010c00884b100460b2406280e1000e07dc01182c9007e023c1108dcf004200cc01b809500c6033c0ad805c811f001c0fb8023011e15f4836408f80fa35ac05a9060802300fc012800718a2010c048801300920044035c02f123d004601f846f011e0a8404f871f002201aa04fc06716f1023e5318a6d149e29ac10485cf011e0d8c38389f28123010c07380910026016600d809f00b2284c07588ea813f082405d40918446088405480210d4d01ae55d8bdd16d9012602c8a13158624ac033403f8196008c064800b07b6020c01f80471c5202f488f403f8016027c06483db0122102c03585a50592020c2fc8049089a039c20683a10126001c00980d1042e07dc06680c5007d03466b58305006a278a024c06b0126002c0038c5101c61c944d287ef028a08841b98d6b018a0122064c00b0192) (ReplayFast.packedGroup 4 0x27e40328ac304121a52002c00d0012001400780e10006276c6ae8ae0801f000c25880e100aa2b8440f8b64801b0054004800f01d60034475800d001212c40708039150a1b345fa8ac70ac201544e2400f8012021c033400d8012004c2668023009a108421284270412173c15084cd075610d463887ed186e1ac402f86930d7e1d1c114806f1b220b4c00c856713e6030c93181b303c6106c01840098026016c001800914da133452080d709e2000c0048a6d002a284c0078a4101ae206c274807b0e721af43128d330ace287c006856500420112007c009002a02fa006c003093e033450a400980061a645378c5119f100160358003800a000c0468008800700340018025263a1ca2001c0050006001c1ed84ad019a00940fb802c801b00142d28009804a0262002c005095a001c001800b019a010404181f7000a002c007804701d22de4028801500262ac433189e280070054008800d0006071c03e80250036020c2fc8041006a01445bd8ab115d22f540044011803a00340588003017201fc01280410106011c8af400d804a003404c808d0082007403e8011016202e403f91608023069c8a2400d895a01f401380370066003400f814117c604342068c411251003601384ad080202dc07f8445014a026c2068011001a022201bc083004e))) (q (ReplayFast.packedGroup 3 0x545d38ac501ae0a84366808b175a028c4fd40038006314200cc00316c500460018b64801f000c5af400d801a24f400a8003001a018400480eb095600140078ac31aca1ae4327843b08422de2007c46f00162e9a006c00d0006001400a80ba801b000c34c800918a20034014882d0aba0f42006c6990012000c06b8c51042633e44a14005800e003c002893d000a2e74001800516be00342388b78801b000c0028b5f002a002400685bd01062b0c19a82a101ce028c00185cf16be108c2fc8c511752134c2b186d10ca627da007c009000a001c00a8ac3173a000c017800701d61c7c5bc400d802a004c0028009000e) (q (ReplayFast.packedGroup 1 0xe004800301ae0014005846f010600ac386862d0e2219a46ef4003800a002434c800f002215743ce87430cd2000c0404005800a00640068009000a) (ReplayFast.packedGroup 0 0x7001a001434c80030002138400b80128003001400580010019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35268 : (runProg 6 (evenMask 217) (s35268,get4 s35268 0) p35268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h109 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u111 := (R (R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s35268 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4278 u90 90) u107 107),(R Z7404 u18 18),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5312 u63 63) u127 127),Z917,Z917⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6044,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u62 Z3181 62),(R Z6816 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4632 u109 109),(R Z7553 u18 18),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5427,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,Z6308,Z2256,Z2256⟩,⟨Z3470,Z6910,Z3470,Z3470⟩⟩,⟨⟨Z484,Z4985,(R Z7727 u111 111),Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5591 u100 100) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u118 118),Z6508,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3666,(R Z7080 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z679,(R Z5155 u84 84),Z679,Z679⟩,⟨(R u1 Z1666 1),(R (R Z5817 u109 109) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2938 57),Z6732,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3874,(R Z7208 u18 18),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4330,(R Z7445 u28 28),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5343 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),Z6104,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z6840 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4718 u63 63) u127 127),(R Z7591 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5466 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2351 62),(R (R Z6362 u18 18) u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3524,(R (R Z6947 u18 18) u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5021 u107 107) u109 109),(R (R Z7752 u28 28) u52 52),(R u76 Z578 76)⟩,⟨(R u126 Z1536 126),(R (R Z5649 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2648,Z6572,Z2648,Z2648⟩,⟨Z3735,(R Z7114 u85 85),Z3735,Z3735⟩⟩,⟨⟨Z704,(R (R (R Z5192 u63 63) u84 84) u127 127),Z704,Z704⟩,⟨Z1712,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2954 121),(R Z6752 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4063,(R Z7250 u28 28),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4405,(R Z7483 u111 111),(R u1 Z39 1)⟩,⟨Z1076,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨Z2164,(R Z6180 u18 18),Z2164,Z2164⟩,⟨Z3372,(R Z6860 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),Z4931,(R Z7621 u52 52),(R u7 Z339 7)⟩,⟨Z1352,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1352,Z1352⟩,⟨Z2461,(R Z6404 u85 85),Z2461,Z2461⟩,⟨Z3575,(R Z6989 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5050 u63 63) u127 127),(R Z7780 u52 52),(R u76 Z594 76)⟩,⟨Z1584,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z1584,Z1584⟩,⟨Z2722,(R Z6646 u52 52),Z2722,Z2722⟩,⟨Z3782,(R Z7143 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z745 71),(R Z5215 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6775,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4122 u84 84),(R Z7275 u111 111),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4511 u63 63) u100 100) u127 127),(R (R Z7522 u18 18) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R Z5401 u90 90) u112 112),Z1129,Z1129⟩,⟨Z2206,(R Z6240 u18 18),Z2206,Z2206⟩,⟨Z3425,Z6886,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z428 65),(R Z4958 u109 109),(R (R Z7683 u52 52) u85 85),(R u65 Z428 65)⟩,⟨Z1376,(R (R Z5550 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u121 Z2547 121),Z6448,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7045,Z3620,Z3620⟩⟩,⟨⟨Z628,(R (R Z5095 u84 84) u112 112),(R Z7828 u52 52),Z628⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5781,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,Z7169,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z823 1),(R Z5283 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,Z6002,Z1822,Z1822⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6795 u18 18),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),Z7345,(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4286 u90 90) u112 112),(R Z7410 u18 18),(R u1 Z10 1)⟩,⟨Z926,(R (R Z5318 u90 90) u107 107),Z926,Z926⟩,⟨(R u102 Z1957 102),Z6060,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3198 126),(R Z6822 u85 85),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7563 u18 18),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5433,Z1193,Z1193⟩,⟨(R Z2267 u12 12),Z6320,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩,⟨⟨(R Z515 u12 12),(R Z4992 u100 100),(R Z7735 u28 28),(R Z515 u12 12)⟩,⟨Z1464,Z5612,Z1464,Z1464⟩,⟨Z2630,(R Z6524 u111 111),Z2630,Z2630⟩,⟨Z3708,(R (R Z7093 u18 18) u52 52),Z3708,Z3708⟩⟩,⟨⟨Z684,(R (R Z5159 u84 84) u107 107),Z684,Z684⟩,⟨(R u1 Z1677 1),(R Z5826 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2942 57),Z6737,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3878,Z7219,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4347,(R (R Z7450 u28 28) u111 111),(R u65 Z26 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5347 u90 90),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u57 Z2095 57),Z6120,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3331,(R (R Z6845 u28 28) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4905 u84 84) u90 90),(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z5472 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),(R Z6370 u18 18),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3545,(R Z6955 u18 18),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z7757 u28 28) u52 52),(R u76 Z582 76)⟩,⟨(R Z1547 u90 90),(R Z5667 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2660,(R Z6592 u111 111),Z2660,Z2660⟩,⟨Z3754,Z7121,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5199 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1728,(R (R Z5859 u63 63) u127 127),Z1728,Z1728⟩,⟨(R u121 Z2958 121),Z6757,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4086 u107 107),(R (R Z7255 u28 28) u52 52),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4420 u63 63) u127 127),(R Z7494 u18 18),(R u65 Z62 65)⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R Z5385 u90 90) u107 107),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z2180,(R Z6196 u28 28),Z2180,Z2180⟩,⟨Z3378,(R Z6867 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R Z4942 u90 90),Z7629,(R u1 Z389 1)⟩,⟨Z1359,(R (R Z5508 u63 63) u127 127),Z1359,Z1359⟩,⟨(R (R Z2480 u40 40) u64 64),Z6416,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3596,Z7002,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z598 76),(R Z5068 u84 84),(R Z7796 u52 52),(R u76 Z598 76)⟩,⟨Z1600,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1600,Z1600⟩,⟨Z2732,(R Z6664 u111 111),Z2732,Z2732⟩,⟨Z3789,(R Z7150 u52 52),Z3789,Z3789⟩⟩,⟨⟨Z768,Z5225,Z768,Z768⟩,⟨Z1773,Z5970,Z1773,Z1773⟩,⟨(R u57 Z3021 57),Z6782,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4142 u84 84) u100 100),(R (R Z7290 u52 52) u111 111),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4567,(R (R Z7527 u18 18) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5406 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z6256 u28 28),Z2210,Z2210⟩,⟨Z3441,Z6890,Z3441,Z3441⟩⟩,⟨⟨Z450,Z4964,(R Z7693 u28 28),Z450⟩,⟨Z1384,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1384,Z1384⟩,⟨Z2560,(R Z6464 u85 85),Z2560,Z2560⟩,⟨Z3644,Z7052,Z3644,Z3644⟩⟩,⟨⟨(R Z649 u109 109),(R Z5113 u84 84),(R Z7838 u52 52),(R Z649 u109 109)⟩,⟨Z1637,(R (R Z5792 u107 107) u109 109),Z1637,Z1637⟩,⟨(R Z2848 u56 56),(R Z6717 u18 18),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3841,Z7180,Z3841,Z3841⟩⟩,⟨⟨(R u65 Z847 65),(R Z5288 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1841 u40 40) u52 52),Z6013,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z3107,(R Z6800 u18 18),Z3107,Z3107⟩,⟨(R Z4223 u109 109),(R Z7358 u28 28),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4296 u90 90),Z7419,(R u1 Z14 1)⟩,⟨Z940,(R Z5325 u90 90),Z940,Z940⟩,⟨(R (R u102 Z1975 102) u118 118),Z6074,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 Z3209 126),Z6830,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z268,(R (R (R Z4670 u63 63) u112 112) u127 127),(R Z7577 u85 85),Z268⟩,⟨(R Z1205 u56 56),(R (R Z5442 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2299,(R Z6342 u52 52),Z2299,Z2299⟩,⟨Z3506,Z6935,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z7742 u28 28),(R u76 Z522 76)⟩,⟨Z1476,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1476,Z1476⟩,⟨(R Z2637 u52 52),(R Z6536 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,Z7099,Z3715,Z3715⟩⟩,⟨⟨Z692,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z692,Z692⟩,⟨(R u65 Z1694 65),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),Z6744,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3939 u107 107),(R Z7225 u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4375 u100 100),Z7461,(R u65 Z30 65)⟩,⟨Z1032,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1032,Z1032⟩,⟨(R (R Z2131 u107 107) u109 109),Z6136,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3339,Z6849,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z325 71),(R Z4919 u84 84),Z7606,(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6380 u18 18),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3563,Z6963,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R (R Z7766 u28 28) u52 52) u111 111),(R u76 Z586 76)⟩,⟨Z1558,(R (R Z5674 u100 100) u107 107),Z1558,Z1558⟩,⟨Z2664,Z6614,Z2664,Z2664⟩,⟨Z3760,Z7127,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z720 7),(R Z5203 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1743 102),(R (R Z5871 u63 63) u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2962 121),(R Z6762 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4092 u109 109),(R Z7262 u111 111),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4474 u100 100),(R (R Z7505 u18 18) u85 85),(R u65 Z66 65)⟩,⟨Z1114,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1114,Z1114⟩,⟨Z2187,Z6206,Z2187,Z2187⟩,⟨Z3386,Z6873,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z402 1),(R Z4946 u90 90),(R (R Z7645 u28 28) u85 85),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),Z5517,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2516 57),Z6424,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,Z7018,Z3611,Z3611⟩⟩,⟨⟨Z609,(R (R Z5078 u84 84) u90 90),(R Z7812 u111 111),Z609⟩,⟨(R Z1604 u127 127),(R Z5759 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2744,(R Z6692 u111 111),Z2744,Z2744⟩,⟨Z3806,(R Z7155 u111 111),Z3806,Z3806⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5246 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1790,(R Z5984 u85 85),Z1790,Z1790⟩,⟨(R u57 Z3034 57),Z6786,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4158 u84 84) u109 109),Z7299,(R (R Z4158 u84 84) u109 109),(R (R Z4158 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4590 u107 107) u109 109),(R Z7532 u18 18),Z157⟩,⟨(R u7 Z1146 7),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨Z3447,Z6894,Z3447,Z3447⟩⟩,⟨⟨(R Z462 u12 12),Z4973,Z7706,(R Z462 u12 12)⟩,⟨Z1390,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1390,Z1390⟩,⟨(R (R Z2584 u18 18) u52 52),(R (R Z6486 u52 52) u85 85),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩,⟨⟨Z653,(R Z5125 u84 84),(R (R Z7852 u52 52) u111 111),Z653⟩,⟨Z1644,(R (R Z5800 u107 107) u112 112),Z1644,Z1644⟩,⟨(R u120 Z2852 120),(R Z6721 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3860,(R Z7192 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z897,(R Z5293 u112 112),Z897,Z897⟩,⟨Z1885,(R Z6020 u111 111),Z1885,Z1885⟩,⟨(R Z3120 u128 128),Z6807,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4246,Z7373,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7434 u28 28),(R u1 Z18 1)⟩,⟨Z956,(R (R Z5332 u90 90) u109 109),Z956,Z956⟩,⟨(R u7 Z1995 7),(R Z6092 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z6835,Z3319,Z3319⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4691 u63 63) u127 127),Z7584,(R u102 Z291 102)⟩,⟨(R u120 Z1217 120),(R Z5449 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2316,(R (R Z6354 u18 18) u85 85),Z2316,Z2316⟩,⟨Z3517,Z6939,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z574 76),Z5016,(R Z7747 u28 28),(R u76 Z574 76)⟩,⟨(R Z1498 u85 85),(R (R (R Z5637 u63 63) u112 112) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2644,(R (R Z6560 u28 28) u111 111),Z2644,Z2644⟩,⟨Z3725,Z7106,Z3725,Z3725⟩⟩,⟨⟨Z700,(R Z5178 u84 84),Z700,Z700⟩,⟨(R u65 Z1701 65),(R Z5839 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2950 121),Z6748,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4055,Z7240,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4391 u109 109),Z7467,(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5375 u90 90) u112 112),Z1044,Z1044⟩,⟨Z2157,(R Z6162 u52 52),Z2157,Z2157⟩,⟨Z3353,(R Z6854 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4923,Z7614,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2406,(R (R Z6395 u18 18) u52 52),Z2406,Z2406⟩,⟨Z3569,(R Z6976 u85 85),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z590 76),Z5042,Z7772,(R u76 Z590 76)⟩,⟨(R Z1579 u63 63),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u120 Z2697 120),Z6628,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3775,(R Z7133 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z733 71),Z5208,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1756 102),Z5918,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4108,Z7268,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4486 u100 100) u112 112),(R Z7514 u18 18),(R u65 Z70 65)⟩,⟨(R (R Z1125 u85 85) u118 118),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2198,(R Z6226 u52 52),Z2198,Z2198⟩,⟨Z3413,(R (R Z6881 u52 52) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),Z4953,(R Z7663 u85 85),(R u65 Z421 65)⟩,⟨Z1372,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2538 121),Z6435,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3615,(R (R Z7034 u52 52) u111 111),Z3615,Z3615⟩⟩,⟨⟨Z621,(R (R Z5086 u84 84) u90 90),(R Z7817 u52 52),Z621⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5772 u112 112),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2769 u85 85) u118 118),(R (R Z6704 u52 52) u111 111),(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩,⟨Z3823,(R Z7161 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z790 76),Z5272,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5992 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6791 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4170 u84 84),(R Z7322 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7548 u18 18),Z164⟩,⟨(R u71 Z1163 71),(R Z5422 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,⟨Z3454,(R Z6899 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z473,Z4981,Z7714,Z473⟩,⟨(R u76 Z1426 76),(R (R Z5583 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2596,Z6500,Z2596,Z2596⟩,⟨Z3658,Z7073,Z3658,Z3658⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1656 u128 128),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 Z2911 120),Z6727,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3864,(R Z7200 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5302 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1895 u38 38),Z6030,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6811,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4266 u90 90) u100 100),(R (R Z7399 u18 18) u85 85),(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4279 u90 90) u107 107),(R Z7407 u18 18),(R u1 Z5 1)⟩,⟨Z919,(R Z5313 u90 90),Z919,Z919⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6048 u18 18),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u62 Z3182 62),Z6817,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4636 u109 109),(R (R Z7555 u18 18) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1177 u85 85),Z5429,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2259,(R Z6312 u28 28),Z2259,Z2259⟩,⟨Z3471,(R Z6915 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),Z4986,(R Z7728 u52 52),(R Z491 u90 90)⟩,⟨Z1447,(R Z5593 u100 100),Z1447,Z1447⟩,⟨(R Z2612 u118 118),Z6512,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3668,Z7081,Z3668,Z3668⟩⟩,⟨⟨Z680,(R (R (R Z5156 u63 63) u84 84) u127 127),Z680,Z680⟩,⟨(R u1 Z1672 1),(R (R Z5819 u109 109) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),Z6733,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R Z7211 u18 18),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4331,(R Z7446 u28 28),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R Z5344 u90 90) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,(R Z6841 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4719 u63 63) u127 127),(R Z7593 u28 28),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z5468,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2354 62),(R (R Z6363 u18 18) u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3525,(R Z6948 u18 18),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z579 76),(R Z5023 u107 107),(R Z7753 u28 28),(R u76 Z579 76)⟩,⟨(R u126 Z1541 126),(R (R Z5652 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2649,Z6576,Z2649,Z2649⟩,⟨Z3737,(R (R Z7116 u52 52) u85 85),Z3737,Z3737⟩⟩,⟨⟨Z705,(R Z5193 u90 90),Z705,Z705⟩,⟨Z1714,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1714,Z1714⟩,⟨(R u121 Z2955 121),Z6753,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4068,(R Z7251 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4407,(R (R Z7486 u52 52) u111 111),(R u1 Z40 1)⟩,⟨Z1079,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1079,Z1079⟩,⟨Z2166,Z6184,Z2166,Z2166⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),Z4933,Z7622,(R u7 Z340 7)⟩,⟨Z1353,(R (R Z5498 u63 63) u127 127),Z1353,Z1353⟩,⟨(R (R Z2475 u40 40) u64 64),Z6408,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3579,(R Z6990 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5053 u63 63) u127 127),(R Z7791 u111 111),(R u76 Z595 76)⟩,⟨Z1585,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1585,Z1585⟩,⟨Z2723,(R Z6648 u52 52),Z2723,Z2723⟩,⟨Z3783,Z7145,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z748 71),Z5217,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,Z5962,Z1767,Z1767⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6779 u18 18),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4126 u84 84) u90 90),(R Z7276 u52 52),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4554 u107 107),(R (R Z7523 u18 18) u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨Z3427,(R Z6887 u18 18),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R Z4959 u112 112),(R Z7688 u28 28),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z5551 u107 107) u109 109),Z1377,Z1377⟩,⟨(R u121 Z2548 121),(R Z6452 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7047,Z3632,Z3632⟩⟩,⟨⟨Z631,(R (R (R Z5101 u63 63) u84 84) u127 127),Z7829,Z631⟩,⟨Z1633,(R (R Z5782 u63 63) u127 127),Z1633,Z1633⟩,⟨(R (R Z2795 u38 38) u56 56),Z6714,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3835,(R (R Z7170 u52 52) u111 111),Z3835,Z3835⟩⟩,⟨⟨(R Z833 u18 18),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z833 u18 18),(R Z833 u18 18)⟩,⟨Z1827,Z6004,Z1827,Z1827⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6796 u18 18) u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R Z4191 u90 90),(R Z7354 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4288 u90 90) u112 112),(R Z7413 u28 28),(R u1 Z11 1)⟩,⟨Z928,(R (R Z5319 u90 90) u109 109),Z928,Z928⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6064 u28 28),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 Z3199 126),(R Z6823 u85 85),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R (R Z7564 u18 18) u52 52) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1194,(R Z5434 u107 107),Z1194,Z1194⟩,⟨(R u76 Z2284 76),Z6324,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z6924,Z3501,Z3501⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4995 u100 100) u112 112),(R Z7737 u28 28),(R Z517 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5616 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2632,(R Z6526 u52 52),Z2632,Z2632⟩,⟨Z3710,(R Z7095 u85 85),Z3710,Z3710⟩⟩,⟨⟨Z686,(R (R Z5163 u84 84) u107 107),Z686,Z686⟩,⟨(R u1 Z1678 1),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2943 57),(R Z6738 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3879,Z7220,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4350,(R (R Z7451 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u57 Z2100 57),(R Z6124 u85 85),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R (R Z6846 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4912 u84 84) u107 107),Z7598,(R u7 Z316 7)⟩,⟨(R u57 Z1250 57),(R (R Z5474 u107 107) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2367 62),(R Z6372 u18 18),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3547,(R (R Z6957 u18 18) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5029 u109 109) u112 112),(R (R Z7763 u28 28) u111 111),(R u76 Z583 76)⟩,⟨Z1553,(R Z5670 u100 100),Z1553,Z1553⟩,⟨Z2661,(R Z6596 u52 52),Z2661,Z2661⟩,⟨Z3756,Z7122,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5200 u90 90) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R (R Z5862 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u121 Z2959 121),Z6758,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4087 u107 107),(R Z7256 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4434 u107 107),(R Z7497 u18 18),(R u65 Z63 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z5386 u90 90) u107 107),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2183,Z6200,Z2183,Z2183⟩,⟨Z3382,Z6868,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4943 u90 90) u107 107),(R (R Z7630 u52 52) u111 111),(R u1 Z392 1)⟩,⟨Z1360,(R Z5509 u100 100),Z1360,Z1360⟩,⟨Z2507,Z6418,Z2507,Z2507⟩,⟨Z3606,(R Z7007 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z599,(R (R (R Z5072 u63 63) u84 84) u127 127),Z7799,Z599⟩,⟨(R Z1601 u127 127),(R (R Z5754 u107 107) u112 112),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2735,(R Z6668 u52 52),Z2735,Z2735⟩,⟨Z3792,Z7151,Z3792,Z3792⟩⟩,⟨⟨Z774,(R Z5227 u109 109),Z774,Z774⟩,⟨Z1787,Z5972,Z1787,Z1787⟩,⟨(R u57 Z3022 57),(R Z6783 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4150 u84 84),Z7294,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4570,(R (R (R Z7528 u18 18) u28 28) u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨Z3443,(R Z6891 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z459,(R (R Z4965 u63 63) u127 127),(R (R Z7695 u28 28) u52 52),Z459⟩,⟨Z1386,(R Z5561 u109 109),Z1386,Z1386⟩,⟨Z2566,(R Z6468 u85 85),Z2566,Z2566⟩,⟨Z3645,(R Z7058 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z7842 u52 52),(R Z650 u109 109)⟩,⟨Z1638,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1638,Z1638⟩,⟨(R (R Z2849 u56 56) u63 63),Z6718,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3854,Z7181,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),(R Z5290 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6014,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z3117,(R Z6802 u18 18),Z3117,Z3117⟩,⟨Z4236,(R (R Z7359 u28 28) u111 111),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4306 u90 90),(R Z7421 u52 52),(R u1 Z15 1)⟩,⟨Z941,(R (R (R Z5326 u63 63) u90 90) u127 127),Z941,Z941⟩,⟨(R u7 Z1990 7),Z6076,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6831,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4671 u63 63) u112 112) u127 127),(R Z7578 u28 28),(R Z269 u38 38)⟩,⟨(R Z1206 u56 56),(R Z5444 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2306,(R Z6344 u52 52),Z2306,Z2306⟩,⟨Z3509,(R Z6936 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z525 76),(R Z5012 u107 107),(R Z7744 u28 28),(R u76 Z525 76)⟩,⟨(R Z1495 u85 85),(R Z5628 u109 109),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2640,(R Z6542 u28 28),Z2640,Z2640⟩,⟨Z3716,Z7100,Z3716,Z3716⟩⟩,⟨⟨Z695,(R (R Z5173 u84 84) u112 112),Z695,Z695⟩,⟨(R u65 Z1695 65),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R Z6745 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3947 u112 112),(R (R Z7228 u28 28) u85 85),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4383,Z7462,(R u65 Z31 65)⟩,⟨Z1034,(R (R Z5358 u90 90) u100 100),Z1034,Z1034⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z3341,Z6850,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7608,(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R Z5481 u109 109) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,(R Z6386 u18 18),Z2402,Z2402⟩,⟨Z3564,Z6964,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z587 76),(R Z5037 u112 112),(R (R Z7767 u28 28) u111 111),(R u76 Z587 76)⟩,⟨Z1574,(R (R Z5678 u100 100) u107 107),Z1574,Z1574⟩,⟨Z2665,(R Z6620 u111 111),Z2665,Z2665⟩,⟨Z3762,(R Z7129 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z722 7),(R Z5204 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1744 102),Z5890,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2963 121),Z6763,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4098,(R Z7263 u52 52),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4475 u100 100),(R (R Z7506 u18 18) u85 85),(R u65 Z67 65)⟩,⟨Z1116,(R (R Z5392 u90 90) u109 109),Z1116,Z1116⟩,⟨Z2188,Z6208,Z2188,Z2188⟩,⟨Z3388,(R Z6878 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z405 1),(R Z4947 u90 90),(R (R Z7648 u28 28) u85 85),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),(R (R Z5520 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z6428,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3612,(R Z7020 u52 52),Z3612,Z3612⟩⟩,⟨⟨Z615,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7813 u52 52),Z615⟩,⟨(R Z1605 u127 127),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2745,(R Z6694 u52 52),Z2745,Z2745⟩,⟨Z3817,(R Z7156 u52 52),Z3817,Z3817⟩⟩,⟨⟨(R Z783 u12 12),(R Z5253 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨(R u121 Z3046 121),Z6787,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4159 u84 84) u109 109),Z7300,(R (R Z4159 u84 84) u109 109),(R (R Z4159 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4594 u107 107) u112 112),(R Z7542 u18 18),Z160⟩,⟨(R u7 Z1148 7),Z5418,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2244,Z6280,Z2244,Z2244⟩,⟨Z3449,Z6895,Z3449,Z3449⟩⟩,⟨⟨(R Z464 u12 12),Z4975,Z7708,(R Z464 u12 12)⟩,⟨Z1391,(R (R Z5576 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R Z2586 u18 18) u52 52),(R (R Z6488 u52 52) u85 85),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3652,Z7069,Z3652,Z3652⟩⟩,⟨⟨Z654,(R (R (R Z5126 u63 63) u84 84) u127 127),Z654,Z654⟩,⟨Z1649,(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),Z1649,Z1649⟩,⟨(R u120 Z2855 120),Z6723,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3861,Z7194,Z3861,Z3861⟩⟩,⟨⟨Z909,(R (R (R Z5297 u63 63) u112 112) u127 127),Z909,Z909⟩,⟨Z1888,(R Z6022 u52 52),Z1888,Z1888⟩,⟨(R Z3123 u128 128),(R Z6808 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,⟨(R (R Z4250 u63 63) u127 127),Z7379,(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7436,(R u65 Z19 65)⟩,⟨Z958,(R (R Z5333 u90 90) u112 112),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z6094 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,(R Z6837 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u102 Z292 102),Z4702,(R Z7588 u28 28),(R u102 Z292 102)⟩,⟨(R u120 Z1223 120),(R Z5452 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2318,(R (R Z6356 u18 18) u85 85),Z2318,Z2318⟩,⟨Z3519,Z6940,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z575 76),Z5017,(R Z7748 u28 28),(R u76 Z575 76)⟩,⟨(R Z1499 u85 85),Z5638,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2645,(R (R Z6562 u28 28) u52 52),Z2645,Z2645⟩,⟨Z3729,(R Z7107 u85 85),Z3729,Z3729⟩⟩,⟨⟨Z701,(R (R (R Z5182 u63 63) u84 84) u127 127),Z701,Z701⟩,⟨(R u65 Z1703 65),(R Z5841 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),Z6749,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4056,Z7241,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z35,(R Z4392 u109 109),Z7470,Z35⟩,⟨Z1046,(R Z5376 u90 90),Z1046,Z1046⟩,⟨Z2159,Z6168,Z2159,Z2159⟩,⟨Z3355,Z6855,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),Z4927,(R Z7615 u111 111),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5488 u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2425 u63 63),(R (R Z6396 u18 18) u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3570,(R Z6982 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z591 76),Z5043,(R Z7774 u52 52),(R u76 Z591 76)⟩,⟨Z1580,(R (R Z5687 u100 100) u112 112),Z1580,Z1580⟩,⟨(R u120 Z2703 120),Z6632,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3776,(R (R Z7134 u28 28) u111 111),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z736 71),Z5209,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1757 102),Z5930,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6771,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4114,(R Z7270 u52 52),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4494 u100 100),(R Z7515 u18 18),(R u65 Z71 65)⟩,⟨(R (R Z1126 u85 85) u118 118),(R (R Z5397 u90 90) u112 112),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨Z2200,(R Z6228 u52 52),Z2200,Z2200⟩,⟨Z3415,(R Z6883 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R Z4954 u100 100),(R (R Z7665 u52 52) u85 85),(R u65 Z422 65)⟩,⟨Z1373,Z5545,Z1373,Z1373⟩,⟨(R u121 Z2541 121),(R Z6440 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7040,Z3616,Z3616⟩⟩,⟨⟨Z623,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z7819,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5773 u63 63) u112 112) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2770 u85 85) u118 118),(R Z6708 u111 111),(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩,⟨Z3824,Z7162,Z3824,Z3824⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5276 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5996,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z3071,Z6792,Z3071,Z3071⟩,⟨(R Z4174 u84 84),Z7324,(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7549 u18 18) u111 111),(R Z166 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5423 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,(R Z6296 u18 18),Z2250,Z2250⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z477 76),(R Z4982 u107 107),(R Z7715 u111 111),(R u76 Z477 76)⟩,⟨Z1427,(R (R Z5586 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2602,Z6502,Z2602,Z2602⟩,⟨Z3661,Z7074,Z3661,Z3661⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5148 u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1658 u128 128),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6728 u111 111),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3866,(R Z7202 u18 18),Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5306 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6812,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4267 u90 90) u100 100),(R Z7400 u18 18),(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4283 u90 90) u109 109),(R (R Z7408 u18 18) u111 111),(R u1 Z6 1)⟩,⟨Z922,(R Z5314 u90 90),Z922,Z922⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6052,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u62 Z3191 62),(R Z6818 u85 85),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4642 u109 109),(R (R Z7561 u18 18) u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R (R Z5430 u63 63) u127 127),Z1182,Z1182⟩,⟨(R Z2264 u12 12),Z6316,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3472,(R Z6920 u85 85),Z3472,Z3472⟩⟩,⟨⟨Z493,Z4989,(R Z7733 u28 28),Z493⟩,⟨Z1459,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1459,Z1459⟩,⟨Z2613,Z6518,Z2613,Z2613⟩,⟨Z3670,(R (R Z7085 u18 18) u28 28),Z3670,Z3670⟩⟩,⟨⟨Z681,(R (R (R Z5157 u84 84) u107 107) u109 109),Z681,Z681⟩,⟨(R u1 Z1674 1),(R (R Z5821 u109 109) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2940 57),(R Z6734 u18 18),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3876,(R (R Z7213 u18 18) u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4334 u107 107),(R Z7447 u28 28),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5345 u90 90) u112 112),Z969,Z969⟩,⟨(R u57 Z2091 57),Z6112,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,(R Z6842 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4720 u63 63) u127 127),(R (R Z7594 u28 28) u111 111),(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),Z5469,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2358 62),(R (R Z6364 u18 18) u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3528,(R (R Z6949 u18 18) u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z580 76),(R Z5024 u107 107),(R Z7755 u28 28),(R u76 Z580 76)⟩,⟨(R u126 Z1542 126),(R (R Z5663 u100 100) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,Z6580,Z2656,Z2656⟩,⟨Z3739,(R Z7118 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5196 u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R (R (R Z5852 u63 63) u112 112) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4082,(R Z7253 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u63 63) u127 127),(R Z7488 u52 52),(R u1 Z42 1)⟩,⟨Z1080,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1080,Z1080⟩,⟨Z2171,(R Z6188 u85 85),Z2171,Z2171⟩,⟨Z3375,Z6865,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4936 u63 63) u127 127),(R Z7627 u111 111),(R u7 Z342 7)⟩,⟨Z1355,(R (R Z5502 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2477 u64 64),(R Z6410 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,(R Z6994 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5056 u63 63) u127 127),(R Z7792 u52 52),(R u76 Z596 76)⟩,⟨Z1590,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1590,Z1590⟩,⟨Z2729,Z6652,Z2729,Z2729⟩,⟨Z3784,Z7146,Z3784,Z3784⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5221 u63 63) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1770,Z5964,Z1770,Z1770⟩,⟨Z3018,Z6780,Z3018,Z3018⟩,⟨(R Z4130 u84 84),(R Z7287 u111 111),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4555 u107 107),(R (R Z7524 u18 18) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5403 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2208,(R Z6248 u85 85),Z2208,Z2208⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨Z436,Z4961,(R Z7689 u28 28),Z436⟩,⟨Z1378,(R Z5553 u107 107),Z1378,Z1378⟩,⟨(R u121 Z2550 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,(R Z7050 u111 111),Z3633,Z3633⟩⟩,⟨⟨Z646,(R (R Z5106 u84 84) u107 107),(R (R Z7830 u52 52) u111 111),Z646⟩,⟨Z1634,(R (R Z5785 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2825,Z6715,Z2825,Z2825⟩,⟨Z3837,(R Z7172 u52 52),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5285 u109 109) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨Z3105,(R Z6797 u18 18),Z3105,Z3105⟩,⟨Z4199,(R Z7355 u28 28),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4291 u90 90),Z7415,(R u1 Z12 1)⟩,⟨Z932,(R (R Z5320 u90 90) u112 112),Z932,Z932⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6068,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 Z3205 126),(R Z6825 u85 85),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4654 u112 112),(R (R Z7566 u18 18) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,Z5438,Z1199,Z1199⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6328,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩,⟨⟨(R Z518 u12 12),(R Z4997 u100 100),(R (R Z7739 u28 28) u52 52),(R Z518 u12 12)⟩,⟨(R Z1470 u30 30),(R (R Z5618 u107 107) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2634 u52 52),(R Z6528 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,Z7096,Z3712,Z3712⟩⟩,⟨⟨Z687,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z5828 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2944 57),Z6741,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3881,Z7223,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4362,(R Z7452 u28 28),(R u65 Z28 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5353 u90 90) u100 100),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z6128,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4914 u84 84) u112 112),(R Z7603 u52 52),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R Z5475 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6376 u18 18),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3548,Z6960,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z584 76),(R Z5032 u109 109),(R (R Z7764 u28 28) u52 52),(R u76 Z584 76)⟩,⟨Z1554,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1554,Z1554⟩,⟨Z2662,Z6600,Z2662,Z2662⟩,⟨Z3758,Z7124,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5201 u90 90) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u38 38),(R (R Z5865 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2960 121),Z6760,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4090 u109 109),Z7258,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4462,(R (R Z7499 u18 18) u52 52),(R u65 Z64 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2185,Z6202,Z2185,Z2185⟩,⟨Z3384,Z6870,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4944 u90 90) u109 109),(R (R Z7633 u28 28) u85 85),(R u1 Z398 1)⟩,⟨Z1361,(R Z5513 u109 109),Z1361,Z1361⟩,⟨(R u57 Z2509 57),Z6420,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7009,Z3609,Z3609⟩⟩,⟨⟨Z605,(R (R Z5074 u84 84) u90 90),(R Z7801 u52 52),Z605⟩,⟨(R Z1602 u127 127),(R Z5755 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2738,Z6672,Z2738,Z2738⟩,⟨Z3803,Z7152,Z3803,Z3803⟩⟩,⟨⟨Z778,Z5233,Z778,Z778⟩,⟨Z1788,(R Z5976 u18 18),Z1788,Z1788⟩,⟨(R u57 Z3032 57),Z6784,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4151 u84 84),(R Z7297 u28 28),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R (R (R Z7529 u18 18) u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,Z6264,Z2213,Z2213⟩,⟨Z3445,Z6892,Z3445,Z3445⟩⟩,⟨⟨Z460,Z4969,(R Z7703 u52 52),Z460⟩,⟨Z1388,(R Z5562 u109 109),Z1388,Z1388⟩,⟨(R Z2581 u52 52),(R Z6472 u85 85),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3647,Z7059,Z3647,Z3647⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5118 u84 84) u107 107),(R (R Z7849 u52 52) u111 111),(R Z651 u109 109)⟩,⟨Z1640,(R (R Z5796 u107 107) u112 112),Z1640,Z1640⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6719 u85 85),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3858,(R Z7185 u111 111),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6015,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z3118 u128 128),(R (R Z6803 u18 18) u111 111),(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨Z4238,(R Z7367 u111 111),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7427 u85 85),(R u1 Z16 1)⟩,⟨Z942,(R Z5330 u90 90),Z942,Z942⟩,⟨(R u7 Z1992 7),Z6080,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z6832,Z3317,Z3317⟩⟩,⟨⟨(R Z270 u38 38),Z4674,Z7580,(R Z270 u38 38)⟩,⟨(R Z1207 u56 56),(R (R Z5445 u100 100) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2308,Z6348,Z2308,Z2308⟩,⟨Z3512,Z6937,Z3512,Z3512⟩⟩,⟨⟨(R Z545 u107 107),(R Z5013 u109 109),(R (R Z7745 u28 28) u111 111),(R Z545 u107 107)⟩,⟨Z1496,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1496,Z1496⟩,⟨Z2642,(R Z6544 u28 28),Z2642,Z2642⟩,⟨Z3719,Z7101,Z3719,Z3719⟩⟩,⟨⟨Z696,(R (R Z5176 u84 84) u112 112),Z696,Z696⟩,⟨(R u65 Z1698 65),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2948 57),(R Z6746 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3967,(R Z7230 u85 85),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4386 u107 107),Z7464,(R u65 Z32 65)⟩,⟨Z1036,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z1036,Z1036⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z3351,Z6852,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R Z4921 u90 90),(R Z7610 u52 52),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5482 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2403,(R (R Z6392 u18 18) u111 111),Z2403,Z2403⟩,⟨Z3566,Z6965,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z588 76),(R Z5040 u112 112),(R (R Z7768 u28 28) u52 52),(R u76 Z588 76)⟩,⟨(R Z1577 u63 63),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u120 Z2693 120),(R Z6622 u52 52),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3763,(R Z7130 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),(R Z5206 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z5902,Z1746,Z1746⟩,⟨(R u121 Z2964 121),Z6764,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4099,Z7265,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4478 u100 100) u107 107),(R (R Z7508 u18 18) u85 85),(R u65 Z68 65)⟩,⟨Z1119,(R (R Z5393 u90 90) u109 109),Z1119,Z1119⟩,⟨Z2194,Z6212,Z2194,Z2194⟩,⟨Z3390,(R Z6879 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R (R Z7649 u28 28) u85 85) u111 111),(R u65 Z415 65)⟩,⟨Z1369,(R Z5522 u100 100),Z1369,Z1369⟩,⟨(R u57 Z2521 57),Z6433,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R Z7031 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z618,(R (R (R Z5080 u84 84) u90 90) u109 109),Z7814,Z618⟩,⟨Z1606,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1606,Z1606⟩,⟨(R Z2766 u118 118),(R Z6696 u52 52),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3818,Z7157,Z3818,Z3818⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5988,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z3048 121),Z6789,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4162 u84 84) u112 112),(R (R Z7310 u18 18) u28 28),(R (R Z4162 u84 84) u112 112),(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4602 u107 107),(R (R Z7544 u18 18) u52 52),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),(R Z5419 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R Z6284 u111 111),Z2245,Z2245⟩,⟨Z3451,Z6897,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4978 u63 63) u127 127),(R Z7710 u52 52),(R u76 Z467 76)⟩,⟨Z1392,Z5577,Z1392,Z1392⟩,⟨Z2589,(R Z6492 u85 85),Z2589,Z2589⟩,⟨Z3653,(R Z7070 u85 85),Z3653,Z3653⟩⟩,⟨⟨Z657,(R (R (R Z5131 u84 84) u100 100) u112 112),Z657,Z657⟩,⟨(R Z1654 u128 128),(R Z5802 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6724,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3862,Z7195,Z3862,Z3862⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5298,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R Z6024 u52 52),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3124,Z6809,Z3124,Z3124⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7392 u111 111),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4319,Z7437,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5335 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6096 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z6838,Z3321,Z3321⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4706 u63 63) u127 127),(R Z7589 u28 28),(R u102 Z293 102)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5453 u63 63) u100 100) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2320,(R Z6358 u18 18),Z2320,Z2320⟩,⟨Z3521,(R Z6944 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z576 76),Z5019,(R Z7750 u28 28),(R u76 Z576 76)⟩,⟨(R u126 Z1530 126),(R (R Z5642 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2646,(R (R Z6564 u28 28) u52 52),Z2646,Z2646⟩,⟨Z3732,(R (R Z7108 u28 28) u85 85),Z3732,Z3732⟩⟩,⟨⟨Z702,(R (R (R Z5186 u63 63) u84 84) u127 127),Z702,Z702⟩,⟨(R u65 Z1704 65),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),(R Z6750 u18 18),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4058 u90 90),(R Z7246 u52 52),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4394 u112 112),(R Z7471 u111 111),(R u1 Z36 1)⟩,⟨Z1047,(R Z5377 u90 90),Z1047,Z1047⟩,⟨Z2161,Z6172,Z2161,Z2161⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z336 7),(R Z4929 u109 109),(R Z7616 u52 52),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z5489 u112 112),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R Z2427 u63 63),(R Z6398 u18 18),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3572,Z6984,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5046 u63 63) u127 127),Z7778,(R u76 Z592 76)⟩,⟨Z1581,(R (R Z5688 u100 100) u112 112),Z1581,Z1581⟩,⟨(R (R Z2716 u84 84) u100 100),Z6638,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3778,(R (R Z7135 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z739 71),Z5212,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z5954,Z1758,Z1758⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6772,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4117 u63 63) u127 127),Z7271,(R (R Z4117 u63 63) u127 127),(R (R Z4117 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R Z4506 u100 100),(R Z7518 u18 18),Z88⟩,⟨(R (R Z1127 u85 85) u118 118),(R (R Z5398 u90 90) u112 112),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨Z2202,Z6232,Z2202,Z2202⟩,⟨Z3422,Z6884,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z424 65),Z4956,(R Z7669 u85 85),(R u65 Z424 65)⟩,⟨Z1374,Z5546,Z1374,Z1374⟩,⟨(R u121 Z2542 121),(R Z6442 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z7041 u85 85),Z3618,Z3618⟩⟩,⟨⟨Z625,(R Z5088 u84 84),(R Z7821 u52 52),Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2777 62),(R Z6710 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z7167 u111 111),Z3825,Z3825⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5278 u107 107) u112 112),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5998,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6793 u18 18),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4182 u84 84),(R Z7337 u85 85),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4627 u109 109),(R (R Z7550 u18 18) u52 52),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5424 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,Z6300,Z2253,Z2253⟩,⟨Z3458,(R Z6903 u18 18),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z479 76),(R Z4983 u109 109),(R Z7716 u52 52),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),(R (R Z5589 u100 100) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2607 u118 118),Z6504,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3663,Z7075,Z3663,Z3663⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5150 u84 84) u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z6729 u52 52),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3868,(R Z7204 u18 18),Z3868,Z3868⟩⟩,⟨⟨(R Z915 u90 90),Z5308,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1903 102),Z6036,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6814,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R Z4274 u90 90),(R (R Z7401 u18 18) u28 28),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4284 u90 90) u109 109),(R (R Z7409 u18 18) u52 52),(R u1 Z7 1)⟩,⟨Z924,(R Z5317 u90 90),Z924,Z924⟩,⟨(R u102 Z1955 102),(R Z6056 u85 85),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6819 u28 28) u85 85),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R Z7562 u18 18) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R Z5431 u100 100),Z1187,Z1187⟩,⟨(R Z2266 u12 12),Z6318,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3477,(R Z6922 u28 28),Z3477,Z3477⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4990 u63 63) u127 127),(R Z7734 u28 28),(R Z514 u12 12)⟩,⟨Z1461,(R Z5610 u112 112),Z1461,Z1461⟩,⟨Z2625,Z6520,Z2625,Z2625⟩,⟨Z3707,(R (R Z7092 u18 18) u111 111),Z3707,Z3707⟩⟩,⟨⟨Z683,(R (R (R Z5158 u84 84) u107 107) u112 112),Z683,Z683⟩,⟨(R u1 Z1675 1),(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2941 57),Z6735,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3877,(R Z7217 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4342 u112 112),(R Z7449 u28 28),(R u65 Z25 65)⟩,⟨Z976,(R Z5346 u90 90),Z976,Z976⟩,⟨(R u57 Z2093 57),(R Z6116 u18 18),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,(R Z6844 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4731 u63 63) u127 127),(R (R Z7595 u28 28) u52 52),(R u7 Z314 7)⟩,⟨(R u57 Z1245 57),Z5471,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2360 62),(R Z6368 u18 18),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3531,(R Z6952 u18 18),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z581 76),(R Z5027 u107 107),(R (R Z7756 u28 28) u111 111),(R u76 Z581 76)⟩,⟨(R u126 Z1546 126),(R (R Z5665 u100 100) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,Z6588,Z2658,Z2658⟩,⟨Z3741,Z7120,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z710 7),(R Z5198 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R (R Z5856 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4083,(R (R Z7254 u28 28) u111 111),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4419 u63 63) u127 127),(R (R Z7491 u18 18) u28 28),(R u1 Z44 1)⟩,⟨Z1092,(R (R Z5384 u90 90) u107 107),Z1092,Z1092⟩,⟨Z2177,Z6192,Z2177,Z2177⟩,⟨Z3376,(R Z6866 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z387,(R Z4937 u90 90),(R Z7628 u52 52),Z387⟩,⟨Z1358,(R (R Z5505 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6412 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3591,(R (R Z6999 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5064 u84 84) u107 107),(R (R Z7794 u52 52) u111 111),(R u76 Z597 76)⟩,⟨Z1591,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1591,Z1591⟩,⟨Z2731,Z6658,Z2731,Z2731⟩,⟨Z3786,Z7148,Z3786,Z3786⟩⟩,⟨⟨Z758,Z5222,Z758,Z758⟩,⟨Z1771,Z5968,Z1771,Z1771⟩,⟨(R u57 Z3020 57),(R Z6781 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4134 u84 84),(R Z7288 u52 52),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4559 u109 109),(R (R Z7525 u18 18) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5404 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6252,Z2209,Z2209⟩,⟨Z3430,(R Z6889 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z440,Z4962,(R Z7690 u28 28),Z440⟩,⟨Z1379,(R Z5557 u107 107),Z1379,Z1379⟩,⟨(R u121 Z2551 121),(R Z6460 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,(R Z7051 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5107 u84 84) u109 109),(R Z7837 u111 111),(R Z647 u109 109)⟩,⟨Z1635,(R (R Z5788 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2837,Z6716,Z2837,Z2837⟩,⟨Z3840,Z7179,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z845 65),(R Z5287 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6008,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3106,(R Z6799 u18 18),Z3106,Z3106⟩,⟨Z4215,(R Z7356 u28 28),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4294 u90 90),Z7416,(R u1 Z13 1)⟩,⟨Z938,(R Z5322 u90 90),Z938,Z938⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6072,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u126 Z3206 126),(R Z6829 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z247,(R Z4666 u112 112),(R (R Z7568 u28 28) u85 85),Z247⟩,⟨Z1203,Z5441,Z1203,Z1203⟩,⟨Z2297,(R Z6340 u111 111),Z2297,Z2297⟩,⟨Z3505,(R Z6932 u18 18),Z3505,Z3505⟩⟩,⟨⟨Z519,(R Z5000 u100 100),(R Z7741 u28 28),Z519⟩,⟨(R Z1472 u30 30),(R Z5620 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2635 u52 52),Z6532,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R Z7097 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z690,(R (R Z5170 u84 84) u109 109),Z690,Z690⟩,⟨(R u65 Z1692 65),(R Z5830 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),Z6742,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3899,(R Z7224 u111 111),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4366 u63 63) u127 127),(R Z7459 u52 52),(R u65 Z29 65)⟩,⟨Z1027,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1027,Z1027⟩,⟨(R u121 Z2119 121),(R Z6132 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z6848,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z324 71),(R Z4915 u84 84),Z7605,(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z5479 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2393 126),(R Z6378 u18 18),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z6961 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z585 76),(R Z5034 u109 109),(R Z7765 u28 28),(R u76 Z585 76)⟩,⟨Z1555,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1555,Z1555⟩,⟨Z2663,Z6602,Z2663,Z2663⟩,⟨Z3759,(R Z7126 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z719 7),(R Z5202 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u38 38),(R (R Z5868 u63 63) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2961 121),(R Z6761 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4091 u109 109),Z7261,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4467 u63 63) u127 127),(R (R (R Z7502 u18 18) u28 28) u85 85),(R u65 Z65 65)⟩,⟨Z1113,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1113,Z1113⟩,⟨Z2186,Z6204,Z2186,Z2186⟩,⟨Z3385,(R Z6872 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4945 u90 90) u112 112),(R (R Z7644 u28 28) u85 85),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),Z5516,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2512 57),Z6422,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z7014 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z606,(R (R Z5075 u84 84) u90 90),(R Z7806 u52 52),Z606⟩,⟨(R Z1603 u127 127),(R Z5756 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2740,(R Z6690 u111 111),Z2740,Z2740⟩,⟨Z3805,Z7154,Z3805,Z3805⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5234 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1789,Z5980,Z1789,Z1789⟩,⟨(R u57 Z3033 57),Z6785,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7298,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4586 u63 63) u127 127),(R (R Z7530 u18 18) u28 28),Z141⟩,⟨(R u7 Z1145 7),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z6268,Z2242,Z2242⟩,⟨Z3446,Z6893,Z3446,Z3446⟩⟩,⟨⟨(R Z461 u12 12),(R Z4971 u109 109),Z7705,(R Z461 u12 12)⟩,⟨Z1389,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1389,Z1389⟩,⟨(R (R Z2582 u18 18) u52 52),(R (R Z6484 u85 85) u111 111),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3649,Z7060,Z3649,Z3649⟩⟩,⟨⟨Z652,(R (R Z5119 u84 84) u109 109),(R Z7851 u52 52),Z652⟩,⟨Z1643,(R (R Z5798 u107 107) u112 112),Z1643,Z1643⟩,⟨(R Z2851 u63 63),Z6720,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3859,(R Z7188 u18 18),Z3859,Z3859⟩⟩,⟨⟨(R Z859 u85 85),(R Z5292 u112 112),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨(R Z3119 u128 128),(R (R Z6804 u18 18) u52 52),(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨Z4240,Z7370,Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7432 u52 52) u85 85),(R u1 Z17 1)⟩,⟨Z943,(R (R Z5331 u90 90) u107 107),Z943,Z943⟩,⟨(R u7 Z1993 7),Z6086,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨Z290,(R (R Z4690 u63 63) u127 127),Z7581,Z290⟩,⟨(R u120 Z1212 120),(R (R Z5447 u100 100) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,(R Z6352 u18 18),Z2310,Z2310⟩,⟨Z3515,Z6938,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z573 76),Z5015,(R (R Z7746 u28 28) u52 52),(R u76 Z573 76)⟩,⟨(R Z1497 u85 85),(R Z5633 u112 112),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2643,(R Z6548 u28 28),Z2643,Z2643⟩,⟨Z3722,(R Z7105 u52 52),Z3722,Z3722⟩⟩,⟨⟨Z699,(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),Z699,Z699⟩,⟨(R u65 Z1700 65),(R Z5838 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2949 121),Z6747,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4050 u84 84),(R Z7238 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4387 u107 107),(R Z7466 u52 52),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5373 u90 90) u107 107),Z1038,Z1038⟩,⟨Z2151,(R Z6160 u111 111),Z2151,Z2151⟩,⟨Z3352,(R Z6853 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),Z4922,Z7611,(R u71 Z330 71)⟩,⟨(R Z1282 u90 90),(R Z5486 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2405,(R (R Z6394 u18 18) u52 52),Z2405,Z2405⟩,⟨Z3568,(R Z6969 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5041 u63 63) u112 112) u127 127),Z7769,(R u76 Z589 76)⟩,⟨(R Z1578 u63 63),(R (R (R Z5680 u100 100) u109 109) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2694,(R Z6624 u52 52),Z2694,Z2694⟩,⟨Z3764,(R Z7131 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1755 102),(R Z5906 u85 85),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6765 u18 18),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4102,Z7266,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4482 u100 100) u109 109),(R (R Z7512 u18 18) u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1124 u85 85) u118 118),(R (R Z5395 u90 90) u109 109),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨Z2196,(R Z6224 u111 111),Z2196,Z2196⟩,⟨Z3412,Z6880,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z418 65),Z4952,(R (R (R Z7650 u28 28) u52 52) u85 85),(R u65 Z418 65)⟩,⟨Z1370,(R (R Z5525 u100 100) u112 112),Z1370,Z1370⟩,⟨(R u121 Z2535 121),Z6434,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7032 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z620,(R (R (R Z5081 u84 84) u90 90) u112 112),(R (R Z7815 u52 52) u111 111),Z620⟩,⟨Z1614,(R Z5768 u112 112),Z1614,Z1614⟩,⟨(R (R Z2767 u85 85) u118 118),Z6700,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩,⟨Z3821,Z7159,Z3821,Z3821⟩⟩,⟨⟨Z787,(R Z5268 u107 107),Z787,Z787⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5990 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z3059 121),(R Z6790 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4166 u84 84),(R Z7313 u18 18),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4614 u107 107),(R Z7546 u18 18),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),Z5421,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,(R Z6288 u52 52),Z2247,Z2247⟩,⟨Z3452,(R Z6898 u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z470 76),(R Z4979 u100 100),Z7711,(R u76 Z470 76)⟩,⟨Z1393,(R (R Z5580 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2590,(R Z6496 u28 28),Z2590,Z2590⟩,⟨Z3656,(R Z7072 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z663,(R (R Z5136 u84 84) u100 100),Z663,Z663⟩,⟨(R Z1655 u128 128),(R Z5805 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6725,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3863,Z7198,Z3863,Z3863⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5301,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6028,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6810,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4254 u90 90),(R Z7398 u18 18),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4322 u100 100),(R Z7442 u52 52),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨Z3322,(R Z6839 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4707 u63 63) u127 127),(R Z7590 u28 28),(R Z294 u72 72)⟩,⟨Z1235,(R Z5464 u107 107),Z1235,Z1235⟩,⟨Z2348,(R Z6360 u18 18),Z2348,Z2348⟩,⟨Z3522,(R Z6946 u18 18),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5020 u63 63) u127 127),(R (R Z7751 u28 28) u111 111),(R u76 Z577 76)⟩,⟨(R u126 Z1535 126),(R (R Z5646 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2647,(R Z6568 u28 28),Z2647,Z2647⟩,⟨Z3733,(R Z7110 u85 85),Z3733,Z3733⟩⟩,⟨⟨Z703,(R (R (R Z5189 u63 63) u84 84) u127 127),Z703,Z703⟩,⟨Z1706,(R Z5845 u112 112),Z1706,Z1706⟩,⟨(R u121 Z2953 121),Z6751,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4062,(R Z7249 u28 28),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R Z7472 u52 52),(R u1 Z37 1)⟩,⟨Z1049,(R Z5380 u90 90),Z1049,Z1049⟩,⟨Z2162,Z6176,Z2162,Z2162⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),(R Z4930 u112 112),Z7619,(R u7 Z337 7)⟩,⟨Z1341,(R Z5492 u112 112),Z1341,Z1341⟩,⟨Z2458,(R Z6400 u18 18),Z2458,Z2458⟩,⟨Z3574,Z6985,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z593 76),Z5047,(R Z7779 u111 111),(R u76 Z593 76)⟩,⟨Z1582,(R (R Z5691 u100 100) u112 112),Z1582,Z1582⟩,⟨Z2719,(R Z6644 u111 111),Z2719,Z2719⟩,⟨Z3780,(R Z7136 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z742 71),(R Z5213 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z5956,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7274,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R Z7520 u18 18) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5399 u90 90) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2204,Z6236,Z2204,Z2204⟩,⟨Z3424,Z6885,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z427 65),(R Z4957 u107 107),(R (R Z7671 u52 52) u85 85),(R u65 Z427 65)⟩,⟨Z1375,Z5547,Z1375,Z1375⟩,⟨(R u121 Z2544 121),(R Z6444 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R Z7043 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z626,(R (R Z5093 u84 84) u107 107),(R Z7827 u111 111),Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5778 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 Z2781 62),(R Z6712 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R Z7168 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z811,(R Z5280 u107 107),Z811,Z811⟩,⟨Z1820,Z6000,Z1820,Z1820⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6794 u18 18) u85 85),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7343 u28 28),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨Z194,(R Z4630 u109 109),(R Z7551 u18 18),Z194⟩,⟨(R u71 Z1174 71),Z5426,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R Z6304 u85 85),Z2254,Z2254⟩,⟨Z3469,Z6909,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z481 76),(R Z4984 u112 112),Z7719,(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R (R Z5590 u100 100) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2608 u118 118),Z6506,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3665,Z7076,Z3665,Z3665⟩⟩,⟨⟨(R Z678 u30 30),(R Z5152 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1663 1),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6731,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3873,(R (R Z7205 u18 18) u28 28),Z3873,Z3873⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5309 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1923 u103 103) u109 109),Z6040,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6815 u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4275 u90 90),(R Z7402 u18 18),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35268 ok35268)
