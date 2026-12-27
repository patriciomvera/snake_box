import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27462 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 900805694495195164) (lf 286725) (lf 286725)) (node (lf 1062946280693858444) (lf 1026940568519524404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568621101206) (lf 1117012562812010586) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3195179) (lf 101164196823048) (lf 3195179) (lf 3195179))) (node (node (lf 95118293082253) (lf 7113965608) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711688377) (lf 981890277923356730) (lf 16711688377) (lf 16711688377)) (node (lf 122610177982670) (lf 134702523580428) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391851) (lf 882806691430170636) (lf 3391851) (lf 3391851))) (node (node (lf 14563844233) (lf 819749694074175532) (lf 14563844233) (lf 14563844233)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 134701180551200) (lf 16175177957) (lf 16175177957)) (node (lf 131950455947316) (lf 855768595756744730) (lf 131950455947316) (lf 131950455947316))) (node (node (lf 88253503491431971867082756) (lf 100064014286900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972619) (lf 9150666034429723279432) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 1130514568956166192) (lf 16712130791) (lf 16712130791)) (node (lf 6715389547731715719196) (lf 7453340383171314171946) (lf 6715389547731715719196) (lf 6715389547731715719196)))) (node (node (node (lf 1597579) (lf 8855392004271011168284) (lf 1597579) (lf 1597579)) (node (lf 1369155862660481064) (lf 126450951569460) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 136903762043081) (lf 1117019159881777254) (lf 136903762043081) (lf 136903762043081)) (node (lf 3350935) (lf 828759097586614280) (lf 3350935) (lf 3350935))) (node (node (lf 1433739) (lf 954868679756480552) (lf 1433739) (lf 1433739)) (node (lf 434205) (lf 1117002666804314170) (lf 434205) (lf 434205)) (node (lf 15504007331) (lf 1103489670777962516) (lf 15504007331) (lf 15504007331)) (node (lf 3506547) (lf 101165002440724) (lf 3506547) (lf 3506547))) (node (node (lf 119857170497674) (lf 7896071249239915102252) (lf 119857170497674) (lf 119857170497674)) (node (lf 1468229558448218178) (lf 1008922877649125440) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1080995317645164718) (lf 134705073340448) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 15033524282) (lf 93463186325536) (lf 15033524282) (lf 15033524282))) (node (node (lf 1324114369164148775) (lf 954868679756480564) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 5839151123) (lf 1080976068272013388) (lf 5839151123) (lf 5839151123)) (node (lf 2056413) (lf 134705074077790) (lf 2056413) (lf 2056413)) (node (lf 954848888547082268) (lf 8781623061066245931070) (lf 954848888547082268) (lf 954848888547082268)))) (node (node (node (lf 9463472261) (lf 123155772325916) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 100062672142390) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1103473177297993736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490125) (lf 8781623031379431981064) (lf 3490125) (lf 3490125))) (node (node (lf 10403094675) (lf 1026938369496236072) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272048) (lf 123159664312378) (lf 106115624272048) (lf 106115624272048)) (node (lf 56631493189671) (lf 138001058545686) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473791) (lf 6125057705276382412822) (lf 3473791) (lf 3473791))) (node (node (lf 270363) (lf 8486457131592242069548) (lf 270363) (lf 270363)) (node (lf 14564270277) (lf 1117015865776078912) (lf 14564270277) (lf 14564270277)) (node (lf 679987) (lf 1103478676869480486) (lf 679987) (lf 679987)) (node (lf 109960491941960) (lf 6494001601647080685604) (lf 109960491941960) (lf 109960491941960))) (node (node (lf 1333091880732508168) (lf 109958276907060) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1531272257522516036) (lf 8855473099850629562452) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 138002265882694) (lf 3514795) (lf 3514795)) (lf 1008906382558543900))) (node (node (node (lf 145140366778372) (lf 123156845396008) (lf 145140366778372) (lf 145140366778372)) (node (lf 11437512780695877238806) (lf 1008922876978036790) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305037) (lf 1130522262853320712) (lf 15101305037) (lf 15101305037)) (node (lf 3342681) (lf 675616914617319436) (lf 3342681) (lf 3342681))) (node (node (lf 117108525670533) (lf 131949851967528) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530505150531) (lf 136354475212858) (lf 55530505150531) (lf 55530505150531)) (node (lf 16711999689) (lf 1130494776270176282) (lf 16711999689) (lf 16711999689)) (node (lf 15033491496) (lf 972878684648833046) (lf 15033491496) (lf 15033491496))) (node (node (lf 11208532131) (lf 1080958476085968940) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 1008926176720928840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 134702523826218) (lf 1728691) (lf 1728691)) (node (lf 136348770959466) (lf 8781623046772594769956) (lf 136348770959466) (lf 136348770959466))) (node (node (lf 26941055131661) (lf 123159530078260) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1035945569153761366) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 5682263782215928414216) (lf 3277077) (lf 3277077)) (lf 7379562406379015110684)))) (node (node (node (node (lf 548899) (lf 7896125283639350624284) (lf 548899) (lf 548899)) (node (lf 16040468655) (lf 1117012562409111604) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 1117019166458445926) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211569) (lf 999873890375434248) (lf 3211569) (lf 3211569))) (node (node (lf 112710479093893) (lf 1026920777309929512) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228341787) (lf 105560230330426) (lf 4228341787) (lf 4228341787)) (node (lf 15101313244) (lf 1103500665357533196) (lf 15101313244) (lf 15101313244)) (node (lf 3162479) (lf 7969876222341210996748) (lf 3162479) (lf 3162479))) (node (node (lf 118757323341960) (lf 900814488306401324) (lf 118757323341960) (lf 118757323341960)) (node (lf 125908377247941) (lf 8412616123096857378880) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 138000520839200) (lf 15906676909) (lf 15906676909)) (node (lf 864791193073483830) (lf 7010501423015074758682) (lf 864791193073483830) (lf 864791193073483830))) (node (node (lf 125905692565637) (lf 116553870164020) (lf 125905692565637) (lf 125905692565637)) (node (lf 7583932489) (lf 9150539935839179931724) (lf 7583932489) (lf 7583932489)) (node (lf 16577781943) (lf 1103512762401538096) (lf 16577781943) (lf 16577781943)) (node (lf 7527046286976412385308) (lf 7969849220534656024624) (lf 7527046286976412385308) (lf 7527046286976412385308)))) (node (node (node (lf 7158066364012550996100) (lf 8412679153700431380508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 131948912394292) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904298930389) (lf 1103458883646619656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227973) (lf 101164197134344) (lf 3227973) (lf 3227973))) (node (node (lf 1695919) (lf 105561572507688) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 1035940071326974010) (lf 69823350956091) (lf 69823350956091)) (node (lf 195719848542244) (lf 1103503964429336596) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424633) (lf 972858889278636052) (lf 3424633) (lf 3424633))) (node (node (lf 15944730714125) (lf 864785693569187884) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 954868682575216704) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 1103478676735262756) (lf 1974385) (lf 1974385)) (node (lf 136348770959418) (lf 118759604551712) (lf 136348770959418) (lf 136348770959418))) (node (node (lf 127005875364007) (lf 1026926274868150324) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 1103489673596534846) (lf 137455329968348) (lf 137455329968348)) (node (lf 1026906483658752028) (lf 999910174259494982) (lf 1026906483658752028) (lf 1026906483658752028)))) (node (node (node (lf 10000375941) (lf 1035913684658733084) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1008911881861595190) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 1103478674856214536) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260753) (lf 6124985642184786214924) (lf 3260753) (lf 3260753))) (node (node (lf 14161240211) (lf 1080983764853276712) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 1117010363385823290) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 134700241305622) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85770967138332) (lf 828753600967917590) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 221207) (lf 9150548925446248644652) (lf 221207) (lf 221207)) (node (lf 118760746287240) (lf 1080969471202246720) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007267) (lf 1103486373450989606) (lf 2007267) (lf 2007267)) (node (lf 123159664713814) (lf 7231889378995314442276) (lf 123159664713814) (lf 123159664713814))) (node (node (lf 1342104577746755618) (lf 954875276826345524) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1531272257522401300) (lf 116556689129556) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 134706147213382) (lf 3211529) (lf 3211529)) (lf 900805692213379100))) (node (node (node (lf 13490004101) (lf 94566456066088) (lf 13490004101) (lf 13490004101)) (node (lf 105015642841255) (lf 1026943872557416502) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832738461) (lf 1130534357481406472) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 693631313126834188) (lf 3514795) (lf 3514795))) (node (node (lf 12282159251) (lf 900814488306352172) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 1117018059967332410) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081609) (lf 138001058578458) (lf 16712081609) (lf 16712081609)) (node (lf 94567328596012) (lf 7453340372176197894166) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 11476983971) (lf 1116987274044571692) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1035951073020133448) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 134701583482922) (lf 2007253) (lf 2007253)) (node (lf 864776894657396764) (lf 792724798580326438) (lf 864776894657396764) (lf 864776894657396764))) (node (node (lf 3020201997) (lf 1080980466318344244) (lf 3020201997) (lf 3020201997)) (node (lf 52232641372183) (lf 1026943874973335642) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 666607516339306504) (lf 3277089) (lf 3277089)) (lf 1008911880116764700)))) (node (node (node (node (lf 1204357) (lf 918820093004709916) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 15033253940) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248486510664) (lf 1117024664016584816) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3391797) (lf 7231862342004387381256) (lf 3391797) (lf 3391797))) (node (node (lf 7526974222789667537028) (lf 119852807700520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532539) (lf 918844280247222330) (lf 532539) (lf 532539)) (node (lf 6913040483) (lf 134700106776596) (lf 6913040483) (lf 6913040483)) (node (lf 3375473) (lf 675621312663830548) (lf 3375473) (lf 3375473))) (node (node (lf 118759605043336) (lf 123156845510700) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412670172896167502018) (lf 7896125303430559924288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574827) (lf 138001460477984) (lf 69826572574827) (lf 69826572574827)) (node (lf 1026920779659116598) (lf 101165405093914) (lf 1026920779659116598) (lf 1026920779659116598))) (node (node (lf 125355399856260) (lf 125351036928052) (lf 125355399856260) (lf 125355399856260)) (node (lf 22549495880) (lf 8855419052257054507084) (lf 22549495880) (lf 22549495880)) (node (lf 25233924214) (lf 134703329247300) (lf 25233924214) (lf 25233924214)) (node (lf 8412490002516081475612) (lf 111063023042630) (lf 8412490002516081475612) (lf 8412490002516081475612)))) (node (node (node (lf 2483101701) (lf 8855419025868775440412) (lf 2483101701) (lf 2483101701)) (node (lf 132503030833297) (lf 131949851967540) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1103464381204840456) (lf 16711885013) (lf 16711885013)) (node (lf 3227975) (lf 7231979435594699227144) (lf 3227975) (lf 3227975))) (node (node (lf 11879456905) (lf 1117004865827602472) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372719) (lf 981901273039798330) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 1103472078725873686) (lf 15369789637) (lf 15369789637)) (node (lf 3539321) (lf 7010456384819777716246) (lf 3539321) (lf 3539321))) (node (node (lf 86322065875085) (lf 7527172396562072010796) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286983) (lf 1008926176184057920) (lf 5973286983) (lf 5973286983)) (node (lf 16175194289) (lf 1103486373316771876) (lf 16175194289) (lf 16175194289)) (node (lf 981890281211904064) (lf 107756837699616) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 1035927981531652230) (lf 1116998268757737524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 123159530258516) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 1103500668712976446) (lf 3162371) (lf 3162371)) (lf 1116978477548339228))) (node (node (node (lf 13221666949) (lf 94561490010152) (lf 13221666949) (lf 13221666949)) (node (lf 1387137825643986964) (lf 8855301946572114755638) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675162) (lf 1103486371437723656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424597) (lf 7010429357724455305228) (lf 3424597) (lf 3424597))) (node (node (lf 10182836931262867980292) (lf 136354475212840) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 13624713411) (lf 119853881704506) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 1103503964563554326) (lf 16577847527) (lf 16577847527)) (node (lf 123155772399644) (lf 828759098526138390) (lf 123155772399644) (lf 123155772399644))) (node (node (lf 778263) (lf 1026943871886327852) (lf 778263) (lf 778263)) (node (lf 1486246156249423938) (lf 1008918480139419720) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2023651) (lf 137999849930790) (lf 2023651) (lf 2023651)) (node (lf 123159933149274) (lf 101166076182564) (lf 123159933149274) (lf 123159933149274))) (node (node (lf 96218878664867) (lf 1026932871938015284) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510599237829) (lf 8855419057754612645974) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 1103503968992739416) (lf 3326217) (lf 3326217)) (lf 981870486714007580))) (node (node (node (lf 1269899) (lf 109955995041832) (lf 1269899) (lf 1269899)) (node (lf 135802505322647) (lf 1026920779055136822) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523604059) (lf 1130488178260787212) (lf 8523604059) (lf 8523604059)) (node (lf 3457381) (lf 101164465258508) (lf 3457381) (lf 3457381))) (node (node (lf 963870385950048390) (lf 981879282806980652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 1117019159478976570) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355549855944) (lf 1130511268944838682) (lf 136355549855944) (lf 136355549855944)) (node (lf 9328607284) (lf 882787995034877974) (lf 9328607284) (lf 9328607284))) (node (node (lf 15235113123) (lf 918834384642424884) (lf 15235113123) (lf 15235113123)) (node (lf 130305886871749) (lf 123158725115976) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147479) (lf 1130525563669954602) (lf 8121147479) (lf 8121147479)) (node (lf 963856087935942684) (lf 101166210400294) (lf 963856087935942684) (lf 963856087935942684))) (node (node (lf 97318390243469) (lf 123159664312372) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 1117015867520909402) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211559) (lf 6124994647185017716744) (lf 3211559) (lf 3211559)) (lf 8855301932278463594524)))) (node (node (node (node (lf 1335431) (lf 8043735265026314502172) (lf 1335431) (lf 1335431)) (node (lf 62125695672361) (lf 125351439925300) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 1080990361923174502) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 828753600028393480) (lf 3359031) (lf 3359031))) (node (node (lf 1187979) (lf 7114014760) (lf 1187979) (lf 1187979)) (node (lf 532533) (lf 123158724673594) (lf 532533) (lf 532533)) (node (lf 15504023779) (lf 1103478675661520916) (lf 15504023779) (lf 15504023779)) (node (lf 3482023) (lf 972858889278324756) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 1080958476085575724) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412670172895966150788) (lf 8855355995265201438784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648386740367253606) (lf 16844898336) (lf 1648386740367253606) (lf 1648386740367253606)) (node (lf 1116992772206690358) (lf 855774093314916384) (lf 1116992772206690358) (lf 1116992772206690358))) (node (node (lf 30239321546787) (lf 136347495383092) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107603027) (lf 1117015866581385292) (lf 6107603027) (lf 6107603027)) (node (lf 16711884985) (lf 134703731900490) (lf 16711884985) (lf 16711884985)) (node (lf 85765799706652) (lf 882809985267433534) (lf 85765799706652) (lf 85765799706652)))) (node (node (node (lf 4630618117) (lf 1035951070067343388) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880016) (lf 954863182198292534) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885001) (lf 134699301470216) (lf 16711885001) (lf 16711885001)) (node (lf 3457353) (lf 8191237149027105013768) (lf 3457353) (lf 3457353))) (node (node (lf 1812111379) (lf 1035944469373550632) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1080980466318344250) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130496975025029142) (lf 15369543845) (lf 15369543845)) (node (lf 3359103) (lf 882787994900365334) (lf 3359103) (lf 3359103))) (node (node (lf 120956816408724) (lf 1008918478260371500) (lf 120956816408724) (lf 120956816408724)) (node (lf 4899512329) (lf 1026943873228505152) (lf 4899512329) (lf 4899512329)) (node (lf 974931) (lf 1103500666968145956) (lf 974931) (lf 974931)) (node (lf 123158725189704) (lf 122052099489824) (lf 123158725189704) (lf 123158725189704))) (node (node (lf 26940786647049) (lf 963880277192015924) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 8855464092651374805076) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 1103500669115629636) (lf 3260675) (lf 3260675)) (lf 7379517370382741323804))) (node (node (node (lf 1237127) (lf 918828887084204072) (lf 1237127) (lf 1237127)) (node (lf 34638307581975) (lf 1008916279908171830) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 137997836664840) (lf 14832853205) (lf 14832853205)) (node (lf 3408215) (lf 7969660049559096819724) (lf 3408215) (lf 3408215))) (node (node (lf 117108525670547) (lf 1080990361923141672) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235375299) (lf 125359358771258) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 134700509429786) (lf 16711999717) (lf 16711999717)) (node (lf 9060122664) (lf 7969786155846221561878) (lf 9060122664) (lf 9060122664))) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1008922878185996360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056403) (lf 1103503965637296166) (lf 2056403) (lf 2056403)) (node (lf 131956428824688) (lf 882795691616272420) (lf 131956428824688) (lf 131956428824688))) (node (node (lf 94569476931722) (lf 1117004865827602484) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 1117015867252473942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 5534653800828964536328) (lf 3293453) (lf 3293453)) (lf 85769020981276))) (node (node (node (lf 42334217805837) (lf 119852807651368) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 900825483422728250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099727) (lf 1103473177566429196) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408231) (lf 7453223273088327909388) (lf 3408231) (lf 3408231))) (node (node (lf 12416376969) (lf 94565113954348) (lf 12416376969) (lf 12416376969)) (node (lf 117111747289283) (lf 8456585274) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 1103500666297057306) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 15033524276) (lf 972859988790263830) (lf 15033524276) (lf 15033524276))) (node (node (lf 29140078370853) (lf 1026920777309929524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472097464516) (lf 1035937873914544200) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523800631) (lf 1103489672657010736) (lf 8523800631) (lf 8523800631)) (node (lf 85769020833820) (lf 1071957877524906022) (lf 85769020833820) (lf 85769020833820))) (node (node (lf 792728653582860428) (lf 1080981565829988404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1108007568621101266) (lf 1035947769519194202) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3375401) (lf 675614715594063880) (lf 3375401) (lf 3375401)) (lf 7822320292945868685340))))) (node (node (node (node (node (lf 548869) (lf 9150485866255372320796) (lf 548869) (lf 548869)) (node (lf 11879702699) (lf 1035947767908483124) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 1117018066946818148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244331) (lf 882780298318970888) (lf 3244331) (lf 3244331))) (node (node (lf 112710479126669) (lf 131948911951912) (lf 112710479126669) (lf 112710479126669)) (node (lf 136352328261814) (lf 123158187737146) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212121) (lf 1130507969470382092) (lf 123710025212121) (lf 123710025212121)) (node (lf 3441003) (lf 909828289194442764) (lf 3441003) (lf 3441003))) (node (node (lf 14564139157) (lf 8412535047308448284716) (lf 14564139157) (lf 14564139157)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177933) (lf 134701314785312) (lf 16175177933) (lf 16175177933)) (node (lf 136348502523956) (lf 882790193923620890) (lf 136348502523956) (lf 136348502523956))) (node (node (lf 88255274378863047984037892) (lf 105557411708980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 1080973870188331080) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 1103500667773452336) (lf 16712130775) (lf 16712130775)) (node (lf 774704901707366428) (lf 101166881488944) (lf 774704901707366428) (lf 774704901707366428)))) (node (node (node (lf 1335443) (lf 9150539909450900865052) (lf 1335443) (lf 1335443)) (node (lf 1369155863667154988) (lf 1080990361923141684) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14564384969) (lf 1117024657037197418) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 792708305905909768) (lf 3547567) (lf 3547567))) (node (node (lf 1695883) (lf 963875879145439272) (lf 1695883) (lf 1695883)) (node (lf 368669) (lf 109959619084346) (lf 368669) (lf 368669)) (node (lf 1876069) (lf 134700107087892) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 8781505944386189901844) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1008911881190506540) (lf 1286173) (lf 1286173)) (node (lf 12027736550504451858498) (lf 8412670166292385923136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 131957436039342) (lf 138003608223776) (lf 131957436039342) (lf 131957436039342)) (node (lf 9060565050) (lf 972870983906312224) (lf 9060565050) (lf 9060565050))) (node (node (lf 1324114369164140578) (lf 963875879145439284) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6107586579) (lf 1117004865827848268) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 138003608961118) (lf 2007277) (lf 2007277)) (node (lf 963856087936040988) (lf 972885277557702724) (lf 963856087936040988) (lf 963856087936040988)))) (node (node (node (lf 10000343173) (lf 1026906484061798428) (lf 10000343173) (lf 10000343173)) (node (lf 3691405347) (lf 1116992771199549494) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 1130494775062216712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178833) (lf 5534689831825006821388) (lf 3178833) (lf 3178833))) (node (node (lf 12013707411) (lf 117654858416168) (lf 12013707411) (lf 12013707411)) (node (lf 12953567416) (lf 1026938369496236090) (lf 12953567416) (lf 12953567416)) (node (lf 61029808136231) (lf 1103486372377247766) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539327) (lf 6272631657866327261206) (lf 3539327) (lf 3539327))) (node (node (lf 270359) (lf 9150539918246993887276) (lf 270359) (lf 270359)) (node (lf 119310502109321) (lf 123158188245056) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 1130500274633703462) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1117004867103031372) (lf 828753601907441700) (lf 1117004867103031372) (lf 1117004867103031372))) (node (node (lf 1333091880732491784) (lf 1080973869248479284) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1531272257522515988) (lf 9150621005030519259220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 134704670638150) (lf 3547567) (lf 3547567)) (lf 8486322014807327686684))) (node (node (node (lf 1188989886728839172) (lf 1026915279751708712) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015777091751) (lf 9150539923744552026166) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1103503963624030216) (lf 15101304989) (lf 15101304989)) (node (lf 3391835) (lf 8781325796003048243212) (lf 3391835) (lf 3391835))) (node (node (lf 954848892909928580) (lf 819749693805723692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 15033417786) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712081637) (lf 1130496975293464602) (lf 16712081637) (lf 16712081637)) (node (lf 136348770959400) (lf 999900282413105174) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 11476967587) (lf 1116987273641803820) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 981894677043822664) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 138001058709546) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 774704900767809564) (lf 828755801064947750) (lf 774704900767809564) (lf 774704900767809564))) (node (node (lf 3020251173) (lf 1026937269984591924) (lf 3020251173) (lf 3020251173)) (node (lf 52232775721031) (lf 1035945570495938646) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326229) (lf 666607513789169672) (lf 3326229) (lf 3326229)) (lf 7527136358968959959068)))) (node (node (node (node (lf 1161964990027153412) (lf 8043699236229295472668) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11745452199) (lf 119855223881780) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 126458870612070) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244337) (lf 6125057697579801018376) (lf 3244337) (lf 3244337))) (node (node (lf 112711552835717) (lf 105557411708968) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959775259) (lf 1080969471201902650) (lf 3959775259) (lf 3959775259)) (node (lf 15101313240) (lf 1103512759985618956) (lf 15101313240) (lf 15101313240)) (node (lf 3244399) (lf 675621310113693716) (lf 3244399) (lf 3244399))) (node (node (lf 118759605059732) (lf 918828887084318764) (lf 118759605059732) (lf 118759605059732)) (node (lf 117111747289221) (lf 8855337980866691924032) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 16443179040) (lf 15906480301) (lf 15906480301)) (node (lf 900819990092513334) (lf 7969732114849716273178) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 94569074278532) (lf 117653516009524) (lf 94569074278532) (lf 94569074278532)) (node (lf 22549200968) (lf 9150548943038434689100) (lf 22549200968) (lf 22549200968)) (node (lf 16577650871) (lf 1130534360165761072) (lf 16577650871) (lf 16577650871)) (node (lf 7822194192156302082076) (lf 972881985465417790) (lf 7822194192156302082076) (lf 7822194192156302082076)))) (node (node (node (lf 1089541) (lf 9150548916650155622428) (lf 1089541) (lf 1089541)) (node (lf 132504104607919) (lf 136347495776308) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272277) (lf 1130480481410842632) (lf 15101272277) (lf 15101272277)) (node (lf 3342661) (lf 909828288926007304) (lf 3342661) (lf 3342661))) (node (node (lf 927837190414745734) (lf 1117002666804314152) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 69823350956087) (lf 112157300195386) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 1130488178931875862) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3449251) (lf 999880487445512212) (lf 3449251) (lf 3449251))) (node (node (lf 1946378261) (lf 8855301941074556616748) (lf 1946378261) (lf 1946378261)) (node (lf 4899528773) (lf 1008923977160769600) (lf 4899528773) (lf 4899528773)) (node (lf 7584210993) (lf 1130500274499485732) (lf 7584210993) (lf 7584210993)) (node (lf 9060728890) (lf 882809985133166624) (lf 9060728890) (lf 9060728890))) (node (node (lf 819750800901554310) (lf 1035933474257109044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 981901274113589332) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 134702925660222) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1035913683047710748))) (node (node (node (lf 11074117765) (lf 1080949679992946716) (lf 11074117765) (lf 11074117765)) (node (lf 100067571941522) (lf 8412580088802280210486) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245066907) (lf 1130500272620437512) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342673) (lf 6272559594774731063308) (lf 3342673) (lf 3342673))) (node (node (lf 7748434236364146507923) (lf 1117012562409111592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 123159932780602) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 1130514567211335702) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 85771235573788) (lf 747680006213517334) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 516123) (lf 1008926174841880620) (lf 516123) (lf 516123)) (node (lf 1663051) (lf 105561572851776) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251)) (node (lf 1026938371845161046) (lf 828759099465662500) (lf 1026938371845161046) (lf 1026938371845161046))) (node (node (lf 1342130966025822242) (lf 963882476215304244) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 119311307530437) (lf 1080980467258097748) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 138004682096710) (lf 3227913) (lf 3227913)) (lf 918820090991296540))) (node (node (node (lf 13490069641) (lf 100059182432296) (lf 13490069641) (lf 13490069641)) (node (lf 105015642841239) (lf 123157516992566) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265136760400524181660) (lf 1103463281961631756) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375461) (lf 7969687071156861091852) (lf 3375461) (lf 3375461))) (node (node (lf 14429642899) (lf 918828887084269612) (lf 14429642899) (lf 14429642899)) (node (lf 55531042086981) (lf 125352782102586) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549855972) (lf 1103486372645683226) (lf 136355549855972) (lf 136355549855972)) (node (lf 1116987274916986924) (lf 7969849206241004863510) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12013854883) (lf 100059450884148) (lf 12013854883) (lf 12013854883)) (node (lf 5167947789) (lf 123158724952136) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 138000118366250) (lf 2023543) (lf 2023543)) (node (lf 900805692213231644) (lf 7969786164642314584102) (lf 900805692213231644) (lf 900805692213231644))) (node (node (lf 97318390292645) (lf 1117009263874179124) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 1035951074228093018) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178789) (lf 7969660047360073564168) (lf 3178789) (lf 3178789)) (lf 8412580074508629049372)))) (node (node (node (node (lf 1335429) (lf 9150503880653881835548) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 131956428636212) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 131956428750960) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473717) (lf 738665110377365512) (lf 3473717) (lf 3473717))) (node (node (lf 7527046280383705464964) (lf 15032860712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 483381) (lf 954873077803057210) (lf 483381) (lf 483381)) (node (lf 7181475939) (lf 137998641659924) (lf 7181475939) (lf 7181475939)) (node (lf 3408241) (lf 828747003763834900) (lf 3408241) (lf 3408241))) (node (node (lf 1269787) (lf 1026915279751823404) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 1008918479602548800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574823) (lf 134703328296992) (lf 69826572574823) (lf 69826572574823)) (node (lf 1035927978913873974) (lf 972878684917268506) (lf 1035927978913873974) (lf 1035927978913873974))) (node (node (lf 1026915284114751620) (lf 126450682773556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184725470281800) (lf 9150566957436944203852) (lf 184725470281800) (lf 184725470281800)) (node (lf 206716307161176) (lf 138001864130628) (lf 206716307161176) (lf 206716307161176)) (node (lf 9150359765465805717532) (lf 122058139484230) (lf 9150359765465805717532) (lf 9150359765465805717532)))) (node (node (node (lf 4630585349) (lf 9150566931048665137180) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607889) (lf 136347898544180) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930377) (lf 1130485978969063432) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260743) (lf 855758700689211400) (lf 3260743) (lf 3260743))) (node (node (lf 96766755176584) (lf 963886874261880872) (lf 96766755176584) (lf 96766755176584)) (node (lf 12886466742) (lf 123159530078266) (lf 12886466742) (lf 12886466742)) (node (lf 15369789605) (lf 1130493676490096662) (lf 15369789605) (lf 15369789605)) (node (lf 3187075) (lf 792716001010778134) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 7822320301741961707564) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899528713) (lf 8412697187890150195264) (lf 4899528713) (lf 4899528713)) (node (lf 16175177905) (lf 1103489671851704356) (lf 16175177905) (lf 16175177905)) (node (lf 123158188318784) (lf 999906875724562464) (lf 123158188318784) (lf 123158188318784))) (node (node (lf 26940786663461) (lf 105561572507700) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569923) (lf 1080987070099226708) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 1103503967247908926) (lf 3187075) (lf 3187075)) (lf 85770363109404))) (node (node (node (lf 13221798021) (lf 819749693805658152) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1103489669972656136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473749) (lf 7231790286609372577804) (lf 3473749) (lf 3473749))) (node (node (lf 10182981046450943836164) (lf 125351439925288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161584323) (lf 1080983764853276730) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 1130525562327777302) (lf 16040911015) (lf 16040911015)) (node (lf 1116978478555529244) (lf 7010555464011580047382) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 778303) (lf 1117015864433901612) (lf 778303) (lf 778303)) (node (lf 1486246157188948034) (lf 8855355999663247949896) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2023635) (lf 1103492970520854566) (lf 2023635) (lf 2023635)) (node (lf 1117012563684425818) (lf 972878685588357156) (lf 1117012563684425818) (lf 1117012563684425818))) (node (node (lf 783720904639398026) (lf 1035940071326974004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 981902374967394390) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 1103512765085892696) (lf 3178765) (lf 3178765)) (lf 123155771768860))) (node (node (node (lf 1400971) (lf 112155286732840) (lf 1400971) (lf 1400971)) (node (lf 135801968320663) (lf 1035927978309894198) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195735) (lf 134699569905676) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506533) (lf 76970511826956) (lf 3506533) (lf 3506533))) (node (node (lf 10134659209) (lf 123156845461548) (lf 10134659209) (lf 10134659209)) (node (lf 112713432342723) (lf 126452293746746) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355549839560) (lf 134700509741082) (lf 136355549839560) (lf 136355549839560)) (node (lf 105562176487476) (lf 7969876227838769135638) (lf 105562176487476) (lf 105562176487476))) (node (node (lf 8338730055520019054755) (lf 954863182198259764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447)) (node (lf 981870486713860124) (lf 909828290939273254) (lf 981870486713860124) (lf 981870486713860124))) (node (node (lf 130304007577765) (lf 1026938369496236084) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881943) (lf 123159933075546) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227943) (lf 6493929528659879837704) (lf 3227943) (lf 3227943)) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597575) (lf 1008922875233206300) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 1080989262411497524) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 1117019159479009382) (lf 123709622509769) (lf 123709622509769)) (node (lf 3408183) (lf 747672309632122888) (lf 3408183) (lf 3408183))) (node (node (lf 1187975) (lf 131948912001064) (lf 1187975) (lf 1187975)) (node (lf 532525) (lf 1026930672914726970) (lf 532525) (lf 532525)) (node (lf 15369789635) (lf 134702523645972) (lf 15369789635) (lf 15369789635)) (node (lf 3359091) (lf 738671707447132180) (lf 3359091) (lf 3359091))) (node (node (lf 85772310036618) (lf 1116987273641410604) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412670172896167501956) (lf 9150503900445091135552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192058063) (lf 134703730999328) (lf 132507192058063) (lf 132507192058063)) (node (lf 105562176487482) (lf 90164651393056) (lf 105562176487482) (lf 105562176487482))) (node (node (lf 56628540153895) (lf 8456192052) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933395) (lf 9150611993433217990732) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521802424) (lf 138002266783818) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 864776894657495068) (lf 8781532989073698357310) (lf 864776894657495068) (lf 864776894657495068)))) (node (node (node (lf 2483200005) (lf 123155772162076) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 123157516599350) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843240136) (lf 137997836353544) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3162443) (lf 972852292208869384) (lf 3162443) (lf 3162443))) (node (node (lf 3422724115) (lf 1117009263874179112) (lf 3422724115) (lf 3422724115)) (node (lf 35738356162593) (lf 1117009263874179130) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 1103478675795738646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 82468069965846) (lf 3383707) (lf 3383707))) (node (node (lf 120956816408716) (lf 918828890439909420) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166948361) (lf 1035951072483262528) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 1103503965503078436) (lf 974899) (lf 974899)) (node (lf 1026930675263766600) (lf 130849266253856) (lf 1026930675263766600) (lf 1026930675263766600))) (node (node (lf 1333091880732508196) (lf 981894675969933364) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933972369429) (lf 9150611997831264501844) (lf 48933972369429) (lf 48933972369429)) (node (lf 3318163) (lf 1130522266879852612) (lf 3318163) (lf 3318163)) (lf 7527091322972686172188))) (node (node (node (lf 1368199) (lf 954857684640038952) (lf 1368199) (lf 1368199)) (node (lf 65425170161703) (lf 900819988146356278) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853197) (lf 1103492968507588616) (lf 14832853197) (lf 14832853197)) (node (lf 3490135) (lf 8191020978444014092300) (lf 3490135) (lf 3490135))) (node (node (lf 10537312389) (lf 131948912394280) (lf 10537312389) (lf 10537312389)) (node (lf 1017928978064244931) (lf 126458870415418) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504023753) (lf 137999044313114) (lf 15504023753) (lf 15504023753)) (node (lf 9060171816) (lf 855785094336987158) (lf 9060171816) (lf 9060171816))) (node (node (lf 2617548835) (lf 1026915281496997932) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 954873079279550536) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371)) (node (lf 136354475335800) (lf 972867685371658276) (lf 136354475335800) (lf 136354475335800))) (node (node (lf 95668988559498) (lf 112158642372660) (lf 95668988559498) (lf 95668988559498)) (node (lf 9002984002601856041108) (lf 123159664640086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 5682227753418909384712) (lf 3326221) (lf 3326221)) (lf 1080949679992553500))) (node (node (node (lf 1206988891270258692) (lf 15032811560) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12953526455) (lf 918839882200645690) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373654) (lf 1103475376589717516) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424615) (lf 828753600296828940) (lf 3424615) (lf 3424615))) (node (node (lf 14563860617) (lf 1080958476085526572) (lf 14563860617) (lf 14563860617)) (node (lf 125907840311491) (lf 1117024657037197370) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 1130522264061280282) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 126452897726516) (lf 1071939182068809750) (lf 126452897726516) (lf 126452897726516))) (node (node (lf 55528357437477) (lf 1035927976698888244) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 1080973869248757832) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798679) (lf 134701986136112) (lf 7986798679) (lf 7986798679)) (node (lf 1116978477548240924) (lf 972868784883286054) (lf 1116978477548240924) (lf 1116978477548240924))) (node (node (lf 1062946280693907620) (lf 1117010363385823284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999917878962176150) (lf 1080983764853407834) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3408169) (lf 7969669054559328321544) (lf 3408169) (lf 3408169)) (lf 8043681221830785957916))))) (node (node (node (node (node (lf 286739) (lf 900805695837372444) (lf 286739) (lf 286739)) (node (lf 11879702695) (lf 119853881704500) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 125359358984292) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 74771488571400) (lf 3309867) (lf 3309867))) (node (node (lf 112711552868493) (lf 136347495333928) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341811) (lf 1026926274868150330) (lf 4228341811) (lf 4228341811)) (node (lf 123709958095064) (lf 1103489670241091596) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457387) (lf 972878683977744396) (lf 3457387) (lf 3457387))) (node (node (lf 14564139145) (lf 819749698637578284) (lf 14564139145) (lf 14564139145)) (node (lf 117111478853765) (lf 7896107289032050409536) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177901) (lf 137999849668640) (lf 16175177901) (lf 16175177901)) (node (lf 136348770959412) (lf 84667093221402) (lf 136348770959412) (lf 136348770959412))) (node (node (lf 88255274414894044026257412) (lf 109955995090996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040845519) (lf 1008922878454431820) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 1103503966308384816) (lf 16712130743) (lf 16712130743)) (node (lf 7084324429206577840156) (lf 972878686393663536) (lf 7084324429206577840156) (lf 7084324429206577840156)))) (node (node (node (lf 1597587) (lf 954848891365916700) (lf 1597587) (lf 1597587)) (node (lf 1369155863667154984) (lf 1117019159478976564) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16711885015) (lf 136347898544234) (lf 16711885015) (lf 16711885015)) (node (lf 3178821) (lf 7969786148149640167432) (lf 3178821) (lf 3178821))) (node (node (lf 1433735) (lf 1026926274868150312) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 981896874993221690) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 1103492969312894996) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375481) (lf 882786895523250196) (lf 3375481) (lf 3375481))) (node (node (lf 18143888236565) (lf 8412580083304722071596) (lf 18143888236565) (lf 18143888236565)) (node (lf 1468229559387750471) (lf 8486457142587358347328) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1080995317645164718) (lf 138004682096672) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 9329000506) (lf 882802288551657504) (lf 9329000506) (lf 9329000506))) (node (node (lf 100617059360931) (lf 981890277923356724) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430150867) (lf 1117004866230616140) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 134706147819630) (lf 2007261) (lf 2007261)) (node (lf 981870486713958428) (lf 999906875724578884) (lf 981870486713958428) (lf 981870486713958428)))) (node (node (node (lf 11074084997) (lf 8855464061865049227292) (lf 11074084997) (lf 11074084997)) (node (lf 3691405331) (lf 7379562420672666271798) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224209946) (lf 1103475376321282056) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211601) (lf 5682263784414951669772) (lf 3211601) (lf 3211601))) (node (node (lf 10403111059) (lf 1117010363385823272) (lf 10403111059) (lf 10403111059)) (node (lf 12953567408) (lf 1035945568885194810) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012121219142) (lf 1130507970141470742) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 85771235524636) (lf 738672806958759958) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 516129) (lf 954857687458938924) (lf 516129) (lf 516129)) (node (lf 13490495625) (lf 1026926276613275712) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 134702523793446) (lf 2023669) (lf 2023669)) (node (lf 123159530496084) (lf 747687702794911780) (lf 123159530496084) (lf 123159530496084))) (node (node (lf 1400875) (lf 1117002666804314164) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 1035944470984310868) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 134705073340486) (lf 3383707) (lf 3383707)) (lf 819740901202378780))) (node (node (node (lf 1188989886728839172) (lf 1080958476085461032) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015777091735) (lf 9150548930943806783542) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3473755) (lf 6272586616372495335436) (lf 3473755) (lf 3473755))) (node (node (lf 1237015) (lf 94561892728876) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 125351439925306) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175112393) (lf 1130500273828397082) (lf 16175112393) (lf 16175112393)) (node (lf 94567328546860) (lf 7231979443291280621590) (lf 94567328546860) (lf 94567328546860))) (node (node (lf 12013838499) (lf 94566456573996) (lf 12013838499) (lf 12013838499)) (node (lf 5167996997) (lf 9150566955237920948296) (lf 5167996997) (lf 5167996997)) (node (lf 2040053) (lf 1130507971483648042) (lf 2040053) (lf 2040053)) (node (lf 85765396955164) (lf 7453250308979743342630) (lf 85765396955164) (lf 85765396955164))) (node (node (lf 24741897609229) (lf 1035944469373550644) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 117656200757334) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 828743704423596040) (lf 3277079) (lf 3277079)) (lf 7822284264148849655836)))) (node (node (node (node (lf 1106053) (lf 1008918477186629660) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 125359358771252) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 131956428636266) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309873) (lf 6272631650169745866760) (lf 3309873) (lf 3309873))) (node (node (lf 112711552966797) (lf 109955995090984) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 1116998268757737530) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101296856) (lf 1103464382010146836) (lf 15101296856) (lf 15101296856)) (node (lf 3285391) (lf 6493929535256949604372) (lf 3285391) (lf 3285391))) (node (node (lf 972878684649324680) (lf 954857684640153644) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907840311429) (lf 900825487046672448) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 16845832224) (lf 1957999) (lf 1957999)) (node (lf 963870384875814966) (lf 828753601236353050) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 125355869642914) (lf 119852807700532) (lf 125355869642914) (lf 125355869642914)) (node (lf 184725470281800) (lf 1008926176989364300) (lf 184725470281800) (lf 184725470281800)) (node (lf 2039929) (lf 134702926594110) (lf 2039929) (lf 2039929)) (node (lf 8043555121041219354652) (lf 107764488126532) (lf 8043555121041219354652) (lf 8043555121041219354652)))) (node (node (node (lf 872488965) (lf 1008926173768138780) (lf 872488965) (lf 872488965)) (node (lf 106114751766673) (lf 8456585268) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762026697) (lf 1103463281693196296) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162439) (lf 972878683709308936) (lf 3162439) (lf 3162439))) (node (node (lf 9731940489) (lf 963882476215304232) (lf 9731940489) (lf 9731940489)) (node (lf 69823216705591) (lf 1117004865827602490) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 134700240994326) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473785) (lf 8781623037976501747732) (lf 3473785) (lf 3473785))) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 8412679173491640680512) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 134702523777060) (lf 202317723713584) (lf 202317723713584)) (node (lf 900825487650652224) (lf 104458302767136) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 1035923583015338118) (lf 105560230330420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 9150566961834990714964) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 138001460543550) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 85769020932124))) (node (node (node (lf 13221601413) (lf 1116978477548781596) (lf 13221601413) (lf 13221601413)) (node (lf 3557187621) (lf 8486367065097252634678) (lf 3557187621) (lf 3557187621)) (node (lf 122610245001371) (lf 134702523547656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375445) (lf 6493920523659648335884) (lf 3375445) (lf 3375445))) (node (node (lf 1220629) (lf 125359358771240) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 1026940568519524410) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 1103500666028621846) (lf 16040911075) (lf 16040911075)) (node (lf 954848891969896476) (lf 7010528442413815775254) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 778267) (lf 981879283881033772) (lf 778267) (lf 778267)) (node (lf 58829979623499) (lf 1080969472141819968) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 1103489671985922086) (lf 2007219) (lf 2007219)) (node (lf 1035945571099918422) (lf 792723699068698660) (lf 1035945571099918422) (lf 1035945571099918422))) (node (node (lf 1342130966965354539) (lf 981896874993221684) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 121510330785989) (lf 8486484176279750525014) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260681) (lf 1103512764146368586) (lf 3260681) (lf 3260681)) (lf 954848888547131420))) (node (node (node (lf 900799099506311300) (lf 3892740136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617327796375) (lf 1117015865104990262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3391845) (lf 8781343810401557757964) (lf 3391845) (lf 3391845))) (node (node (lf 14429905047) (lf 954857684640104492) (lf 14429905047) (lf 14429905047)) (node (lf 97926090784102505085681668) (lf 126450951569466) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131956832239816) (lf 1130507970409906202) (lf 131956832239816) (lf 131956832239816)) (node (lf 100064618266676) (lf 8191210135125922136086) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 15235080355) (lf 864791188308672564) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 1080987069293920328) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523817079) (lf 1130514568553513002) (lf 8523817079) (lf 8523817079)) (node (lf 918820090991149084) (lf 855785095410728998) (lf 918820090991149084) (lf 918820090991149084))) (node (node (lf 97318390292621) (lf 116556688949300) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 123159932911706) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195173) (lf 675614713043927048) (lf 3195173) (lf 3195173)) (lf 8486367050803601473564)))) (node (node (node (node (lf 1597573) (lf 918820094346887196) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 136354475212852) (lf 16040583343) (lf 16040583343)) (node (lf 119311441764553) (lf 136354475262072) (lf 119311441764553) (lf 119311441764553)) (node (lf 3506485) (lf 7969732104954111623176) (lf 3506485) (lf 3506485))) (node (node (lf 7527046286980976582794) (lf 125351036928040) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 483373) (lf 963880277192015930) (lf 483373) (lf 483373)) (node (lf 6778806339) (lf 1103472078591655956) (lf 6778806339) (lf 6778806339)) (node (lf 3441009) (lf 7969687075554907602964) (lf 3441009) (lf 3441009))) (node (node (lf 50031738724379) (lf 1035922479140782124) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412634141899923931268) (lf 8412634137495366893632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324327) (lf 138001863180320) (lf 69826438324327) (lf 69826438324327)) (node (lf 100064618692662) (lf 7969849208440028119066) (lf 100064618692662) (lf 100064618692662))) (node (node (lf 125355869642884) (lf 7114014772) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 981896877409255500) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 16443179078) (lf 25233924184) (lf 25233924184)) (node (lf 774704906270769180) (lf 999917876880851032) (lf 774704906270769180) (lf 774704906270769180)))) (node (node (node (lf 1409392645) (lf 981870489130188828) (lf 1409392645) (lf 1409392645)) (node (lf 864788446912544912) (lf 864791188308705334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272265) (lf 1103466580228128776) (lf 15101272265) (lf 15101272265)) (node (lf 3293511) (lf 882780298453483528) (lf 3293511) (lf 3293511))) (node (node (lf 1204243) (lf 123159530078248) (lf 1204243) (lf 1204243)) (node (lf 12886466734) (lf 1035944469373550650) (lf 12886466734) (lf 12886466734)) (node (lf 15906676933) (lf 1103473178237517846) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 101165136347158) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 1008916279237083180) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964745) (lf 8855419045659984740416) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507124990128) (lf 134701180829732) (lf 132507124990128) (lf 132507124990128)) (node (lf 1026926277217255488) (lf 1071964470836232224) (lf 1026926277217255488) (lf 1026926277217255488))) (node (node (lf 22542605918217) (lf 918844280247222324) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 1117015867118256212) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 1130525565012131902) (lf 3195139) (lf 3195139)) (lf 819740897981153308))) (node (node (node (lf 7231862348606289805445) (lf 94561892663336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638307680295) (lf 7527172402059630149686) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224362949183415074970) (lf 1130511267736879112) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490133) (lf 666609715362562060) (lf 3490133) (lf 3490133))) (node (node (lf 10537312403) (lf 1117018059967332392) (lf 10537312403) (lf 10537312403)) (node (lf 15235326147) (lf 1117012562409111610) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1103512760656707606) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116978478823964700) (lf 7231916392896497319958) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 4362346525) (lf 123156846067756) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455107) (lf 9150503904843137646664) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 1130514568285077542) (lf 2023603) (lf 2023603)) (node (lf 125359359058020) (lf 999900283352629284) (lf 125359359058020) (lf 125359359058020))) (node (node (lf 783720904639398026) (lf 112157300195380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510330671253) (lf 1026943874704900182) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 1103512765488545886) (lf 3195149) (lf 3195149)) (lf 1026906483658801180))) (node (node (node (lf 1663115) (lf 116553870114856) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 100064014712886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 137998104789004) (lf 123710025195727) (lf 123710025195727)) (node (lf 3539301) (lf 972854491231813644) (lf 3539301) (lf 3539301))) (node (node (lf 12416376981) (lf 1026915279751774252) (lf 12416376981) (lf 12416376981)) (node (lf 117111478853827) (lf 131948912394298) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 137999044624410) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223064116) (lf 8191237156723686408214) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 1351717) (lf 981884780365135924) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1035937872572366920) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 1103486374122078256) (lf 8523800679) (lf 8523800679)) (node (lf 123155771621404) (lf 972878685722574886) (lf 123155771621404) (lf 123155771621404))) (node (node (lf 130304007577741) (lf 1035945568885194804) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631447) (lf 1035947768177016922) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309863) (lf 828744803935240200) (lf 3309863) (lf 3309863)) (lf 864776898818342940)))) (node (node (node (node (lf 1204363) (lf 8486457122796149047324) (lf 1204363) (lf 1204363)) (node (lf 62126769446953) (lf 1117018059967332404) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 9150666050922397696102) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522871) (lf 7969741112153366380552) (lf 3522871) (lf 3522871))) (node (node (lf 1433745) (lf 900825483422728232) (lf 1433745) (lf 1433745)) (node (lf 532509) (lf 109958276907066) (lf 532509) (lf 532509)) (node (lf 15369789603) (lf 138001058529300) (lf 15369789603) (lf 15369789603)) (node (lf 3391859) (lf 828753600833699860) (lf 3391859) (lf 3391859))) (node (node (lf 119857237680266) (lf 94566456180780) (lf 119857237680266) (lf 119857237680266)) (node (lf 56630687899719) (lf 918839885556187200) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235982) (lf 138002265882656) (lf 131957436235982) (lf 131957436235982)) (node (lf 109960223064122) (lf 101166210138144) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 1324087979945549858) (lf 900825483422728244) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6107619411) (lf 1026932873683042380) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 134704671424600) (lf 2056411) (lf 2056411)) (node (lf 900805692213329948) (lf 972881979022819390) (lf 900805692213329948) (lf 900805692213329948)))) (node (node (node (lf 4630683653) (lf 1080987066341130268) (lf 4630683653) (lf 4630683653)) (node (lf 3959857203) (lf 1026920777309962294) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1103472077786349576) (lf 1794139) (lf 1794139)) (node (lf 3195211) (lf 999873890375745544) (lf 3195211) (lf 3195211))) (node (node (lf 5570207763) (lf 116556688949288) (lf 5570207763) (lf 5570207763)) (node (lf 106115691389105) (lf 116556688949306) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1130500273559961622) (lf 1892455) (lf 1892455)) (node (lf 3408255) (lf 972859988789952534) (lf 3408255) (lf 3408255))) (node (node (lf 990878240020267148) (lf 1008922876306948140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286921) (lf 123158188081216) (lf 5973286921) (lf 5973286921)) (node (lf 811091) (lf 1103512761596231716) (lf 811091) (lf 811091)) (node (lf 1035937874518523976) (lf 1071975465952673824) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 10920688686960707141640) (lf 123158724673588) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 46734814781461) (lf 1026937271729553492) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326211) (lf 1103512763743715396) (lf 3326211) (lf 3326211)) (lf 7822239228152575868956))) (node (node (node (lf 1122313) (lf 963864884028997672) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 9150485880549023481910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853149) (lf 1130514566271811592) (lf 14832853149) (lf 14832853149)) (node (lf 3178841) (lf 8781316788803793485836) (lf 3178841) (lf 3178841))) (node (node (lf 14295474325) (lf 136347495776296) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 15033253946) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 1103472078994309146) (lf 16712081639) (lf 16712081639)) (node (lf 105562176487464) (lf 882806692101259286) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 9150539933640156676168) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 1103478677137915946) (lf 1859795) (lf 1859795)) (node (lf 1035953267681312868) (lf 999889283538534436) (lf 1035953267681312868) (lf 1035953267681312868))) (node (node (lf 1417261) (lf 963886874261880884) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 8486529212276024311894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195157) (lf 630578716770140168) (lf 3195157) (lf 3195157)) (lf 1116978477548388380))) (node (node (node (lf 1207006483456303108) (lf 125351036878888) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 136902151184567) (lf 954868679756480570) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373646) (lf 1130496974353940492) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457383) (lf 7453250294686092181516) (lf 3457383) (lf 3457383))) (node (node (lf 14564139159) (lf 1116987273641361452) (lf 14564139159) (lf 14564139159)) (node (lf 125908377182403) (lf 131949851967546) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 1130525562596212762) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9060565044) (lf 8781623039076013375510) (lf 9060565044) (lf 9060565044))) (node (node (lf 55528894308389) (lf 100062672109620) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854107422429315212) (lf 1117002666804592712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 138000521019440) (lf 7986798647) (lf 7986798647)) (node (lf 85770363011100) (lf 999890383050162214) (lf 85770363011100) (lf 85770363011100))) (node (node (lf 1062946280693907596) (lf 117656200593460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 1117012562409242714) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457321) (lf 693629111553441800) (lf 3457321) (lf 3457321)) (lf 1008916278163341340))))) (node (node (node (node (node (lf 548883) (lf 7822338307344378200092) (lf 548883) (lf 548883)) (node (lf 12819243183) (lf 1080983764853276724) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 1080990369439416422) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178801) (lf 972852292208558088) (lf 3178801) (lf 3178801))) (node (node (lf 95118293049477) (lf 8456142888) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228341803) (lf 1035933474257109050) (lf 4228341803) (lf 4228341803)) (node (lf 123709958095064) (lf 134699570216972) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506539) (lf 999900281742016524) (lf 3506539) (lf 3506539))) (node (node (lf 101165137297544) (lf 864785690750566444) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907571875973) (lf 1008916280579260480) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 138000118136864) (lf 15906676941) (lf 15906676941)) (node (lf 9060728884) (lf 972862187813208090) (lf 9060728884) (lf 9060728884))) (node (node (lf 125905692565667) (lf 112155286782004) (lf 125905692565667) (lf 125905692565667)) (node (lf 130856783569098) (lf 8855392030659290234956) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577781975) (lf 1130525564072607792) (lf 16577781975) (lf 16577781975)) (node (lf 7379472334386467536924) (lf 855780690921766960) (lf 7379472334386467536924) (lf 7379472334386467536924)))) (node (node (node (lf 1597603) (lf 1008923974744850460) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 126452293746740) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1117024657439916144) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195205) (lf 882806691161735176) (lf 3195205) (lf 3195205))) (node (node (lf 1695879) (lf 105560230330408) (lf 1695879) (lf 1695879)) (node (lf 35738356244535) (lf 123158993141818) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542276) (lf 1103500665894404116) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408249) (lf 7453367392674450538516) (lf 3408249) (lf 3408249))) (node (node (lf 18143888236557) (lf 8486367059599694495788) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468229559387742274) (lf 8855392024062220468288) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131407076245678) (lf 1103473179177041956) (lf 131407076245678) (lf 131407076245678)) (node (lf 136348502523962) (lf 96761721258016) (lf 136348502523962) (lf 136348502523962))) (node (node (lf 127005875298467) (lf 123158187737140) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698586323) (lf 1008923978502946900) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 138004682702958) (lf 1941725) (lf 1941725)) (node (lf 123155771719708) (lf 7969903274725300846660) (lf 123155771719708) (lf 123155771719708)))) (node (node (node (lf 13221568645) (lf 1026906485403975708) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 7527136373262611120182) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 1130496974085505032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244369) (lf 666609712812425228) (lf 3244369) (lf 3244369))) (node (node (lf 12013723795) (lf 117656200593448) (lf 12013723795) (lf 12013723795)) (node (lf 12953518256) (lf 117654858416186) (lf 12953518256) (lf 12953518256)) (node (lf 13208400242012121219110) (lf 1103489670912180246) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 819740903148535836) (lf 6494001593950499291158) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 778273) (lf 8412679162496524402732) (lf 778273) (lf 778273)) (node (lf 14564270217) (lf 8855473088855513284672) (lf 14564270217) (lf 14564270217)) (node (lf 2056437) (lf 138001058676774) (lf 2056437) (lf 2056437)) (node (lf 1117009265149542484) (lf 7969741127546529169444) (lf 1117009265149542484) (lf 1117009265149542484))) (node (node (lf 58827831877675) (lf 109959619084340) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531270608053633044) (lf 1080980466318524500) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 138003608223814) (lf 3178761) (lf 3178761)) (lf 864776894657544220))) (node (node (node (lf 145140367032329) (lf 1116987273641295912) (lf 145140367032329) (lf 145140367032329)) (node (lf 101717107859607) (lf 963870384271835190) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 1103512759717183496) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 828747003226963980) (lf 3318163) (lf 3318163))) (node (node (lf 1252047979033059346) (lf 864785690750517292) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 55530505183301) (lf 1080989262411497530) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711983305) (lf 134702523695130) (lf 16711983305) (lf 16711983305)) (node (lf 819749699241558060) (lf 855766397270605846) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 15235063971) (lf 1080958477025542188) (lf 15235063971) (lf 15235063971)) (node (lf 5167996941) (lf 981894678385999944) (lf 5167996941) (lf 5167996941)) (node (lf 2007269) (lf 1103489672254357546) (lf 2007269) (lf 2007269)) (node (lf 85765799608348) (lf 828759099599880230) (lf 85765799608348) (lf 85765799608348))) (node (node (lf 26941055082509) (lf 116555346772020) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1117010363788755030) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 7231790284410349322248) (lf 3178785) (lf 3178785)) (lf 8043645193033766928412)))) (node (node (node (node (lf 1138821) (lf 8486421093999130017820) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 126458870415412) (lf 16040452267) (lf 16040452267)) (node (lf 1549287205854937160) (lf 136354475212906) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3326257) (lf 828752500516749320) (lf 3326257) (lf 3326257))) (node (node (lf 6346382602072256233604) (lf 112155286781992) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11584834533905444192282) (lf 105561572507706) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1859683) (lf 1130488178797658132) (lf 1859683) (lf 1859683)) (node (lf 3309935) (lf 7010438369321756573716) (lf 3309935) (lf 3309935))) (node (node (lf 118759605059720) (lf 981879282807029804) (lf 118759605059720) (lf 118759605059720)) (node (lf 125908377182341) (lf 7822338327135587500096) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929895) (lf 134702925594656) (lf 62129856929895) (lf 62129856929895)) (node (lf 123157517230134) (lf 7969759136447480545306) (lf 123157517230134) (lf 123157517230134))) (node (node (lf 1026915284114751620) (lf 15032860724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 22549495884) (lf 981896876067078220) (lf 22549495884) (lf 22549495884)) (node (lf 206716307161176) (lf 138001461477438) (lf 206716307161176) (lf 206716307161176)) (node (lf 1008900885000323100) (lf 909834889216999492) (lf 1008900885000323100) (lf 1008900885000323100)))) (node (node (node (lf 1409359877) (lf 8486484144393913319452) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607917) (lf 1117024657037197364) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368585) (lf 1130484879457419272) (lf 14564368585) (lf 14564368585)) (node (lf 3211591) (lf 999900281473581064) (lf 3211591) (lf 3211591))) (node (node (lf 11879456909) (lf 123158993141800) (lf 11879456909) (lf 11879456909)) (node (lf 8523341883) (lf 112158642372666) (lf 8523341883) (lf 8523341883)) (node (lf 195719848296484) (lf 137998775877654) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506553) (lf 693636808134836246) (lf 3506553) (lf 3506553))) (node (node (lf 2214830093) (lf 864785694911365164) (lf 2214830093) (lf 2214830093)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 138001058660388) (lf 16175194349) (lf 16175194349)) (node (lf 963875882433953856) (lf 972881979022753824) (lf 963875882433953856) (lf 963875882433953856))) (node (node (lf 1035927981061849222) (lf 1080969471201902644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 1026943874570682452) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 1130514569895690302) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1080949679992504348))) (node (node (node (lf 11074183301) (lf 1116978477951549468) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 864791191127326774) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675210) (lf 138001058430984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391829) (lf 828743704692031500) (lf 3391829) (lf 3391829))) (node (node (lf 46732801187861) (lf 15033253928) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033746499) (lf 1035947767908483130) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 1130522263792844822) (lf 15504007335) (lf 15504007335)) (node (lf 963856091224653852) (lf 7453250300183650320406) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 516119) (lf 981879285223211052) (lf 516119) (lf 516119)) (node (lf 1486237360156401730) (lf 1116998269160849472) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2056439) (lf 134701315047462) (lf 2056439) (lf 2056439)) (node (lf 1080981567373705302) (lf 7969786163542802956324) (lf 1080981567373705302) (lf 1080981567373705302))) (node (node (lf 1342130966965346338) (lf 123158993141812) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 117112149942421) (lf 981902373625217110) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449)) (lf 963856087936090140))) (node (node (node (lf 1155211) (lf 105557411659816) (lf 1155211) (lf 1155211)) (node (lf 105015642742935) (lf 123157517156406) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1103464381473275916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424613) (lf 792710503452639244) (lf 3424613) (lf 3424613))) (node (node (lf 118209782145171) (lf 963864884029063212) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 1080990361923141690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136354878750920) (lf 1103489671180615706) (lf 136354878750920) (lf 136354878750920)) (node (lf 9060171828) (lf 8781505945485701529622) (lf 9060171828) (lf 9060171828))) (node (node (lf 12013887651) (lf 900819985864507444) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 1117015866312949832) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 1103500667370799146) (lf 8121147495) (lf 8121147495)) (node (lf 954848888546983964) (lf 882806693175001126) (lf 954848888546983964) (lf 954848888546983964))) (node (node (lf 95119232770189) (lf 981902372551442484) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511405016791359471638) (lf 1080987070501879898) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 6051207670890045292552) (lf 3162407) (lf 3162407)) (lf 864776897476165660)))) (node (node (node (node (lf 1204359) (lf 7896161312436369653788) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 15033417780) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 9150666049822886068324) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522869) (lf 6494001586253917896712) (lf 3522869) (lf 3522869))) (node (node (lf 7527046286980775231620) (lf 126450682773544) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 483357) (lf 981894675969933370) (lf 483357) (lf 483357)) (node (lf 7181492323) (lf 1103473178103300116) (lf 7181492323) (lf 7181492323)) (node (lf 3457393) (lf 101165002129428) (lf 3457393) (lf 3457393))) (node (node (lf 6107389979) (lf 94565114003500) (lf 6107389979) (lf 6107389979)) (node (lf 8412670170696942895236) (lf 918839884214009920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1648379043718709350) (lf 16442245152) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 1080963975187660854) (lf 765702099425329184) (lf 1080963975187660854) (lf 1080963975187660854))) (node (node (lf 1368103) (lf 131948912001076) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1026943874033811532) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 16845832262) (lf 16712130777) (lf 16712130777)) (node (lf 819740897712701468) (lf 1071975470918910040) (lf 819740897712701468) (lf 819740897712701468)))) (node (node (node (lf 2483134469) (lf 1026943870812586012) (lf 2483134469) (lf 2483134469)) (node (lf 1080961229026328720) (lf 900819985864540214) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 1130488177992351752) (lf 16711950553) (lf 16711950553)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663))) (node (node (lf 1543675923) (lf 1026937269984591912) (lf 1543675923) (lf 1543675923)) (node (lf 12819284142) (lf 116555346772026) (lf 12819284142) (lf 12819284142)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901)) (node (lf 3416479) (lf 855766396733489174) (lf 3416479) (lf 3416479))) (node (node (lf 86321998758028) (lf 7822338316140471222316) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973286981) (lf 981890280339488832) (lf 5973286981) (lf 5973286981)) (node (lf 974947) (lf 1103492970386636836) (lf 974947) (lf 974947)) (node (lf 1035933476472012864) (lf 118753161953312) (lf 1035933476472012864) (lf 1035933476472012864))) (node (node (lf 26940786663433) (lf 954873077803057204) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 123159530422356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 134703328313412) (lf 3227907) (lf 3227907)) (lf 7084369465202851627036))) (node (node (node (lf 1122439) (lf 864785690750451752) (lf 1122439) (lf 1122439)) (node (lf 30239992635415) (lf 8043681236124437119030) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 134699301781512) (lf 15101305051) (lf 15101305051)) (node (lf 3359063) (lf 7453151215494289850380) (lf 3359063) (lf 3359063))) (node (node (lf 14295408787) (lf 125352782102568) (lf 14295408787) (lf 14295408787)) (node (lf 14161633475) (lf 119855223881786) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 1130534358420930582) (lf 16175128805) (lf 16175128805)) (node (lf 85770967695388) (lf 792716002487304214) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 158333969637404) (lf 8855464070661142249516) (lf 158333969637404) (lf 158333969637404)) (node (lf 120410282221763) (lf 918844283602698312) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 1103500667102363686) (lf 2056419) (lf 2056419)) (node (lf 126458870685798) (lf 7969849213937586257956) (lf 126458870685798) (lf 126458870685798))) (node (node (lf 95669055742090) (lf 1080976068271767604) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406084) (lf 1080987070233444438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 5460866824533992112136) (lf 3244301) (lf 3244301)) (lf 1035913683047759900))) (node (node (node (lf 1155085) (lf 117653515960360) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 1116992771602710582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162959) (lf 1103472078054785036) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359079) (lf 1071933684510359564) (lf 3359079) (lf 3359079))) (node (node (lf 14563860629) (lf 1035922479140732972) (lf 14563860629) (lf 14563860629)) (node (lf 125907571876035) (lf 136347495776314) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 1130514567479771162) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 15033491508) (lf 8781532967083465801750) (lf 15033491508) (lf 15033491508))) (node (node (lf 55528894275619) (lf 123157516566580) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886822541) (lf 8855473093253559795784) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 1130507971886301232) (lf 8523800663) (lf 8523800663)) (node (lf 1026906483658653724) (lf 999900283486847014) (lf 1026906483658653724) (lf 1026906483658653724))) (node (node (lf 130303739076749) (lf 117654858416180) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068439) (lf 8855473103149164445786) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326247) (lf 7231799291609604079624) (lf 3326247) (lf 3326247)) (lf 7527172387765978988572)))) (node (node (node (node (lf 1335435) (lf 954848890023739420) (lf 1335435) (lf 1335435)) (node (lf 1369129474381414440) (lf 125352782102580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101272279) (lf 1080990362862747750) (lf 15101272279) (lf 15101272279)) (node (lf 3391803) (lf 8781415865796572561416) (lf 3391803) (lf 3391803))) (node (node (lf 1695889) (lf 918839882200645672) (lf 1695889) (lf 1695889)) (node (lf 434221) (lf 1080973869248479290) (lf 434221) (lf 434221)) (node (lf 15504007363) (lf 1130507970007253012) (lf 15504007363) (lf 15504007363)) (node (lf 3424627) (lf 747678906701889556) (lf 3424627) (lf 3424627))) (node (node (lf 981870491076804746) (lf 7527136367765052981292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1468220762355195970) (lf 7896161332227578953792) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131957436235950) (lf 134704670638112) (lf 131957436235950) (lf 131957436235950)) (node (lf 15033491514) (lf 91264163037216) (lf 15033491514) (lf 15033491514))) (node (node (lf 1324114368224616482) (lf 918839882200645684) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5839151171) (lf 9150621000632472748108) (lf 5839151171) (lf 5839151171)) (node (lf 2056429) (lf 138003206307928) (lf 2056429) (lf 2056429)) (node (lf 918820090991247388) (lf 1071961172301365310) (lf 918820090991247388) (lf 918820090991247388)))) (node (node (node (lf 4630814725) (lf 1117015863360159772) (lf 4630814725) (lf 4630814725)) (node (lf 3557187619) (lf 1035927976698921014) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391821) (lf 8191327221019652587528) (lf 3391821) (lf 3391821))) (node (node (lf 10134659219) (lf 123159664312360) (lf 10134659219) (lf 10134659219)) (node (lf 106115624272048) (lf 981902372551442490) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808365639) (lf 134702523662358) (lf 61029808365639) (lf 61029808365639)) (node (lf 3441023) (lf 1071939182068498454) (lf 3441023) (lf 3441023))) (node (node (lf 120956816359564) (lf 8412670155297269645356) (lf 120956816359564) (lf 120956816359564)) (node (lf 12101460469257547055112) (lf 1080987068757049408) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811059) (lf 1130496976098770982) (lf 811059) (lf 811059)) (node (lf 1080973870792310856) (lf 1071978764487606304) (lf 1080973870792310856) (lf 1080973870792310856))) (node (node (lf 1333088032240467976) (lf 1026930672914726964) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933972254741) (lf 1035944469642133588) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 134703730999366) (lf 3482023) (lf 3482023)) (lf 8043600157037493141532))) (node (node (node (lf 145138219294724) (lf 981879282806915112) (lf 145138219294724) (lf 145138219294724)) (node (lf 11437512784544503578646) (lf 9150503894947532996662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1103500665089097736) (lf 15101305045) (lf 15101305045)) (node (lf 3277145) (lf 6493929530858903093260) (lf 3277145) (lf 3277145))) (node (node (lf 14295408773) (lf 8456585256) (lf 14295408773) (lf 14295408773)) (node (lf 42336097181763) (lf 131956428636218) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175128777) (lf 1130493676758532122) (lf 16175128777) (lf 16175128777)) (node (lf 117656804573224) (lf 101165136658454) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 2886000675) (lf 1035922480751755308) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 1008923977697640520) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763)) (node (lf 1080989263955099748) (lf 8191327236412815376420) (lf 1080989263955099748) (lf 1080989263955099748))) (node (node (lf 26941055131685) (lf 981901273039798324) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 8855464093750886432854) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227925) (lf 5534689829625983565832) (lf 3227925) (lf 3227925)) (lf 85770363158556))) (node (node (node (lf 1207006484530044932) (lf 126450682724392) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 16711622839) (lf 963875879145439290) (lf 16711622839) (lf 16711622839)) (node (lf 123160269340878) (lf 1103478675124649996) (lf 123160269340878) (lf 123160269340878)) (node (lf 3539303) (lf 8781415867995595816972) (lf 3539303) (lf 3539303))) (node (node (lf 12416360585) (lf 94566456131628) (lf 12416360585) (lf 12416360585)) (node (lf 117111747322053) (lf 136347898544186) (lf 117111747322053) (lf 117111747322053)) (node (lf 13355938164155175485482) (lf 1130534358689366042) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 9329000500) (lf 101165404782618) (lf 9329000500) (lf 9329000500))) (node (node (lf 55528894341157) (lf 1080963973643681844) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 109959619362888) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986667575) (lf 1103492971191943216) (lf 7986667575) (lf 7986667575)) (node (lf 774704901304713244) (lf 8191327237512327004198) (lf 774704901304713244) (lf 774704901304713244))) (node (node (lf 1062944631225090188) (lf 123159932780596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108004270019068054) (lf 1080983765792981082) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162411) (lf 828747002958528520) (lf 3162411) (lf 3162411)) (lf 8486403079600620503068))))))
set_option maxRecDepth 524288 in
private def p27462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae457b4cb78b42151c2ac8c8f02721f640678ab707b210ac56e495d8b3e429c6748ba119ca32dc66f81790366257467081fb0422418a65bd0a7174233948168ce1036e03fc61b4ba1857a0aca35cd0190d4a1aec35c9007080311b42378ac70802107c56e428f851e187e149897c851f0a4430f828f2092363a147c28f113216842ce90bb057a0adc05080a9042a32dc0ca909b12ce429c80e811d00460044012813f031606441b0808d197a167c6848d1d0972345429a852b06ca2e8265eccb7217a32f40db8143186542f608285a10b3a050c0a38cd3091a11f284dcce5036e426c61b50bb851e33b485b8d770d8701c42ce8121023a1684011801101821b0c0c550b7842e0b12361c1f1027d187e14989ac8c3b1adc331428f852642e485d8a2b051e167450285790b42187431186c30b5e11b423789f714221074243428f848242f435d866b0b3a28142bc88990b3e097c12e80e50336288426c84e11432270485b8ff70d7a1adc30f8663051e0a5414b81c5088623e43d681ff0a7a023425382e713a942de2ce8a050a9e156485b50bd8b3a28142bc854f0ab2186435c825f0b5e039485bc46d08de27dc85b8a10a17715e42d082930b221a9435d86b9200e11b42448a10a1730a4c51650b7883a0ff2354c6ab0d51331667689671989330666090b592ce33a2858c6b70c9d226644c8293110129d615c8a7521622be2859ca8914eb29d415382ad169529d653a82a9149d42c61558a40a15f01c42ce90ae993f01c42ce802d005e320c64f90af818204c408f50ad8d761ae480350ab99c613d467b4961842e42ac8118195042e155c2a7859f0a6a14ac26a8960a157257410b8215204942a613282b6a14f030480e495d842e257465b50a589a6149a851c2930f05324e64990a318da049463850a3825a049c6474c939926336c0948c74a1430a5c48e509f850209fc159495d92ba085484ac2b704f60ad24aec217213206540cb85570a9e167c84a85110a2a135429a895ca13b34740a18ccaa13703e48475099922e0a4c47c508fa11e32ac0a08caea12f341c0a0814319c6259c65c45ff8d6617fa84ac91d21270a4c47f41a382be130c0d145f38d4617ca848c1b3036e30fa2e5c6a30b9542360db908c996f408c65b896719c234160a08d04996f408c65b81431a09423e0a1814919b54236017805ea11735542618dc08bab1ad42ea508999c2130c67a41cf8bfe045c0e75087895240fe2a1903f0cd54216025808ea1071ad430050818a222fe283fc06f0082023a83ec511109141ee579851115d941e60798138a0cf00b42dd8063033e171c00485b38b6618b419045bb8bde17d42d985bb0b8e18d48338062a0ef1a8c31850758bea199c31a4c198b3a14ac60c8bf715de071c11086070b6617bc839811719c141ce0af819ea0e3008c0ed506f833a40dc0ac8d5f206b08340ed4cbd8282050c67290351979259e038903492c325744b0851512cd41b603d821f0baa1ad4304460d8b761832835d06919fa0544655506982920534669506780060c82811c21120454196108805b04c606aa811c2b520460ada831c16903b541860be8bd4a0bf0af413182b2a0bb094c15c9058a08341042f7505b89b6064282cc21f1faa067282bc6b30bdd415613d82c6a0a7167c0fe820100e60834828c16303b5413e359862ca09b1674825c071023941261599047856e081c16350338ab6153c02c805b04ee40ca822c2bd0569410e011901d0271410635985c68bbb1ad42ee503f8d761a6a692c0731a493f4603a8fd0a07b16ec2fa503b8d7a1a0635b8680a06b167481a4d25841a075a0cad03b1a4906360c68013032940ee2ce8141028633fc66b903980e240d281bc15f033940d60628120a067029415b5031813a0ada817c05b205b0844814c16103551a5e02b90288b7f16fc34b502b88da1222814c06d020a409e04e80b1204b0b1c15a502384c60b1a810c56d200616b280fc0b1046d40762ce901b80e204827d9c56d1f6540662b685908b8b1ae42e286a50b21405e10a82b4a02b15a417f846507ad170e2e1861ca02715a420b859a82d705ac0b685629fbf11a47ef50118caa164c2e0c5c10d5d403e7fb9003a0061ae2806c0ed04ed402e041837ea01315bc2c750078ada16ba802c6a70c231adc30850038b8a1a942c950018af60c741f54fff8b0a159413e859a9ffb244c14988f49ff715b42c94ff982ca00a27fbc5790b5d3fd635d86189fe7037409c4ff1873a110a7f7c569074a106423380dd07b13fb614c88f49fd70e641e14fe98f220a8447a469f8d3e150a328c6ab0ca13f9e231813a9fcb0fac7f1c64d0caf1aec32b4fe1846608ac0554fdf810604ea7eec5570a923efa0e9c20d03a5075610581d49fb7101c7ecc39707813f5e008802506253f562f786b30c0d1796319868d0bc9059e05180a7005105960b281670ac53f4e03a8c651fa30e041b04fcf870a02aa7e6c46106f53f2e230837e9f9313cc27685810b353f1e02b80b100d93f1602b834500d93f0e31686b30c8510062a783fd158d0fee200855307f53f062ac854b1f7f11a42d44fbd841e075a27dc34d09f53eee2c884a91f731a9c336c6b70cd93ede23085a89f6b0d342234fb38b2216b43528fb18d761ae25ebcbb308122f5a7d7c7f1052e2a2a7d6c3a9075600a27d5c19b0375) (ReplayFast.packedGroup 6 0x8c4055435386a60d3c6b28367218e320a470c31f064a0b241678af52116373a318c14b029a36d2300c5110c0107360e68631204631d2318c14b039a08146aa41cd8c6243640e688e1032a31d46b68d518b3e14d42ab854f1aa235f426a81b70a5623626b6c59d08fa12042d0855b0a9e081c15a82b7091a0af41f9827698eb18c457cc14b1b5923860a581cd218a18c46d681a1842a0ad415b85230a4e0ae41298529097a35f46a881b70341236e0308003063d18c6470859d21b2073424083e102960ccc46d8af9032a408c6bb852b0722191c3518631064a045c8724af984262be246dc33311c2167486c81cd09020f840a58d63032a045c2a7855709aa31d446d4d6386662be410a820f1aca352c6bb815f036e358c18f82c9059e2bd46d74d638c5a18d435986670c8617d41c8819f0a5212f428e4d55822605048478d111a3b09bc15b48e191c2167486c81cd08fa43bc6aa81411a3935560e690d90b3a12041f0847d06661684167831f0c5a1acc321838b069a045c54e8d058836123260cc0af21e52be629185270a520a2e25e828a95eb1674554c07506c123860e690c5032a23842618d0491c3073486c859d09020f8486281950666153c2ab84d5022e236e83d828b864a3f0c1c841cd829643642ab854f0b3e0e140ca81cd1b5a0a2c6be8535204614ac6a884d5036e236646c88db0a2a2382145c0a9029643840e6c14b21b20e140ca83810b3e2aa40e6853515f2408c6d78d7709ea14ac1458af495f343641c2859f039a14d40ca8aa90702044c2ab854f09aa2bb427a811715de2be42898af495db36046aa908b036e30620e7c52b072107360a590d90702358c0e68daf20be366a0e6cd6d1ac643641c2819515520ccc04f80a9014e13d457c81cd15da144c0d68159039e18063598643072107361998a9d097a181c26f862f046e1ad40ee8601039935b61458aa89ac7052c86c8aa9070202a408b8d631b5e0ad415e8d9a9ac743641c2854f0aae13540a58195015213d457684c321b92aa60a58aa91ac618648118d649ac743641c2859f155214d40ca85570a9e135408b8aef18eb130c8728d4295df41ec5774aa982962aa430c8d631ac92aa60a590d9070a06541c080a90146155c2a784d5022e35b45548c75218e425a63ac14118e92aa62d0859f00ee0d9c1bd8aa89adb35b48458daf03ae41ec15a822f15dd2aa65558aaf0a2a2aa2879c05b040a02aa6ddc335065e36ea878c339071543be03a859d06c20b4400d835d0b3e081405580af1f9543b61c28dcaa1d70e1485250e983020a6410f50a584264292873c385218943962cf852b0a6a2bf428a8af4a18f080c86350e3813e08e2870cdad056a0af46cb50dd9a96437415a50df85a202bc1bf50dd857a351a86dc02d00fd43660a681411a453f560db82251faa40da303c2cf06660c822f7d0370bde16ec35984bd0c0e147c2948224a1af077c4b04d63a0be358a86acc8f21a742ac67f435389ea0d4a868c5cb0c8d06860d08fd504491a7635b869d0a85433e0da803100bd43362e5860aa0a3040c2464d5f840e0ada695cd2b1abe01cc82850bb82c642ea314c6a30c51432e0b181fc8c6f188431b50c98a6208e2863c06f03da075a862c209218714c429150c185261f2285fc04b03de058c0c5428d9abe0a346bb461980e6186285ec0af046942ee03981eb03b141960b09064a17301ec859c0612137172c2eb5085938e0a4c551506395ae0a4c50546b980b61ae2824c399078140b614c8291132940a614786ac998328a41498af48bfb1ab434c85fd037532de80e80c1027d323e391811d00ba32dc647827b198226526c7c295132934261498916999f080c0ed4cc1852226b265bc11d0e460174647827b19670a4c14c8a8896970a445a54c8f92ce429c08347d98b4216743ec4ac7845e062a53ac64b0c42176a302c2070569176630286670bb1257605781f104691f66246847a8e4733a408e8cdb028a423c1328cec8cc71eb4327c2930fb1187e03780af03e2421230cc1690416076a200c20503550a3e34c85fc823b047430f811d051e0ab485c411d851e29d485982a508020474655861901ea0b0a30cc11d191e2b742d085470ab2186455b842b07b118662d081390fb2033c4ca411d8e4a167408e90a712ce10041478a7521660a9444c85a10c3233044ca82c5027e193c2028cb68c9f333c0828c33036a32cc0f8829f122d18664ca840114822be42bc828f14ea42cc11d82611982186414086bb15ee1a944ae85928803290457c85790b3a2b441478a7521660a942ac80e50c9e0b0c1408af70e4634245638ab7073225742c986a70d6e198c2008442958f2be42ce8ad10b42151c2ac83d91fde10145638593073a11bc353861d08853426392859d02391c8e1478a7521660a94327872514820b144ca82590e4622642d085470ab233846478139040a1ae43ec81ab19be324c067801302fa02bc55b8ae501220c241ee464f851e29d485982a50c9e2bdc65ec2810585193e5208af90af2193c4aec4050b4232da327c0cd0b3a2b442c986a70d6e193c4ae8feb156d257606e899505421f622e0c5c10ca91ae61029028851f0a3c4ae8cc50b421ae465bc48d15b91ae66c780e515ba10dc35c828292bb4124147899505662264392872312ba32dc4b386b98b3a2b4457c85590502)) (q (ReplayFast.packedGroup 6 0xd341bd880e95df168409d841b0a9e156c1cd82770b3e4364638837b09120d9c40680f31925106e470839b84aa081c82242558836044c12a839b08352bb6011901c948b009418c48e180c6313a391c17d1f75096e0b0821300b6096a318c027063118b60b08190819703a4065460182c2063a2fac0ed07fd17be0398fbc8837106c676814519b5106e0a581411a210d8602b804500d90d76020835389be01b2193c41f09190a3621a848c839b434c39141a1887e368a090c2092191018e031812104220adc13781a1039a423c1ae83811a190736090902300c50686031812104220adc13182b5058e0684031812104220adc13786191a1a106c1ae838503290686031812104220adc137861920d643ac66b41218b3a068403a81cd024200941b0838106b907360d08075051a018c0e6859d19c233941938ce3041a0ad415b81db0572094c013835306c10c9e14681cd19ca33840db81a119ea0c9c0ca90890c0241ca193c063042a0e0c15a82b70a460ae412985291fa90686031859d064e01c40908023206a0c9c4b381a1083606522f0c68d0bc1106e0e68c8f212e13d484e41a180c60a34152859d06ba0e1424088e103410d764b3835d02860544691435d995e051c6694327851a018c0e68ce119ca06dc19380731a4a08340ed81dd056a0adc0ac905c864f06dc0e68cf700c6335c6718215056a0adc15c82531faa40dc29485f50a3e199c25e86350c0e33d2157c6051abe0af413b428d80c607342ad854f040e0ad415b82bd216a09da031c1cd00c6095666281431a21018e12a81cd0b3a0a3403a8063055e17bc1c0848115ea0d7419383e105920b441b1896707e6339467a8cff1b760c7c31686b30c860ccc295838c855f0e0c85240638b3a0a3412a81cd0bde0e042408af5064e0f8416482d112ce0fcc6788ce519ea33846dd8033036e2d9c031428d88360a340e68c8f055e186466b896719950abe14682550736153c2ab84d5039a167c67f8ce519c2130c29a8aef0a560abc60f4601866616ea146c28d08370e6c6a1428d851a0e6e4b38327829e0514657428d9a56073467b90a5059e09540e68ce50b3a156c2a78ce1036e327c240847d051a33ec1f9841b195609e41628cdb04b20ccc15d8a44851b167424083e1066a0c7c31686b30519096e26981ac84ab0734647859d17f209546768cc5032a01c4090802504b613d46d78361070205446da425b84aa18c41018d6484ab2fe42d0859d0b3e2bb412a8619040a343466b807506ba0d8486f90f284ab2bb40e6859d04aa096c03a836119ea0094090425b84aa2fe457681cd191e350c68682031b9618044b3814f197109565fc8aed039a167464f848107c2337c03a835d06c20d8c013802505920b4480e8cf119fe33848448033065e0c9c316862f0c6a1acc35a86670c4a16d42fa82ef05da333c0e68c8f0926338c0af90730346002c0da825b04aa0e6c8434cdf95da167464f848107c211f45fc854f0ab2337c4b3841f07fd337e0e68cff19c233dc66b84c3059e42ec1938cdf0c6a056c0da86670bea067a686c5a10b3a343266bc1cd21a92bb60e68cd70bde02a405181cd191e43b41c0860115d9350e0e68cf499af2fe46a180a901461674090802303b6259c0e68c8f193e0e04665c14f19ae332c27a8cb89a8707346478cff1a86186485583810bdd350e0e68cff0666323c67084c31a8642ac1c08c9e9a87073485d90c719be31c40da9066993f07342f74bf9839a16842ce82091a8633b4038904d0242005c0608cfd039a33146768c9f07060e146d78db51b5a0b3c5fc4d438412430c695c1cd070a17ba686c071209a048400b80c119fb02ac057813e97f30ccc1f4806116cf0c7c57cd04f0b8d18c60e6859d19da3594038863095db07342ce8cf51ad618c683881208bdf053c0a98cd312ce33f21a9c1b717f10a362e38066839b07341a985ef051a408c6a881948bdf07341468215056e17bc1318d968bdf0d4c0d08385029a371a146c1cd15f10a2e34e8678839b0d4c0e6859d0aae153c2cf8aed0a6a0a2c811819509aa2d9c6868d43098642045fa428b86a6167c57685350bde0ccc0e6859d1a5618641468631032a12042958b6707c20a2a695c3530b3e2bb429a81cd0aae153c26a814b032a35dc5b3c52b1a192bb62f78333039a16742868aed054a0854291852709be13745b38fb316c92bb61a985ef214a16740a58631090223861f08d628bdf0d4c0e6859d0b3e17bc30c88e1204614d4146814b0c6206546b283810a5636bc27a8bfa851b16741468d8b15a22b5c2888ad291c317bc05483850c62347483445ef86660d4c0e681130b3a155c2a7859f0bde14d426a814b029a0654686852b1aee350c6c388e109860e045fa84f515d934362ce8bff17f614545fb48e18152350c69588e1098606d42dd45ef81520ccc1a98385029a18c46ad8d87056a0adc0db82b904a62fe42f78d7097f302a405181db03ae05640ee905891c302a415b82530146350c69581b520dd0d4e1a9820502963552300c4f51b810d4e1a98207056a0af40a08d0c86a7052c6a58631039a16741a98481218a0f840ca8dad0b3a155c2a7833311c2130c26a862d17f218045fa4353839a0e141c08dad032a36bc26182cf0c0e0d4c317863d8d6a18f26b6c073040602aa641c07506b9238619988e098eb) (ReplayFast.packedGroup 6 0x42ee7dc8590a16b01641fd4e5386ce0d947294d659aca13e2855c52d0b7e1ab2852c6510d0534461998d1106494276016836700f9425e10382348bc300f42f0508b842206aa844c5b50b91421e02990818972064204bc4bb0a0e142404b507f8152027c0d6801300d941ee06280f0a0db02bc049500f855a403a835c469011a04fa2d7c5850b5e41ac148829320da411c1498297052216142c185810ad6154c4d589a30f3625b44d38463055a090421b848707b211b44d08ff7072e26b435e84970d3941b682389b2a0d741b48358299131e41ac14c829d20d21e62835ca8320f6260a2d7d06b20da16bc14c8a8320d641b42d7829920f70a8483487c68b5f41fc835906d20f616bc06685850b0615ac2a2854f131625ac4cb89830556144c14d829d0b5a23943cc86bd01ba42c44c48397131e0f1c23185a90a1614244c382eb132141fe835906d0a8a153c83f898305360a7447287990a0a16a4231898ea0ff41ac83685450a9e0a8414f82990f8e241c28285a908c62a0a83dca8f0532266a83cc99b053e247283ac98f20e30a7c488506f88be1232835d06b20db0a042c29044a0d70a4c14b82910f36269c834c43720b1419e24884a8a0bf124433684a8a0bb124484345af8b0a16042d782930522411c4d55041886e2b1623184868b5f16044c982a105321f5c543828120ba16042c18ac515e603342b580dd05862ad41528397078619347d890410b5d41762c0840513262b6c15087d720b3118c24650478502411682382c2a083160c5628af308da11bc5678adb08ae122281ac45f07ad40ce1d68450a04b14442d650238a9e16a280ac3a707ad404e140859a9fab129c3348682863716742d443118622005418d4fd3809a0dcc16883129f9f11641d383d89f8b1a9c7fd4fc3a16219b4253853d07813ef61cb90b10781373e2b385a89b9703b42c584029b8f162c13a4dc1874a0f6a6ddc30307bd36d623685aa9b5f0e941ec4dad861212ea6cdc20d0569365e31386449b171a9c2c9439b8ace0e6a6c3c0e107b9360624e849b005131d61148c749afb03741ec4d77845e0b126b8c103027135ae11785349acb1aa43414d63892613f26adc399088d355610682b69aa311a47ef80ab00de04ea145c28b098d352e02680909a87320c55482d11f9534fe02781909a5717543174d238642344657c80649a1b04b403d4d078ace064267fc463027d33ee019832f064233de57c806099eb01040484cf1818a046a676c50b06f933a621a848a99cb02c4671c0471f8933861d6845708e6113a2ecc15f0bb1337e01c836b00fd336e0228cd7868e01b2669c03100c9333e2328ccb8ad216a2662c4670b5132e62308378995f056c8679041033932ae14f80d0993f00b419c836b1927018484d807c991f1744325839098fb08dc04985031f7d31c620a83a5202931a6165831e98cb02fc0784525870a1492630c2151f9d31761b5807c98b305940c846bb804e0c5235bc5650b51149610a85248bc30efc06945b98bc216e235ac01903151ace23285a88d570b2c19046a389720c5a32dc65b0a851a8603d86a10bad176603d85d903950b5616a82d30ac51a862e5805e8d3f119c09d469b806e079c836469987320b941e0468fa0ea0c821aec05706b90d4e02b83528d1b013c0c54689813a4092342c59d1fa519ee355869e8cdf1aac33d46698d5619ba31fc6b70c7d16de35185b68bbf1a8c2ef45b18d6616c231dc6b30d11188e359863a8c2f188c30b465b8cd2196a32ac6690ca9190633486408cfb1a6434246778d3219f231cc6990c7119c634c86708b7b1aec2de46618d7619da310c6210cc1192e310864a8c57188431546678cce1a3a32fc68d0cbd17a634685e88b6b1ad42da46278d6a189a2f6c6b50bd9150e35085428b7b1a6c2a1400b8b7a002a2dcc5b9001516de2db800a8b6b16d400545b18b62002a62ac20d03b5100602d8400989f160c80941d580e607520e9c07303a50d6603a8358812f01bc04b409380de024a0d5c05b03550d6e03a835a86bf01d41af41af80b606ba0d6c05b035906c602d81b083b701cc0ed41d780e6075a0ecc07303b10f662b483d888a3167422844538b3a114a22ac59d08a9113e2ce844e81e30164078409180de0242047c06f011d025603780948977159c25d43df8ad20f7a1edc56907b50f5e2b483d687bb15a41ee406d80ae01b22cdc5650b35046e038811a823f01c408f41a186960682625c073199d311e0228fc69887018c6344c3f80c6319261dc06318c130de0318c5c9867018c62c4c2f80c63152615c0631895307e0318c4697f3018c6214b6780c630fa577c063187520c60318c328fb3018c617466380c630aa20dc063186d0e6e28385a885e7142c0fd42af8a160de20e6c47d08fe0eb422a41a184aa156c2a781a112ce0aba0d0c255040e0adc12a8207054a16842a3855b0a9e0e6c13b82b5083607348638d25027608bc0798c9301f603b42cd87d90cc60bcc0d08ce885e7167441a8831106614447d941cd8836153c2ad839b04ee0bcc0e685a1027603cc649866285e702c412a854f0ab609dc81985a105e641e483f42f3816201bc02085a10ab6155c2ac81f101e601b40b9813901d200a404882f305b507362a785a10b3a155c2cf813b15de439c26a8195039a13d469f8d0718fa35ac09384c3105e))) (q (q (ReplayFast.packedGroup 6 0x120c215874e9bc7015c02c8ddf0286378a6fec58f1bd716f43524de7866237aa6f0c55d0aa20ffa691cd230b51376e27984f1093212ea691c0a5013614cc2798509046d33ee25c8d3e8ebf1c0c15086d28ebb11946d746a380360034351475980b2015c066810686ef0ddc2d447578eae3c140948e728eaf04b40928e688e9f1bec2d4473f80b2015c20c81088e7315b42d547338a1602341bf471d859e0d3a387c0171f7e047a386c4590b511b763268de31bae049c6f0464d8c9a37740948dfc8c9b04b40928dda884b1b74326870d0652166402b801b001a10c421287490e3a1374271870e8e3b1b8439980a50136015c3ac8239043a38841998f828e1f1d5c18b831d00131c04714400180120004691470d8c9a1b7421c914c8c9b0a0436e84310dba10e439c864d09b21c3c06686dd084a1c343a286dd080a1c72386c3390e191cf624884a68e7708bc163471d8e921d5c1cb90011fc60f12326c01b001a1b743878439062e033420280570e721d143aa842505d21d241cb83c50ca619343388657094e05c41998e268e1f016402b81068e1b015c1958e288e171c2c19983391d491c2e02b8de90656379a384c6f505261c72380c33306723e3237dc01b001a12d418b46dd8df61c048aa828104fe1b7402d800d00321c2438683331ef61c2c0da81911eb51c36052809b00b6015c00680191c3a1c2c0c88e150366389411c84dd0eb91c26052809b00b6015c00680190e1a06443848e1d1c2a06cc712823909ba13a4298915f0e791c36052809b00b61c2c27384e30e7e1cb411c821d1ed51c26052809b00b6003400c81910e123d1c0dc8f6b047213a437a817d0e751c26052809b036a06dc7a7870904711c0637d805b00ae003400c8e3f1efe1b840da8f951ebe09fc38581908df71b8402d80590df63ffc879828122aa3ddc2cd8f931dc616041f3870c8df71bec2c2827f0b351bee380870f09c21bea387c7010aca029404d80570036003400c870b03224534198833d066e30cc71a8e13062e0c540d984651c4608e429985a88e17136438747018e6e1c043858739014a026c006801909ce13a40c882391e891c2e2c6874f09ce13a437b800d003206443af870a8e5f08ec8ae470b8136029411c805b00b21cbc7638f4107ce1c2a397c05b00b206e439783e71d811d7e39b83e12292104632f84108e9f1cdc8a64735859633ea380c73700b6015c00680190e0213a427186f503221cec0be8e0a8e03029404d805b00ae08e470b870109ce1cb410e87588e03015c02d809b014a08e470b800d003206447058735043a1c040be875e8e6b1bcc0be87348e5f1cbc10e874e9e8b016c02b8e1b0e973d140dc8f688e6f016c02b8331067a386a385c17d0e951c2626e84e90e151bee37d870905321cda384c19b05321c223aec6fb02fa1c440cd875c8df71bb40cd86faa2c306cc0da8e24a2bf015c72084c31c75455e053805908fe455c23e515d8922419c2be903ea2b70e941ff470f8e1e066c3ab51598c4e0bb23a6c4e703211c363a6870d03361b7a8abc3ad07fd455605390ed08fd454e85883c8a2a3119c23483128dbb1b7414c86d8a29f11742d4471f8e3e0a4c37b471b85261c6a7a5c1b7036a3d2a385c70b03361cf28a6c72d05321bd28a5c0571c5206d47a846b38a061aca8a4c5cd0c660ccc46d45bb8b76067a8a3c45d027d4516165832d063d450e0ad819ea283005400d8021004e3eb41ed4d1d8422347289fc09f013a149a89ec2d106b1112e225901aa27705ac0d5513985b2158a89bc09b01320b440288028a26b02b403651338532265a898c461091144be09d8cff225b030480d46658cfa1992895c27b058544a602c80570211449e353866d094d44961d48314a24714fc128512185d2447e24984a6a23b118c244500585ce129a29dc53b0ce212a429b853f0b224014128453b8c261ab4128853b0b2140ee27b903b0b55446e1748fc2a23304ec09c804901253f5628884931faa13da88bc50f092e13da88ac50b011a07f2889c2f7060e00a2522c01114893f3e2158fce8de33d8c7b984f51ef119a633486948dd310c42cd46e58dca1bc4374511182f612ba887c19b0515108621090ec8dcb0a5437245438a86443632a83c0a21714042d4510988d20dea74bc42307f93a4e74b8e93024e393a372c2930dc9441e037800f00e6007c0c881fea20b01bc03981fd03f2142437c51038b4e07f234fc06f00e21a7a378c29f0de144062b98590a1ff161c1ff4e7980f20d3473c50fd88be104c6d750fb855a3eca87cc07500de0dea87bc17b1f03124c2544f65869a13da767c07500e2116487b4259838e0d347c08ecf04b23d9287bc3a708a913362668562a1eb341c0ff50f3850243b2872c1ff0df3003c00f81908d631ac42c846cb8ae6097c2c986b18b861ac2362c6f90d960a5c14986c4a13701d403883ad08a93f9e01680612136436a37cc6cb0e420a4c37c472180de01c47f346cba1ca1b2c03780710276118c39050ef80de01c409b50ed8b06166a875c0a1013208da873c583084a166a872c2a10de139d60948e74a1c3082c0b481aca1bf081486c50dd809a024a0b8c5370a7a0faa0b7c16f02e2158a86cc1610359435616983a50632136c18950d389860c92864c0af03da024a863c5750b5942b685686a4a18b124c7dd50c3895e) (ReplayFast.packedGroup 6 0x6c0068315097237bc0d986e080f7015c0e98059065230c4002839f02aa20c41bb403b83a601ec3ac8005073e05c42cc83291bca1d1402c80571062006c006842b083e37b418b83130d46128c1b18def0076087c6f9403b80ae016402d8df102b606cc201805700b2016c6f881b302b600ec04d800d0ba6179c2f586431bea060c1c78dd903ba086c047812302ad100e82b819f063a1b7a1cfc3331bbd0dc62a585450805029e05380a50a5e148a16fd0030b55074e0e981710eb20ca402b801b001a01ec16f8745073e1ad403b83710b4e37941e88e2506261c3c234864d0da10dc61b882df0d6a01dc19486cb0286173a365c01b001a0c4c37d837a8b9f074c21584190b9d1ad619482df03a61ad421586fb1bca1d6416f839f06521d4235ac75903a601ec16f839f0d6a10640a183290df61d1402b8ddd02aa16a235ac1430b9f01ec0028057014e1d241f4847f1c110dc600d8371014e0d6a1b8c2df0036029c57a836f06e20ca43a882de8b9b113408f43d5831612ea1cfc0a5212a095216fc07b02860e7a10fc3291a45077e09681251cd5074e0b880cd225106762a9856104f1055600d800d06ea385a03dc333000b1c2c0b8805b000a3c7c0aa8f2700f606740fa81d303e23c6c0da809b001a024468b8057186616a423186e083a706740fa8d1700ae30cc2d4837503a5067668b80571866029404d800d18fa023a03dc0591d7602dc02d8f1f005e0ca400d800d1ce606740ef85d700f601f40ee83630d6a3c6c867815b0b9216d42ee82df01a63cc41dc831283bf067402c8ebb016e016c78f802f0652172c2ef90cf01a63c6c1dc86a303a70ce4798419d802e048c0e9415582e20014385801702aa048c0ce81d382361d5a0cec1710e1600140aa812300b63c7c84685cf0c1a06dc04d800d011e077414e821e82ab016475d80b700b63c7c846814f1e5a17242f685dd005e034c1dc805b1e3e06dc194801b001a006419c873f0d460c5c78d84a302b6060c0ee81df03a63c82002c1710e1600bc194805b00b205541ea8143028a3b7c7658ed706720cf484681b71de23be42e385c90b9a17442cc90570bba17b42f4864b02ae1b341dc80d3000a02ec0ce86cb08561d6a366c05900b63b2c00d800d0d460c4c18b8ec506c6128c0ad838f0436060a1eac7590e160cf419c83d50652050c02b8c3300b2006c0068cc91de23be42cc91511a450f560aa8171019a016402b8109080a1c2c19c86d10856107c21b86cd0d9e1b4c1cb857107aa163a0aac171025a048c385805718660ca404d805b00b2003419c833d0286332476f8ecb1cc23bc477c8091011e0dd42cc81dd1a463b5c84681b70b9e18340aa821e9c4b006c006845b1c2f0f4418947598eb205c2701c1b51e991ad600686b49beb04b403e4de982be16d26f3c58b04f1379600d800d08be37d239bc55d07b91c2e02b80591bf2050c702439f80ae380c1958e0482e31cdc0b88057073e1094714439f873e05c4081870a9bbf016402b832b1bed1cde19c833302e20e7c7c681031d490e6e356859482e30e6c1cf810302e21cdc199805700b205446ef473782e21cdc02c81511d211cde1cd8103073d17062e0859487370e7c02b839b07a637941998ea087370ca439b805711c20e6a3a8c7450b511cde02b88e106521d141cf8171003600342d383d10626118422d836f0e1e1d441998f910e6e3c423a8c05711c2169c00d800d07a20c4c3a2845b0e1e0dbc2308e2b1bfe1cde21f875087d715c42c943d58b820f021cfc17108da00646f3848b07aa0e7c39b833d06720fac7d143d588da122c198833307a9379e6f38333067a3aa26f3c0571bce37a2705c3330def0ce46db43d588da42d402c80571bf60fa43a4439f88da42d402c80571c7637e41f2874882e3382c1998171073e1bdc705833d06520ce41ea8fa2995f06d46574e0b8dee0e7c0b8832900ae382c71d833707aa38d2705c05706520cc419583d51c6d3806856901887ab123400d800d07aa37d623083128e9f14142d44745803600342b48567062d1bde37b817100ae1d140818e2e8e8b05c41cf86f70e8a0ca402b84830656040c21588e1189a1d3c7134cfba1ae307a3aac1a1186d1d1637b875502e11c9e14987268def018c1cf81710652006c00686f70906040c2158701062e1bec6e7473f86663cc237bc33302063e4a1cdc01b001a0c5c1cd8312873f0e7c39f817100b2015c19981031bea050c70044258656389a1cfc6f70e7e10943ad80570e8a103467d839f065638da1cfc4250eb61d1420682dd073e165267dc3330e7f10943ad817100ae1cfc37b8745081a33ec6f1ce3b06723e8a67dc057020600223aac057020638a239fc1710dee10943ad805700321d1420687550e7e1cda3aac32900b6040c7b886a322961b8237bc17101ba1b4415086f68e7f38ec1f5ccfb1c2e0faa39bc05b0e6e3dea1f5c33d1eb505c6194805b00ae006c0068de31d3e37a438583eb02e20c5425c8e0a82e3378c02b8de91d420cf4754859907d61d6c19c870b00b63a7c712873f06121d240b887549c4b015c6f4870b00b63a7c19486a31c17385c74d43eb9bc6015c6f4833d1d521c2c6518eab0fb20ca4705439fa2a61a9a0b8c5710b1e1a9c352866d0cae05c41f584ab073e0e84018815b2112433a70bc1b50dc1378e1998de29c17)) (q (ReplayFast.packedGroup 6 0x46968d289b0a39316242508562a38f05fc0be8866a38b11bc5ec51c385461eca8e0c4670ead46fe2ae8553237d0c2e232808906160dfa42fc17f10bd46fe0d384d497ab11bc5ea51bd82f6221a8ddcfb90b1d46e60bc88cca36f10bc1ec4d6b8d0619bc26342d98a02320c1af83831ad60b6245bc17f116d46d62828d6aa367124c39188a0a31715b43a59180a17742ec88f510da31623e23c2c2e92242443433946418f0a19028c4c17f02fa215a320c64123111e1614c82a10f091e461508790a01711a4805492d853224b28d8c053062d468e8d189a6a35f14542ba85aa9bfb08ec6fe51ad853e252a8d5c2eb1f8546a60bd8fbaa34f0bac8c3d1870ca60f02496c29f1259469614d88fca3470a6c47951a1a3420a6414f892ea34323fc14d89b2916f05e445b519f91da0a8c3d0519d82fa21a28cdc0130801466615187968f530a8c3d444cb8996066c44051978cc21a928cac497141d464e248856f1f75464611d857d0b79463e14c87a8a31b0a7c492518b853626b28bcd17913651e1614f8784a3131dfc14d879aa30f19c488f51858ade164289cc50d0a690b5e16b9138a30710245ea42d9804e005416c5181892e145427b4641853a19023c5c29f0f151e4614f879092530a7c49446418546239a1eac64106d90b6616c82d107a945fe25d84e5062545f60258090a2f7085c0fd51798a2a26aa8bbc2990f4d45d615089a69f8b3f0c7e251738f3e0a744cf517184f60b028b7c17d0ed145b61758fd8a2d710244135169873201ea8b3c2150a6945962c384d4a007379415090c09bd70a5c3ce47f38fe6400a53cca791bd5361e232830b1b0d29e614c829314f1458e1498a9c8e5b0014396515f85262a2a8aec291131d45564c78291134d2aee1498abaa2a70a4c541515185262a32547c293151d453614c8a8185262a028a5c98d0522269289ac29315a144be11d8250a24f0c0439950f585322c8a879c0ed0e15439e23486b68b5b15e415585aca1af31d429a50c7852e1e9285cc58707f101ee24b856f00f542d62c183f889ff125c2ba84fea15b195433950958cca111a846cf950d531aa435f5089881a2daa808c40d16d9403e16e84ba8fe70a8414c87f2a0071ec414e89b09fef0e0c2914fe38d4e16427c6c6a70b293b167c68ec49f470a844244f958aea144c2d54bc789261d125dfd0670a5a06cc263405580d201523f7cbbf178d1eb63f787ac977f144c5df4f8d85420a643fa4b778a2214545bb4f838a2214546034bc18a2214545e04a238a2214545114f7b880e27c27b4c3b10ac53d6e7e186a69e9b0a843f54f458506041a7a0c01503213c861c185349e3f40441e445bb8b76043a052c29315ed006600c80a503b53c6e11682009e0f3c1c149829914f93c1e4c4829113413aae148899a89ff3aac27f4bc58a1e2f122c9d0ad0b253b8e18e84c489ff125c28a84fe9bdf144416f4b7b85d23f6a327c64f1bdd1a863508b7a9d9714448104ec78f5e0a744d74ec58f660a744d9430d861a3b060c484ba8d531aa480c4eab8cf61a0a754c513218d3a96186837e8deb001437a4e9f8ada3eea6face031be93a6e0858343020d3a464d4829d0f511f9674882a105321f92748c7a1053a26823d6c7ad053a26b273ac997052e1eba735cadb0a2a2b8a734ce291c770a8414987d29c53263c713c2970f4d389670b87cd85260a843e64e178f420a5c4c44e0994461454518464f8542193a701c29905420a4c3e347ef85320a843f749818ada15cc4c04dfb93220a5c3d44df59bda37ce14e82910f3137c61418d9c9bdf265414b87ac9bdb1e6c14b89829bd7267414889849bcb1e7414b89849bbf2de42d44ddd88c644ba6ecc579201d348e2d190f487df15c41f7464d80de1932686c0351a1933d601690b8880708142014c7d806a37d2399c4690e65319614086e88d130aac7fb435d815a0d72342c0af0d11018e031868496f3005c80e805900ae2dd641881490835086e267821a95d3010489a475b8502439a3acc4c300011d5e06e83dc8ea3109c246474b8d061d2635485908e8b05f4254470f882a0f5a385c42307f51bee10281b08dc319b42fd46df804600440c846d382c206ba368c56104ed0c8e16583228b7731940884001800216ea367c38508f91b3602780e287df10241cb83ee8d970a8415188fc83bf077c73a8f068d6b15ec2b8857718411a8e3508b790a1e2dfa350c5130a222dd2334c02d0d41112e25786690a590326064844a8c9b015c0568c608c870cf41c845eb815a33d22f3c7890f220bac3c545cf894200a22ccca1d05262ba216fc56d05bd14be1668365069d07560b481d48a3f09946aa451d8e9606dc701440389a606c21e8c3d108061dfc0be8790880705e40bd87a887a31d8c3bb817f0ec90e7e231874e86ef2c842048b40843f1474054851e843715442a485570aba05ac0e9c205035905c6026808e82ab15bc24891270b2101ee6f585908077130c0cf4005800a074c01d833300b2015c1988dfa8077016402b81d3000a00ec1998dec80770014199803b03a600140b880cd0652016402b801b001a01ec6ec812d02aa0e7c18986d107a204fa0aac17103a6016402b807b1bb204b401d80cd0da2026e234813e80f7015c0e98059186200ec4188759000a0ca41cf81550b32348c6f9807b00ae016402d8df10652) (ReplayFast.packedGroup 6 0x24c8bcc0af1b95454e4918f7f803614042b38f7f08c63f442ab84bb03e2454a8a7c20f0a69046622e811886b716748a74119876a04641ad860308a90d6e22e924b08a20d6c08c81669ae340746b85153863614d27bfc3871ed30a648ae4e85a2723eca600cf2119052e967d982991d09006e26b801a84b329dc57f8c25174a09646004a438b12293c2b142d394860b4a7a5c02f00c1383e4f690491415294e5298e0f1e963d0a53ec9a1052629f27afc9e105262aca71fc09d0569372e89f853492cb26640e38a2a80372ba400d804d1b9602bc0498373046a08143aa84692215257e2c58f68929f24744b48965128a253c4af8905048245a2527c247149d372e2808dcb0a69245648a8515122d388614989109b97006c28085671b950c6e18d85a89b97013489f809308d2372c05482b517e52a3654682829b97013489f809308d2149c10a8bf384aa16a2546c0e90211294e9318e20803712e400d4a4f849200a251fc21303590c6e80b825480370234280856700363f4c168846706360d7a1f8c2911cd50e1e8a989a685a72a341568a52803714042b3917903f6006c23385a90c0a095200dc50122f207ec114804d011a498457485670626009c0d687551fa216a409a845d0b4201340468313004e06b400d808115d201bc169846d070e02aa169c2dd17e628fc12982d3087647b423d8f5f1efe32bc71f42d385ba2fcc51f82d3004e3f5c6e583f124a20b5251fca3f22a2293c5a04a3f947e49aa5f9cf8b17e5494612580ed021210145f9926924a22cf428a8b3aa4d32fcc934926b85222b82934c2df1c020aa4735517983da013404692611513140429a4a4f85be380452682ad15112936527851514992a265448515150d29068bc89ac947f406470086a505520aac7d88a41235e28fa1f8c3f107ee0422735ce6b15b9499e57b851515e149965718293142d498e0dc81b31c31498628092610a6207ea930c5010ace083c0ed80271b3609546628312a4bf119c7d6802901b20f62445c88b05220a64436488b911621ba92ecaa10526271292dc46d0d513e2e60a8f8b176d49668a8829914c1495e55d89eaa4ab040409b500d8b164032929caff052628ca5f9cbf30b2a30525f9c6a721622fcc8248bb69d0b0aa44c746699c5a19a4742515196822c842068b069f1710345b84f299f163e1415d8f289c433d9c7a58e20936326c414c8291133126c68a889b0a21302348844a4385560aa45214a8f88c604e24d9ca8f136549463548b40a49f118c35b45778ada15da926c467027d33b62348ceca49711742275249847a08ec51d46db85261b6a923c29315c14916468819b1811490e2b78be2a3df164480c91ee91170a4c4454739937a273c1c48a128d531aa439c4b1f85322c7a920c2ab20413f4623185a89a87003400d805706320d22101c203046d0d567e68d4306aa3f4291fcb0308162c7a6fbcdf706663bc291ec99d2477124c80244fd838a13f291cc1e70cd113f61a584fca46f124c27b4bd187320e5c5e850b7854a42da8f2c573217524ae8f2892aa15714448558ffaa45b0bac9164ee38a1e3b8a91ac46d091548ce82882c694cb0a7c4ed45778aee15e45325231813e1202917c437202548b61748b54a4570b9c888466588ce0f622e7cfe1058d111627b86650889127e2c38563093e173a1bbc37716552f6e2048bda90af0a6414f8856a353124c8d445938ada164a1cdc39b095148a616e874890d3221c14f8868a44f0a7c4f6467b847615e433d51f78a060dfa8d6ca7507150e6e338839a9bfb15cc6fe4fb98b1e3ee47c051a3a35a27fa7c1c42d13790226044809a9247248c8d14c139f0647dc609519d82fe467242fc17d10bd489620b8daea447256c14f8a1ea37b467414f91bca33b467447f522188d247328f2c29923c924ae49589aea43f0a6450f521d81ba10c41ec521b892613e290cc29f12ad24ae14f892a83871b840e15217892e15f428792158336131a909c0f502710b5e1c182d71551356e6ad92118cca13da907c027076d46367fa825e9fdb3fb48c689a8a21b0ba44da4929925244327f6c29b1fd9483648f829f133d482e85684aea413027c23f52078696445a3a5c56f0e96445a902c3af05b5480e1c08c82a4030ebc2b151ff8a2247628fec34b05ba0de28fdc5110b5947e61c48b6aa3ef143c60551f58a2215e42d545c58ada17148ee460387020d6a2dcc2e51fb5090e12282430b7203420e4c15d0b6e180c0e44de781da379a7dac3991f6947ce00980270625469607691ec9acb35942c8492d925a4692752c4690a0e022475245c1843247621e2c5c1078947c611d857304b947be2b78a26976b2fc41cc8bb494c328544de840d13c11cb6530840d14b11bd639686f4a3db47c48f791eca3e32e9c5da840b16b147be204840d16bd1cb614c872ca3db2dbc2038bd894e715b42b9856f14e547ae24b850f09f147a6477829b1345479e437829b10a1479647d829b135d478e0578236a3c304fc0568108a3bf02a404f8236a217159c88551dd8a221ce23a4c46701ba10bc1ef46958e921a528edc46f0e714766855901892470a7c14c8922888f044c22351d78a0e3efa8eac2d106bd253614f894ca16b0e9485a51d3819a14ea8e8c049011d24a614c8928a39f03741ef51cd8a061ada8e5c17f02fa218285ac4172169)))) (q (q (q (ReplayFast.packedGroup 6 0xbb2393c27b04ed1c0e39387028e371cac38346f39e321c6c3794f1985320a4437743a1816e0e841f64f1782b61a3a6bec4671af91b2615086c89e2b119c06e91b68daf0a8436b472b85261caa787c50d05bd1a5634a852c9e1719b434090671e13486c0ba81c503f53b0e7fd8fbd0d4d3ab610b82c0977f124435e86bf0d8219b433785bf177d1cde2848737097539fe25184ea99db02346764e6b88ce4872186c50b061937ce14c8df29c7f116480a4dad8b0a09fc6d64e2d877e0bc2347c4c30d1e00ea710c3390066018270fc0451ff138361168227015537a633684ae9b5b10dc2cd4bf180a20c4a5dac42b090d2ec68448bb092bf08040ff822703b51d5e0408f1a86fb01bc03a837c88ab01c403a84548e5b293c4af46f581d209da1d5c0ad01250c6e2af855104e908f61cc83c6826b1cb4536401b8036140411e8467176a135c09a4189874e0eac80d4135826a1bd418d801b17e236b40c3823d0d3e0624233875697e30c6c11e801b08ce0bf42808567097207fc10085a921c233942ce835f0ea908f626b823c87e347145f8423d87e2006c11e43f187e2118c09a926b16812d3e9288b4e87e3006c1f8846904790fc600d83f1047b140411e4cb7893a1822334cce51c5a3d4c33481b51ee90fc609a845d08c632dc1c3846307e136b628081ff040212ec114849d03b533ee2c59200819703540654cb79f1637a47c646b58d6a490a62ec9e1209227fa56bc29111c924b691f8409081a2c12331c06d0211078661581e10cc50c6e49681350a02159c18d8ad70a69307e2398486955f0a4c5574bb586120dfa56bc68d17e51826280860894ff01d456b4a739856095467d8b6692c30a4c53f49398132028411a44ff815213fa496c46708c624b409a9258925b118c09a846908ce11748d089391259253e1528fb28d1b38fc84b44ff813e08d209ac01b0a0204d4231823c826b006c09a850108ce08f20f0cd2512c2078460f424d8072317211ec567174904d600d85010ace08f409a85a9049a08bc82982c4849b04ec09f8aed0d1904d611e801b026a140411781fd030e093209ac4ff08d2117426b894f05860a9409a494f88d2117413d8a73129e3052539c46908ba29ca11ec01b0a02159c11e8ba58b522dbe65b813a95af0b440144a73974a24e649c907492972a642068ab292733fec35390b1052a24f449c89350d32252a3ecc35f09360b4425d423d88d21174280801b050a135c11e82c3054a04d427fc91514c104d63ec84ff181e2b844a98135142913fe5399020847b006c27f8a610a020a1448a4135976a2e646048bf1038e08f409a4915853e388227fc01b09fe1404142845d08d21f6660a85950d4e42c456b8685852a424a27fc27b09fe14c40f182c48c13004c013917e89ff140400d828509ae13fc5d28a731c1a051479e44ff8a02006c142845d09ae048c0828ba51c1a29cc80c82a5122a1a9c8d182c5216208ac7af81d7209239fc64f8e1e859b28241498ad4850b08bc10041e3842a0ada09ac34d09fd006e09a81e30036159c28084670b5209542ab84bb009a36b4142873b0d0a024a142c01b0ace140423385a915d209545b382bd185633ec12c87d915da42a484741e38ace140409a84670b523fcc2ac8467026212e41ee41358036140416684d70c1211742318469026a04cc0f1804d0626009c12c850122f243720f1c50109ae2ba425d855f0936127412c81e305860b1c115821b022210ec80682b684b308bc0fd824d98aa0b120f1c35f15d207640f182bd0a6a085470741e3891e0b14298821b04f6078c084840516de096412682851c1b3ecc539ce6b05260a544794259929e09644b4494f94e6163c35390b115ae0a544a7424d849a0a164a988d102f22852126ca7320321a9c7af91a307321a741268285131d2dbe5b789151c192dbe78b81431d852456143907483c709ec07280fd16de078c7c58a61122a3ab414f89529d5b3e2c53990190e5a1a9411d918c922b3d5c53682ad15c1078e48a81e31e2a050479741e383c60a1c57149159e1e050479141e3922a078c14388e4922b078c1278287122a3ab25b7cf0b1f1629845b78e0d9e12050478c4b6fa0a23d5c7a48e0d06762dba828cf5712a6303c0e38ae09eaf1cb415690709e173c2c0a58f568c13140457485670b52155c4708b670976095415e8c2b15de18240a0841a99f7349467d460984aa40745768fd7011a076467d42cd80362ba428085670c12118c7e884b911c24144166504389ea072a304c4b915d214042b38609026a04c42d488e10a9e1564081921318763aae1ff91ec8c13135c00d8ae9059a11a4304822f058a1f6439d8e0f84f60ada6f4d0b115ae0a4c70789ed138e0b944ed4ad7957a2b5c5518699155d2e969238a148fb308548da46098a022e92166d0bf00960ae428085290ace16a42ce8c2f11c2307c3ec803d2086062c0ee808d045e0b646158255186e41941668bf90272407411180b51bd218225d2c04b249526ce4d982991d550fc61f88ba48eaf3eb43ab515388ce3fca7bfc467239d35c67168f85036e3dd200dd15308c6006c202848c8037454c00d85010ace35c425d85571fa135c68a98f7f15d214042b3804b0316008c2318fd111c235c461d4dc781da40346e39269842206b2931c2150a4d49862b3835aa4a32bfc1538a76a497) (ReplayFast.packedGroup 6 0x118c14651078a0a441a73ec2a523e139c6050809900de01cc11c81fc9ccb0e5c20483c28e4b071c03a806f00e601c403c8e7d1cca0d3408a872483bf077c738521188be109c6dd51cb869a48442205105a20a062a7dfc50b1f7d170628885c0a377141435b401983fe080400c8d6ca37346ec88f4fd586fe0dec16e834b1fa9418606e906a95a316745684dcf8a12373a760c509061e3b027f1c1ff1d5702bc0484c198b4a0c9a58fc2eb223d22de45b89ea95770ccc69a4a698ace159427946e58b4601cc03781fd0dc925061998dc2916f0bac4ec48299992205e39a8cc68d8b007c039800f00de348c37240e7816e039a1ddc84702fa1df2005c4050b4a12341dd8405019a002c08486c501da27c2362c81707760efc36289770ae6159c50690bb14211b162b283bb142911e643d8a0d02f623ca1ddc817077e1014066800b021204442d28565019e250414186c505720eec09f921d20f6425423c882920d602040438059080a159c2a2854b07f229a46998c531b6e07c40c882c51af2058419a8c611a9a22dc6de4a698ace15a42d18319004e064449f82bd0a3e07ea414c567031a30f46808d3502ae17a48a44479880a042490e907b018a169409f86c50aca044414180590ace15242a2854b10520b141fc84791fc233f460c820912a34594275447988f2406a414c1750aca0a0c2d182bd105235540fd48298ace1ac68e591b912a10eee4a083bb080a002c40b88290d624254067927102fa49ba358c0cf080a29a435890950ee929a62b29095107d1ac620280cd021208ec2b2811105061b14067805901ca159c2a485450a9615cc358825f04c20a940cb819b058a425449f8839031a45949368e0c905325041dd8817019e0efc3b89273105215cc0be90c292830334202800b022209ec08480ed128125ce83088be92831694202848d24e90eee1dd8816927f34040a28d30877710142d2848d077522de0db875887770eec1df85670aca29a45368fe314dd205e20280cd001604240888817116e24fc2b48293147124fe2b480ed163d22de2b489dd01da25ca40bc4050a8a15942b4854b102e27744f583f90ae611b42c886a51f6227b480382ad1311205e40b85650ad22aea40bc23b080a0334005810901ca15cc2c886ad0d4a16fc7fa826104be0a9440b48219042159c2b4893f10b520862b38569116d205e1298111021216942a285690a960a8414f882107f241ec909881690431594088825305060b140cb81090d8a01644108ba70ad235dc42d819b12812e9e2b3856509d5208610b85490a8a15a426a850d070a0824298852d19fa208258fc27b163d002e00583bf174e3aac1a28d9101f249ee0a18cc69d57101406685a515d204fc24685650ad22984067883f081a49ea5d3c4050b4a15142b285690a96342c68980f9068a1234755400ba4fe49f493f800b174e34b407c9283828632c25d3cba72503159c022819102c606342d18ae9188e07f25d3c329068a2e9c07c8d911b2a19762079145209e19725d3c4050a8a15a42a583ff174d002e20285670a8a15942b4854b1a16340407c8045195a064405b81591a2e0ffc8f683451a2600f478d82cb001549fe2029094927f05f449f527d8ace15a45d788b502fa27827f1c56d1e463f8a78ccaf91e3140fe81f84a6a4f72d6406787fc8c4b413c312527986e60c6293bc491232149d614c8b2aa4e7159493948298ace20a44f9527393f615942b48ba9019e20aa938c567106d20a60678828a4df21ec0678774a4db0e141fc4cfd8b4a33f2935c31118a54966248856f0e4542562d2848c8e5700f439544fb8ad2209c4f880cf174d0f961f383e51b891116222834d09f614f484a4445869a111290ac57d2429359624b850f1ac945ee0e2917aa4a3085c7844cc58ad2331289dc2112275492e2b184d502d6492a35dc0130d75492e108826903550c26232830907ad1cb639680289f8b0b947e2469b85761a6a69fc1611a7d491e1d285f58b1617d2386c5690b3a1c32921c45708c6047a1d5c041075543a648988e502fa21527f2c56d21753bfe890840d23753a667ec83971fc9399e28884f88a470e14291460b9d323bfc73345f18be217cc2f6860b21d148fe23383dc8e1f0e94387521d8b4a04e274cc12d1ccd09be0b0826f21153a5610781da9ce3396474a81271d31399e73881251ccd3bfe0948efea4032354442817f10cd28760bc817b1439240e900897902f2240a900c17d02f6238a8e7c03100c1148e10a8522a18343043ce4ccb88be332a89ec381089a44f28e2c381227946de21e811ea34716342794eb1828a3ac28c6d04d083545fe1678320a1bb00b403050938022424a854c2931231425e1378267057d424e01283148c5718ac2ed50898dbe03c2105c7c10eea066c41c416982d2082c0d5421b8436437c25d507586620e2a833c50503f5414610981b0a02b03b4087419380a618c40c94ff380a6064a7dec25d029e09827c6c59d08ba1ada1acc38106b13d5e28990fa9d5b3ab48124f538a2242ec1b292369d5b0a9475646c18cee1b027a4c3b107fd3cf62888f2f9f66054c3544f09892619c433e8f090951253e288894f058a085c8ec4ec388123b0a791c66d216212bc12783c6801718dc005460f82d606ba110c221071a192c3074f1b87ce451278cc2cf063d1cae165832d077e)) (q (ReplayFast.packedGroup 6 0x4340c0834707fe49d408d4181828630c208dc1431999043607f8103069102d62b2822f021a02d414182530236098c1328181195e050c65a4181816a08bc2b282830236098c129810d195e340a08dc0b5023603f40c08cad029e343a0c0c0b5023603f40a181451985046e301805d0aca08bc05a810d0506046c0c081090ad200ec44b8131039632b40a48cd88397180c02e8565045e02d408682830236060408485690076225c098814519860524675418184a603d41338caf192d046e1178565016a0a0c129810d00ba1694066810904ce322c6578d56816b342c086860303da35840ae811b036a3514298805b1b4a02d42e3887f239d02d60ee85ff0396051c27a80b51b420e046cc411b9a16043430181ed1ac20574018803b0462077402f85c90ba217b4325818118de046c63981310282339a639c24f193531be2948363071a21fe1998d94823716942a585291a9602446c880150672046c43f8d988c0704343018c8118e603f46374c7398e631ac2d28c891917002c63dc48d1e2d31ce07a8c6f98de050c63946038c06043401880610b92175402e81dd1fce337c1b1836718f6180c0ee8cf50246043401880610b92175466f8fe7007615a46468c8b01c603d4028927b1a25322e30181dd19ea048c7f3836706c6043401880610b92175466f803b0b4a152c6508c8b1949323609183630b4a152c0968d1b1a26322e168811a98f7159c2b48d911b320c44168831900a20d0408849c587ce002a301c505021a05d40ff833d0666321c30190cf138a05a46ca8267151b33240a18d16938b35146ab80fd196a050c681460386660ce419485670ad207742e485d521b60d8c1888db688a3014c18c411b8c060d7c08d8450912f01240714643809a159c2b489c48b6b0d9443f84f50c8a18f41a8410d8a0a225c08685b503e22aea2dacabb065249bc2da410d912e00ec2b481dd0c862a340868d13190a33d4091812d0d9a3282086c56700a606440b0856903d6348c18c8363007607742948c7b0d9a3f9c635802f021a018263dc5670ad2348c18c83630aca08bc0ee812319ea31ec63c8c8d0c8e17cc64085310506322c643825303453236294838c951b15a46808d3318ee33d4091812d192a291602880e2938b0b4493c4643912e07c4699804d1a0200ec2b485290c8601840178c9501c604c44e246438ace15a42e8864b0c860e3469c836306820c424e2c14119b9225e019852906724a2243fc365071918c619c80330c6120a62e485d519bd18c68598cde89f732346868c6e872721fc1498896824b159c2b480130c6102d62b382310a0a31d46b6806f21c900ee2b386df016a02fc060803b1962052466e403b8ad2159c01d8a450022009418b832906c613ec29491cf021b17443258392807702d406080bf007633bc0a48cc6807713ec01d833b239e174432585290c8500ee01d80b50206030405f8cf90292333201dc0b5017e13ec2b386df1a5a005c00e8c75004a00442b4852900760c5c31d8d90816b043427d85670dbe008c11480b501d203f406281ab1a1648746738d2d1936351409281b5049e1d9205ac5670dbe13ec00b801d18ea009400885690a5202d464a8cb1005e20a419480610ba2192c0a8838d1a760d8c1c083191a6e0d9469948298ace15a418b8d330c770ce40c1cc8f1c4102d62b384fb002e007463a8a8d004a00442b4803b062e159c2b2853109de02d40c185c7239e38842dac3331b6d060e2b2856709de18ec0c184bd0a5205440a785190b26382c2b3856516e622ac0be89c4830712f46de87351b9102d625e8828807713ec01880b5004a004401185670ad208a40ee8529065201842e385c90ba2415c325838d06c60c6429884df035a00ec66a8cc9196a130c414403b807635340a883651ab20e046a9403b8bda00c40da815b030600ec6db82e10b6900ee0a8803b1b7a37541b283811b99043654684fb00ba159c36f822f1a7237c4074810d199a094c0a78caf1b62098c6ab4df18aca37c2546c5450a96101454680eb07fd2a3627d822f080a16942468a8ca5170cf4944c39121a20182546c05d151930d66968c9b17bb3c5c0054a8d880a159c36f856517ba3c5c5468d2c89f7159c36f8011004616941188229186a01b4194853109be0d1c67281ad251227d407980eb018a0a3490e8d2d1b3a326c78b84faa513159c36f85a50a8a152c07f80f9051a0ffc93a927d999a050c68f527597ba3c5c65883e71a693c5e78b856524ea49f278bc5670aca49f42048c0302fa23425eec567001627c44b98c9493eb15142a583ff0ace34b46c88da51b3a32fc6ca8d4505960f9c2618f1713ea05f45ee528587ce0f8c66843e59992370c65183e5001530d60088567004a15a461a8329062e314c1958c56986b4a1405f80c11862052461a52878aca0a0c62652859872159c36f8c3d046200440128017003a15a4114852924fe14c49438645071a0d8c18c8c5306ca4a12943cc67185a005c00e81dd210617546868c2903da31140ae81cb09ea4a1662d8381015549fe61c814718c549d62048a14a4e729d41c64d1b86ce04b468d50dfa1c2437c0ff4d23804e0054691526f8b4a159c2b4831100a60dec1688316a4db0aa41558a3a914b21bc8c488a4a38b02c4224c04700d90dbe1b7844923893fce18b80271fe534162318d04a427) (ReplayFast.packedGroup 6 0x11b41448a2b145a1604510856b110211d42738a188dff0a248348a2a8dfb15d423ac513177e3e52154c42b1af90a2651689d508da1bf437f90191c021a9c152861d132a0aa44d682c5052a0a2447c8e0d13aa11b423b847513ee3fc45024699881a1a625f9c581202527562198a29091233a423089c1071227525dac41f07f510ce32784332239279e175916d215a129a32cc45f176910ce2198a2b18421bf437f8d0f0a6a196461189c117e6279c20489f708ee341468d4c238cb210cc515840d17e6279a32cc659086628ac61186a50cae3ec4236847708ea27dc5028a2d0ae20e74803814f07d919666108d0f0a6a1bf437f8fe10cb1343e2868d0e9a373f843d64d0f945a10cc92d8a2a97e7308422f8569086628ac5169019145611b43528fb1200e0a945f9465998ea24a2219c46d0866160c516888109ba28842718a190cb2143423b8c210dfa1bfc91789ad0536435c47c4659892236b4917897d135a48543608688886713744fb8d0f0852279c1cb8433138210142368a212002196485884e316f62862687c4e91382343c2718a189a1f27dc68789d51a2711842464d0f89ba288418e84910af640143358661099222040cd8dad12f9309e2068fc4984314146104c239ff628b2610cd8f11f130761888317009a3f3260dcc1b183a14546114c1b8a22144c60d45f19842309c2878c24806f06cc0ad81e7006e17c2686c4970a2a131a681c147028a164a67cc17902f6286a67bc4e500352bf623283d684eb11cc245416b84ea09dc108816a896b12d4276491b892232ba393cdaf0e3703d41ff46cf8526246a315c03905da18ac03e45cf831a064428290ca8a470d0c188405b870a0854367813b202e016c29180711c1e173a381c29311351346518829315f9029e54f82931385016e10a86cf027604fc85382a5070a33dc02d847f056e162c8ab84050a1a1c6c810870280b71b3c80b813f00b61494298923280b7085480b805b00b21344053854d0e4e0ada053c6cf014e377a67bc6cf014e1ada677c38524c51b3e22e84630d9d32361c08c8c99d726d4673c2eb136d3376288921a99b3141438640918182047a024c0490121335e21183fe99ab3c3c26a43f187e23052254c66d0c22448c2544cc388ca47322fec591043a17f265ac591205206fa657c2eb094d1b863708f80994b142c1004c8d85a22aa2645c5530ac209d2639d181092e35aa637c22f05810c261d2830898db142425d4c6b87122a9a18ac315009a04fa634c5df01a530d6204916c985b42ec5eec2dd0e652d3e2a2902294e30a544c7495d8a1644222d5c3f10b5518261b991d482bf057c30441ab813a06aa0afce4f02be2572525c03306720192524c1690d7207fa4fac33300c905ae0b581ac938b0e0c10486028d570cac35546098c12390a0afc26502bd25ce12391bf2391257672881451c8d241e0db8064912f0324925468f865631a2316c16f03b517962f28f1a8c17058484046098286391a301c057016202aa28fd19b00d9068e226901a82bf391c0a08147028a391472d8e5120f60fd41fb8c6d18d6057c89d8e4882bf41ec28f8e4b1caa03e46eb80fd1cb20cd41f0815f03c639720afc15f21a6000c67b415f8986057c3478321036e18d4726903d0346094c723814517423942266c4d1099917ce040813e8bb30cac1998e3689f705b414a829b13050d763058e9286a729c45a282a715d50aae1558a4b055a2a12155c2ab055228f2169c2d3169d0c6652482ad150508c6149890a83970e748e5416d85320a7c1498906821b0dac1b28e56816b009c0b68609063100ee05a803b1872043401d81cb020a03e46488d1f195a002c1f38d16839700ec68541819a7232c469a89c51929043601d80ff1a1500ee05a8565045e00ec1298283250e043409ac0f309e9043611785650076094c1418c9b016a4a1c2d28567028632fc07d8df1091a002c61a83e1211100ee05a8135030204340e5803b0462141466b80410c3207fa0e5c045038504d601d80b501f607aa08dcc530c86316a01dc5a5091a046c0e5810d007603cc6ce813500d2070c61a41358aca15a48d281348077046c0e5810d007615a4085804301c60d4c0858131197e05246734353846214141a990de8397072c087411b821a02d42d285670a8a15942a5822f0506099c08d8c5f021234fc61e848d1e2e0ffc114c97313e1046e07f810d045e159414182670236329c2a2854b07fe08a208dc565045e04341418267023603fc11785650506099c00583e1045316942b28569091a47b403492750387159c316410d816a043462081c31aae351407f80f9192e32d400583e71a9d070e0828d44821b02d408681c3039607ae07e8c4c839708bc05a928701da15942b481dd0a52317c84a91ed06520e44626864501ea17546168d0d17ba30a40f88c3c8387043407980f91936043411780f301f6425407c80b5045236742d2821703ba2f74696895d03d604fc6408d61025a343401a85d924e2175c2f9903703863e02086c35d021a041427a410d86ba04340ee85290236180c0e581431991072e0e586450baa050c27d460381fe13d60a18cbe86bb02d40c041cb86620e42086c10d0a6207c405a85450a9a08bc13b928715d20d741a38ce5065227d2086c53103e202d40c08ce50b4a159c2a485450aca152c26a84ef051a))) (q (q (ReplayFast.packedGroup 6 0x53c29581bf0b262e0228cc31b01ce2ba474481051d010c6e0b080e7008a06ac036809d21b212f40de84cf0b12070c15d81431a2a05240a781511e063cac44b8f3285771aac18d862f0946175430081dd19bd09ce0228191094609cc0a18e6e84e70c6c0a18f24837b0114073806d013a43640b084bd188e2ba40de82bb04e63acc72f8ed90202064474684b9025a3b541268d2b0d5509ce02280e700da027486c8161037a0aec25e8ae90322128c25c82731cc63bdc18dc36b00720cac16586ab0c4a0bba139c1bd008a039c036809d21b2058413981910972135c08282bb188e14ac18d82bf0a320cac76e451996160a644e1431b808a039c34b427385760114073806d013a43640b081ab00ba3bf4295827301fe3b82139c1610322042c25c84d720ca09ec1398ef306562c2a15dc04501ce01b404e90d9099e05840d58589013e026462381c300ae09bc07c80fb04da425c0768f29032236bc26b84811f0a3e5c245852b167d06f60de8ef9020a3b7a0dec26f01f63e740a28f3682af10146d78563057612047d6814b891647b2073c15702a2039c28c8157008a05840cb814b1b5a1b4c0d6874d01fe0394645804502ea01740c884e50379052e022816120b6052a16dcf3506d639da0a5c0e701fe055c0728345008a058436981ad24d228fc0508c15029634fc060901b089a050c79f414b81fe039418d805705b600a4060814a8bcb01c46d780908a33040407341bf8a561462073c1611b5a06b404e8cdb01ce17c46d6804502c2064402e84e709ca05d40cb81bc81cf06fc0b08dad147e1b4c129926902ae0d14073814f1f3d039e1f380e70bca053c7cd40e781ce053c75145f182c236b43698045035a02840ab80e50386015c2f441bf82c236b40d680a10da6055c07280450386015c0df85e98b160ffc6f085590ac20aea0dfc1611b5a01140c881d302ae05d40cb805d09ce13942fc85f10bd21ad40df90290b1d17e651f9269029e3e822f4d269029e14ac7c441bf837e2362268c57114cd01fe53a807e8967109c22f83de85e30ab454542bb99f61cb2139cd99181d06f62f886b5037a09cc2688515198109ce65a85130a1e237a0deccb50725035e06b83da82af05846d681ad0152028493486d303a601ac66d8345008a070c0ba819700ba015c0ab819109ce12cc27282bb01f209cc136909701d203b46d780292282120467482f11e5235840de85b5916a22fc20488d0837b08740de85f91f6216d41f887e28b6b1ad42fe42f1967e2d0459e8f3d16850aee6d6804502c2055c0c884a3147e49a40e9806b19b60d1419482f10b6a051415d86290c8e073c0a28eee8b6b051476942f19b5a01140b08157032228fc25181d300d6336c1a283291d663a2c75d8ebd1d7e3ae401e82cb077e073c6cb82f085773a3c7738eeb1dca00f41658e2c82af05846d68a3f24d243840e98345065203cc07f8dbb1dbe3ad40ab8edb05763b420abc1451da63bbc7728ecd1dda14ac0e782cb0c9216d42f48ee90296055c06081230b9936ee0a38eb49b5b01146d64daf8b3a158c1dac3b5076600a26d6c16120b5366615d8eea9b1f102445f4639808a0642255c4910ca60cfe33886390cee12ac19f81b509911ba613f85850dd10dd61ba8d4a9acb15bc6b24d7d9be61e6a6b6c04b03211c9e8b982990e4d35ae14b82930f6135865eb8c108297052c69fc1490286053c780414b9a7e05040a58eb69a7f3ac475740018666000269bc49102fa12aa602ca1708de27c25eacbd5180913de1b284f6926b103449a41ab835601b257ac2a1053e428a47fc17b02fa23fa4b4c9690546213a365c6cb0fba0a543c9413795ea04da60dc137027e117480d4af5a28e40e22f8cc1b0be10de61c0901d004a2bd20b8c37b02e20de2682c49120090ec620b83088187108c076810b1a0a008c1d880c30b0e371a691c17518d9346e141810a83f301bc0fc4d0f856a081c8b34d0d904a10344024c8b8b16322a682c0ed0216405402180e299170ffc60acc8b0422154a607ce0701f23af2604c3a52069212e11c81f882d7157c0b547e39812303c8d78c148e4f0a843f1462d8e4e313a1a9c2a110950aae15583528aab15542a6855b0ac218b23edce7501e30a4c15087da818f031c0784ac393e60a4c56147cf8f9e262c14b87a28f9f0a8414987ce94cf15cc2b68a668d6715a43594cb995920a4c4fd4b8d8aee15fc53b40df87122e3206bc0d701be00a2611c5751a19161e2c38cd68233008c08c4305885e0c1228fc0b10a3d271603a89c489f7077427d41e1a0a60782610c50319712efe1179066945b10649234a2b886a4252514c3e322891ad62c686b4850b14141424a2180ae387a12cc50504b1046600881189433037492646b58ada1ad2508c4610519281612391c893ef06340c8816322051b460278ff88aa7154c36845d993ee0cc42ec49f79bc60cdc19e8e3493ab0d1439949c1842206c24d6c42f1b7526567ad859492fb141466248f98afe0c74248819b09910a261448a109103085c34a46ff8a0a08bc2e782848d7f119c387466f8246193a265c081016511d6281870c860b037c18283da8867069c0b9428988661bfc1448a2b245e1eb2219c289145627542368433145215ac2c285830b0225f451689f714423e5428986bf0cde11d44e0831d099511d62198a2913aa) (ReplayFast.packedGroup 6 0x2f361518bb5852e23925c0c42f1c7d2de61758b1c96e70a7c8cc4b6d94ce07ea5afcaa316a723ec14a8996968341245034a4f949e1ff2595cb23081a2c22590c293053e244a431c863053e21f257ec103058529fe8708a7e809f012c027813e95d703b45da43b5876a113a47bc8f7052a264a562c9d705120d345034aa3853e42a2381c703110529fe53f81ac916b363c45a4a9f9ff61a9c8588ec320922f3254bc3030e9129fe10281fa92c325844d14a7596561024590481ba2d6206a533d17d03f90c2620c8308949f0a844de4a4385220a644c84a3788ae16a24c2c011012523665ea8be891a310ac837485591a20a4c14f885491a321b414a8850910f0a4c44348bf90be21e2454c5690ac616841ec48978ad216741d3856283c31d540f0482d889e16942b1482799660a223e4c887053222a237ac1fb1ada07f236bc29315b1182e50f85fd85262baa124c2490de9164e14e82a113511466066923e88270bac85d42ed9fea47c209ec4131811003600690c1052e17f4006c00d0dae421454d8a9d092615b4176400d819229e409e8827210a164c15684cf0a32101400645198ae6376423691310a320a4c33389b48b27164c1528d770c15164e416859308da4472300cb6108de2d7a252c08d08d204ea09ed25d2006209c09e8625094a0a4c4e389c30c02101406e83148c030ab43e444a5894a04f218ac315011a4932252c0c9153104f692e813d0c020a4c4e389c312de0ab425287c99d960a22252c405001a298209ec62515362a4c54f8a37130a2a8c2bc82a1047640643e486a70d4a04f454b84a5080a10244a58a9508e62b12252c6810cce3f0c54882dd19da0d2c54e8511246d04f630e83990b7a3c8c25282dd05d612a409e8a9090e314442f8413d819a04f2416c40512962a8c006c00d1c0104f6234813c85db0bb44c2482792de0a4c51b47e3873a49da3f0c5a70401071e0e38d6287bf0f7c1b383651d010f7e7c7836b1d050c5623383d907be0ea418a46498c9222323d4c1fb03fe02bc11c40c988ce0aa406e842b090e032409c479185421ff23afc75f05420a8c474475f8f3a0a7c3c345e9815e0252002c0050bd10ed600283b481af001406b46d1800a1b4224fc005093d1d460028a428e9b00146c0472f800a33f2396c0051c191c7e0028a7e8e33001492f4717800a293a38ac00522251c4e0028c748e2300146a84709800a3182383c0051fc102ae00280aa8053001401446f3800a3eb2377c34d1f4d1bb633c92148dcf1a0433c46db8db61f84150899c8db70a6414e879c8db32c0461a8b048daf0a4c4de46c9838a085c88a46c78a7a32ba35bc50b0d6d1ac615087c88ccf46ac6c5444782fa1cba09ec08d19da04f41a584468c4b18943054649852621c2312c295052623a2305c909053e2612300c2931bd517f63e482a1130917e6285808d03fd17c62df92510a59179614982888aab008c9074519852626da267c293137d12de5ae922d16e50be61758b0285db1c8c44642db84c605a202cc2f915f9001637980050502001402c871e8433125c771405785960bb2002c0050db2001436d400d88da2b12002c00d0009005e0d98c40801b1c7c16d86f3001a09ec02b400d801a1c6425b86c704321c4438c86ed002e05f48e9421988c61c5c5bc85670b5214243738715043211e426d8712896f003425b805704f61bca25bc2a10dd9005e21a9128801b10d400b846d158a19640064017886a44a400b80dd0ebe44043528fb1096e1b5c38344b7a00e0ab436486ee80af10d402b4059886e015e02c8057021d005e21a9059001b005c00680e322510c962848cc485b70b6c19244798ade143c34a432594220c9219fc08d19490c9621a84e51a8500160028708863706e470e42db88be1d4215dc7910f5223d2106c20d0aa909ce248833e84df119c1ef426d8a1e13da134c6772429073e1a6918a837f010c03641bd8d6211e20d5c82d104e11bc4204157980a27fa0a5d0111765039e073804500da052c04e84d321b101fe03f838e8297058402280e7035601b404e90d90b1212f404f8099188e2ba40e18057099e182c0de8405029617a40ab81bf04da073c75c81471dea05142408ee504d236ba0e7c3310d560aec83b8e5f0c8e073a136ce6305763bda0dfc33102860f9c19290770c8e0e2c16d81cf07163c941b58e6e82af039c0de814b15d2055c73081431ce5055e0de814b037e055c77d414b880a01140738161035601b404e90d90b12133c305809f0132070c02b80f304da03a407681911b5e00a426c84812282052a0abc1bf008a039c0b08c4700da027486c819109b2135c25b8157028a09cc2958ed704de3e1a0abc1bd008a039c036809d21b2015c04c81610356133c2c4809f03863aec68c826d02ad09ce0df81bd008a039c574860b028a09cc778826f1f3109ce19b836b16a63f2c5b641bf837a101402280e702c206ac623806d013a43642c48057099e182c0e180e502863cec7938f310a560cdc1b58039071a0524322814f1e0a1754796807d20ca09a409185e5021506f60df81bd008a039c036809d21b205840d584cf0b12070c1398d190292053c0a88f051e5a225c79c4273828606f20dfc0450c1606f402280e700da027486c8161097a311c57482730636146419586ab02a218d433384bd0322136426b81431cee)) (q (ReplayFast.packedGroup 6 0x26e2136c86f04da26f454b8d8084db102c4f8407b870e37cc1368243070e1634171807b125631848d0407b870e090c490826d00f617cc2c682e30b7241ac06687a1072e2f741e247a193f231844fe46698ae616443528fb1180a11e460a45b993d231844f6407b9242090c1c386690be61ebc27287a10ae6164435390b10b72135c03d45b9853a1e8c2dc879c8f430a743d04669870e090c490826d0be6195c2b985910d4a3ec435390b10b1a24d433488a318c227f44e385b913d9228e4fc88a313d119a621a828309b6301410f8c150a1e3e5a32bc58d05c7484c00d426d870e09b42f982e284db09b4490824302da141c2c68283224e10ec1f6c3ed09721cca1f6c08d03ba048c19f8733149219a2136c26d0b1a248421d85730b221a9432b86a7216217cc4f089f1072e399406682830216039483d83ed029a3c4a451c5b9138509b6451892104860e1c14c84db0ae627842c886a7216227c47ec8291132e15cc2c886ad0cee272c8ca826c9397274c90b887284db1644353868104da283a451c9cb048615cc1c385910d5a19dc2f989dd09ae0a74451879c939726b4121407b8ae6164435286570d5a19dc4e489cb136a01ec4e949dd89ca090a4d6c58d19ed268e5748ce504011ebe14e87ae92430e1c1218921125b198c6f949218be645741c348a38f461eac6a1876485c70a743d3426f952e006a121c38704de0b8c14c824313e610244f142438ae6164435386810cda124c85d8fbb05ba00fc0ba88a3081232bc4e5824309fa47a2451c57309263eec85d803f0486227e4ee840b136e484c437cb7313c10b8e137838705c617cc7488573092646e47dc803f048715cc2c886a721621a9414e87e504861e8a171c86f1485090e1cb82e31cca090c2de486f84de15cc1c385910d4e0a647dc817523720b743408493052205b427e8d188be70a641c343ef8e92468a137c16d070e0fbc6f984050ae60374064826f05ba42ec64543ef870e0fbc0648df287df0e1c6f98c8b0ae6164435386810cda0fbc8dc82dd05321d2444f45398be60a8429c89ae8feb1da43fa87ec870f0e1c07046d98db632cc2c945f38ed21fc490b87ec8a7321bc90b89aa8553118c09f808720d60aa4215912504dd0e1e1c385730b221a9c85885390cc61b64451892d1242118c09c858d0036198c496816d20f615cc2c6850920d617cc4d689a3160a2cbc1c48b10934742c41cb8fd91346403a4d6c3611e89268e24789830d3924862b985910d4e42c40668e651e3e2c144d182dd05ca0a7c58887331241228e231858d086a30240668e6512c11b6653e866388c6037421589ad027209bc83d830f23c2198a29cc5730b221a9c30e866d070e2c0c4518b25165a14e4835816c8a7324b485885390db12cb61c384630ae61644353866d0c3a2c0c4518b25027241ec2c684351a352c962b985910d4e1a04858866d019a31d47328493223e3e041758b1104ae363a451c3870ae61644353866d0c3a2c0c59185730b221a9c3368f812162228c4d04b0388c60aa406e842b1f9e0e5409c826f02260b7488f8b33246a110a450c4e5164e228426d921716491b665918b2d161216e458a4539a16219b458185390db12c0e587923b1605365e16e80cd04dd363e4d1829f1241362e09e82dd223e34aa6c0c29d22ed1fa68ba87e8930708ec4c14d65853e0a226a8d1270035308e14c87648feb066c61187f49a87125c0cd831d099103867018dec81b3038406c874c9a7f1bec82885349a570a647484d199312199c4c3489f937a48ec4e7489d854245ba35fd11f05ba124c2b9889d0d7e227c39189a6913f2284333889e913b124c44e8723247a267a44ec89f24762272473d189114a05ec47348a382fa093c4508e65114529064378a4124292b9657286671555301660285ad146133b654389aa930709044c14cb3a4761c9a639cf4d135101ee1cb857300f51b26659829919da26da1f7cfb9092646e412bc17505ba13f203dc49700f60c74264825707dd11e66b286c908f1210e3378842971b15c45c640b582c202d208cc02502312dbe2d08b6e818f09ac0634c4b8402312c0ff40418b420104021813e92a7145463940b5802602d2497c92f12a508662bd821899db124c88f8f8124763bfc16e817509fa2722006c58d001913f62fc84fd19d91ebe3cd87af18c21eca49ed0c5051124d64eb899f12e231844ed492f926a24f229cceff0a721e1214dc29b0fea0a8c497408b811601441bf4d15a03221c43564cfd8106026a67dc5110d261af4756852c998327a41498ab8996b0a5414f899690af215c8f34427884e4162659d0f513c53296652915f135d3296148913299170a645064a4394862a1414989a898eb2cb47328b2298c314449204c15851226ac8fd8a26981f081c8f14c099a3641ec09c4c059c120a225e6c1f120d91e665e687990efd2f862048be08f330a543cc478b85421e2a5b9c40913e11e061508b730f012f465e883c08fd7044405f810e8b27164c8c787ea97b710546e04a8785260a645434bb797b62eda533c50514ce2efa5d7d183175d2fa614f829513211d8e150829f0ec52f565ea8763053e1d925eac2a1054621421fdd03319e20fea342c68520f12b5e56b82950526238a56bc901053e25aa47acb2109f7264414a88f482db05b427d8ad711cd0a6e14e829b0f29) (ReplayFast.packedGroup 6 0x2f32418cab5156e2ae43f78a38888b045422242418482443a3dec76f103a485c3de47f595ca2ada373d1170dce485a3f7d101232e485a376c4931e161bb22f4c5e90a691ca690884f08e032ea45e1831d16b912de38084b68e4b1d8436a87290dd61d0c39287528fd341245c347e7806227d2047d179011d131e24884c686332acc2048ac0854f0a9c93683188fcb46bc28a8f0b0d791cfe19c873e8f5f2df45aa834d16c912061c284808f47101c41147a1a4ce2bfa398c73117821fba153cae316860a9c537479b875604fa398cbcb178a2f22393cfe303f51c063808bbb05ca0ba45cd470185ce0ba45c446ef8b3a28da021c0431f8d15e62bc819b12a51b6e17382e9126d106e0a081430836259c41846d988ee1c1a364c57d03361b2224fc49f11b91afe36c83390d7d1b6671883331f311b261a68952821b04347298ea6804b009418b46c784aa414c818917c8d7f0cac71946a18d42386223ccdf7067211e2351c207046d11e61958df887b711e41ed46a186663dc2344ce39065638f2334c40121160b1218dc31b22c238540db8f4e86373dac18d8f468cc7014418b460189723fca2f9cf431cf607947b1405f836e0894866805e8b7b384c1958e108b7318045b84539805e00b40af44798d4611e2212cc2f065630ca004c4250011129e288850f17c5127e458834d119511e65bb8b8288e7143c83e44258e021092209c0a9056d0fb6174920b16f50f6e3508b7e874719b4340911f23fa48da154c0dd05510e1e7f7866280f701ec1c3896d052628d21c3c299052225aa184cae9040109d62178303097615741ed42458cda42c425382438a7a0f1a03dc07b104d07263638f2281c31024333407b82da01ec122857301c216443528fb1074501ee07081c900f6090c1848245070e3da420f8274870f15cc2c886a705321a947d890b120d619a406684db070e27b48fd89e8870f0e1c8fd89c708e6282a1c3ca0708e6270a122c3870c8226b4122438783920384122858d1aa237ca17cc07300de07fa122c16d048707240708df30ae630b452140e182da038403d82f90486107c2b984130b21090e0e48469048609142ce8dce848b091403d81c905f2090c2c683090a160e1c26d915105060fb2122c57300f6072412184790b221014122906a88f30c2453e4413994a1afc4d94257892642ec12b8f80870f15cc2c886a5070e11e459d42f982da090c2c68cf701c1090e03d81c9048601ec0e487e90ae6090c2c886a7167219b45ee911e8487107c68941c980f6072412182f9083e15cc8d0892b0d7e164217cc2430c820724121807b083e15cc231848708da0be42c886a51f621a248d042f98b1a484c00d8fef0ae6483417c8fec87f7125c28a921487470a6476391fb1d89090e20982430ae616443528fb1136647ec6524243848614242b984130b221a9c30e807b0392107c2c682e307f6127c3f2829d05321c9c1d187a488e710347f5424380f6072420985730b221a9c2dc847304860a642b985910d4a3ec429c89db23f6275a29cc5730b221a947d886a70cda2c7c29c91fb143516e63368fef1b1511ce20981c900f611cc2dc87e50e4e15cc2c886a70cda2c7c69545b98ae616443528fb10d4e1a04336841f08c6484c243846d0d121b2429c8b9d22422d5a29cc5730b221a9c3368b1f243d11ce282849f03910fee22b847307f509a68c284970a2a09a435644138b7a16e403d81c9083e15cc3f28727082631cc29c86db081a0b942c786a7216241242f983891f5d17ce2b9858f0d5a19dc2c682831b3e135c88587f508ae0a844d2453989b613942b985910d5a19dc29c44138fca15cc20945bd839216e403d85730b1a16f4909801b0b22107c35390b10d0217cc36c86bf163a2ca459b869916191b665938b0b16321a6459a46bf8d4a3ec491a91f4870f0e1c59345f388e60eb485c85f2870f26bc59a8387168d17ce6708ca5240e33b22dec1c90b7215cc2de8b15161e3bfc9098b008b7b072423185b900f6107c2b9921306220be45918b2b16120b94243847324061bbc59942f9a1760b9c17c45b9839201ec09e82dd1fde47946398509093f332c1e2c2b304a9072649181c91b021fa40e4cf690391090e1488299131107260e4807b1fde16348a88573078a164412584db1fde16348a886a5093e269c1218b3a893f1ab433b8fef11410f162b98b390b22124c353866d078a32bc58943c5a36626821d1c3991f6a0d340a68440870f125c1cc919083933da40b681c90fd1090e24b919107322cc20e4c5730b1e1a9c85886a5039201ec1218983049609b41cc90490b7a125c67684db14f20b94170c99f052629ea136ca811349092e2849260848b1ab433b86a7216218442b380cd01aa036c1e483c31fd60b741ca853d048a167422e909b0e9a31b40ba81870496127c8978a41135509164d28731225e1d3469142439fde29f20e4c16d00f615cc0e4824318e61f9433387268487290c2b9858f0d4e19b435f41c983ba01ec7f785730e4e163c2c986a7237219b416e86d9170215cc8dc82e11f7200fc2c786a70d02124c352824305420a5c4d2834d03920e8c12285bc848715cc8dc82e11f7200fc2c786a70d02124c3cd87e7052637f41a683a3039307246b1407b8be601ec121838704da24b41e2829d0fca10243d143c584da227c204840d2426))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6be0d7807b0ace118c12c85090b521d5c2ab8c6d19c609be20d8aee84b32b5c105c1af0b1a09641e0820b04de0e1a247c28923f20a4c5554387891e1c0a105c07b070e0f0412c820b091f1a7426d848e8417082c381436d82961efc1b68c0d069a2fba34ec69d052621ea34ec88f07122232247c39311263d5c4434269922a09a21e4c6a7216231721e0c1af08821dbc0d784630ae6159c2c786a51fea0e1c284807b0b521d5c2ab825518da0a943a58ce304762bbc0a1825e870f215412cc573035e09641e0807b070e245428487570b221a947fa87b9064903662338c6d01b21cda1c3c1af070e0f0612c8573035e159c3c6850900f61d5c1e083c90b221a947fa87b91fa20a4c3d343c98f121e6c1e08405035e096411d90590296136c24782930791123e6068bef22d2301a1e0c78d0f1209641e08c6d0932123c1498830891f15cc2c786a704b208ec3c683c118da123c34e84990ace14243cd81af00f61d5c3528ff50f721ef47e8839917da1fbc5f543c989b620c21e0c7bd0f3606bc03d878d0a12159c12c87570ae6163c3528ff50f723f443c48509035e01ec3ab8ce307820f2426d8b8507122d621e4c58d09e2087c39883410d2a39040dc8f6087830b742c786a70d0242c428483c1209214f41e48b8f172a42ac8bd8e6687930b742c786a7216241241e4858d049e1f0426d838916c11f06278821f068224b47b047bd835e01ec3c685090ace09643cd87570ae6163c3528ff50f723f443c485730b1e1a9c11d87bd05ba31b424784990d3a15cc2c786ad0cee1f041cc8bb28f832ffc5fd83fb17ed1efe3f48b908f7b15cc2c786a721622ecc8248bee8f73155c12a8c6d054a338c8f888e121222e8461547ab8d4e42c4565904915651e9e4a584db11451e96284849d0e9a021c4af479b8f361e323cec29306311e6e12581ae8f330a4c487478d84b20a7c12c878d00f60a4c342894f122d1e363c490a904b11e264d681ae8f070a7c684476f8cae06ba12cc57304b206bc03d876f0e960a2439c84db12451e065a089e88e9714243ab82890ace3f4437785570fb21d2c63682550b22338c15286a5186e3ec4562834d204a276a3b7c2590edd1df64758295130d1dd6478829513191dbe03d82890d0a253c5a9474b940e253c5054259835e1634137807b196e096426b874a8ed727844e789bd05ca31723a5c28923de1ab434288f70cee0fea220c40520b10c6e080879a84d329c4479420b996e09620d7c441041606bc65b8df504b21e2a0d7c20b088232dc6fa825904d206bc3c04269835e11041058cb71bea096441e41af9bea082c2208cb7035e09643cc41af9c76110426b820b1bea09a43a58df50416110427285730b1e1a9c15086a51fea42c426b8cb7035e14042b386ef0eea08bc1428ae90ed60c6c20f876f033639f46bb476f901e1ffc1728a9e8ed71db43b582e50edd1dd614f87870f1a0b943c4474b8ae6163c15086a51fea1df4424819b053e47c43ca82a51aed09a626b840d054213943ff876b100209a468644418fb611043ba8783054225c414482a111c6159c28486ef12ea0d343ce874b12f51e7626d838912dd1e0e3e287970f761e042b385090dde1efc1a687830e961f0a3c1c4db07121ee23bac77508820a844bb47758f8211063ce82a1041611042b985910d5a19dc40f88070f7a136c1c487f888831e742b985910d4e0a843ba86ad0cee42c42b384410eda204414f92170f12203c284849909b61bbc63687f710160b7449544418f3a0a844d2864f0f3a15cc2c882a10d5a19dc90b82930fae126426d879d0ae60a4c14f82a10eea1e0c63682dd0b221a9c30e90b10ace142437783890ff60e64824834d080a48d422047758f3a0a8440687750f3a15cc2c882a10d5a19dc41d92171072136c1c487fc8f3b1e743d382890f3a1dd43f78297135e26844e7479d85121e944d387ef0f3a0a5c4d782a3052e16346ed850911c91e964d582890ae6269c3f787a50f3b1e7c3d5838909b61e723d2c2dd052e1e944d7c4db13251e962c8820b05461a9c8588567135e23ac4da8509081a1bbc3d249af8b220a8c353829705121874858856711ca1424377838913760e647da812b078d26ae105828910ea27243f789e509b60e244db47eb868a0d0408887eb1489238e15188e28f1b1e2c150829f0dde1e323dac2a105261ed24d3c765052e21b23c6d0490f191e964e4904913991e463af840d0f151dfe47882a30f49082e10583030efe1424636855d093612743c8492394261fbc5074791860a248c3c8477985421de241ed19911c51e4621780d68eeb1dd443d420b8efe37d446889a70f22135c11782c5054a20f42b985910d4a3fd48f882a1041520f615087c08f23269c3c888d1054220323c8c9a711a21e4446889a707120a8441e49a791a238a24d2c2930ecd1dd615087748f1f20d43c4477f934a1e3c5da877e934b0a7c3cc49a1871226f23c7c8d105421e3a4c1c389139d25b60bc8e7892a72bd43cc49378b1a13c23c5c78b233d20d615182a111d51dce82488348edf1dcc824876e8f530d0421d41a5a1c206943d449358b1605cc0e8848b07ea0ad413c492d98262fb22f4c095227e17a2495c40d2091212e039806f01320284425492380e61c9a490c4191b81232e28e8e1b0366388a451cadb11431fbc56e489f8096) (ReplayFast.packedGroup 6 0x444484412181920a7c3c78763053e4064353866d02fa12a425782a1019a0b7417384b30f0d03be08c820b024203bc43d90190d4e19b487b828881df03bc08c412181de23ca088c42f0221046608590190d4e082c0028119053e071414f90190d4e19b4149817d095e2434175890a82334064353866d02420464095887303a221d2095d0190d4e0a54336911113120bac3be41198242046480c86a7039205ec90981a48243046480c86a70cda23ac47688510256484c0e84119a0321a9c3368bd502320a7c15081208233406435382110cda0462108d0190d4e42c433688eb11da30d409580c311dd082e0028ffd000a2fa2085c8550d0a001447a856d02160a7c8d482888217042c105420d82fa23ea105c91511e5074617581bd095d042e085800501de21a40e4d0190d4e2f5443181c5053e21d4439844123550716336885910a2216c0d7c2eb039104ce29e8f228217042c0d7842b20b204cc14f91c2826710ac82c8132835f042c002922311fe07140d79111244e0bac53241c5920a24ec4a2857305d6430a0d7c6710d5a06a62c8829f13010696336829f034a12ba099d0a10f29042e077800520321a9c336810b02662fa414f9111242606960d2910d139106969158ce68267042c7fe90190d4e484c099417385d612ba099c66d026604ac498840d223504ce476893302fa1b6c257412b85d6309c257817d11d1042e08590190d4e19b415d829f02334444151878b05d61e7a085d0190d4e42c43368fe902161e2c21a8121054220d408c8c3508ae307c477412187a2179c2574119a0321a9c30e82a1106a1dfc1758399048a04ac221846d19d1042e80c86a70f221e2c88d875e81df03244a940e98362084416040d9842a0b12065c07100ea114a002c00504ea1264636850909b6032c08c89a304de0c92065c005093209d4636850909b6135c08581af23e61624625804d08361c9c0fd8081047204840d484d480ab1c7c1da40058232083413a800506061a7c06c4005823209d4284820d021606bc0e2805504ea14240e2810b035e0694106884b0196101400280e901de0c1c17b87170e2a1d340b981d1063103be2c580ef1e9103a65eb8a75176e0a641d540cb838a046413a8509041a042c0d7820b00ab31b442581a50aae373c636849d0aa2157c2ae850900aa1d3407480cb04f204cc62a81fe841709d408c800505ba082a18cc2b51bcd082e125820b0b290716272820c800b04642c68319000a03743944005823209d41b681af06320e1c0858005080a122c23686b50b221a947d88ca5072626ca002c7210a1200140e243938d523e548ee8be10e6107160d28c6d093a15442af850900aa1d3407481c480ab021c06d8054834b069453f438782160c641b68435091611b465289b31bde209a002c0ed0b160c1c17b87210e2e10d4284856709620ffc00281a512690db649b83198cae046213ac10b02d9083608c858d19ee13c206bc3a50832035a0e2c27918aa18140fd4119821637d2087c51d1196384a085c02309b6008c0858a970231042e0d781190046484c13a836d0a12043c152810b042e092c0e2838705ba0c6435a858f0d4e1ab435290b10b7e3ec410643878a1209ec25d821b0aa21274124895f00de1e92106c6b5070e41247ec8bd117a640945e741c584f6159c211858b01da09640b5814a821706bc087836d0a1209d408c827b0046484c08581fb038a083430c900d068a0d0435a839314a622d21c9c58f1ae21a9c44c8681072647ac381431997ae2edc18c829307573cf414443878e6214b4660436d8232008c909826884eb139401141198046136c0118119035e09ec13a850912a509d621783030ace09d425d855102d608b607983488217142408581fa82d715742ab816a82970d1425d41198792085c0d780230232139406186b50fb61a5432787310812129a08cc9530046136c1e4822f042e04642b6856f1f46289a08cc58f0d5a193c3ed85bf129e14b42878473052e2bca087d12b035d042e636849d18a9030e13d80c28047046420281af0b1a0f24085801b20b2052c284822d1bb611241c3830f05fa043c03781ed0e32008c34e414b82321014085858d003641640d781110b1a052c5d8894f1f15044613d80dd14320eac088411982160f240d7858d00360db42198509045a376c22481190c7d1a763d28029048e13c2087c5091bb608b4224810f09e118fe13d80dd22a640e408341198a12376c17e830f0ace167408c8ecf074e1e943a884f08bdf26146ee436d8b1a042c00d83c9042e159c2198509045a376c22482dd23e63f5c2f7895f00ee0d6c1b69264891f0a4c571436d9ff61a9c31f90b106da42ac24745ef8a12159c7e886ef16de182412a8755203a34745ba44338b1a042c00d83c9042e2d7c34290ab07831e0c14441db88c64462085c3c9035e10cc24c8953045a31b46a584490216043e28481ff00e6126463685890ace3b0417e871712be186444b87d90eaa0f040b7410b92a61424219849918da0f241168d4b03fe089c8f981da808703b4085841f0086043a219c3c90b1a254c11784f0883716248f986191d2a1352123c247086507660ec85ef12e50f3623f83850a69042e20f810a879341540d743c1879a16a21c3c40523da096613d9014821703b4085420b87920a4c3d541af841606bc4bb82931475)) (q (ReplayFast.packedGroup 6 0x7646c3850308ce128c87c812b05ae0164359830b09be09544ae8697031e238453982630ea90c2e8e0860914310b5e2b48027140a069c16b8aa90a36135216bc25512ba34942aa41d98a06119c2b484a30ab2158418590f902561bcc0d381d905ae13520ecc5030616119c87c86f30ab215a44ae81d90aab063412345439c5638bc21f8dfe87e30fc401e88d889ef159c27b451d8d76421a28bc36521e1141e7f7875d1a950e36195838c82cb15540b240258152438a008c011004913de2838fb6896316142cd44ab870a135224ecd9b0c0a07f20b5c55102d5116e285808d08d22e92216c42d1ffd086e344833306723e920c3c509093a061c25d416f82ca05ba0d6c59d08b61ada05ac501043602d40d64043883e4164021444594121ec447e89d913320a244b28444894f11a42838ba48087234402144a19286033c3c943ed82fa0fb224cc31d09562dea106c499041a219224cc17b02fe220a24ac8bf10be05ec478448f88523ffa239c2e91391115e1cb84070f09114e6b5899905421f7214ac45311fa0a544cc4453853e1b3a221c3970af6150a219cf59066616f20b7c16f0e4d10be08a8aa088572e2c18e8b9e86ab140c041835487df128c47343c194460a221dac07300de07f21d5cae900da011c1bf439b801e008418b837c83f301cc0fc412b807a01ea02cc0590e31036e288902507461af201ec20b007a04ac83080da87270d24279425f82f62152095c20b007a036c09585490aae3efa095c20b007a036c0958d551abe4452095c20b007a036c046850b072604ac2c684a30736101412f83ab057e089c52489511fee25721d5c46920d6142c07a8fc1169e0ffa1cdc08d03ba048c27989d506520ea461d839b1f7d0ea61a087328737317c67a8c88872708bc6bb8d55222906a62818fdc81b704ac1e080db0d4e40640d4895481b7128c33681bd1f01022606d80888137406c06a809a84bf1e74437412b82560eac01e412b841600f46899131080a11b412f812b0b2a1a9c336829f07263e046844393894646748748dd90769097e0468d7700b646d2095c20b007a344c20289810b1e1a9c33691310a061c8423482890746447c28682dd0a6a0ea4610403d801a05d4105803d080a097c095839304163eec7f784d0872714dc2c886a70952365c6f4412b84be04ac1498aa704be00340ba812b05260e4c29b85910d4e06bc55943939d3e0e4a12fc03d080a00340ba820b13021644353866d095e0b747bf800d02ea26042c886a70cda12bc01e8405041641644e782eb13c100f60068175007a1654353866d095e097c16e820b09460fba12fc00d02ea128c2ca86a704be0e6c29b82930cda3e043fa4427804e3d0212fc00d02ea1654353866d03b73e04144412b8416128c01e812a8333076c2f7901a807b14a4213822f001a0b140ba82a5085649942b690191f661a9c352866d0c223fd47c088cf051229ac11d91f1225e464c7dd84af04be066401e80b7092a145c2db868a8857109c117820b058a0034251910708c6013c37f8081236a1c2488e44278946106e0c6800c8417082c6fa43bb85420eea1e4c2750349082e1e4820b04e90f260d2820b92a64064356820b0a16193c43887db04160f1e28581d08757128c1d543b5852624021d5ca1123450ea61c0870687273eec2b98a6e870f0ba449542ed854a0bb2105c20b0542082c18c8175052e24f42b9896a84170e1c18c817504150e1e3cb8573063205d449e436d88de072a192c2eb078d0c660068df4818720dc1508a0c8087030c02182c6860f17ac6a58348800306dc00042478942091a17bc3e1171901661d480588583115c24642bb845e299a154c59d10590916122813a854737740fa8fd0848b44b409f420b84161644353866d04233e04327420b8ae61ed20e4c1c91bf504ce14b876481df0a844d2400d81de04cc247800c81df0a8c1088005041603ba108c2a3048a04cc0068aaf0526084455e42a38266003413ac2a105261f7a122c133001a00142fe4133801a001409986d720321a9c336829311262f1c56e420b884e0aa2099c20b026508e61498aa4826704cc73442319f022aaa0d7c66d035d04ce006800511a20724099829305421f2a099d0190d4e19b415082930f9a1d9c3a282eb0265072614982a10fa900360068a170392003400289db143e03244f6821185d611044ca41c9801a06963d982971335044604e82b70589003608880ef001a07241088289034a273c80c86a70cda447c16e8681092648ec0e287491385069680c86a70cda06944e7421181de0444006820b83920014095c58d02550726077822f0a0a0b141528e84801b4064353800d0512082c4e7866d0512447c24981c884174064356850503a308bc89c8f08834b2c7c4f0400d801a069414441c98d021f6c0e2c51109ed06964a787da801b14141178bbf050a17ac0068ccb0c3230ac5b38bf90366269a006c22f20aa001400681198f3e0a5c4c3400d9c2e309c175800d02aa137c4bd91b51326143487d411181de04640028a0d022200142c681210257484c2794121845e415208cc005141a00144e880ef000a044408c9059086a286c1c489be82332efc6aa8d76822300146fd40ef81de1a12085c29f05262472077c20b02160464077829f0462048414f886112a60a7c80c86a70cda0a4c0be84af05ce) (ReplayFast.packedGroup 6 0x386478e86a1005a051c7bb407d9e3a050c093403980723dd40808123193e386201cc2f5013a3b2405f81231e3a3dc4196803906d23dcc0a381a31eed00e601c8c9305fd015e4378a1480a30d9c73d4003821a3dbc02883451e3a0bec7bb810d1ede01441948e1900ae000c73d90dd005a174432580c1025e3dca001c08500de4744024836306e63dcc1c586470c8a172c31e8061239e000c7a1835103de1bc4384831e80af386478e82fb1eee04347b780510652048c01680571cf500b601690dd0b92175403e909d02820d8c300410d9e3a0b7419a8051028608b476440f7810a0d8c1b580491cf5014678e80f700a1015e098861e80a33dd402b810d14c20a6414f805122a21cec497405180ae014408683cf1ede3dd470c833b006647b41f080610b8e413c27884bd06463dc2086c0511ede021408690ed037e11ec21e8e191c42171c311852f1ee60e0423f410d9eee16347ba80511ede04347b84051866a015c0288f7523da3dc419883dd05e612c42dd40f781ee1482028c051066b03dc160c5211e3901461f08f711eea014470c82c106c60cd483a864720ee172c46d42c19ee2015c0428bf105a23dcc1608e7b1a960f2e09882f58c3e3c72028c051010a01b202bc0571eea0bd41e580dd149d0f3e04281be8797021419b833d1ede3864028806c85ff03cc70c42f580ae3dd417a8f7106920bcc7b882f51ede0ca402b8f750772197217ac32900ae3dd41dc808505fe0f3c17a83451c323dc41e58e7b1e2a01221e5d0dd0ba2192c1e583e31eee3c740a090751e1a0d9c1ac8f728797452432f840e80af015c1b183ca80af0f4c7b783e70772040470c80331c42172431380571ee10f9e19c81011c310f2e7b883d31ede0ee4042832b0596037408080491c3239ec0198e2106d645642e442c1866a3c6486e426ba4e601f20adc36b0c5504be1b3838a818f46b403e4091828a050c7b680c71d9102160488085013a3b241359030813b050c78e4091863e3c72042cf1d063e0b040978e7b013a3dbc02680851eea024470c80af1ece18242e68d451a8e056c030928b0ba214a4295864b1ef20e2c292836321aa13320adc2c1013a3dbc78e80911c32182404c8d451a8e00bc0188e9d1e86050c76483f707ea056a160c0850582182218fc1451ed90b0604f9231058211fa04ec12f013a39ea097cf1d0122386401686090b9a01842e8864b02823c340978f6f063e0d8c1b38560863f17341c5412f8122386401685cd00c2174432585c90baa18241b5824d0a2e31f42ed40919ee202b473d8f1d010a3dd4304812f1ede181478e80ad1cf602147ba86090b9a41d4323864520ee18f42ea8c7d1d3a0244001831f05e70f9c093c0f31d9102460568e7b1e3a31f474e807d0796048c093843d01223c32097c0ad1cf60dac83a864720ee18a478d872b1d9203cc74e4085810a39ec09786191ede0dac17946199e3a021473d86090c0a186230fc1411e19186609780851cf60bce78e85cd071619142ea82f2825f18240428f1d1cf638642e686190c8e04bc7b7838b0c0b05041b183670c033c342b0d13d1ee50f2e63e807d0e3a176a097c12f193d02167b885cd015a02bc70c809d1ede01341e5860500c200bc74e834107a615840428600879717342e385d10c960f2c1c8461d87e614860a18ec88797413c30480ad013a3dbc78e80af1ece38647b88d451a8e14a42958f79068205147b68525097a133430383cb1fa63dca04ec0af1ece02b470c8f710b9a027c04e80330e6a018425e85d10c961874294852b0a423de230ec5cd072118662e685cb21b9182617d8f768c0b386452987e71e8517362e68f750bdf0cc47b845db9d3a03047b945cd8d42113678e830d82860c0607d8ec885f7051c78e42f398fa040474e40c18246049c78680c10b9907b62269038826f04dc67841e1811a3f520d9c56723ad045e44282a10ef5025e12a81e120ca2382031c5a10a12025c03184b903de0dfa031c0970c3216fc2ad85570a9e1564284856306020bec4d1918d16ce045c1008755029a018a08bc61917f201cc2ce808503da095461581b3022e310c384814d187d045e286852b0a6a232408b889a812f155c18685bf0a12176c0ff809705e6339413745db8b42142425c837f0b7e176a2f3c21f0329176e30f904d211e09bc07c82c71be916fe2348567011a14245d245898b122bc2121c4ad0caa090a2dbc463050a013c37f4589852628922b1c5670976167c2b145738afa15d453b456189720c42208cbad17260b945b2410d87c6104200ec00f003a1b543a187050e8e038c067810c88230cb451484110c650d66226835880b71c24037805a8abf10f423d44a1894223f22aad2010aaa28748e388fc8aab235450e89588a730054137851b80da40c412a4475a2c60a221f7c17500190f764dc829315290c561998314871b1394271801b071a1ac4149838d89c6139400d8de4862b14e4030430b903620fa16bcc230ed107661b581a98656176c32585d70c5241dc16586ab071a0bbc25e85291cfd056e05f82d50da100de0ad80370366067a0c4c3ef114a26a40bc892480b304ac2c4805901ba076425182d7080a1654353866d03120b740d4418988ce0f740c4813885af137c18a41d989460634006816c835312bc88f8175051200340c7c29902fa229a02cc4750352))) (q (q (ReplayFast.packedGroup 6 0x1c2808c0106be320c013801501522b1c15a838d0d7e051439f4085800e007470281471c7901e600e865880e70a84504406f909a20cc1a68812800f008428084d7000e0d846238dca800f135c271808f000a16240108ae9003a140424488d109164474080841f020a001c4d18fd724860d743bd87b1010a1e4c0bc8f50800f0074244848b020a03ec04785a109ae138c00285890a021f640108ae90ace12ec2ae855102d6183c0038002804333a400ec01d090200848da850101ee008e24085348043138c01084d70b1202f4047801d0a0233dc2f4806f08da412c2228023092e0a4c5648ad503962ab2037c01d09010086010806f08c602f423686a9053501be04792030b1a33dc00e9231012a00142728361012e442a010c4e5011e00142c6801d246233dc04a8361018e034c2408a88803b007426b80210db214041628cef0a69008e5d18bfd15ee21344b18079022a39b2010c01d014611dc28087130042135c6e5402189c611dc38982e3011e1404055914f16d9007605e808f240611b4280856700e6003c010806f0132138c272806d0036008c0ff80970b52332c2418313003a1aa42ec87408047023c90184e309ca008c280893909ae028429a40238036026403982bb00de003c00f818b00461d4c3a187610dc61c1436a896d0dd502f605e80d101ef03dc27184e500361fca05ac205016902f627180d101ee140426b85890ace04347e8822f017a1e82086c50d09ca140412a84e31a1e135c2c4801b0f4246d405e40f789ca023c901800501ee227c623809681ef159c069822f073e37d2069c08f000a159c2808fd1188e12e488584830bb21d7a068c50d151102f64b48515052e2132047c4e305c644c423085010ace023c26b86ef0b522d3c2ac85570ab6018c2b18c8d0179023e23085010ace16a4031808e818f167416c80968147138c67b8640814302840518526811f140c25c84d723ee012c04740c5920621ac429817f111103068de88d712b605e450f40bf8aaa34b205ec50306f645e40b840bb992a002c69c40b988d2142c0f040b796a602dc51890190d4a3ec44cb80bb140e1aa487d91db08da25fc5098aeb13f102de51890190d4e42c405c80b713d202ec1e084db138610343c082e513ae16fc3ed40bb8172159c5098cb50dde142447d40b99426286c05c89f9016e27a420483eb0d4e42c405d8b7b138502ee05c89f9016e27a42048a1b07d61a9c858916d1422275a05cca1b1426329401e804384f6010a05bc8d11425024e85d82888123066c001408590560c74401407d90ee05ec477406188c2118c18c4051858e1a8c16140398ade15ca003c3df1162066c52f40039e3a051c18f80911eea3ddc03e8f7300063a7404280071cf601bc3848f7900a23864017802d067a01849458f6f0b8e1744295804d0bfe192c7b380390126432444f81dd1ec63d0c04ec15d208501460488f7500fa3dcc0018e9d1ee202747b7836500a202da04ec345013902de1b2872a813b001c05b40919eee027404880070d4202de5748e7a812314847bb80b7000e39ec026806f013a18741ee8f7100fa3dcc16780031d3a02e470c802f00c2171c82783210af610140428d451a8e050404881451e1a3db4062907b0e1209c47bc82d5097e00a40ac85b1017602f432d83a0817302dc04e8085089102de7b7807d1ee600b41868e18813b0d0421a861d1ede01f47b983471c3238842e386230abe14ba03ecf1d0c3e0b0417d81ed1eed014631480358c8e41d2003c0031d3a04b40018e9d000e02dc76480b91e1a01dc09b4007800e02740018e9d006a01447ba85ef017e386464990dd19ea0d8c2e481dd0bba034c1dc807d0972064a03ec1dd00ee021403e82030be502fe00380511eea02fc2f780031d3a00d47b880c106c6031c06985e30c4203447bb83e3081d0346168835905e9031e0608363000e011c05f82d107720d1418940c180a23dd42f780031d3a00d406340bf80a23dd400380031d3a00d40428f7306ce02fc70c80c106521122060c0031d3a00d47b98367018d02fe19e8c9280a3113470c80031d3a00d403b8f710d420c540288cf4800f000c74e8035010a3dbc64f824d1c32175c2ef8007066e3dd40608cdb01a2093c7a140079ede09342eb85df193e38640018e9d006a02fc7ba8007077a03040688f71049a175c31490770ba60dac165868f0d560bbc2d8857b02ee08fc82e40c180063a7405b8300800f09342eb85df006a056c00380d2817f09342eb85df077e1784003815a813b000c74e8035013a3dd405f8f6f066e0efc126815b0bae001c63440bf813a3dd429480031d3a00d47b8833104d60d9c7b982d11e3a000c74e8035066209ac1b38f7306c605040a38f0d06b23dda04ecf710a52000c74e8035013a3dbc1b5832b04d5027604e80850686112204ec5291c321a8464790dc80fb38647a18f6714a648e2028c5c90bba32aa016ce2121a2145a001cf71066a3dd40018f6f065a00b407b809d0716386432380f320ee3c6c7644003866a000c05f807d00a23dcc1b7848a80fb3dc419a83311ee90146028807d1c3101460168085017e0dd473d90dd0ba2192c02840bf866a12340014051817e01441c540bf805a021402483351eea0cf401c409d805a03dc71090d121e100b601683cb1cf500e61b1838a805b048c01c8f6f00fa) (ReplayFast.packedGroup 6 0x9f47ff8405010a28343298091139e0e244de842d08423d7c8b689f0812309a450b80850122283204cc085141a09a48aa858d016a142c68a8a16810b021429480b904d1021613485090ace018c2949155141e143c0428a1504fa3ffc2738405142e087c2ba8da719f642c473485bf198a0d6c3b54085941e018c29491550ade0292031c87b00c628540428a0d12ee1fbc50784db137a260c1348085017a2832031c085141a018c4e784e71341018e0318f5f010a28344bb8269035a27fc43d839909b2283c24b850f0afa0904047406384d2021450685090132273c0318cce813309a40428a0d0a121c344ff834d010a28344bb84d9141e1b9c43d408592ee455401e8a1501d227c40428a170afe036c4e784930a220e241b689bd13fe138404c80a1141d036e134850b08ca285c04782ad01b502164f88f5f010a115c4e789bd04d206b4270887b141e285c0ab86fc810b3d7c2499155163e279c33584050cc22fcc042887a81d3455401e875b1429034e26b8a0c81a33d7c17489f11ef61262063c491200a19ac330801f11f23d7c3748976817b16fc71440b9811e389c2df89cf1426136c4d040a58b221a947d88a13141e285c75485130149028e507808f1c4e464c2c680a305ba02d439984a3037902d61448493142a285c1f78e9e8147055450a409985ba0b9c7c18e3e810b485c507406f80de2b7c05a8085131d023e04780a315c1023e037808e80e702d404c406f816a263c03784e909be01cc56d40b5931e01bc05484e915c2137c2728adb1126496456c40a9811e02f2052c2a5110245c2047cadf15ba3cf4571407982a63eca037c06f00f22b7c4c782a10fa609a42df80a4810b02a44494079814601bc4c782a100361f4a039c073112501be56c898f00de00b45708e6900f20334835907080f32b8c80c86a7011e12a2016c079010a159401682811f91024605c8e68810b2b640488585010901be449898f018e02d45708a9915b22a9c1c4806f15bd031e05a80bd95c2263c2c28299010a2a0a05acad915322a9c173898f15c64064353866d011e12ba054c58d00e62b6c14f891109b62a6415087d30b7e31aa052caa707122a62039c0730152029456f40a995c228ec0cd8269230a08bc35282ed0589029657088a11475028e03c85af0109028639e866b1f623aa40a98f948133263c01e80728123263c449812b15c201be03784dd15b5023e0be8892810b00b48094079931e01ce14c8a8280df28ec2be819b249205f48c98ae100e6186c037825c80e705f482f406f854a0a9c134828118dd00b63ad8ac1080a10e42188a991ebe01bc0168adb0ca615ec18e8677112601cc56c84e315be086456e407385d209ca016c4051ebe0e5c1e180cd005901be4c78a991ebe01cc449402d91260a043ad802d00de2b0421c843115323d7c4c7807315b601e451d89c1012101e63ad8ac1005a10e454c8893050210c47af898f00e62b6c18e857b080a01e423692091d323a8416e82e505d2033c0048aa715b21f4c752806c80f301bc57182b10eb62b0401684391532224c14084311ebe263c0398adb063a159403c90551f2611bc565835b228e07d429991e280f32b0454c8adb063a1f4c0678ea080df1d6c560802d08722a6444984311ebe263c039912b00dd01ce26c83ed15b101be4498a3b05022b6c0cd80030df60afa016c28111263ffc5f98a3b15b6066c00186fb01d100861f78f80803f2dec8568d04803b253c144401582d240bc0fd40058ace1404377806f0c9e01bc047802d00f2135c010801d000a0a5c150801513261a9c8c2400f803e003c8824015a16238946f28119131a0b9400a406f89c633da002c02d00f2135c271808f19ee0014403881d1032073c412400589c633dc047802d000a01e426b8021003a01bc32a86af20322124686900880df01bc03982e5100a1fec0e787fe80e720543fb876d101e103418e900910121ab433b83fb15d61eea037c07300de34343b940738ffe24ac417406f892e145400a87fb081a402481086a70d0213e414387d0805b01e426b84e3004200740478589005a33dc039884d1026200c411883300de0b948c086830ca20052039c02109c600b404784d700f2162404280a10cde01cc5d688bb0d92298a039c07308220b941a688ab0af22972039c0730a2a125c1a691811ab60264343812907a9028627184d7000a01e4010801d01422bac38040a18042138c26b8589005a023c04b8515092e02845b287af085e356a050c4e309ae00142c4801d063a2bac65c4099869a08f48529180812f029414440958a2a0fec36085ac810b01e404784e317122e4c1cc84d70b1200b45d18515092e22c42ba89d9010a297c0cd823b05150216271808f000a135c0108b5508560074575402d89c633dc42782a11465005682484050915001e58d829d1025001627184d7000a01e40038021003a023c0168531010a1ebc24f8095002a086a04ac4b923e628fc0874085805a14c404785011802007400a8fa8805b00740478529005a021400a8fa923aa18ec7d2402d803a001c01680151c7900b604784e3000a127c01087af00f2135c2808535016a001c00e801504363df425c81b51eb900560a3814d02a23c1481c8eba800b0054042808f000a12e400e8529005a18ec0a38f30805b3e940168fa8802b021404780050972)) (q (ReplayFast.packedGroup 6 0x8146f341038ace043401d84ff031a24e43018c19020606f461e4103821a00ec49c84ff0c06152c03680ed0b0e053402590bd0b4a059c19e8d1f020604fc32041678ace06349418c1902cb159c0de414d809621fc626410d8a960504534406d8ace159403684ea814f15940bb80b480db01b41f085670a8a15942a584ef068e0ffc051c0f301f20712036c5670aca13bc2b3803b014e0634051806d0b4a1594146810d0aaa0264693410d807600f42b388f4814f028c036803b0ace15940c68283250e000c69681b510ad028e036803b0a9a40346f3827b0d1901b603680a30846159c2b284ee80db08142a2854b03a602c4009806d036203b466b40a3840a00ec0d881672029025678b822880c70ca4534404b8096029c0b58a7880970534053856500360a84025835b0ff9012e00d80a700c629e414084d9014619240fa82a1053e05f43ad85810aca16e423d8da31eaa1be436f842702ca0edc51081911c5e012c67a8e8680c72da4801809500c61894086873b14f1043613f80a6812b018c25e8625043e0f6c053814d012a493c27685bf04d5025613f8da680c712f404a821f07b6018c0868c4280c7053405390e7014e05349278187012a06846628b51097a0f6c8428b6b16c2125c031801b1ebe1a0c1cc867a834305347c680a6830f12f404a83db029a029c2f3924f14b102560538095030e11b48208a58830f029c0a686251f1a025452b9085030e145425e84e301461244091857520761f941a681a12442295204ad085030e145405384bd0c4a192427180a3029a048c0cd86ed012a043c117924f160d061e05384bd0c4a192427180a3029a048c7c68a5b16c6066c087897d16b60e642238288829b29e432486250a12028c053859f0b4e46ec285826b014e03dc202841d08520f7423a8493029a2f1c14986731526061c548414d814e03dc20289b513ce26da053c14d014e400a0a6d25d04c204ac02186a70cda271c5bf814d1f01029e138826124ba04ac02186a70cda11d488f82dd0ada1a043128257136a07fc7a980a7238215644be427184c2497423a84930ada1c8c3244261a006098431280a30b7e29e40b8826b811e09a6149873884c3028c134925d051200140538649138e031c130899c84d3028c1498a9d000a029c53c8261a4ba253c842425984aa02f20a6c17d0c9102862068f5e80e7290c0508072827b04f40a6425188c243e2126c2bd0b75026e7ef80830135090e0f8800c84831b7c00640db81b6211206cc20901b108fe01e81c8847b486405b420f91c22e8412a4171845e41540b841e395d20a120d3c20f1e42149a0b8c509045e14d40f18d7680f3144c03c908c82cf09ec0b640698b3a13da021c171145a08f4076827b0086165420285910ade15ac80c858d1f16302c87f90f31e920eb41d7855308fa069c0b3806904b108f680c89b2838b07146ce422d870a11fa068c2eb02fa034429f8541095a42b419241238da6048a10ec4eb032613b210cc2f11699082e5a28b791651080e211872d095642e20ffcceb05ce11ca0fac43101ed07b689a828883c3072c3ba41d9940e0a4c56941cfa29a452a0e5c29f0f3107160058c9a837f012431c41ada19a019a0d1c2a10615064e21c80f68317023467f41878caa45b20bbc17d0e0505c6069859482d710dc07b414d933e0a444c3413d85260a6453d411183ba09a206bc2b10155006622f8019145a0f146e74019945a3fbc00c408199b2406a03dc50712410126865820080331fcc1058592800f10546388a2d074a3fbc1828019027a1c3c5ed8b810b4e05ac00383b500f6035c0c38df50b4e01244fb811122f901261008111009101ee2d3814d084e08040408306800f0e941828c711fde3aac20a801917b62e040b58a2d069203fc6278d5f058601ec1ef800682d7480c1a480f30e1500667f7841518e2006418c816b01ee114a0b5cfef1be9006600c8303074a0c142b48c590b063fbc516830308a604ac0e44019882a31c451683a50b3e153c2ab855b1152095420990311fde05ac024801882d709546af86c682bb08bc279415b88660ce42de415791c2409c03640a98152006a0aac0f71be9053624d920481530a4c0544141884617d2040c081015a11ac20a8348826f014c02283488263326c64e85a8825f15dc17b8be68253076466f412782c235b2091c1690df607ea07bc28101ed0466657853d064903460be82eb04a2184c30a8671048501f6068807d13e503460be80d0822b08ec2be8ff5232209841ca80e507fd043e5fc810d8082146a07bc5af0b3503a638482c481a7024446880d30f9e034c2048e2481b70a8405b40d388820242068c179128d032e13e88e0818f08748ff40bd88c6373a05cc5711dfd02d605b8a2e80ab032c02a40a585322272051c4cf15350286149801a81334914536409180360216149808e80c7125c7b2401b810a28548aa80631426006c04c803d01a5006e0428a1522aa018c509801b09ca024200dc085142a02648aa803d141a39a404280630036284a04cc26922aa018c0908a128123028c5064085a2aa018c509887b142e02144de8091141e15d43ad89f109c6283406880c718ca273c2a78cc28123018c26e8a12810b018c2748a1280c70a241348085141a124c50b851100c619c433e85f1223e142c0e289ce80c745540318099142a) (ReplayFast.packedGroup 6 0xc62480311af60ccc02584bd01460d046bc82cb0d5618bc31b86270ba20bbc0bd80648147000c6248d7b0666012c2b384bd0692190c6bf8607059e18bc051863d19f217041a840778006036c69483330ace15942d18077040205b42aa800d06c607a47f340db8006159c2b280c50386049c0c68d79005631fc0ee8128818b014c0e140bf83720192058c0031af636ac68b869b190d028e0188329097a028c2d985c681470ca4032403f800607e42d2854b08aa15942d182510e420c6439240338066314c01f8c3c809b000c2b385a302c2099c0b486f5031900ee45d82eb1161000e01d80030ace159429884f28077000c2b3856509de15242a284d50006159c2b284f30076081402680b102b6147c11a841b04f6028a026c04d000602a60258c570662317c626807f81fa30c402ec1431871013602e80030096159c2b2856901521bdc188836309e614a401d818d1a6a0134018807e8153000c036c333009501762b381dd031a0172019c033006234ca02ec05d03ba000c02585a50ace15942b4806d01623394574815b190a12dc19b831906363222036c1dd00ba013400185670aca012c61e85550182315c1988d0318710136001804b009a0ccc643404d8006159c2b284f30a6213bc001804b0ace15242a2856906661bdc26a804d040a0c5c85e80271b2a0af4895866880bb077402e80030ace1594279853109de15242a281d509a90176001805d00da012c8e28333188a079461e405d80da017403b85a50b460dfc001804b065a0cbc0ee85a50ace15942b484b7063202a40f28d39063630f2054c5a51ade0c6c622406d9a6a07946b4405d9a6607946b340038d8a0174062827b1a16000c1618d1d09e90176001819702ba01b410b85670aca15a40d881690d72100c26f80a900ba02fc51580db13d627ec1448057072e461c45b81030aaa17e42b2845282071b840dd40db8aca05f469e829301b502fe02e85a5051a159c2b28c0280bb02a410b8003032e01b42b484d101a6163c356828f03761a9c85880c50ace00f40ae81b109be159402e80b517be2ee41278e6480bb02a410b8003032e01b426885a301a6163c356828f03760704018805d018a1ae40068567007a05740d884df0802056419485a5239e17242f680bf06820dfc057823703ba0ea40c28843054247fc42340bf80da09340818db08153000c0ae81b109be031403682170b4a15942b48703051a16d405484d10ace00f434a88d70a22234a054c56900da159c2b285a31176221446a88c511ba045c1cb829f234e219c458808d1491000e06280a9017e159c10e803b031a14c4194812f189a000c6ca8da51a5a06d43ac412f815203142d28567043a0a3401d818d057a059449f40bf8152031403685a50ace0d1c146821d0076063405f812f0ace0314054821d007606342d2828d068e01b42b280f901fe060406080950aaa340c68f412f8ace15a40518d9d007a2eba05fc27b1b3a025469640a9818a01b42d285490a8a153409780a9068e1354146822d017e09dc6ce8d951b4203cc1f181c4817f01b411685490a8a15342a58da1138a0aa405f40a980da04bc51584df097a05dc05485ba82ef15942b487a9189a364439a8d94825f1694146812e829b314439a8da8825f031413d815d00da15242a2854d0a9604bc07c860309aa0e0c1c282a9017e34840a18cd0825f031413d84df00da085c2b385490a8a05dc26a850d025e134401e858f0d4e42c40c3872d029a476411e4187807a15a42a4854509aa12f42b3854d0a960e0c1c282a9017e33546318dc520c62ef439a9048825f159c2b28c03018a0af413d806d0ace15242a2854d0aca152c26a812f0aaa1cb41c18385055202fc69081451b6504be2a4854509aa14340ae80c5057a09ec26f806d042e15342b2854b025e061c225852d05ba1a4c34883490cda3ec457e8f8103420e0c1c282a90b5630920d0c5650e5a1cbc36541878aca30420bbc4df00da085c2b385490a8a15942b48405012a358426a83490a1a0b742258167975e300a0aec0c50ace15242a2822b040a082426a821c818b1694146856700e60312092cdb105b63672081c1451a3d02562b3809481b72bfc57d851115ed03162b289b0817f159c2b283f080db01b407680bf00da040c13d8d0a817f01b4081814304f632fa051c5670aca063405f406d8ace028c0c680c5020601b42b280bb0aaa106c5348a11037902ee05d8d2c814701b40ae80db07c2152c2c384230145036e0ae80db0d8a03142b385650b46108c0b3840114920e4c092808d08a5057608185670aca05720adc5a50b460eaa06dc1030ace15940ae810302ee0034362806d018a00f40ad85670a96108c0b390b902d211b42fc86a91086144406d4177820600f40ad80c500da085c2b385490d7245942868fb302ee25e4156899082ef00f42b3829323b22b9a0adc10302b600f42b3860a82cf040c03685490a8a152c101415b8aca494a05dc3e10ace15942a584f30b0e108c07a80ba829b159c01e9222818b01b42a4803b09be14c40a6916502060af40258567031a15942b484010a3e004c013831702b61afc2aa80c501820ab401e8913112a05e44c8414d80da137c02585310a92151426a8d950a3e0ccc6264103829a040c159414d8aca040c1418d8d0ace0436169812b0555040e2a68103040e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0c072850d005e408409580430006168c3568f0917c900be2a2854d054a09e409540018006004c2d185350ace005c0c681dd04b600ac28685290aca15a40a88c631b0a37146ac8333036e00040258221005e130401989e7117500be2b385690ae2163c353866d0d5222f448d88d6802f00ac00980030b4614d428685670aca00bc018801709a643840fd80350aaa030416f83e91af606e462b40359a760fa469a403181ca000c2d185350a1a14a42d285670aca15a401884ef065200cc01a88bb110a16242bd849113ce22c446e83a30cf213141f48d851a7605fc11040358006168c29a850d01ca00c42b2856709de00cc2b486b50b1e1ab433b8035117222f424882df07d2131201ac56701ca00c435a856509de00cc0708035063233a400186b50b1e1a9c85885a30a6a169408888611fb207ec16e81a7055d00d60018ce90222218419f88ae8067159c43e82a10eee484c46640318006168c29a850d0ace137c269804b006221f415088cd223a1dda018c5650ad200c445d845711b900c62a2854d0ad204ac13c82a5204222f405c88de805f004c00185a30a6a159c2b28569005e137c269804b002e230446288b31186231c1748fe4805f159401580030ace15a401788c1118a21dc45986b50542199c3b888ad053e0cfc42e402f8006168c00b90e103f600c42b3807c805716942a2854b080a121401580e507fa0254017803182a234ea017c4050a8a152c01580e507fa15a42d284850aca004c00191ed00ae159c0c68427069204dc22885cf011a068a015d27f0062004c19e804b005e00ac32385cb1c42473c86e8f4b0066051c64880f5195900ce2b385691b2234b464087eb031a109c0468450805f334419e804b09be16942028485006636840018d850a52168c07a827b195234fc017805f1ab100ce2a685650ad23684141826504ce379c1bb403185721694202848505324552015c0130a52159c2b48391071e0ca419e833706c649aa00ac4090015004e00a80030ace15945d384bd005600cc0098c491aba35040269072802700cc0158ba7002a00c40098034809b415c2e3809d00cd004e031804b0b46000c2b3818d0dea056400981fd084e1b7c25e80670b8e415c0cf804c806b00ac2d180030ace00c40c686f502b207f42b28033174e12f400a8c41033e17dc27986370652028a019c02b174e12f400a80030ace15942d18017031a07f40198053189a13cc01a82dd00fe0d2201ac3290ace109c2b48c530682190c2288c5718be316c1b1917f20ee00d2029c5a30006159c0c686f5002607f421386df0aca06dc279804d865212f40268d4d1c42171c82786ab1a9d01362b385690c8611446a78d53011a181c0718637009a325a019c02b0b46000c2b38015002e063437a801303fa109c36f8ba7097a15942b48c4909e60ca40198d791af6190c2288d7f011a181c0718637193201362e88f4a806712f400187351af500ae0018567006606340b190bf03ba341c029802b189231fc3188d788057013401981631a0e014c2b3818d03ba42fc00a802b036e31e43188d4c805700cc85f81631a0e014c0158567031a07742b280a6809b00cc85f81631a0e014c0158567031a07745d380150aca013403280a79852314c66f836b0352315a032c4bd00ca35340008db680cb12f452585c70b92413c2ea86ab19be321a026c003189231fc6bc8829149500ce00180311a5200546a08c490aca005c5d384bd0ace13cc19480648063159400a8017174e12f400185670b4601340188c41228617dc27980330c6e0ca410080a398ae45fc355811a80632e9c2b28015002e013425e80030ace168c01884f300660ca41008d4f19a6171c82786070d56354c3218d4c80632e9c00a8017009a00c425e914320ae171c0318906809b12f400a804c802f028c00b8c3d036e349a00bc1b9002d028e0018c491a5206d46a04033974e12f42b3856509e60ca400a80030e0600cc6248d291a82019666985c720ae450a019c4bd0a5600cc026cc3d1a4e000469a40338ace15942aa8f2f018100562b3856509d601942b38565002a06340198c3d09a6319c29580b50e0608340bc89568067018c00a8065009a00ca04ec32909e50136269804b0aca159c0c684bd068201342958d3d1ba606e40188555013a37242048d10813b15a44108874809b1c0c0dc8d39017616942b28569051a3582019c567002a05b415c818d00ca134c01984bd0ace15942798329009a37246de8d3d0d562be405f404d8aca14ac05a8703037234d469986ab0c6a183414f8222802b077403284bd0006159c2b285a30a96005426984f318ce14ac05a8c4d009a03141a08c3d03f6317c0538169182e099c87f80d2809b14ac62b8c530d5618d4306829904450056032801509a6372429587030372365469a9065009a36ac0a78cc8802b134c03284bd0ace15942798329013a12f400a87351b21005600185650b46028c14180150589028e1318267102e053c0a6409d8006168c062820103f6190c04e8d3d1b9a00c405f8af90c0d02760b4852b0e0606e469682db04ce01de698814f1961019600185a31af6036c03281fb02d235cc16d82671aea053c65d4065800612f46248d7b09a6362403b8c7f01b634a42b3856502da155400680c106c6019439a8d790c8635fc30381d50c5e3574841809c80cb) (ReplayFast.packedGroup 6 0xc00b801d039e00ac0168529005e09f416382a304d2008a017c27d01ee032c0208697058500b6000845a8057005c29481cf04fa000c015809b00a100ae0e7801704fa000c01582c71bba02bc0cc402b803a037c025401d802e000c834801d002e064c5984023894600b400bc01d002e09b200ec2910532263200bc2cd20c6007403c81d9059a005c01e812100450076017801d059a005c01e80430d4e19b4001802b001a05d47c08bfb17ea2e3c02c81af175500ae01582cd002e00f402186a70d0219b4831856d0006095c0f6402f805600741668017007a0484503402b859a005c011c02b0079007600e80228057010c353866d092a3e044a681da803b00741668017007a010c353866d178e44d2013ca0305262b3a00bc01503c2005c00e8293004d0076166801d20c5009e1669063002e1424001802700023f444a78ad0804f0b3483180171e7a2fb2011c8790526224200bc17103b1005656682931401004e1c4804a80230ba4025400f959a138c569400b8eb627ba001c0030526431a001c7d105422632000c013002210140058001000616942b385490a8a15942d1854b001e03fc29a848d09d60ffc26a809501ce0602007c00f0002005c0154013801e004420280010b4a03e4246802a801f002c00185a3001d0046000801101f6000400880f91b39004600580030b4614d400580111ba6000c6c18ccd0002159c2a485450aca168c29580b509d61c0c26a80e7029e34e4092817902fa07ec4ab40118016000400185a3068e003e29a8a688017000400980f9020a002c0078ccd02a23742007c0130002041407f80f9001600441f2854b0a8a3a5c2d28487001e15949428bd88017000400985a30016159c0c680451a0e03fc001804901f202b437c80e7002215142a6870904f200ba005c0130002041400a80230016033400980010b4a03e463d81808047004c00080f924f9005600980230002041400a40238022004c00085450a96101407c80ff14560ffc04a8c948023000400185a300460c240084023a5020002008c00115d2000400980ff01f20414025800f0b4a15942b4813f0022008c0138d0118ee34e409687a30015009e00785670aca1552011c003192a32640f3815e8023012c2a285650ad2152c4a184a1194e101c1ff8948801f00441c280030046003c01f80328047004401180cd004e00bc009800100d603e41c285450a9a1c2413c8213015500be000806b002603e408280030aca346c37280e8804f008c02580270026000400185670aca04146c184ef15d24a0425e84d3191234e401b8d56804f102c00540238026000407c8023002600d4653801108da15a428685a50a8a152c354848d07fe2eda011c0310025004600980010046004408280270ad200042b385450aca152c07c80ff1d2e329c04a81670a7621ba013c0010ad2012c01880a1002b03fc6534011802200042d280cd027e2ba40098001020a03340118015005e347c0a38dd08023004c0008105002600d400880230ad2143400a8027005e347c7af801b019e21040a29020805f15a41df8f5e804f00d42b480010a8a15942a58ca7003603e474b81a2802b15a40138f5f005e0054650403581fe0002017c3450001009e00083451b7100460118569002600042d285670a8a152c02580a1006237440178db91ebe006c0238011062e291401383f9194e015406781aa80630414000402f8ad2159c7af82e90185008e00980010b4a041424340138026008c015c001068a36441a38d9d0b4a15a42d18d0b1ebe0efc09a813080473654025802306563642011c0010b4a159c2b485a3008e0c4418b82d115d20dea00bc5a5068e1232009cd95000242541a3804b0b4a159c2b485a3065636442918047062e122468582d106f619340a28d8c8003004c00185a30a6a008c10a82b70a9600040a08016804700c400080230a9a15940158de7005d00ae00180311aea008c628802b002e0ca40098529057206b411240318002008c2a68de700060b140184001806a000400980030b460f3201aca2b002d00ce2d2854700e201d40e640318ace15940864023802e000423680130006168c29a84df04b6143469f90e103f6008c696826704c601da011c5670aca008a017c2831b19008e2aa86a90181005e00b804b067a02a200bc01718be008c0f58c308047017400bc04b00460ce402585670ad20c4400b40238096008c19c80170095008e0368dc30ad200042b2802308760fcc54640238026000c2d185351af615a42b385a50736012c0008d17004636fc16886430cc646c40598c8719462aec384812d037202c2011c0011a2e004c00185a30a6a159c2b480110b4a0e6c1b1852906960e3c60e8645059218f40a2834f1b5610f4384802306aa047c1f98cf302923322000c00124fd00ae0018d49036e35d2000c003002600041b880ed005614a4017804b084637c401882c6805f00041b885450a960fe407e887e8003000401580130a5200bc194927f006633341a08183198d00ce93f8013005e0ca42948033068203f40c18d90806749fc009802f065200ac2948d9d006303d4653839121a23d2a017c02b0b4a15942b48031005e317a018c04b0b4a15942b48941005f122421d40179b6e0ccc629400181ca0dc401580130006168c29a8567002e063412d8001005e159465c402f8ace)) (q (ReplayFast.packedGroup 6 0xec01180418b823592011c03b001a16fc0118041129e4262020d0190d4a3ec402091dd1251010623880028077003400285bf007500f6006800500772a8c05b402380d20036011800d0391008e0068a43001a024400588f4803f222c00f801b10aa21b40058132803f222c149885501de0066005808e801b04ac02186a70cda007c006803d0631003609580430d4e19b400c802308ce003401d81db0952033402081f7027d00ee0ba804d104e04ac02186a70cda00ec00c923b223e48a4025400d801a156466280188083006409580430d4e19b401d8f81095e076c16e82e709520a6402580cd0966013459e400d8256007c0228319003203740208019003e011418c800d00861a9c336923f05ba447c0c78288808b003402186a70cda00640ba84af05ba47046fa404180861a9c33684af05ba00647c0800d03b612a428c87ac801b010c353866d0032007c0068175095e0b74020923f03b60334254404180861a9c336801f001a00f60ba82108077014401e80430d4e19b400f800d02ea3e040224021802a25f200cc12b003e128c02186a70cda42c401d80410042013c0298119186a05cc12780191315014e0278051803e04f2027c04100861a9c858866d009e04641758caf02e614dc1278092809f007c006801f00861a9c336802102ea08c2026c01f00190086020803b00861a947d886a70d02007c010804d0ada013c0288291163240941438cdc80a30a4458b404f80861a9c17581af012501360108b4b0042007c02186a70cda128c88f8291041500862f280430d4e19b400f8020808338940118f0700163d7a01dc0430d4e19b402081751f0200ec41340418076010c35390b1009a012c0208003070e3c1a020c023003e010418c404d803e0c64909803b094601ca022c5e5155500ee0908022803f00ec022803b009a007c09580430d4e19b40274045808a013600f812b00861ab401183c70c9d00ee095801f0076010c353866d009a01445e3864e80a3007c01d812b00861a9c33680230a16128c3bc8f811a2a0eea027cf810f59013600f803b0256010c353866d0e0605f47c08352808b007c052803a803f008c8358023007604ac02186a7011a03342548175003e009a01dc12b00861ab4011850b051200ec0e8812b0512008c28580b71a2a010c14480230d4e19b488f82dd03b605d4340849309fa069201dc12b00861a9c33681db02ea1a0414480230926447c16e84fd1be9008e011803a806300c4001402382da00f402186a70cda3e040ba911f05ba0134340800d008a044414f90f700463082022c16d007a010c353866d1f02128c874829707a20244026816d007a010c353866d1f0205d40068503223e0b74234837d008a4474610905920160e041bc80d715fa2a3a026c16d007a010c3528fb10d4e19b4026803b1f0246f42b685c502a6409201dc03b2131013601d8919052602da024c44f000500ee0b6803d00861a9c14f866d04be076a011c34b038e21b200cc07302da163400c80ed083e162c19385a70b4201842318e710dbe109c366810901ce008c2f5849d033900562cf8015007607ec82a8d55058900ee1378015003e02342cf855715d2052c2d0803b027203fc0c9810122a603cc066800b0a9e15641218d9f07fe166492b8b990b6a034402b403b802a007c04682270aae167c2ac90af12ce012457481931e2a052c026827b1a5e3a6c01d8d92809b0adc12a404992ce42bc083827b041d007e2d0859f18962bb409d40158b42005413785a10b3a0b1412281ef00164154163804f0b3e146c07f813902262bb415b811d0dea03640b884db1826065200ac1f10d8604ea005c46320d20324909804d002a012425b800b001a415412181f3003d01260269213019200541889069009213ca026d213009603242318dcf0b7e092c6ee8259010e2ba4026853906261092026c27b02ad00ee0ba800d0b3222dc0be803a809300ac2db8ae9185d011e203804a808b140c00b40418a0a00c201fc5d90692012a01bc43720d20552000c00102dd00d600084a6806700043a7403180020d6a015c001073d009e0008fbe80470004510401f80022e9200ec0011fa1005e00085a8801f0334897400b8256290c007800b007a2c82007c00f002e00f40614017801600f42fe804b001e005c120858d003e028400e401fa2a60204279401d8002012c0078ffb0d4e42c400b803d234614141ad8b971ebe1a6400140178b1a023404486ff09e5003e11f800f002a118c00b80cd19fe090c16282a52056380200bc23f001e40643538611002a002c01e8293147a0fbc89740158002118c285818b1f7e0234252808b15da0644625400f801600f42fe400b800200f48d1801b047e0a2427d839f0b6e167429c8ae9011a000c1af8c37069a2742001c1cf002e000c82340098012012a001c003002e00740e7802f001606cc00a8239002e007400580150946012c1c48293001d00560018017003a073c017800b0366138c0258a0707122732005c015097a000c00b801d039e00bc02584ed2442007c50089cd05ce341433986550046277c7ed800a8047005c0e7848f0121007e00b8003003a073c0178015097a13b49108293159a2a9400f8ab112fa072a00fc017039e005400e804b003e1d6c55f4015802e005426e8026802b076400b801509b2009a00ac0150002) (ReplayFast.packedGroup 5 0xc6fa40079e0e000e00c8281003200dc0208e3b0006002c042804080070b0c1638207002e407c01d80390006001c1888008800f005c16182c7181e005400c82c7002e0b0c103823709b2006401d800300723f5c8f98b6f002e306c25a9137003a00c43ad920900a2001a00ac03b0011000e00c819300320b0c1638207002a05ac0eb80890eb611a400b91df046e43ac3888cfd0106035401a8051031a4114276847f048e00a40018048802f006401d8017244200bc013401780320b1c29984e301ee165c01c803b06221374822802f002e010c025824900a20114004404ba0fe0022022cae924a9010e00c82c7046632f401d80f701ae002408090ee808300640b5801a804f411c00c4015802a009a01ec019006e006a01dc193003100e60fa8018804b138400c402188ce055400cc041004200f402082930032010a003c54300da3e4c788843f1f2100067f7803d074a105c07b804f0cca000400386408003013c912804521fa000402990b4800300040278c4f004a13b45168583082e456c07b803b244a169c29a8217008a0e94332875d1b82424c8db80f921fa027c01c804b05ba164c02a82d702fa35f202ac01b1bd217ec14c87690f6e3eac3f6403b809e489402290fd00aa42d2012c04f074a105c85c90fd0eba13746e092250076011433280f700a6027c01280390fc21902027c3a50b06105c38d8c4e80030e942c184170c5a0e9473583b10b06105c07b85a70b42013c18782fd0972456c07580010c81012e0ef804b0db9000617c80010051013e20b8583189e0e9438d89208093013c0244055870a014a00bc04d002d008e011804507b1012e19e804a80a710f423e4051887a406a001c3570005013e1d98002809b1174001404588b2000a01fc59d000500ee25c851c8073106403d4021807a010c005801a800b13a402180050081003600684dd0081003600684dd0009003626e8042800b08bc01e82c70a0a00141628171004200540138311001a012c29a84cb007e016c07e847902a2086a006c1710a0a00340f14005807646d426f8d7719de33a411782c704f605c4002850d0a0a01147858679007201342634021804200f2002c0050b3101360028098808b00142c44043800a26c2020c005052900f600284528077001404b4023874e000a006cae9188e06fa002c005001a006c149806e800b008c00283c9000a002c4d940238d0a00160068023000a00f401d864e807b03c405b403b929e37d4011c00d000a007c011803b0016484c0258ca50016209c063838905c100ee9098023007a40643528fb10ada007c02580412132031c8ff9025071242dc48f4023803e))) (q (q (ReplayFast.packedGroup 4 0x17c02d83951b6a0fe2005c00b088e0e64085802104e9008e01e823b0045009e336873c804300fc026401b8096004c01a400f91a2006c468808480070a6401740018a2a000400a84bd205a0182000c0010a2a0a22000c299004e0004223801e8003016c01384a30a260e5400180070002008402783d7073a0b7401f873d001e019c01980628007017c02d8027092214542898397009e000c26181150cd6011439e4003872e013c02f805b092208ec2ba805d022a1324335867f0b86097400180471a6e010a02ec19b0085011602280478002001400880068047004424880470885003e33586750fc6185c0078022804f144c14c806900320a4c013403980ba00e200ac015007300e402dc05b0121013602680328073017c01c402f852600ba00cc4e30031000e001821880d7000c54340698006290a033c00319490196001816c80c7000c0c440618006293202fc5af0031017684f801880b710dc00c40598b06006202bc0031675015600187ec80a7000c53d40518006291a027c00312c1012e0018b128093000c3f8404580062d22021c003114d01060018b468077000c52840398b36006201bc003124d00d60018b3e8063000c3e3402f800628d2014c0031509009e0018a8a803b10e400c401789ce006200ac27f0031002e00187c88013) (ReplayFast.packedGroup 3 0x16c15090590091001e000803d001a003c003802b053e00da003c001007a0a8402a40038036000400680568003000c0038001007a0a4c014400780ca0024001801f097a006400b85090b7e002c00a81230076066c003400b802a002a007c03904a9002e00f80170006019400485bf0016004c028400b803216fc2848017097a094c0cd8123000f043c05e801a80070a6401e4001801e001c01e8001002a000a000c03d0002007400f8491088e066c1cb800b1a6e19ac14c804f00b20452005c447033605f42be823b077a12a430d8fbc800300f40118011097a128c276800b004e00042be823b09221af42d6804f207e)) (q (ReplayFast.packedGroup 1 0xa640008065005a00f4150829300610006000803d0526014a000c0030026000401e802500d5000e0008003000a00940204005800a000e01e8003000e) (ReplayFast.packedGroup 0 0x7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27462 : (runProg 6 (evenMask 217) (s27462,get4 s27462 0) p27462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  intro h8 h15 h28 h30 h40 h48 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27462 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4998 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1128 u94 94),(R Z5391 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2240 u99 99),(R Z5837 u127 127),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3519,(R (R Z6783 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z287,(R (R (R Z5084 u84 84) u90 90) u117 117),Z287,Z287⟩,⟨(R u76 Z1439 76),(R Z5513 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6062 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3803,(R Z6993 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u76 Z587 76),(R Z5208 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u126 Z2809 126),(R Z6294 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4302 u90 90),(R Z7298 u80 80),(R Z4302 u90 90),(R Z4302 u90 90)⟩⟩,⟨⟨Z885,(R (R Z5326 u90 90) u127 127),Z885,Z885⟩,⟨(R u71 Z2018 71),Z5705,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6512,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4922,Z7654,Z4922,Z4922⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5018,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1205 u8 8) u23 23),(R (R Z5408 u90 90) u117 117),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2276,(R Z5868 u127 127),Z2276,Z2276⟩,⟨Z3613,(R Z6829 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z325 71),(R Z5117 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5530 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2548 121),Z6138,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3840,(R (R Z7130 u28 28) u99 99),Z3840,Z3840⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5238,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5610 u48 48),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R Z2874 u117 117),(R Z6338 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z4396 u48 48) u93 93),(R (R Z7427 u80 80) u99 99),(R (R Z4396 u48 48) u93 93),(R (R Z4396 u48 48) u93 93)⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5342 u90 90),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u57 Z2099 57),(R Z5747 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3198 126),(R Z6558 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4942 u90 90),Z7793,(R Z4942 u90 90),(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5041 u48 48) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5978,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3677,Z6880,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z418 65),(R Z5159 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5552 u48 48) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2629,(R Z6196 u28 28),Z2629,Z2629⟩,⟨Z3884,Z7202,Z3884,Z3884⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5272,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u116 Z1858 116),(R Z5636 u48 48),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2947 57),Z6406,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4512 u127 127),Z7490,(R Z4512 u127 127),(R Z4512 u127 127)⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5359 u90 90) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5780,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,(R Z6632 u99 99),Z3337,Z3337⟩,(R Z4959 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5066 u48 48) u84 84),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1365 u28 28),(R Z5466 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2388 126),Z6016,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3732,(R Z6910 u99 99),Z3732,Z3732⟩⟩,⟨⟨Z484,(R (R Z5191 u84 84) u127 127),Z484,Z484⟩,⟨Z1718,(R (R Z5570 u48 48) u93 93),Z1718,Z1718⟩,⟨(R u116 Z2700 116),Z6244,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R (R Z4162 u48 48) u84 84),(R Z7253 u28 28),(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5307 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z5680 u48 48),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6454 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4716 u117 117),Z7563,(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩,⟨⟨Z1079,(R (R Z5375 u48 48) u90 90),Z1079,Z1079⟩,⟨Z2189,(R Z5807 u117 117),Z2189,Z2189⟩,⟨Z3417,Z6732,Z3417,Z3417⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5003,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1165 71),(R Z5395 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z5845 u48 48),Z2245,Z2245⟩,⟨Z3546,(R Z6790 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z291,(R Z5096 u84 84),Z291,Z291⟩,⟨(R u30 Z1450 30),(R (R Z5517 u93 93) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6086,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3818,Z7012,Z3818,Z3818⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5223 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1755,Z5592,Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z6308 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4318,Z7311,Z4318,Z4318⟩⟩,⟨⟨Z909,(R (R Z5330 u90 90) u93 93),Z909,Z909⟩,⟨(R u40 Z2042 40),Z5715,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z3059 121),Z6530,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4926,Z7701,Z4926,Z4926⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5023,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,(R (R Z5412 u90 90) u117 117),Z1212,Z1212⟩,⟨Z2280,Z5954,Z2280,Z2280⟩,⟨Z3635,(R (R Z6841 u28 28) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5126 u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,(R Z5537 u93 93),Z1557,Z1557⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6158,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3860,(R Z7154 u99 99),Z3860,Z3860⟩⟩,⟨⟨Z657,(R Z5243 u117 117),Z657,Z657⟩,⟨Z1818,(R Z5616 u127 127),Z1818,Z1818⟩,⟨Z2878,Z6358,Z2878,Z2878⟩,⟨(R Z4416 u93 93),(R (R Z7449 u28 28) u80 80),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩,⟨⟨Z961,(R Z5346 u90 90),Z961,Z961⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6570,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4946 u90 90),(R Z7820 u99 99),(R Z4946 u90 90),(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5050 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z5436 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z5986,Z2323,Z2323⟩,⟨Z3692,Z6888,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z431 65),(R Z5169 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,(R Z5557 u93 93),Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R Z6206 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4066 u93 93),(R Z7217 u28 28),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5283,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5647 u117 117),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2951 121),Z6414,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4594 u48 48),Z7504,(R Z4594 u48 48),(R Z4594 u48 48)⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5363 u90 90),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5785 u117 117) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,(R Z6650 u99 99),Z3352,Z3352⟩,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5072 u84 84) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1378,(R Z5488 u48 48),Z1378,Z1378⟩,⟨(R u126 Z2394 126),Z6028,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3763,(R Z6925 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z522 76),(R Z5196 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1726,(R Z5575 u93 93),Z1726,Z1726⟩,⟨(R u116 Z2709 116),(R Z6256 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨(R Z4200 u93 93),Z7259,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5312 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R Z5688 u48 48),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6466 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4908 u84 84),(R Z7581 u99 99),(R Z4908 u84 84),(R Z4908 u84 84)⟩⟩,⟨⟨(R u30 Z1093 30),(R Z5379 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2207,(R Z5817 u48 48),Z2207,Z2207⟩,⟨Z3472,(R Z6741 u99 99),Z3472,Z3472⟩,(R Z4984 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5008 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5399 u48 48) u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5850 u48 48),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3564,Z6798,Z3564,Z3564⟩⟩,⟨⟨Z295,(R (R Z5107 u84 84) u93 93),Z295,Z295⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5521 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2509 57),(R Z6110 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3826,(R Z7046 u99 99),Z3826,Z3826⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5228 u48 48) u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1759,Z5599,Z1759,Z1759⟩,⟨Z2827,(R Z6316 u80 80),Z2827,Z2827⟩,⟨Z4346,(R (R Z7355 u28 28) u99 99),Z4346,Z4346⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u48 48),Z5729,(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u48 48),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u48 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6538 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4931,(R (R Z7748 u28 28) u99 99),Z4931,Z4931⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5033,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1224,(R (R Z5416 u90 90) u127 127),Z1224,Z1224⟩,⟨(R u76 Z2284 76),Z5962,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3645,Z6848,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z366 71),(R Z5146 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1584,(R Z5543 u93 93),Z1584,Z1584⟩,⟨(R u116 Z2589 116),Z6178,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3864,Z7179,Z3864,Z3864⟩⟩,⟨⟨Z683,Z5247,Z683,Z683⟩,⟨(R u40 Z1823 40),(R Z5625 u48 48),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u116 Z2911 116),Z6366,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4440,(R (R Z7461 u80 80) u99 99),Z4440,Z4440⟩⟩,⟨⟨(R Z968 u84 84),(R Z5350 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),(R (R Z5770 u48 48) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,Z6586,Z3317,Z3317⟩,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5057 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5440,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2344,Z5994,Z2344,Z2344⟩,⟨Z3710,Z6892,Z3710,Z3710⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5176 u48 48) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1692 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),Z6222,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨(R Z4094 u48 48),(R Z7238 u28 28),(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5292 u48 48),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5656 u48 48),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2955 121),(R Z6424 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4622 u48 48),(R (R Z7524 u28 28) u99 99),(R Z4622 u48 48),(R Z4622 u48 48)⟩⟩,⟨⟨Z1050,(R Z5367 u90 90),Z1050,Z1050⟩,⟨Z2173,Z5793,Z2173,Z2173⟩,⟨Z3359,Z6690,Z3359,Z3359⟩,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5076 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1386,(R Z5498 u127 127),Z1386,Z1386⟩,⟨(R u15 Z2417 15),Z6040,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3780,(R (R Z6936 u28 28) u80 80),Z3780,Z3780⟩⟩,⟨⟨(R Z545 u79 79),(R Z5200 u90 90),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1736,(R Z5579 u93 93),Z1736,Z1736⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6264,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7265 u99 99),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5316 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1956,(R (R Z5692 u48 48) u127 127),Z1956,Z1956⟩,⟨(R u57 Z3021 57),Z6484,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4912 u84 84),(R (R Z7590 u28 28) u99 99),(R Z4912 u84 84),(R Z4912 u84 84)⟩⟩,⟨⟨Z1114,(R (R Z5383 u48 48) u90 90),Z1114,Z1114⟩,⟨Z2221,(R Z5821 u48 48),Z2221,Z2221⟩,⟨Z3500,Z6751,Z3500,Z3500⟩,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5013,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,(R (R Z5404 u90 90) u117 117),Z1195,Z1195⟩,⟨(R u76 Z2272 76),(R Z5863 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3572,(R Z6808 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5525 u48 48) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2535 121),Z6126,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3830,(R Z7078 u80 80),Z3830,Z3830⟩⟩,⟨⟨Z632,(R Z5232 u93 93),Z632,Z632⟩,⟨Z1763,Z5605,Z1763,Z1763⟩,⟨(R (R Z2850 u23 23) u39 39),(R (R Z6324 u80 80) u99 99),(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,⟨Z4362,(R Z7402 u80 80),Z4362,Z4362⟩⟩,⟨⟨Z919,(R (R Z5338 u90 90) u93 93),Z919,Z919⟩,⟨(R u57 Z2089 57),(R Z5736 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3117 116),(R Z6546 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4938 u90 90) u93 93),(R Z7769 u99 99),(R (R Z4938 u90 90) u93 93),(R (R Z4938 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5037 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1233 u84 84),(R Z5421 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2288 76),(R Z5970 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3656,Z6860,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z392 1),(R Z5152 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5548 u93 93),Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z6188,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3880,(R Z7194 u80 80),Z3880,Z3880⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5261 u48 48),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z1831 40),(R Z5632 u48 48),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2940 57),Z6386,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4486 u48 48),(R (R Z7471 u80 80) u99 99),(R Z4486 u48 48),(R Z4486 u48 48)⟩⟩,⟨⟨Z982,(R Z5354 u90 90),Z982,Z982⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨Z3323,Z6614,Z3323,Z3323⟩,Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5062 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1358,(R Z5447 u48 48),Z1358,Z1358⟩,⟨(R u126 Z2380 126),(R Z6004 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3718,Z6897,Z3718,Z3718⟩⟩,⟨⟨Z473,(R Z5184 u84 84),Z473,Z473⟩,⟨(R u65 Z1704 65),(R (R Z5566 u48 48) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),(R Z6234 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7244,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨Z1919,(R Z5665 u48 48),Z1919,Z1919⟩,⟨(R u121 Z2959 121),Z6438,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4662 u48 48),(R Z7539 u99 99),(R Z4662 u48 48),(R Z4662 u48 48)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5371 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2185,(R Z5800 u48 48),Z2185,Z2185⟩,⟨Z3378,Z6714,Z3378,Z3378⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z5080 u84 84) u90 90),Z267,Z267⟩,⟨Z1393,(R Z5509 u93 93),Z1393,Z1393⟩,⟨Z2438,Z6050,Z2438,Z2438⟩,⟨Z3786,Z6953,Z3786,Z3786⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5204 u90 90) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1743,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),Z6278,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4288 u48 48) u90 90),(R Z7274 u99 99),(R (R Z4288 u48 48) u90 90),(R (R Z4288 u48 48) u90 90)⟩⟩,⟨⟨Z875,(R Z5321 u90 90),Z875,Z875⟩,⟨(R Z1971 u104 104),(R Z5701 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3031 57),Z6502,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4917 u84 84) u117 117),(R Z7596 u28 28),(R (R Z4917 u84 84) u117 117),(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨(R Z1123 u94 94),(R Z5387 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2236 u99 99),(R Z5831 u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3508,(R Z6757 u99 99),Z3508,Z3508⟩,Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5000,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1158 71),(R Z5392 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2241 u99 99),(R Z5841 u48 48),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3521,(R Z6785 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z288,(R (R Z5085 u84 84) u90 90),Z288,Z288⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5514 u48 48) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2481,Z6068,Z2481,Z2481⟩,⟨Z3805,(R Z6995 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z588 76),Z5216,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1752,Z5588,Z1752,Z1752⟩,⟨(R u126 Z2812 126),(R Z6298 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4306 u90 90),(R Z7299 u80 80),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩,⟨⟨Z887,(R (R Z5327 u90 90) u93 93),Z887,Z887⟩,⟨(R u71 Z2019 71),(R Z5706 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z6518,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4923 u93 93),(R (R Z7690 u28 28) u99 99),(R Z4923 u93 93),(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5019,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5409 u90 90),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u76 Z2277 76),(R Z5869 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3620,(R Z6832 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z326 71),(R Z5118 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5531 u93 93) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2560,(R Z6142 u99 99),Z2560,Z2560⟩,⟨Z3854,Z7144,Z3854,Z3854⟩⟩,⟨⟨Z652,(R Z5240 u48 48),Z652,Z652⟩,⟨(R Z1789 u3 3),Z5611,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6340 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4406 u93 93) u117 117),(R Z7430 u80 80),(R (R Z4406 u93 93) u117 117),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5343 u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u57 Z2102 57),(R Z5748 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),(R Z6560 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4943 u90 90),(R Z7799 u99 99),(R Z4943 u90 90),(R Z4943 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5043 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1250 57),(R Z5429 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5980,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3689,Z6884,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5161 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5553 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2632,Z6198,Z2632,Z2632⟩,⟨Z3886,Z7203,Z3886,Z3886⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5275,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1859,(R (R Z5637 u48 48) u127 127),Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6408,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4548,(R Z7491 u28 28),Z4548,Z4548⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5360 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5781,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,(R Z6638 u99 99),Z3339,Z3339⟩,Z4961⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5067 u84 84),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1372,Z5471,Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6018,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3735,Z6916,Z3735,Z3735⟩⟩,⟨⟨(R Z491 u90 90),(R Z5193 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1720,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1720,Z1720⟩,⟨(R u116 Z2703 116),Z6248,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z4184 u84 84),(R Z7254 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5308 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5683 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2964 121),(R Z6456 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4904 u84 84),(R Z7568 u28 28),(R Z4904 u84 84),(R Z4904 u84 84)⟩⟩,⟨⟨(R u30 Z1081 30),(R Z5376 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2194,(R Z5810 u127 127),Z2194,Z2194⟩,⟨Z3420,(R Z6733 u80 80),Z3420,Z3420⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5004,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1167 71),(R (R Z5396 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R (R Z5846 u48 48) u127 127),Z2250,Z2250⟩,⟨Z3547,Z6793,Z3547,Z3547⟩⟩,⟨⟨Z292,(R (R Z5102 u84 84) u93 93),Z292,Z292⟩,⟨(R u30 Z1455 30),(R Z5518 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6098,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3821,(R Z7038 u80 80),Z3821,Z3821⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5224 u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1756,Z5595,Z1756,Z1756⟩,⟨(R u126 Z2818 126),(R (R Z6310 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4322,Z7316,Z4322,Z4322⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5331 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u40 (R (R Z2052 u8 8) u39 39) 40) u48 48),Z5723,(R (R u40 (R (R Z2052 u8 8) u39 39) 40) u48 48),(R (R u40 (R (R Z2052 u8 8) u39 39) 40) u48 48)⟩,⟨(R u121 Z3060 121),Z6532,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4927,(R Z7737 u28 28),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z35,Z5027,Z35,Z35⟩,⟨Z1217,(R (R Z5413 u90 90) u117 117),Z1217,Z1217⟩,⟨(R u76 Z2281 76),Z5956,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3641,(R Z6842 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5136 u84 84),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1560,(R (R Z5538 u93 93) u117 117),Z1560,Z1560⟩,⟨(R (R Z2584 u52 52) u58 58),Z6172,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3861,(R Z7155 u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u30 Z658 30),Z5244,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u40 Z1819 40),(R Z5618 u48 48),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u40 Z2888 40),Z6360,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R (R Z4418 u93 93) u127 127),(R Z7453 u80 80),(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z5347 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5764 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6574 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5051 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5437,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2334,Z5988,Z2334,Z2334⟩,⟨Z3696,Z6889,Z3696,Z3696⟩⟩,⟨⟨Z436,(R Z5170 u84 84),Z436,Z436⟩,⟨(R u1 Z1663 1),(R (R Z5559 u48 48) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),Z6212,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨(R Z4068 u93 93),(R Z7220 u99 99),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5285 u48 48),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1871,(R (R Z5649 u117 117) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4598,(R Z7512 u28 28),Z4598,Z4598⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5364 u90 90),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2164,(R Z5787 u127 127),Z2164,Z2164⟩,⟨Z3353,(R Z6652 u99 99),Z3353,Z3353⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5073 u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1379,(R (R Z5490 u48 48) u117 117),Z1379,Z1379⟩,⟨Z2396,Z6030,Z2396,Z2396⟩,⟨Z3775,Z6928,Z3775,Z3775⟩⟩,⟨⟨(R u76 Z523 76),(R Z5197 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1729,(R (R Z5576 u93 93) u127 127),Z1729,Z1729⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6258,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z4248,Z7261,Z4248,Z4248⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5313 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1937 40),(R (R Z5689 u48 48) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3018,(R Z6468 u99 99),Z3018,Z3018⟩,⟨(R Z4909 u84 84),Z7584,(R Z4909 u84 84),(R Z4909 u84 84)⟩⟩,⟨⟨Z1103,(R Z5380 u90 90),Z1103,Z1103⟩,⟨Z2210,(R Z5818 u48 48),Z2210,Z2210⟩,⟨Z3488,Z6744,Z3488,Z3488⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),(R (R Z5400 u48 48) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R (R Z5851 u48 48) u127 127),Z2269,Z2269⟩,⟨Z3568,(R Z6799 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z296,(R (R (R Z5108 u48 48) u84 84) u93 93),Z296,Z296⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5522 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6112 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3827,(R Z7058 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z599,(R Z5229 u93 93),Z599,Z599⟩,⟨Z1760,(R Z5601 u48 48),Z1760,Z1760⟩,⟨Z2830,(R Z6318 u80 80),Z2830,Z2830⟩,⟨Z4350,(R Z7358 u28 28),Z4350,Z4350⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5335 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u40 (R Z2056 u8 8) 40) u48 48),Z5730,(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R u40 (R Z2056 u8 8) 40) u48 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6540 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4935,(R (R Z7751 u28 28) u99 99),Z4935,Z4935⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1228,(R (R Z5417 u90 90) u127 127),Z1228,Z1228⟩,⟨Z2285,Z5964,Z2285,Z2285⟩,⟨Z3647,(R Z6849 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5148 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5544 u48 48) u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2590 116),Z6180,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3866,(R Z7191 u80 80),Z3866,Z3866⟩⟩,⟨⟨Z687,Z5248,Z687,Z687⟩,⟨(R u40 Z1825 40),Z5626,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2917 116),Z6370,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4442 u48 48),(R Z7465 u80 80),(R Z4442 u48 48),(R Z4442 u48 48)⟩⟩,⟨⟨Z971,(R (R Z5351 u90 90) u127 127),Z971,Z971⟩,⟨(R u121 Z2126 121),(R Z5771 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z6590,Z3318,Z3318⟩,(R (R Z4951 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5058 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨Z2345,Z5998,Z2345,Z2345⟩,⟨Z3712,Z6893,Z3712,Z3712⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5179 u84 84) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5563 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),Z6224,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4114,Z7239,Z4114,Z4114⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5296 u48 48),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5660,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2956 121),Z6426,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4644,(R Z7527 u28 28),Z4644,Z4644⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5368 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2177,(R Z5795 u127 127),Z2177,Z2177⟩,⟨Z3372,Z6698,Z3372,Z3372⟩,(R (R Z4972 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5077 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1387,(R Z5502 u127 127),Z1387,Z1387⟩,⟨Z2428,(R Z6042 u80 80),Z2428,Z2428⟩,⟨Z3782,(R (R Z6939 u80 80) u99 99),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5201 u48 48) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1739,(R (R Z5580 u93 93) u127 127),Z1739,Z1739⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6266 u99 99),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨(R Z4262 u90 90),Z7268,(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩,⟨⟨Z859,(R Z5317 u90 90),Z859,Z859⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4913 u84 84),(R Z7591 u28 28),(R Z4913 u84 84),(R Z4913 u84 84)⟩⟩,⟨⟨Z1115,(R Z5384 u90 90),Z1115,Z1115⟩,⟨Z2222,(R (R Z5822 u48 48) u127 127),Z2222,Z2222⟩,⟨Z3501,Z6753,Z3501,Z3501⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5014 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1197,(R Z5405 u90 90),Z1197,Z1197⟩,⟨Z2273,(R Z5864 u117 117),Z2273,Z2273⟩,⟨Z3574,(R Z6811 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5112 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5526 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2541 121),(R Z6130 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3833,(R Z7088 u99 99),Z3833,Z3833⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5233 u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1764,Z5606,Z1764,Z1764⟩,⟨Z2857,(R Z6326 u80 80),Z2857,Z2857⟩,⟨(R Z4370 u93 93),(R (R Z7404 u80 80) u99 99),(R Z4370 u93 93),(R Z4370 u93 93)⟩⟩,⟨⟨Z926,(R (R (R Z5339 u90 90) u93 93) u127 127),Z926,Z926⟩,⟨(R u57 Z2093 57),Z5741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u128 128),(R Z6548 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4939 u90 90),Z7775,(R Z4939 u90 90),(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5038 u48 48) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1239 57),(R (R Z5424 u48 48) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2289,(R Z5972 u80 80),Z2289,Z2289⟩,⟨Z3661,(R Z6865 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z395 1),(R Z5155 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1614,(R Z5549 u93 93),Z1614,Z1614⟩,⟨Z2611,Z6190,Z2611,Z2611⟩,⟨Z3881,(R (R Z7195 u80 80) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5267 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1833,(R Z5633 u48 48),Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z6390,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4490,(R (R Z7473 u80 80) u99 99),Z4490,Z4490⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5355 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨Z3326,Z6616,Z3326,Z3326⟩,Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5063 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1359,(R Z5450 u117 117),Z1359,Z1359⟩,⟨(R u126 Z2382 126),Z6006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3722,Z6898,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5187 u84 84) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1706 u99 99),(R (R Z5567 u48 48) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2695 116),(R Z6236 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R (R Z4134 u84 84) u93 93),(R Z7248 u28 28),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5302 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),(R Z5668 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4666 u48 48),(R Z7548 u99 99),(R Z4666 u48 48),(R Z4666 u48 48)⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5372 u90 90) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2186,(R (R Z5801 u48 48) u127 127),Z2186,Z2186⟩,⟨Z3380,Z6715,Z3380,Z3380⟩,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z5081 u48 48) u84 84) u90 90),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u76 Z1426 76),(R Z5510 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6054,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3787,(R Z6961 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z581 76),(R Z5205 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1744,(R Z5584 u93 93),Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z6280,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4294 u90 90),(R Z7277 u99 99),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩,⟨⟨Z877,(R Z5322 u90 90),Z877,Z877⟩,⟨(R Z1974 u104 104),(R Z5702 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3032 57),(R Z6506 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4919 u84 84),(R Z7614 u99 99),(R Z4919 u84 84),(R Z4919 u84 84)⟩⟩,⟨⟨(R Z1124 u94 94),(R Z5388 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2237 u99 99),(R Z5832 u117 117),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3509,Z6760,Z3509,Z3509⟩,Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5001 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1161 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R (R Z5842 u48 48) u127 127),Z2242,Z2242⟩,⟨Z3524,(R (R Z6786 u80 80) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z289,(R (R Z5086 u84 84) u90 90),Z289,Z289⟩,⟨(R u30 Z1448 30),(R Z5515 u93 93),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6070,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3806,(R Z6997 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u76 Z592 76),(R Z5221 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1753,Z5589,Z1753,Z1753⟩,⟨(R u126 Z2813 126),(R Z6300 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4308 u90 90),(R (R Z7300 u80 80) u99 99),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩,⟨⟨Z889,(R (R Z5328 u90 90) u93 93),Z889,Z889⟩,⟨(R u71 Z2023 71),(R Z5710 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6522,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4924,(R Z7693 u28 28),Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5020 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1207 u8 8) u23 23),(R Z5410 u90 90),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨(R u76 Z2278 76),(R (R Z5871 u117 117) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3632,Z6835,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z328 71),(R Z5121 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,(R Z5534 u93 93),Z1553,Z1553⟩,⟨Z2570,Z6146,Z2570,Z2570⟩,⟨Z3858,(R Z7145 u99 99),Z3858,Z3858⟩⟩,⟨⟨Z653,Z5241,Z653,Z653⟩,⟨(R (R Z1790 u3 3) u39 39),Z5612,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z2876 u127 127),(R Z6348 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7436 u80 80),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨Z954,(R Z5344 u90 90),Z954,Z954⟩,⟨(R u121 Z2112 121),(R Z5752 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R Z6566 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4944 u90 90),(R Z7800 u99 99),(R Z4944 u90 90),(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5044,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1251 57),Z5431,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5982,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3690,Z6885,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z424 65),(R Z5163 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5554 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z6200,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4060 u90 90),(R Z7208 u99 99),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5276 u127 127),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u116 Z1860 116),(R Z5642 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2949 121),(R Z6410 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4562 u48 48),(R Z7494 u99 99),(R Z4562 u48 48),(R Z4562 u48 48)⟩⟩,⟨⟨Z1023,(R Z5361 u90 90),Z1023,Z1023⟩,⟨(R Z2160 u58 58),(R Z5782 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,(R Z6642 u99 99),Z3341,Z3341⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z5070 u84 84),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3738,Z6920,Z3738,Z3738⟩⟩,⟨⟨Z493,(R (R Z5194 u90 90) u93 93),Z493,Z493⟩,⟨Z1723,(R (R Z5573 u93 93) u117 117),Z1723,Z1723⟩,⟨(R u116 Z2704 116),Z6252,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨(R Z4192 u90 90),Z7257,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5309 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1925 40),Z5685,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6460,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4905 u84 84) u90 90),Z7572,(R (R Z4905 u84 84) u90 90),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨Z1082,(R Z5377 u90 90),Z1082,Z1082⟩,⟨Z2196,(R (R Z5813 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3427,(R Z6738 u28 28),Z3427,Z3427⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5005 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),(R (R Z5397 u48 48) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,(R (R Z5847 u48 48) u117 117),Z2256,Z2256⟩,⟨Z3550,Z6794,Z3550,Z3550⟩⟩,⟨⟨Z293,(R (R Z5103 u84 84) u93 93),Z293,Z293⟩,⟨Z1461,(R Z5519 u93 93),Z1461,Z1461⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6102,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3823,Z7042,Z3823,Z3823⟩⟩,⟨⟨(R u76 Z596 76),(R Z5225 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1757,(R Z5597 u127 127),Z1757,Z1757⟩,⟨Z2825,(R (R Z6312 u28 28) u80 80),Z2825,Z2825⟩,⟨Z4334,(R Z7322 u28 28),Z4334,Z4334⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5332 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z5725 u48 48),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z3071,(R Z6534 u28 28),Z3071,Z3071⟩,⟨Z4929,(R (R Z7741 u28 28) u99 99),Z4929,Z4929⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5029 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1222,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1222,Z1222⟩,⟨Z2282,Z5958,Z2282,Z2282⟩,⟨Z3642,(R Z6844 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z361 71),(R Z5139 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1566,(R Z5540 u93 93),Z1566,Z1566⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6174 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3862,Z7169,Z3862,Z3862⟩⟩,⟨⟨Z663,Z5245,Z663,Z663⟩,⟨Z1820,Z5619,Z1820,Z1820⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6362 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4422,(R (R Z7454 u80 80) u99 99),Z4422,Z4422⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5348 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),Z5766,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6576 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5052 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1293 30),Z5438,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2336,(R Z5990 u28 28),Z2336,Z2336⟩,⟨Z3707,Z6890,Z3707,Z3707⟩⟩,⟨⟨Z440,(R (R Z5172 u48 48) u84 84),Z440,Z440⟩,⟨(R u1 Z1666 1),(R Z5560 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z6218,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4082,Z7229,Z4082,Z4082⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5288 u117 117),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1879,(R Z5651 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6418,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4602,(R Z7515 u99 99),Z4602,Z4602⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5365 u90 90),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2167,Z5791,Z2167,Z2167⟩,⟨Z3355,Z6670,Z3355,Z3355⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1381,(R Z5492 u48 48),Z1381,Z1381⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3776,Z6931,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z529 76),(R Z5198 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1734,(R (R Z5577 u93 93) u117 117),Z1734,Z1734⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6260,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨(R Z4254 u90 90),Z7262,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5314 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5690 u48 48),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z6472,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4910 u84 84),(R Z7588 u28 28),(R Z4910 u84 84),(R Z4910 u84 84)⟩⟩,⟨⟨Z1105,(R (R Z5381 u90 90) u127 127),Z1105,Z1105⟩,⟨Z2212,(R (R Z5819 u48 48) u117 117),Z2212,Z2212⟩,⟨Z3489,(R Z6749 u80 80),Z3489,Z3489⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5011 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),(R (R Z5401 u48 48) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2270,(R (R Z5852 u48 48) u127 127),Z2270,Z2270⟩,⟨Z3569,Z6802,Z3569,Z3569⟩⟩,⟨⟨Z297,(R (R Z5109 u84 84) u93 93),Z297,Z297⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5523 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2515 57),Z6114,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3828,Z7064,Z3828,Z3828⟩⟩,⟨⟨Z609,(R Z5230 u93 93),Z609,Z609⟩,⟨Z1761,Z5602,Z1761,Z1761⟩,⟨Z2836,(R Z6320 u80 80),Z2836,Z2836⟩,⟨(R Z4354 u117 117),Z7366,(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R Z5731 u127 127),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6542 u28 28) u99 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4936 u127 127),(R Z7763 u28 28),(R Z4936 u127 127),(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5035 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1229 u84 84),(R Z5418 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2286 76),Z5966,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3649,(R Z6856 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z387,(R (R Z5150 u48 48) u84 84),Z387,Z387⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5546 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2598 116),Z6182,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3868,(R (R Z7192 u28 28) u80 80),Z3868,Z3868⟩⟩,⟨⟨Z696,(R Z5251 u48 48),Z696,Z696⟩,⟨Z1827,Z5629,Z1827,Z1827⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6374 u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4446,(R Z7467 u80 80),Z4446,Z4446⟩⟩,⟨⟨Z973,(R Z5352 u90 90),Z973,Z973⟩,⟨(R u121 Z2128 121),(R Z5772 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6592,Z3319,Z3319⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨Z87,(R (R Z5059 u84 84) u93 93),Z87,Z87⟩,⟨Z1352,Z5443,Z1352,Z1352⟩,⟨Z2346,Z6000,Z2346,Z2346⟩,⟨Z3713,(R Z6894 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z467 76),(R Z5181 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1695 65),(R Z5564 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2665 u99 99),Z6230,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4116,Z7240,Z4116,Z4116⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5297 u48 48) u127 127),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1898,Z5661,Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z6428,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4650 u48 48),(R Z7528 u28 28),(R Z4650 u48 48),(R Z4650 u48 48)⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5369 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2180,(R Z5796 u48 48),Z2180,Z2180⟩,⟨Z3373,Z6706,Z3373,Z3373⟩,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5078 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1390,(R (R Z5505 u117 117) u127 127),Z1390,Z1390⟩,⟨Z2429,(R Z6044 u80 80),Z2429,Z2429⟩,⟨Z3783,(R Z6942 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z575 76),(R Z5202 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1740,(R (R Z5581 u93 93) u117 117),Z1740,Z1740⟩,⟨Z2735,(R Z6268 u99 99),Z2735,Z2735⟩,⟨(R Z4266 u90 90),Z7269,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z864,(R Z5319 u90 90),Z864,Z864⟩,⟨Z1968,(R Z5698 u117 117),Z1968,Z1968⟩,⟨(R u57 Z3029 57),Z6498,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4914 u48 48) u84 84),(R Z7593 u28 28),(R (R Z4914 u48 48) u84 84),(R (R Z4914 u48 48) u84 84)⟩⟩,⟨⟨Z1118,(R Z5385 u90 90),Z1118,Z1118⟩,⟨Z2228,(R Z5828 u117 117),Z2228,Z2228⟩,⟨Z3505,(R Z6754 u28 28),Z3505,Z3505⟩,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5016,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1200,(R Z5406 u90 90),Z1200,Z1200⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,⟨Z3579,Z6814,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z321 71),(R Z5115 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5528 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2542 121),(R Z6132 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3835,(R Z7097 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5234 u93 93) u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1773,(R Z5607 u127 127),Z1773,Z1773⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6328 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4374 u93 93),(R (R Z7413 u28 28) u80 80),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5340 u90 90),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u57 Z2095 57),(R Z5742 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6554 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4940 u90 90),(R Z7778 u99 99),(R Z4940 u90 90),(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5039 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1242 57),(R Z5425 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3663,(R Z6866 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5156 u84 84) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1637,(R (R Z5550 u93 93) u127 127),Z1637,Z1637⟩,⟨Z2613,Z6192,Z2613,Z2613⟩,⟨Z3882,(R Z7198 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R Z703 u94 94),(R Z5270 u48 48),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 Z1836 40),(R (R Z5634 u48 48) u117 117),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z2945 57),Z6398,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4494,(R Z7485 u80 80),Z4494,Z4494⟩⟩,⟨⟨(R Z993 u52 52),(R (R Z5356 u48 48) u90 90),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2145,(R Z5778 u127 127),Z2145,Z2145⟩,⟨Z3327,Z6626,Z3327,Z3327⟩,Z4956⟩⟩,⟨⟨⟨Z141,(R Z5064 u84 84),Z141,Z141⟩,⟨(R Z1363 u28 28),Z5452,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2384 126),Z6008,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3725,Z6900,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5188 u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1712,(R (R (R Z5568 u48 48) u93 93) u117 117),Z1712,Z1712⟩,⟨(R u116 Z2697 116),Z6238,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R Z4138 u84 84),(R Z7249 u28 28),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),Z5304,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),Z5670,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),Z6450,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4674,(R Z7549 u99 99),Z4674,Z4674⟩⟩,⟨⟨Z1076,(R Z5373 u90 90),Z1076,Z1076⟩,⟨Z2187,Z5802,Z2187,Z2187⟩,⟨Z3413,(R Z6716 u80 80),Z3413,Z3413⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5082 u84 84) u90 90),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1427,(R Z5511 u93 93),Z1427,Z1427⟩,⟨(R (R Z2451 u79 79) u127 127),Z6056,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3789,Z6976,Z3789,Z3789⟩⟩,⟨⟨(R u76 Z582 76),(R Z5206 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1746,(R (R Z5585 u93 93) u127 127),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z6284,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4298 u90 90) u117 117),Z7289,(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨Z879,(R (R Z5323 u90 90) u117 117),Z879,Z879⟩,⟨Z1975,(R Z5703 u117 117),Z1975,Z1975⟩,⟨(R u57 Z3033 57),(R Z6508 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4920 u84 84) u127 127),(R Z7615 u99 99),(R (R Z4920 u84 84) u127 127),(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨(R Z1126 u94 94),(R (R Z5389 u90 90) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,(R Z5833 u117 117),Z2238,Z2238⟩,⟨Z3512,(R Z6764 u80 80),Z3512,Z3512⟩,(R Z4995 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1163 71),(R Z5394 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R Z5844 u48 48),Z2244,Z2244⟩,⟨Z3545,(R Z6789 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z290,(R (R (R Z5087 u84 84) u90 90) u127 127),Z290,Z290⟩,⟨(R u30 Z1449 30),(R Z5516 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6074 u99 99),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3808,(R Z6998 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5222 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1754,(R Z5591 u48 48),Z1754,Z1754⟩,⟨(R u126 Z2815 126),(R Z6304 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4310 u90 90) u127 127),(R Z7303 u80 80),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨Z897,(R (R Z5329 u90 90) u93 93),Z897,Z897⟩,⟨(R (R Z2024 u99 99) u104 104),Z5714,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3058 121),Z6524,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4925,(R Z7698 u99 99),Z4925,Z4925⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5022 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R (R Z5411 u90 90) u127 127),Z1210,Z1210⟩,⟨Z2279,(R Z5872 u127 127),Z2279,Z2279⟩,⟨Z3633,(R Z6840 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5123 u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1554,(R (R Z5535 u48 48) u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6154,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3859,Z7146,Z3859,Z3859⟩⟩,⟨⟨Z654,Z5242,Z654,Z654⟩,⟨(R (R Z1791 u3 3) u39 39),Z5614,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6350,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4414 u93 93),(R (R Z7437 u80 80) u99 99),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩,⟨⟨Z958,(R (R Z5345 u48 48) u90 90),Z958,Z958⟩,⟨(R u121 Z2115 121),(R Z5754 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),(R Z6568 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R (R Z4945 u48 48) u90 90),Z7804,(R (R Z4945 u48 48) u90 90),(R (R Z4945 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5046 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),Z5432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5984,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3691,(R Z6886 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5164 u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5555 u93 93) u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6202,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4062,Z7216,Z4062,Z4062⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5279,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u116 Z1864 116),Z5644,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2950 121),(R Z6412 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4584,Z7497,Z4584,Z4584⟩⟩,⟨⟨Z1032,(R (R Z5362 u90 90) u127 127),Z1032,Z1032⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5783 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R Z6644 u99 99),Z3351,Z3351⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5071 u84 84),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1375,(R Z5480 u127 127),Z1375,Z1375⟩,⟨(R u126 Z2393 126),Z6026,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3756,(R Z6922 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5195 u90 90),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1724,(R Z5574 u93 93),Z1724,Z1724⟩,⟨(R u116 Z2706 116),(R Z6254 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z4194,(R Z7258 u99 99),Z4194,Z4194⟩⟩,⟨⟨(R u65 Z847 65),(R Z5311 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1928 40),(R Z5686 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6462,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4907 u84 84) u93 93),(R Z7578 u28 28),(R (R Z4907 u84 84) u93 93),(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨Z1088,(R (R Z5378 u90 90) u117 117),Z1088,Z1088⟩,⟨Z2198,(R Z5816 u127 127),Z2198,Z2198⟩,⟨Z3469,Z6740,Z3469,Z3469⟩,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5007,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),(R (R Z5398 u48 48) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z5848 u48 48) u117 117),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3551,(R Z6796 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z294,(R (R Z5104 u84 84) u93 93),Z294,Z294⟩,⟨(R Z1473 u61 61),(R (R Z5520 u93 93) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2507,Z6108,Z2507,Z2507⟩,⟨Z3824,Z7044,Z3824,Z3824⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5227 u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1758,Z5598,Z1758,Z1758⟩,⟨Z2826,(R Z6314 u80 80),Z2826,Z2826⟩,⟨(R Z4342 u48 48),Z7339,(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),(R Z5728 u117 117),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6536 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4930 u48 48),(R Z7742 u28 28),(R Z4930 u48 48),(R Z4930 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5031,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1223,(R Z5415 u90 90),Z1223,Z1223⟩,⟨(R u76 Z2283 76),Z5960,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3644,(R Z6845 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5141 u48 48) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u15 Z1569 15),(R (R Z5541 u93 93) u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6176 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3863,(R Z7173 u80 80),Z3863,Z3863⟩⟩,⟨⟨(R u30 Z666 30),(R Z5246 u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1822,Z5622,Z1822,Z1822⟩,⟨(R u116 Z2905 116),(R Z6364 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4434,(R Z7457 u80 80),Z4434,Z4434⟩⟩,⟨⟨(R Z967 u84 84),(R Z5349 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5768 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6580,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4949 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5056 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1305 30),(R Z5439 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2342,(R Z5992 u28 28),Z2342,Z2342⟩,⟨Z3708,(R Z6891 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z459,(R (R (R Z5174 u48 48) u84 84) u117 117),Z459,Z459⟩,⟨(R u1 Z1672 1),(R Z5561 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),Z6220,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4086,Z7232,Z4086,Z4086⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5291 u127 127),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5652 u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2954 121),(R Z6422 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4610,Z7518,Z4610,Z4610⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5366 u48 48) u90 90),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2171,(R Z5792 u117 117),Z2171,Z2171⟩,⟨Z3357,Z6672,Z3357,Z3357⟩,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5075 u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1384,(R (R Z5493 u48 48) u127 127),Z1384,Z1384⟩,⟨Z2413,Z6034,Z2413,Z2413⟩,⟨Z3778,(R Z6935 u80 80),Z3778,Z3778⟩⟩,⟨⟨Z535,(R Z5199 u90 90),Z535,Z535⟩,⟨Z1735,(R Z5578 u93 93),Z1735,Z1735⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6262,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R (R Z4258 u90 90) u93 93),Z7264,(R (R Z4258 u90 90) u93 93),(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5315 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,(R Z5691 u48 48),Z1955,Z1955⟩,⟨(R u57 Z3020 57),Z6478,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4911 u84 84),(R Z7589 u28 28),(R Z4911 u84 84),(R Z4911 u84 84)⟩⟩,⟨⟨Z1108,(R Z5382 u90 90),Z1108,Z1108⟩,⟨Z2213,(R Z5820 u48 48),Z2213,Z2213⟩,⟨Z3498,Z6750,Z3498,Z3498⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5012,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1182,Z1182⟩,⟨Z2271,Z5860,Z2271,Z2271⟩,⟨Z3570,Z6807,Z3570,Z3570⟩⟩,⟨⟨Z298,(R (R Z5110 u84 84) u93 93),Z298,Z298⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5524 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2518 57),Z6118,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3829,(R (R Z7072 u28 28) u80 80),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5231 u93 93) u117 117),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1762,(R Z5604 u117 117),Z1762,Z1762⟩,⟨(R (R Z2848 u23 23) u39 39),(R (R Z6322 u80 80) u99 99),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z4358,(R Z7399 u80 80),Z4358,Z4358⟩⟩,⟨⟨Z917,(R (R Z5337 u90 90) u93 93),Z917,Z917⟩,⟨(R u57 Z2086 57),(R Z5732 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),(R (R Z6544 u28 28) u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4937 u90 90),(R Z7765 u28 28),(R Z4937 u90 90),(R Z4937 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5036 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1231 u84 84),(R Z5419 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2287 76),Z5968,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3651,Z6859,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z389 1),(R Z5151 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5547 u93 93) u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2599 116),Z6184,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3875,(R Z7193 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5258,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u40 Z1829 40),(R Z5631 u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2939 57),Z6378,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4450,(R (R Z7470 u80 80) u99 99),Z4450,Z4450⟩⟩,⟨⟨Z976,(R Z5353 u90 90),Z976,Z976⟩,⟨Z2131,(R (R Z5773 u48 48) u127 127),Z2131,Z2131⟩,⟨Z3321,(R Z6602 u99 99),Z3321,Z3321⟩,Z4953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1355,Z5446,Z1355,Z1355⟩,⟨(R u126 Z2377 126),(R Z6002 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3716,Z6895,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5182 u84 84) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1703 65),(R (R Z5565 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),Z6232,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4118 u127 127),(R Z7241 u99 99),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),Z5300,(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨Z1902,(R Z5662 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2958 121),Z6434,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4654 u48 48),Z7535,(R Z4654 u48 48),(R Z4654 u48 48)⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5370 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2183,(R Z5799 u48 48),Z2183,Z2183⟩,⟨Z3375,Z6713,Z3375,Z3375⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z5079 u84 84) u90 90),Z247,Z247⟩,⟨Z1391,(R Z5508 u127 127),Z1391,Z1391⟩,⟨Z2432,Z6046,Z2432,Z2432⟩,⟨Z3784,(R Z6945 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u76 Z576 76),(R Z5203 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1741,(R (R Z5582 u93 93) u117 117),Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),Z6272,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4286 u48 48) u90 90),Z7271,(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩,⟨⟨Z873,(R (R Z5320 u48 48) u90 90),Z873,Z873⟩,⟨Z1969,Z5699,Z1969,Z1969⟩,⟨(R u57 Z3030 57),Z6500,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4915 u84 84),(R Z7594 u28 28),(R Z4915 u84 84),(R Z4915 u84 84)⟩⟩,⟨⟨Z1121,(R (R Z5386 u90 90) u117 117),Z1121,Z1121⟩,⟨Z2234,Z5829,Z2234,Z2234⟩,⟨Z3506,Z6756,Z3506,Z3506⟩,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5017 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R Z5407 u90 90) u127 127),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R u76 Z2275 76),(R Z5867 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3591,Z6828,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z322 71),(R Z5116 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5529 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2547 121),Z6136,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3837,(R Z7100 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R Z650 u93 93),Z5236,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5608,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6334 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4394 u48 48) u93 93),(R (R Z7416 u80 80) u99 99),(R (R Z4394 u48 48) u93 93),(R (R Z4394 u48 48) u93 93)⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5341 u90 90),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u57 Z2097 57),Z5745,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3197 126),(R Z6556 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4941 u90 90),(R Z7781 u99 99),(R Z4941 u90 90),(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5040 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1244 57),(R Z5426 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3672,Z6878,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5158 u48 48) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5551 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2625,(R Z6194 u28 28),Z2625,Z2625⟩,⟨Z3883,(R Z7201 u80 80),Z3883,Z3883⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5271,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1842 u52 52),(R Z5635 u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2946 57),Z6404,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4502,(R Z7487 u80 80),Z4502,Z4502⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5357 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2151,(R Z5779 u117 117),Z2151,Z2151⟩,⟨Z3335,(R Z6630 u99 99),Z3335,Z3335⟩,Z4958⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5065 u84 84),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1364 u28 28),Z5462,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),Z6014,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3729,Z6906,Z3729,Z3729⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1713,(R (R Z5569 u48 48) u93 93),Z1713,Z1713⟩,⟨(R u116 Z2698 116),Z6240,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨(R Z4154 u84 84),(R (R Z7250 u28 28) u99 99),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5306 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),(R Z5673 u48 48),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4682,Z7561,Z4682,Z4682⟩⟩,⟨⟨Z1077,(R Z5374 u90 90),Z1077,Z1077⟩,⟨Z2188,Z5804,Z2188,Z2188⟩,⟨Z3415,Z6731,Z3415,Z3415⟩,(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5083 u84 84) u90 90),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u76 Z1430 76),(R Z5512 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6058,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3792,Z6981,Z3792,Z3792⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5207 u90 90) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1749,(R (R Z5586 u93 93) u127 127),Z1749,Z1749⟩,⟨(R Z2745 u61 61),Z6292,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z4300 u90 90) u117 117),(R (R Z7297 u28 28) u80 80),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨Z882,(R Z5324 u90 90),Z882,Z882⟩,⟨(R Z1976 u104 104),(R (R Z5704 u117 117) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3034 57),Z6510,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4921 u90 90),Z7627,(R Z4921 u90 90),(R Z4921 u90 90)⟩⟩,⟨⟨(R Z1127 u94 94),(R (R Z5390 u48 48) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2239 u99 99),(R Z5836 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3517,(R Z6769 u28 28),Z3517,Z3517⟩,Z4997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27462 ok27462)
