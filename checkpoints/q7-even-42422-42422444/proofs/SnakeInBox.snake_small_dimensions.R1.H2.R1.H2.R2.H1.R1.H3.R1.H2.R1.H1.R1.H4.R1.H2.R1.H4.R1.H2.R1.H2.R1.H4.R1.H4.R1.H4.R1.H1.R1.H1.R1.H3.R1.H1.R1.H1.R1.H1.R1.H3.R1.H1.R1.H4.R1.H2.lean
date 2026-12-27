import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s33136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965106901044) (lf 57349) (lf 57349)) (node (lf 4362346527) (lf 8043600170231632674868) (lf 4362346527) (lf 4362346527)) (node (lf 14161600707) (lf 891787499989942280) (lf 14161600707) (lf 14161600707)) (lf 135805726941383)) (node (node (lf 221195) (lf 109958679560203) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 900819986804178998) (lf 15503581351) (lf 15503581351)) (node (lf 58829979607107) (lf 720657311219318804) (lf 58829979607107) (lf 58829979607107)) (lf 62129386946608)) (node (node (lf 14026940557) (lf 94566053412888) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1026937269984591936) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 828759099599880230) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195157)) (node (node (lf 18143619751945) (lf 837755300651417628) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 8634112170965712289876) (lf 101717107957927) (lf 101717107957927)) (lf 1794139) (lf 3187075))) (node (node (node (lf 1597573) (lf 100064618528822) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 900818887292551220) (lf 1335331) (lf 1335331)) (node (lf 15369674957) (lf 7674512144379207122956) (lf 15369674957) (lf 15369674957)) (lf 66528037642341)) (node (node (lf 112711552868493) (lf 126452897726550) (lf 112711552868493) (lf 112711552868493)) (node (lf 101166882275492) (lf 981884780365398070) (lf 101166882275492) (lf 101166882275492)) (node (lf 8634058124478226456714) (lf 7969741119849947774998) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147495)) (node (node (lf 12013707411) (lf 109955995140120) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 8043735289215570313288) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 972874283515314224) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 120409073885339) (lf 85769423863836) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 128650914381910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376054863) (lf 112159514787864))) (node (node (node (lf 1409392645) (lf 1035930178205564986) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 981883680853770292) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 7453178237092054122508) (lf 127007083520195) (lf 127007083520195)) (lf 130857656139978)) (node (node (lf 647199) (lf 119854821228555) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 1053942376416755766) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 8191327228716233981974) (lf 5436465223) (lf 5436465223)) (lf 1958111)) (node (node (lf 83418980732527781374738436) (lf 954875276826345496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 1035937872975020104) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 936857581124190278) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 88521223397525) (lf 7822239236948668891180) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816283967642) (lf 128650914431082) (lf 102816283967642) (lf 102816283967642)) (lf 7181475939) (lf 810733704162213916))) (node (node (node (lf 581639) (lf 125353654517824) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 1053941276905127988) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 828744804740546580) (lf 57729796874249) (lf 57729796874249)) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 128652189565034) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 981886980865081402) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966972615) (lf 828759099197227040) (lf 14966972615) (lf 14966972615)) (lf 3178761)) (node (node (lf 47832447000599) (lf 1035953265466703896) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 1035940071998275660) (lf 99517816152213) (lf 99517816152213)) (lf 5973385289) (lf 3244363)) (node (node (lf 6375596059) (lf 954857687056285740) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 828750301493461000) (lf 12819292335) (lf 12819292335)) (lf 6980149346) (lf 900814488306286603)))) (node (node (node (node (lf 548869) (lf 1053941278180196404) (lf 548869) (lf 548869)) (node (lf 2214830097) (lf 819754095744565300) (lf 2214830097) (lf 2214830097)) (node (lf 13758963907) (lf 972852293282758664) (lf 13758963907) (lf 13758963907)) (lf 1108016365720846534)) (node (node (lf 1269899) (lf 109960491892808) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 900819989085880374) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 6125039690877872898070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811091)) (node (node (lf 11879587985) (lf 1026919677798285336) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 7516897344) (lf 11879702699) (lf 11879702699)) (node (lf 114912656949392) (lf 891813892429758502) (lf 114912656949392) (lf 114912656949392)) (lf 3227927)) (node (node (lf 396334361072549908) (lf 1035913683047809052) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 135802102669479) (lf 1053958869091172436) (lf 135802102669479) (lf 135802102669479)) (lf 51683154083866) (lf 85770966892568))) (node (node (node (lf 1597575) (lf 100063074762763) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 8633977045384704884788) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964864194) (lf 8781316788803793485836) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 13282196226605860044872)) (node (node (lf 112711552966797) (lf 7516897291) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882259080) (lf 100063075024950) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921869) (lf 828759098526138390) (lf 44535388921869) (lf 44535388921869)) (lf 7986798647)) (node (node (lf 14161207443) (lf 125351036977176) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 954873080219074632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5906276434) (lf 108864000032838) (lf 5906276434) (lf 5906276434)) (lf 3211559)) (node (node (lf 8043618172539944263818) (lf 981870488727535644) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 1026940569324912730) (lf 34638576050203) (lf 34638576050203)) (lf 14967070879) (lf 9328836632))) (node (node (node (lf 10000343173) (lf 102262634921991) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 98963563397172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 7010483400919983849484) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1071985919098699946)) (node (node (lf 1187975) (lf 125352379449351) (lf 1187975) (lf 1187975)) (node (lf 8633859947400709554314) (lf 8412616119798322495546) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 828750302701420570) (lf 6375989323) (lf 6375989323)) (lf 16577847487)) (node (node (lf 99516339626117) (lf 1026937269984591896) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 109959216758856) (lf 12282388643) (lf 12282388643)) (node (lf 4353827965996922093590) (lf 936859780147445834) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3244351)) (node (node (lf 720662262378037388) (lf 819749698234925100) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244527) (lf 828743704423596040) (lf 35738356244527) (lf 35738356244527)) (lf 15504023779) (lf 954848892238331932))) (node (node (node (lf 1630343) (lf 9329049664) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 837769594302578742) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 6272586620770541846548) (lf 13490512009) (lf 13490512009)) (lf 16040943823)) (node (node (lf 2214731789) (lf 819740897712504856) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470564) (lf 1035930176930496570) (lf 96768634470564) (lf 96768634470564)) (node (lf 5436465229) (lf 999900283084193824) (lf 5436465229) (lf 5436465229)) (lf 3293449)) (node (node (lf 84023517546408279781031942) (lf 126451891093528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 828761849185206420) (lf 1026937269984608340) (lf 828761849185206420) (lf 828761849185206420)) (lf 48933972287513) (lf 3293521)) (node (node (lf 10805829787) (lf 94565516886060) (lf 10805829787) (lf 10805829787)) (node (lf 4362584112) (lf 720650714149552136) (lf 4362584112) (lf 4362584112)) (lf 15369781412) (lf 1035922481624170540)))) (node (node (node (node (lf 286739) (lf 98965107179572) (lf 286739) (lf 286739)) (node (lf 4362346513) (lf 837768494790950964) (lf 4362346513) (lf 4362346513)) (node (lf 15369609411) (lf 6051198665889813790732) (lf 15369609411) (lf 15369609411)) (lf 1108016365720617126)) (node (node (lf 42334217805837) (lf 981901276059746388) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 918834387595395126) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 7674566193072293806102) (lf 129206375243971) (lf 129206375243971)) (lf 2023651)) (node (node (lf 1204243) (lf 100059853537304) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 119854821228608) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 999900283486847014) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 85231410240267290920763402) (lf 8412616103305648078876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 119854284357718) (lf 135802505322663) (lf 135802505322663)) (lf 122610245001371) (lf 98965375057944))) (node (node (node (lf 1335443) (lf 100064887242806) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 918833287546896436) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964814980) (lf 6272568601973985820684) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 60480320979018)) (node (node (lf 7527046286980976582794) (lf 8053768203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 981884781841825846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5369339916) (lf 972878684648833046) (lf 5369339916) (lf 5369339916)) (lf 16577781943)) (node (node (lf 1220629) (lf 954873077803057176) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 109959216545864) (lf 11879686289) (lf 11879686289)) (node (lf 14295916693) (lf 114361558171728) (lf 14295916693) (lf 14295916693)) (lf 3326247)) (node (node (lf 18143888236565) (lf 1035913683719208988) (lf 18143888236565) (lf 18143888236565)) (node (lf 32438948806682) (lf 1053962167626055770) (lf 32438948806682) (lf 32438948806682)) (lf 6376005665) (lf 126452897726488))) (node (node (node (lf 11074117765) (lf 109960223064128) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 981883682330198068) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 7969732107153134878732) (lf 48933703852103) (lf 48933703852103)) (lf 62129856929839)) (node (node (lf 1302667) (lf 1053968765970890854) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 918836586618650682) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 828753601236353050) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 810733704834072708) (lf 119852807929880) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 6863008549520194945170) (lf 954875278705459276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 66526426882133) (lf 3162439)) (node (node (lf 87971467526284) (lf 900814490990870572) (lf 87971467526284) (lf 87971467526284)) (node (lf 34638576148527) (lf 5903633718300100444168) (lf 34638576148527) (lf 34638576148527)) (lf 15772475619) (lf 1035913685531148316))) (node (node (node (lf 79791760533807327459983364) (lf 918844284206678088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846928735012479320070) (lf 100061330014262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564335817) (lf 7969687075554907602964) (lf 14564335817) (lf 14564335817)) (lf 1076488969238724782)) (node (node (lf 3288473609) (lf 1035913683047514136) (lf 3288473609) (lf 3288473609)) (node (lf 96768634421388) (lf 981894675969933376) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843418185) (lf 8191327234213792120864) (lf 62127843418185) (lf 62127843418185)) (lf 3244301)) (node (node (lf 100066162565254) (lf 774704905868115996) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638307680295) (lf 116556286312532) (lf 34638307680295) (lf 34638307680295)) (lf 8120901657) (lf 3309929)) (node (node (lf 10671579287) (lf 981879284820557868) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 7969786148149640167432) (lf 1597507) (lf 1597507)) (lf 57731273252903) (lf 94566053412875)))) (node (node (node (node (lf 1106053) (lf 100064618348598) (lf 1106053) (lf 1106053)) (node (lf 10805821596) (lf 98963563216948) (lf 10805821596) (lf 10805821596)) (node (lf 13758963845) (lf 828743704692031500) (lf 13758963845) (lf 13758963845)) (lf 57731273498697)) (node (node (lf 81000834017453136196747268) (lf 116557293224020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879620745) (lf 8486457137089800208438) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 6272631657866327261206) (lf 129207314800843) (lf 129207314800843)) (lf 1859763)) (node (node (lf 1812127763) (lf 100063074762776) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8053981248) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 972868785957175334) (lf 6107586579) (lf 6107586579)) (lf 3293467)) (node (node (lf 102815008792731) (lf 954848888681562140) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 125351842578518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 120410617757850) (lf 102263909990424))) (node (node (node (lf 1089541) (lf 102263641784378) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 675616916899020812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411962059)) (node (node (lf 647185) (lf 1035947770391609434) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 1026920778652483638) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027432077) (lf 7969849206241004863510) (lf 14027432077) (lf 14027432077)) (lf 8121024600)) (node (node (lf 46731190542357) (lf 1035937872303685656) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 8486529204579442917448) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 7969930293024530235454) (lf 52232775720983) (lf 52232775720983)) (lf 3260715)) (node (node (lf 17594132414484) (lf 7379508371979579588652) (lf 17594132414484) (lf 17594132414484)) (node (lf 102816351084699) (lf 1053967665184194660) (lf 102816351084699) (lf 102816351084699)) (lf 6308888608) (lf 9329049624))) (node (node (node (lf 1351813) (lf 5771886603) (lf 1351813) (lf 1351813)) (node (lf 11611185285) (lf 1026919679140855860) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 7969786150348663422988) (lf 48933166964745) (lf 48933166964745)) (lf 13503521126143666995246)) (node (node (lf 1433735) (lf 126453166309478) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1026922976333447226) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 828753601639006240) (lf 16040730831) (lf 16040730831)) (lf 3252619)) (node (node (lf 7822230220957683957892) (lf 8053768216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 981896877006602316) (lf 29140413874196) (lf 29140413874196)) (lf 5973401625) (lf 3293511)) (node (node (lf 4228128799) (lf 954857684774584364) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 7969669054559328321544) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772442787) (lf 85769960259595))) (node (node (node (lf 13490004101) (lf 1035937874518523976) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 100063074844726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7305631310497920057364) (lf 1663051) (lf 1663051)) (lf 62129454063665)) (node (node (lf 5436219409) (lf 819749693805658136) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 954875276826345536) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 7969786163542802956324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244303)) (node (node (lf 48929945346069) (lf 819740898383806492) (lf 48929945346069) (lf 48929945346069)) (node (lf 65425170161687) (lf 981901275053113428) (lf 65425170161687) (lf 65425170161687)) (lf 1777876) (lf 3285391)) (node (node (lf 14966579351) (lf 1053936878858616876) (lf 14966579351) (lf 14966579351)) (node (lf 1663171) (lf 101164197412872) (lf 1663171) (lf 1663171)) (lf 4353927054535982596134) (lf 98965106720820))))) (node (node (node (node (node (lf 90117) (lf 981883684142137396) (lf 90117) (lf 90117)) (node (lf 18143888220177) (lf 8412535051706494795828) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235342531) (lf 7969930263337716285448) (lf 15235342531) (lf 15235342531)) (lf 135805726941351)) (node (node (lf 352267) (lf 109959216431111) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 8043681236124437119030) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 828753600833699860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947)) (node (node (lf 10805715081) (lf 900818886352863256) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1053958868151468096) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 7674638259462424887334) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277077)) (node (node (lf 48930482233365) (lf 900805692213428252) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091751) (lf 1035944470044786772) (lf 105015777091751) (lf 105015777091751)) (lf 52232909840411) (lf 3219847))) (node (node (node (lf 1138823) (lf 100061329932299) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 8043681235024925491252) (lf 2617548835) (lf 2617548835)) (node (lf 14295867525) (lf 7969660049559096819724) (lf 14295867525) (lf 14295867525)) (lf 62129454227529)) (node (node (lf 95118293049477) (lf 126450683002891) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768164659336) (lf 1026920777310191670) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058123378647646346) (lf 747680008495218710) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147479)) (node (node (lf 14161191059) (lf 116553870213144) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 8412670170690432434248) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 972881985465417790) (lf 14698569875) (lf 14698569875)) (lf 3227941)) (node (node (lf 120409073868947) (lf 85769960734748) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 8053981270) (lf 12416639157) (lf 12416639157)) (lf 6376054815) (lf 116557292929048))) (node (node (node (lf 2483134469) (lf 1053944576715079738) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 1026919677798563892) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007486189767) (lf 7969687071156861091852) (lf 127007486189767) (lf 127007486189767)) (lf 130857656139946)) (node (node (lf 647215) (lf 119856096542810) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 100063612108854) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 972859989864153110) (lf 6376005711) (lf 6376005711)) (lf 1958079)) (node (node (lf 99516339626131) (lf 112158239719448) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 1035937873511891016) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907479) (lf 8191327255104513048646) (lf 65427317907479) (lf 65427317907479)) (lf 3309873)) (node (node (lf 88521223397517) (lf 819749695953223724) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 5460866824533992112136) (lf 855786745484361882) (lf 855786745484361882)) (lf 7181492323) (lf 837755301926486044))) (node (node (node (lf 1122439) (lf 126452897726528) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 98964100481076) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 7969669061156398088212) (lf 57730333745161) (lf 57730333745161)) (lf 16040943847)) (node (node (lf 7600842271574581133446) (lf 9060679792) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 981886981401952314) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 7969786161343779700768) (lf 16040714439) (lf 16040714439)) (lf 3211529)) (node (node (lf 84022336846697872777953286) (lf 125351842578456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 1035940072535146572) (lf 101716973625493) (lf 101716973625493)) (lf 8120901717) (lf 3260747)) (node (node (lf 4228112407) (lf 981879282807259180) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 7305631303900850290696) (lf 860289795624386718) (lf 860289795624386718)) (lf 57181383442468) (lf 954857684640038919)))) (node (node (node (node (lf 155659) (lf 98963563118603) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 819754096281436212) (lf 4362346525) (lf 4362346525)) (node (lf 14295834819) (lf 5534689831825006821388) (lf 14295834819) (lf 14295834819)) (lf 1108016365720846502)) (node (node (lf 1400971) (lf 112158239719435) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 7822338321638029361206) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 6493974572352735019030) (lf 120410416455883) (lf 120410416455883)) (lf 811059)) (node (node (lf 14027071633) (lf 1053941275965161496) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 8053768256) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 909828290939273254) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 1269787) (lf 1053928081825726492) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 116556286525524) (lf 135802102669463) (lf 135802102669463)) (lf 50033282596890) (lf 85771235328024))) (node (node (node (lf 1204363) (lf 100064887177270) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 900818889037381684) (lf 11476967587) (lf 11476967587)) (node (lf 954875284611940484) (lf 5903633720499123699724) (lf 954875284611940484) (lf 954875284611940484)) (lf 1925227)) (node (node (lf 6346382602072256233604) (lf 9329049686) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 100063611895862) (lf 1400875) (lf 1400875)) (node (lf 5369339978) (lf 7969786155846221561878) (lf 5369339978) (lf 5369339978)) (lf 7986667575)) (node (node (lf 12013756563) (lf 128649974513688) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1026930672914841672) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216547348) (lf 1071965575314260038) (lf 48384216547348) (lf 48384216547348)) (lf 3227943)) (node (node (lf 8043618171440365453450) (lf 8486529180390187106332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 1026940569861783642) (lf 32439015923739) (lf 32439015923739)) (lf 122610177917086) (lf 119856096296984))) (node (node (node (lf 11074084997) (lf 102263642062906) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 98964100268084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 7453205258689818394636) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1957999)) (node (node (lf 1302673) (lf 125353386246244) (lf 1302673) (lf 1302673)) (node (lf 8633913991695816810634) (lf 900822187572265018) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 7010483408616565243930) (lf 7449731147) (lf 7449731147)) (lf 16577716415)) (node (node (lf 117108525670533) (lf 1035944469373550616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 954875276960628812) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 972888577166475338) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 87971467575444) (lf 837764096744439852) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356244511) (lf 7969660047360073564168) (lf 35738356244511) (lf 35738356244511)) (lf 15772459235) (lf 85771235803164))) (node (node (node (lf 1122313) (lf 9060679744) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 900819985864589366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 828747003763834900) (lf 119311039013063) (lf 119311039013063)) (lf 16040943791)) (node (node (lf 3288473613) (lf 900805692213133336) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 1053944575440011322) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434569) (lf 101165808025632) (lf 62127843434569) (lf 62127843434569)) (lf 3326217)) (node (node (lf 819742003734659206) (lf 128650914381848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517749035156) (lf 1035944469373567060) (lf 99517749035156) (lf 99517749035156)) (lf 66526426865689) (lf 3342673)) (node (node (lf 10805829783) (lf 94566053756972) (lf 10805829783) (lf 10805829783)) (node (lf 4362584096) (lf 7969732104954111623176) (lf 4362584096) (lf 4362584096)) (lf 1892455) (lf 94565516541963)))) (node (node (node (node (lf 548883) (lf 98964099989515) (lf 548883) (lf 548883)) (node (lf 87045020344130017658339344) (lf 900818886352961588) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369674947) (lf 6124985642184786214924) (lf 15369674947) (lf 15369674947)) (lf 9076870067985174806694)) (node (node (lf 80999653353768227677749252) (lf 1026937272601968724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 954863182332723254) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 7969714098252183502870) (lf 129207314784459) (lf 129207314784459)) (lf 2023635)) (node (node (lf 1543675923) (lf 900819985864507416) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 125352379449408) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 101166210678822) (lf 5839151171) (lf 5839151171)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 900805694897848348) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 119854821228630) (lf 135802505322647) (lf 135802505322647)) (lf 122060489244874) (lf 100064618266648))) (node (node (node (lf 1597587) (lf 102263641604154) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 918833288083767348) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964864132) (lf 6493929530858903093260) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 60480320978986)) (node (node (lf 7527046286980775231620) (lf 9329115222) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 981884782378696758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432139) (lf 999900282413105174) (lf 14027432139) (lf 14027432139)) (lf 66528373178456)) (node (node (lf 29139004465171) (lf 109956934729752) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318457409680) (lf 8486484168583169130568) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368533) (lf 999917876880851032) (lf 14564368533) (lf 14564368533)) (lf 3162411)) (node (node (lf 18143888236557) (lf 1035913684256079900) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276715) (lf 119854821408858) (lf 105015911276715) (lf 105015911276715)) (lf 5973352481) (lf 128651921014808))) (node (node (node (lf 1155205) (lf 109955995140107) (lf 1155205) (lf 1155205)) (node (lf 125905692565667) (lf 981883682867068980) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 828753600296828940) (lf 57729796874311) (lf 57729796874311)) (lf 62129856897071)) (node (node (lf 1433739) (lf 126452897808486) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 954865381355978810) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 7674638252865355120666) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 954848892909928580) (lf 125351037157400) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 954875279242330188) (lf 1482805) (lf 1482805)) (lf 48934106603545) (lf 3211591)) (node (node (lf 1302559) (lf 900814491527741484) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 6493929528659879837704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15504007363) (lf 1053928084040663068))) (node (node (node (lf 9740205138888510980100) (lf 109960223178824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 981884780365217846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399305) (lf 6272613642368306118676) (lf 14027399305) (lf 14027399305)) (lf 62129856913489)) (node (node (lf 5435957257) (lf 1053928081825431576) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1026930672914726976) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 972865487422292000) (lf 7583965261) (lf 7583965261)) (lf 3293453)) (node (node (lf 819742003734659206) (lf 8486313007608072929308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307680279) (lf 8412697198885266473044) (lf 34638307680279) (lf 34638307680279)) (lf 66526426767385) (lf 3162479)) (node (node (lf 12819095707) (lf 8486529189186280128556) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 891813890416492552) (lf 5033746499) (lf 5033746499)) (lf 56631493189671) (lf 94567329103916)))) (node (node (node (node (lf 1138821) (lf 100059853537291) (lf 1138821) (lf 1138821)) (node (lf 88521290514576) (lf 98964100087860) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369674953) (lf 7010429357724455305228) (lf 15369674953) (lf 15369674953)) (lf 66528037642343)) (node (node (lf 95117487743109) (lf 116557561659476) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 8634031089679745056822) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 6493992586751244533782) (lf 129207314768067) (lf 129207314768067)) (lf 1728691)) (node (node (lf 5570224147) (lf 100063611633688) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 918844282663174216) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 7969786166841337839658) (lf 14698586323) (lf 14698586323)) (lf 3178785)) (node (node (lf 120407194837147) (lf 954848890426392604) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 125352379449430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999919527894007962) (lf 9060220952))) (node (node (node (lf 872488965) (lf 981886982677020730) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 8486457135990288580660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 6272586616372495335436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962027)) (node (node (lf 253963) (lf 119856096477274) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 1035927977370370102) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260748) (lf 7969885235038023893014) (lf 114362968260748) (lf 114362968260748)) (lf 2023663)) (node (node (lf 46732801155093) (lf 1053952271081603096) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 1026930673720262728) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 972881980096708670) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 17594132414476) (lf 810742496698466348) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454634) (lf 125352379547748) (lf 104466155454634) (lf 104466155454634)) (lf 5906235424) (lf 9060679704))) (node (node (node (lf 73735) (lf 119855827861568) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 1035926877858742324) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 101164465848332) (lf 57729259986953) (lf 57729259986953)) (lf 110620845065368920025317422)) (node (node (lf 1695879) (lf 128652189499498) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 102262098280506) (lf 26391299309604) (lf 26391299309604)) (node (lf 13893198023) (lf 7305658338692754096160) (lf 13893198023) (lf 13893198023)) (lf 3260675)) (node (node (lf 954862087519248516) (lf 1026940568519524376) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3557064724) (lf 8486529206778466173004) (lf 3557064724) (lf 3557064724)) (lf 66526426882121) (lf 3342663)) (node (node (lf 6375612447) (lf 8043735273822407524396) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 8191029983444245594120) (lf 12819325111) (lf 12819325111)) (lf 8634112179769926238370) (lf 85771236081692))) (node (node (node (lf 13490069641) (lf 1053952273028038728) (lf 13490069641) (lf 13490069641)) (node (lf 12282290339) (lf 100063611715638) (lf 12282290339) (lf 12282290339)) (node (lf 58829040083011) (lf 7453205263087864905748) (lf 58829040083011) (lf 58829040083011)) (lf 62129789796432)) (node (node (lf 9731940489) (lf 954857684640038936) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 112158239719488) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 101166076461092) (lf 114912858317001) (lf 114912858317001)) (lf 3260687)) (node (node (lf 18143619768329) (lf 8486322014807327686684) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576742) (lf 8486529211176512684116) (lf 531458844581576742) (lf 531458844581576742)) (lf 14564360392) (lf 3309935)) (node (node (lf 14966841503) (lf 94566053969964) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 1071957875511640072) (lf 1728707) (lf 1728707)) (lf 131407143526599) (lf 900818890849321012))))) (node (node (node (node (node (lf 155653) (lf 1026919680415924276) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 8486322028001467220020) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 936823496263729160) (lf 14161633475) (lf 14161633475)) (lf 131407143297191)) (node (node (lf 614411) (lf 109960223457352) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 8486403093894271664182) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 972878684514615316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 11879456905) (lf 954862082686615576) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 116556286296128) (lf 7449468967) (lf 7449468967)) (node (lf 114912791199888) (lf 8781442903887011250214) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 48929945329673) (lf 981870486714056732) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 1035944470581657684) (lf 105015777091735) (lf 105015777091735)) (lf 50033349713947) (lf 98965106622475))) (node (node (node (lf 1204359) (lf 981884783385329718) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 8412616116499787612212) (lf 2885984291) (lf 2885984291)) (node (lf 15369609349) (lf 8191020978444014092300) (lf 15369609349) (lf 15369609349)) (lf 66527500738633)) (node (node (lf 112710479093893) (lf 7516897287) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166211170440) (lf 1035927976699150390) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634058124478159274122) (lf 6494019608349008805910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147447)) (node (node (lf 10403111059) (lf 5771886616) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 8486457146985404858440) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 972886383511928902) (lf 981901281160872082) (lf 981901281160872082)) (lf 3309861)) (node (node (lf 6862900449933387776138) (lf 8486484144393913319452) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416630964) (lf 8486529214475047567450) (lf 12416630964) (lf 12416630964)) (lf 52232909938767) (lf 116557561364504))) (node (node (node (lf 2483200005) (lf 102262098051083) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 1035926877187522612) (lf 55528894341157) (lf 55528894341157)) (node (lf 927851487757353094) (lf 6272613637970259607564) (lf 927851487757353094) (lf 927851487757353094)) (lf 130857655943338)) (node (node (lf 81605370723245044590002182) (lf 1035953267681312868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 102262634971194) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1071939182069088278) (lf 7449747535) (lf 7449747535)) (lf 1827007)) (node (node (lf 117108525670547) (lf 116554004594712) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 1053952271484534856) (lf 12148170899) (lf 12148170899)) (node (lf 4353854988144777773126) (lf 972886378143219782) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326257)) (node (node (lf 86322065875085) (lf 8633895976193365557292) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 5903588682303826657288) (lf 1564735) (lf 1564735)) (lf 7181459523) (lf 900805696709787676))) (node (node (node (lf 1237127) (lf 128652189450304) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 837769592020877366) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 675621314945531924) (lf 14027399367) (lf 14027399367)) (lf 131407411994831)) (node (node (lf 1187857) (lf 8053981195) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1026922977675739194) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 891813892027105312) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 125352379449368) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101167217918116) (lf 1053954471044661324) (lf 101167217918116) (lf 101167217918116)) (lf 5973385241) (lf 3342667)) (node (node (lf 6375596055) (lf 1026915279752052780) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7969714090555602108424) (lf 35738356162593) (lf 35738356162593)) (lf 6778798116) (lf 954857684640038923)))) (node (node (node (node (lf 286731) (lf 98965375549492) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 837768492509249588) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369576643) (lf 5682263784414951669772) (lf 15369576643) (lf 15369576643)) (lf 1071983720075411622)) (node (node (lf 1663115) (lf 112159515148364) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 918834385313693750) (lf 12416508069) (lf 12416508069)) (node (lf 129206509478091) (lf 828750302432985110) (lf 129206509478091) (lf 129206509478091)) (lf 679987)) (node (node (lf 14027202705) (lf 98963563118616) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 1026940568519524416) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 936849888703545382) (lf 5839167571) (lf 5839167571)) (lf 3293463)) (node (node (lf 50031738724379) (lf 85769423683612) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 1026940568519524438) (lf 105015642841239) (lf 105015642841239)) (lf 122610245066955) (lf 94567328481304))) (node (node (node (lf 1335435) (lf 100064618807350) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 900818889574252596) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649868420) (lf 6051207673089068548108) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 61030076604459)) (node (node (lf 7526974222789667537028) (lf 8053768199) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58826892337187) (lf 8412697182392592056374) (lf 58826892337187) (lf 58826892337187)) (node (lf 43985633099788) (lf 891813891356016662) (lf 43985633099788) (lf 43985633099788)) (lf 2023655)) (node (node (lf 14161240211) (lf 7516717080) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 1035937872303800392) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704925204) (lf 972888582535184458) (lf 5704925204) (lf 5704925204)) (lf 3260711)) (node (node (lf 8043618172539877081226) (lf 1026906484464451612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 1035947769116541018) (lf 34088820293674) (lf 34088820293674)) (lf 6376071249) (lf 125353386082328))) (node (node (node (lf 1122437) (lf 102262634921995) (lf 1122437) (lf 1122437)) (node (lf 11611185315) (lf 8412697181293080428596) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 7969714092754625363980) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856929895)) (node (node (lf 1433745) (lf 125352379449355) (lf 1433745) (lf 1433745)) (node (lf 8633913990596238000266) (lf 900822188109135930) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 7453205266386399789082) (lf 6375989319) (lf 6375989319)) (lf 16040845503)) (node (node (lf 117110136348821) (lf 116555749425176) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 8043735291414593568844) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 972891875701358672) (lf 5973401685) (lf 5973401685)) (lf 3309887)) (node (node (lf 87971467575436) (lf 94566053576748) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356211759) (lf 8191020976244990836744) (lf 35738356211759) (lf 35738356211759)) (lf 15369789635) (lf 981870490002604060))) (node (node (node (lf 40133852209157) (lf 8053587979) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368103) (lf 918834384642506806) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 7010456383720266088468) (lf 114912455614601) (lf 114912455614601)) (lf 16040911055)) (node (node (lf 5435957261) (lf 981870486713761816) (lf 5435957261) (lf 5435957261)) (node (lf 96768634470540) (lf 102262635364410) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965263) (lf 1071957877122252832) (lf 7583965263) (lf 7583965263)) (lf 3178765)) (node (node (lf 86871553228934) (lf 8053981208) (lf 86871553228934) (lf 86871553228934)) (node (lf 101167217803412) (lf 1053958868151484500) (lf 101167217803412) (lf 101167217803412)) (lf 8120901705) (lf 3318163)) (node (node (lf 12819112095) (lf 8412697176895033917484) (lf 12819112095) (lf 12819112095)) (node (lf 35738289045536) (lf 828753600028393480) (lf 35738289045536) (lf 35738289045536)) (lf 61029942616135) (lf 94567329038380)))) (node (node (node (node (lf 548899) (lf 98965375615028) (lf 548899) (lf 548899)) (node (lf 88521290514576) (lf 981883680853590068) (lf 88521290514576) (lf 88521290514576)) (node (lf 14295867593) (lf 6272559594774731063308) (lf 14295867593) (lf 14295867593)) (lf 62129454243941)) (node (node (lf 81000833945388945089052676) (lf 1053958870097805396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8043735279319965663286) (lf 12416508041) (lf 12416508041)) (node (lf 120410416439491) (lf 8191075027137100775446) (lf 120410416439491) (lf 120410416439491)) (lf 2023603)) (node (node (lf 1812111379) (lf 100061329932312) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 126451891093568) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1071957877524906022) (lf 5839151123) (lf 5839151123)) (lf 3244315)) (node (node (lf 85232590957989897477251082) (lf 900805695434719260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135801968320663) (lf 1035953265466703958) (lf 135801968320663) (lf 135801968320663)) (lf 122060489244826) (lf 100064886702104))) (node (node (node (lf 1597603) (lf 102263910039610) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 954862082821095476) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 7453160222693544607756) (lf 1630279) (lf 1630279)) (lf 60480320782378)) (node (node (lf 253969) (lf 1026940568519524359) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8486529194683838267446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 101165136936982) (lf 114912724082829) (lf 114912724082829)) (lf 8121139304)) (node (node (lf 46732801122323) (lf 981894675969933336) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 981894677446475848) (lf 1466419) (lf 1466419)) (node (lf 118761551708308) (lf 118759604682840) (lf 118761551708308) (lf 118761551708308)) (lf 3195179)) (node (node (lf 15944730714125) (lf 1053928082765594652) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 1035953266137808996) (lf 105015911276699) (lf 105015911276699)) (lf 6308954192) (lf 128652189450264))) (node (node (node (lf 11074183301) (lf 112159514787904) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436579) (lf 8486529193584326639668) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 7453250294686092181516) (lf 44535120453641) (lf 44535120453641)) (lf 61030076833839)) (node (node (lf 1695883) (lf 126452897874022) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 954865383100809274) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 7674701303260138422298) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 954862087519248530) (lf 126450683002904) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557179428) (lf 1026932871938097228) (lf 3557179428) (lf 3557179428)) (lf 5973401673) (lf 3227975)) (node (node (lf 2214846491) (lf 7822338316140471222316) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893935505438) (lf 828744803935240200) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15504007331) (lf 85771236016156))) (node (node (node (lf 9740205143286557491204) (lf 981894678989979720) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912192639614982) (lf 1026920777310011446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270217) (lf 828750302298767380) (lf 14564270217) (lf 14564270217)) (lf 62129856913457)) (node (node (lf 3288604689) (lf 85769423388696) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 109958679560256) (lf 3288719403) (lf 3288719403)) (node (lf 5436448785) (lf 828753601907441700) (lf 5436448785) (lf 5436448785)) (lf 3162383)) (node (node (lf 18143619768341) (lf 810733702350274588) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 8486484175180238897236) (lf 34638307581975) (lf 34638307581975)) (lf 14564360392) (lf 3244399)) (node (node (lf 14966579355) (lf 1026915281094344748) (lf 14966579355) (lf 14966579355)) (node (lf 5570650179) (lf 972878683709308936) (lf 5570650179) (lf 5570650179)) (lf 61029808136231) (lf 819754091852234763)))) (node (node (node (node (lf 1204357) (lf 954863185621057590) (lf 1204357) (lf 1204357)) (node (lf 10805821584) (lf 7527172400960118521908) (lf 10805821584) (lf 10805821584)) (node (lf 14295834757) (lf 7305577262904345001996) (lf 14295834757) (lf 14295834757)) (lf 62129454243913)) (node (node (lf 95118293082253) (lf 125353386082390) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589961) (lf 954863184077553718) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 7969732112650693017622) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 135255098540210)) (node (node (lf 10134659219) (lf 102260353220632) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 918844283200045128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 101166479114282) (lf 14295916739) (lf 14295916739)) (lf 3244321)) (node (node (lf 102814874558611) (lf 954848890963263516) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 126451354222678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1826911) (lf 109960223064088))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 8634031088580233429044) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 828747003226963980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411765419)) (node (node (lf 385035) (lf 119854821228551) (lf 385035) (lf 385035)) (node (lf 129204227498147) (lf 1035927977907241014) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 7969903249436533407766) (lf 1695823) (lf 1695823)) (lf 2023647)) (node (node (lf 46732801187861) (lf 109958679560216) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 1026930674257133640) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 7674755370644922777670) (lf 52232641470535) (lf 52232641470535)) (lf 3178801)) (node (node (lf 15944663597068) (lf 810742498980167724) (lf 15944663597068) (lf 15944663597068)) (node (lf 104466155454618) (lf 1053968764695822438) (lf 104466155454618) (lf 104466155454618)) (lf 1859683) (lf 8053260299))) (node (node (node (lf 188423) (lf 119856096297024) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 1035926878395613236) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 972854492306014220) (lf 57730333810761) (lf 57730333810761)) (lf 13503521126143666798638)) (node (node (lf 1433759) (lf 128651921129578) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 102262635151418) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972619) (lf 7969741125347505913888) (lf 14966972619) (lf 14966972619)) (lf 3293443)) (node (node (lf 30238650343447) (lf 1035947767908483096) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740197) (lf 1026932872743518284) (lf 101716973740197) (lf 101716973740197)) (lf 48934106505241) (lf 3162443)) (node (node (lf 2080595991) (lf 8634031084182186917932) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 675614717875765256) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 810742500255236140))) (node (node (node (lf 900799099506311300) (lf 109958679560199) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503515811) (lf 7527172402059630149686) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 7969714097152671875092) (lf 58829979623499) (lf 58829979623499)) (lf 62129789796400)) (node (node (lf 10805715085) (lf 94563771711512) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 116554004594752) (lf 3154468903) (lf 3154468903)) (node (lf 114912724066449) (lf 972867686445547556) (lf 114912724066449) (lf 114912724066449)) (lf 3293455)) (node (node (lf 48930482233367) (lf 819740901605031964) (lf 48930482233367) (lf 48930482233367)) (node (lf 531458844581576726) (lf 1026937270790029396) (lf 531458844581576726) (lf 531458844581576726)) (lf 1777864) (lf 3342703)) (node (node (lf 8191210140627843104918) (lf 7822239241346715402292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1859779) (lf 7674737322161552801800) (lf 1859779) (lf 1859779)) (lf 131407143526567) (lf 918833289358835764))))) (node (node (node (node (node (lf 286725) (lf 1035926879670681652) (lf 286725) (lf 286725)) (node (lf 2214830105) (lf 8633895980591412068404) (lf 2214830105) (lf 2214830105)) (node (lf 15235375299) (lf 8191327221019652587528) (lf 15235375299) (lf 15235375299)) (lf 135805189808295)) (node (node (lf 1155211) (lf 109959216431115) (lf 1155211) (lf 1155211)) (node (lf 127005875364007) (lf 900819988549009462) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 972858890352525332) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974899)) (node (node (lf 14026940553) (lf 98961818288152) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 125351037157440) (lf 7449600047) (lf 7449600047)) (node (lf 114912791167120) (lf 855785095410728998) (lf 114912791167120) (lf 114912791167120)) (lf 3211543)) (node (node (lf 48930482233353) (lf 1026906483658850332) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 1053958868554301524) (lf 101717107859607) (lf 101717107859607)) (lf 51683154083914) (lf 9060679691))) (node (node (node (lf 1335431) (lf 1035927978913873974) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 8486403092794760036404) (lf 2886000675) (lf 2886000675)) (node (lf 15369674885) (lf 666609717644263436) (lf 15369674885) (lf 15369674885)) (lf 66528037642313)) (node (node (lf 112711552835717) (lf 9060614230) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882275464) (lf 1053942375477067830) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679437) (lf 7969759134248457289750) (lf 1679437) (lf 1679437)) (lf 7986798679)) (node (node (lf 12013723795) (lf 119852807749656) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 954873079682203720) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 999907981276201030) (lf 1744981) (lf 1744981)) (lf 3162407)) (node (node (lf 8043492070650799079562) (lf 981870488190664732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 8634103167064992415834) (lf 1531963) (lf 1531963)) (lf 14967070927) (lf 9060401176))) (node (node (node (lf 9463472261) (lf 102263910432826) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 1053941275965440052) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 828750301761896460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129207784521898)) (node (node (lf 1187979) (lf 125351842578443) (lf 1187979) (lf 1187979)) (node (lf 6862972516324592599178) (lf 8043681238323460374586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 6272613645666841002010) (lf 5302214727) (lf 5302214727)) (lf 16577847519)) (node (node (lf 117110136283283) (lf 981901273039798296) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 1053952272021405768) (lf 12550856883) (lf 12550856883)) (node (lf 4353854988144777773078) (lf 7969930299621600002122) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3162431)) (node (node (lf 88521223348365) (lf 819749697698054188) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 7969624018563054534664) (lf 35738356244535) (lf 35738356244535)) (lf 7181459491) (lf 918820095219302428))) (node (node (node (lf 1368199) (lf 9060614208) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 837769593765707830) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 5903651739295679725588) (lf 14564270279) (lf 14564270279)) (lf 131407411994799)) (node (node (lf 1140957193) (lf 9329115248) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 1035930176393625658) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 972878685319921696) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 126451354222616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101167217918100) (lf 112158240014412) (lf 101167217918100) (lf 101167217918100)) (lf 66526426865737) (lf 3244369)) (node (node (lf 6375858207) (lf 1053936877918928940) (lf 6375858207) (lf 6375858207)) (node (lf 35738289045536) (lf 8191075019440519381000) (lf 35738289045536) (lf 35738289045536)) (lf 6980149284) (lf 1026915279751708683)))) (node (node (node (node (lf 548875) (lf 98964099989511) (lf 548875) (lf 548875)) (node (lf 4362346521) (lf 837768494254080052) (lf 4362346521) (lf 4362346521)) (node (lf 14295867587) (lf 5903624713299868942348) (lf 14295867587) (lf 14295867587)) (lf 1108012517094375590)) (node (node (lf 1155085) (lf 116557561380948) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 918834387058524214) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 7305631311597431685142) (lf 120410282221763) (lf 120410282221763)) (lf 64877763379250)) (node (node (lf 7674638256168252833928) (lf 98964099989528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 119854284357696) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 972878685722574886) (lf 6107603027) (lf 6107603027)) (lf 3326231)) (node (node (lf 50031738740763) (lf 85769960554524) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 1035947767908483158) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066907) (lf 98965106622488))) (node (node (node (lf 1597579) (lf 100063611633675) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 7822338320538517733428) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696379524) (lf 6124994649384040972300) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 58830516477995)) (node (node (lf 7527046280383705464964) (lf 9060679766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 8486484158687564480566) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167988748) (lf 936849887629803542) (lf 5167988748) (lf 5167988748)) (lf 2023607)) (node (node (lf 7748434236364146507923) (lf 8053587992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 109958679674952) (lf 11879702701) (lf 11879702701)) (node (lf 5906276372) (lf 972891881070067792) (lf 5906276372) (lf 5906276372)) (lf 3309863)) (node (node (lf 1286173) (lf 1026906485001322524) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 1053962167089184858) (lf 34088820293658) (lf 34088820293658)) (lf 6376071201) (lf 125353654517784))) (node (node (node (lf 10000375941) (lf 102263910498362) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 8486484157588052852788) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 720652913172807692) (lf 1646665) (lf 1646665)) (lf 62129856929871)) (node (node (lf 1695889) (lf 125353654681700) (lf 1695889) (lf 1695889)) (node (lf 8633913991695749628042) (lf 918836586081779770) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 7969714100451206758426) (lf 7449731143) (lf 7449731143)) (lf 135255903944894)) (node (node (lf 117110136283269) (lf 116556286296088) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 8634031101774372962380) (lf 12550824083) (lf 12550824083)) (lf 48934106603593) (lf 3350935)) (node (node (lf 86321998758028) (lf 8043681230626878980140) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356211743) (lf 666607518621007880) (lf 35738356211743) (lf 35738356211743)) (lf 15369789603) (lf 1026906486276390940))) (node (node (node (lf 9739988966106397196292) (lf 9329115200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 954863182198341686) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125705) (lf 7453178241490100633620) (lf 119310502125705) (lf 119310502125705)) (lf 16040911023)) (node (node (lf 2214731785) (lf 1026906483658555416) (lf 2214731785) (lf 2214731785)) (node (lf 95119165653132) (lf 109956934729792) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436448841) (lf 7969885240535582031904) (lf 5436448841) (lf 5436448841)) (lf 3195149)) (node (node (lf 100065692762246) (lf 8412490002516081475612) (lf 100065692762246) (lf 100065692762246)) (node (lf 1499191) (lf 116555749441620) (lf 1499191) (lf 1499191)) (lf 5973286937) (lf 3228009)) (node (node (lf 14966595743) (lf 8486484153190006341676) (lf 14966595743) (lf 14966595743)) (node (lf 4362469408) (lf 7969741112153366380552) (lf 4362469408) (lf 4362469408)) (lf 61029942616103) (lf 94567060668460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290514576) (lf 1026919677798383668) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369609417) (lf 6493920523659648335884) (lf 15369609417) (lf 15369609417)) (lf 66527500755045)) (node (node (lf 81000834017446539126980612) (lf 116557561593940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 8412670160794827784246) (lf 12416589989) (lf 12416589989)) (node (lf 129206509461699) (lf 720658410730946582) (lf 129206509461699) (lf 129206509461699)) (lf 1859795)) (node (node (lf 5570207763) (lf 1026920777309929496) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 128650914381888) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 7674755353052736733222) (lf 6107586627) (lf 6107586627)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 918820093944234012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 1053967664244621398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122060489179290) (lf 102263641554968))) (node (node (node (lf 7158066364012550996100) (lf 954865384912748602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 8043735278220454035508) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 7969669056758351577100) (lf 56630687899719) (lf 56630687899719)) (lf 58830449360938)) (node (node (lf 385041) (lf 1026940571136852058) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 1026920778115612726) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980237) (lf 1071957876451164182) (lf 13758980237) (lf 13758980237)) (lf 8121139288)) (node (node (lf 29139004497941) (lf 1026930672914726936) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 981894677983346760) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 130854232637544) (lf 52232775721031) (lf 52232775721031)) (lf 3244331)) (node (node (lf 18143888187405) (lf 85769960947740) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1035953266674679908) (lf 105015911211163) (lf 105015911211163)) (lf 6308954144) (lf 9060614168))) (node (node (node (lf 1220741) (lf 9060401216) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 1026919678603984948) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 7969759128750899150860) (lf 57730333745223) (lf 57730333745223)) (lf 13503521126143666995278)) (node (node (lf 1302663) (lf 126451891093515) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 954865383637680186) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 7969732118148251156512) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 954862087049461892) (lf 7516897304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557179412) (lf 112158239801420) (lf 3557179412) (lf 3557179412)) (lf 8120901719) (lf 3260743)) (node (node (lf 2214846487) (lf 918828890037256236) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 7674521149379438624776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15772442819) (lf 85770967646236))) (node (node (node (lf 9740205143287027277830) (lf 1026930675263766600) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 1053942375476887606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 972891882211819656) (lf 7010483405318030360596) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 85769960259608) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 109959216431168) (lf 3288719399) (lf 3288719399)) (node (lf 7583965257) (lf 7969759141945038684196) (lf 7583965257) (lf 7583965257)) (lf 3211535)) (node (node (lf 13745439023113) (lf 810733702887145500) (lf 13745439023113) (lf 13745439023113)) (node (lf 65425170161703) (lf 981901274516242516) (lf 65425170161703) (lf 65425170161703)) (lf 14564360392) (lf 3260783)) (node (node (lf 12819095703) (lf 1035922480349102124) (lf 12819095703) (lf 12819095703)) (node (lf 1630403) (lf 999900281473581064) (lf 1630403) (lf 1630403)) (lf 65427854647335) (lf 837768496066019380)))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 1335429) (lf 1335429)) (node (lf 10805805200) (lf 7822320306140008218676) (lf 10805805200) (lf 10805805200)) (node (lf 15369576581) (lf 7453151215494289850380) (lf 15369576581) (lf 15369576581)) (lf 66527500755017)) (node (node (lf 112710479126669) (lf 125353654517846) (lf 112710479126669) (lf 112710479126669)) (node (lf 828759099600830600) (lf 954863184614424630) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634004080183119200394) (lf 828753600967917590) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023543)) (node (node (lf 10403094675) (lf 102262634922008) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 954873077937373256) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7969849220534656024624) (lf 14295916691) (lf 14295916691)) (lf 3277089)) (node (node (lf 120407060603027) (lf 1026906483659030556) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 126451891093590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376087639) (lf 109960491499544))) (node (node (node (lf 2483101701) (lf 1026922978950807610) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 954862085102796852) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 7010456379322219577356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207851638955)) (node (node (lf 385031) (lf 119855828107354) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 1053942375879884854) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 909809595080851478) (lf 5436465227) (lf 5436465227)) (lf 2023615)) (node (node (lf 46732801122309) (lf 109959216431128) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 8634112164368642523208) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 7969930297422576746566) (lf 65427317907527) (lf 65427317907527)) (lf 3211569)) (node (node (lf 17594132365324) (lf 7379517379178834346028) (lf 17594132365324) (lf 17594132365324)) (node (lf 104466155389082) (lf 126451891175526) (lf 104466155389082) (lf 104466155389082)) (lf 6913040483) (lf 9329115160))) (node (node (node (lf 319495) (lf 125353386082368) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 1053941276368257076) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 5903633724897170210836) (lf 48933703852041) (lf 48933703852041)) (lf 13503521126143398363182)) (node (node (lf 1695903) (lf 128650914381835) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 8412697184591615311930) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714443) (lf 7969759139746015428640) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 47830836387863) (lf 119854821228568) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740181) (lf 1026932873280389196) (lf 101716973740181) (lf 101716973740181)) (lf 66526426882073) (lf 3195211)) (node (node (lf 4228112411) (lf 954857686519414828) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 7674539163777948139528) (lf 12819325087) (lf 12819325087)) (lf 57731139264549) (lf 94567328645164))) (node (node (node (lf 106507) (lf 109960223391816) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 7822320307239519846454) (lf 12282355879) (lf 12282355879)) (node (lf 58829979639883) (lf 8191075026037589147668) (lf 58829979639883) (lf 58829979639883)) (lf 62129789599792)) (node (node (lf 11879456909) (lf 1026915279751708696) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 981901273039798336) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199944) (lf 828755801064947750) (lf 114912791199944) (lf 114912791199944)) (lf 3326223)) (node (node (lf 48929945346057) (lf 819740902141902876) (lf 48929945346057) (lf 48929945346057)) (node (lf 531454995955236886) (lf 1026937271326900308) (lf 531454995955236886) (lf 531454995955236886)) (lf 14564360392) (lf 3252619)) (node (node (lf 1318945) (lf 819754093999734836) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 7969885227341442498568) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 954862086377865268))))))
set_option maxRecDepth 524288 in
private def p33136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4223417380ca05ca03ec06300f902b604380ac8163021c058416d80ca05b26b3c0891acd069e04481a6834b02240d241ab811206aa224c0690891112e034844a9b2f0ffc6cb4d8b809a362a6abc0671aad3a5618d8e269d271aa43474e3b9c7601ba748c1eb1bcb01946f24e8f810204540d881909d1b175c01b4c7b823a05be032816e82e301940b84c4b989606cc0d88c1e9897312c0da8c7a9d170be407a83e506511cfe03281eb02e11cd639f87349c6b077c02f83751c693a260d78218889b01a42264dff88d6141a3a6cdff0e5f1db43a647198e321cba3b2c74f0ec91c463c087109d0f047c01b4e8586721a3a741c1eb01c5388e71182b49afb01346be45858b0a1a3a37dc4e10c2509ce02f8272818b1bec0624e8180be0dd46fb4e7f821a39f626a80e29cf714446b84e79821a39de26b80e28e4f1c9c04b47038ef21c0a73ac67709f139ce1f282129ce31d443704e6f8e261d4a728c3f31ca137de6fb80c49bab0bf46ea4e6d821a37e2734c7530ebf1e0c3af4df981160c2407144a1811a128237ac05b018a1bd43c086e100e6001c6ec4755818a37e40b246f9818a1bd437c87810efe1b843aa8e690871129604684a49cd7019c18580e29cc7077c0408e629cd300240394e6787ca260a732c3751bc5398e08c83751c353986355868e9cbf00ec04b4e5d81e2131c36c4e59897e016c1f98e589cb7016c72cc4550875395e07884cd0be21b6237fc6ff0189395606286f50f021b840394e5380b605ec0b24e518c5a12223b3c6e50ecd1b6622d837980b61b621b9c37906e61a3a727c6f5018914f629e868e9bb337641394e4980b63922726c6e50e81392e077807780b601da724c03f00dd391e0bd80ef05ee378a722c05b1bdd390e1f2832c9bc7016c6ff876d0e5e09c400880071bc537fe02d86e90e1a37fa6fbcdf704ed1d2e3bc874a9bcf005c0628de70da91cee3b6873a9c83047471fc06503f205b271ec22b05d91d6e3a7875a8e331db438c47278e4e031237bc6f7018937a61d480c51bd2064271dce1f042538e602d80e7012601c471bc6e50de138d608c816285630ea41584e338a22167c2c44e3181060ac2717c73b0eda1bca37ec6fd018938b619c83569c57185c35a4e2986720eba713c4d901c502ae07d80aa9b9f032c0688dce82d701940fb838502d5389619c83549c4703146f387348e671e043994e21844e17d413c472b8efe1caa70fc71d0dcb1dfc3724e1d82f6084a70dc05d018a37e40b44e198216087270bc7350e7e0caa377c7830ddd374e6e9832a9c0b020c02f82271c0a0acc3948e158f061cd26fbcdf70e55384e02f8e049be707540d980c5012a1c9e37a87810dd902ae043804701551b7e0238049039d1b4e393872f0da61b7c37087591be5384637c80c48db3031437a86f90da61b6437087551be737cc0394e0f818a10ec37c8e0d8efe1d52705c1f71c1301941c281709c0f1cbc3b687589c0b089c1394e0387e6150421f4e0181c600ac0b64dff80de00140b1473f8f061cfa6fec08d1bf7134c0714df59bea0312384c77f0e1137e63848df78efe1be26fac6fb1b3e058a3a1c6df0e8537ce004843a8e0b1e043824df180ba00fc077817b1bdf01bc6e8c0c51ba21b8238bc7790e2d377e6ef87269bdb07740b14deb8f021c9a389c7830e251d463c087509bd31c4c6f3c7830ded06a604481a89bcb04740b5470b8e161de43964de382c601bc6f0c7051bbf1e0437047018f061c026ebc08b1bad36560468d949bbb1b7c3974ddb8b8218c26ecc72f018a1b7c37e4dd786260b2a6eac22704e1374e062873d1ba31e0437a4dcf809e02aa0d6c089035908d62b686270d6508ce11982350d39373610385b69b9706340dc4dc9863e0fa26e3c6a7086e15126e2c33f06cd370e6cc80369b83083c1f54dbf8a2216226dec20b07d50df60b0837c9b7704b46dcc12b0d3936de1de83bf069a0b226dac239062a0b226d9c6ab0ab205842a34db186260b1a6d7c327041a0fba284c311059113fe27f80cf0a11153e2a78dad8a1a14a26d5c01d006610aa6c1c22d04560f02601c3bd0782022c115831305912d861ff8d8296bb023426d83ff09492d6e5ad8b5d0c2a18845b14b5d96ce185c5b04b5b96be2d7430d8b5a97ff36ac601845317fd36ae22e8c0508ae2ff26d4c32b0e4e1e0439e4da78196033c2d54da589c207e42d547478f021d1a600c0cf01be085a22ec45d08a23002222c0690889368e031810300f90006004800500021304228853b087205946d0c7571b3f1de43854d9d86820d926cdc0d501b600da6ccc22d045e1a726cbc06909b611126cac4dd0949364e27280e29b23048c2924d8f89ae36360f785aa9b17040c031847500f9087e08e81528433087c06582189b13135c2834d8781ba086a6c2c1090665360e04684db093936060f782149af702341fc8d7a9aff1354034846507ee111a6bec063020e11cc03e4d7b8966134c24e4d7989aa11b42224d7784d2095401b4d758d4a35ce2b886b69ae311f42c34d6f84620b1a6b6c47d0b1535ae3028d569ad31a8c2af86b69acf04b40d34d658aae158c5b74d638d4a1ada6b0c51d0a3e00da6afc6b71abb1a1c1aa4d5b864a1a026acc33d078e0eb26abc23106220a226aac59f0a22161a6a9c5570ada2bba6a8cb0b0aaa2bda6a7c32505b5) (ReplayFast.packedGroup 6 0x9227e7c0ff05ca02ba7e6c10903da038a7e5c1091f9307bc07145778a6615da7e3c30905c63f1611582c68097012c03e4b418c4a18845a04fc38c36187c30b8b3a9f83143c2c44fbf8b8217927decfa901c602241e04fbb864a0fa278ecf1d08713ee6611817f18153ede08580fd18413ca626084551e5210f27dac62d1c2d3ece01d84a901293ec602a81569f5f18141444fad83ba04640c847678ece13e27d5c50f1ae13a8e75186f09f53022c18980e29f4f044c08c8c0c8eab01743aa4fa580b200da7d1c6b10d391cd617a83290e6a38c2159c2f5044a0b4c1594fa1899e17b421d4f9f8cee0cb27cec1f1024a05ca7c3c4db1f0d3e6e0f983b706260f8a7ccc3b71b613e5e04884b09f2b0f1415583ba9f2703fc0574f91815207427c7c50d0a9a14aa7c6c5bf0d1d3e2e2df85e29f13095c1b2415b823e06920aac15b003a05527c3c3ff088d10ce05482f0885310a401084329f0b0fe42154f838a3614d27c0c34107813dfe03f80831eb13df6132836a9ef702a47bcc1a1039d3dde2b186b69eeb097c1b64f738d2e17a402c83fb08553dc615f83c09edf172c3204f6d8926164a7b5c1a10b293da62e780369ecf14ac34286b69ecb083c2dd48d78b9e173401b48a391ae228c7b1c6a30aae1ada7b0c51b0b253d7e35186b69ebb152c35b4f5b829a0daa7acc32505b93d5e12f83649eab0afc3214f538b9617a27a8c6a30c421aca7a7c2bf07753d3619c83b09e9708ac1644f49810a01fc7a24f478d3e1ada7a2c4f309593d0e36583bc9e83082c0dd4f3f8b8218da79ec50f0b153cee02f87591c1a3774708800d04e53ce604284cb0ee53cde04380fd01c53cd61fb846708893cce02980ac9e630ea41ec4f2f8dde1d4a796c3f308b63cae21d8f299ce201ca793c4e103d2163c2d54f2583de042c73b4f2380ba15047018da102d13c860db80929e3f174432043d385f20f9437e872f07a53c7673880709e37011c0564f1983e204940d24f178b1e359a78ac6730bda196a789c12b0682069271dc3e503b238ea788c1e306ea058a0d4c1a5035204b42c94e1785a6089470b4f0f83ee05b2746c5d91d193c362c085aa9e1700cc0908123089a3c262fd86010d39152628885489e0b089c17e83a9056a1cdc3958f049e0f042410e4f0586ea3752201c40308021a72781c08305fe388c37f80150eb610e26f4c08305fe37a2711c08305fe0ea471140178e42005a780cddf04e538d61ba8e350e1609c277fc0a906653bf6750842a9df7377c1384e079c0e09d277cc33f06c93bde1b781709deb38dc04a4ef383f205ca741c0651d053bc62df85e49ddf0c047084eed8b02065a775c3a905fe1c443998ee900220ad2774c3a903be0642773c1ed04293b9618681fb1cf1364e0fd8d928e470894159872304953b8e0a9815b02420d92770c5d10c8d3a560fb80651d293b7e750842e9dbb13842264edb85ee17bc33a865a9b270c6c6c94ed989c2112a76bc5cb0c8d381e703843c9dab0fdc27084449da713547644ed19baa0dbc1f14ecf89aa1112766c1651b3e1b6a765c4d50a010eb619c83ac9d930fdc2224ec787ee10aa1d7c33d075d3b1600484389b530bdc2f786751b5209ca761c54102d13b060a1824f006d1c0e38186da9d7f0fdc2264ebd839e085275dc1f702e13ae62f5844c9d6f36641354eb59bbe3752759c4e308953a76078845f1d393ac60fb8de49d5f0c6c756c4e301c5385e17a8e1705653aae018812706ce09aa754c3c507d53a9e1d383e29d4b1b9403b4ea38dca01ba080c101097202ba750c3fd07f61a7274fc06f1bc237b274ec677098a13e274dc33706a91c8e39187369d3313c42554e7f823a05b2731c50f0a51397e0bd8dec9cbb113c2be439f81fa08721cbc3970d2a0e7a72dc2771caf381c21d4e5383d60872393c07f0e4d376602f8dd89bef017c6fb4df381d237ca728c0851cb9393e17b8e568da701843694df183ae37c2158c0830561390e17c8e429c8f02147284e398606398a710c0611c41380e2648e029aa701fc71c4d519aa63542702c0691cfd1e0e0eb8e528f03075c723477f8982396a3bec07f1cbd1dee17e8e0488bb117c22e407380b601ca037c05b00dd01d602d807480e3016c038419181020642138c05f04e1025e03f8096813301fc04c42b381060aca0c9c0810325065e04081968877018421d409380fe024a242c085090910e60308438887f018421f443d80c210f20cac081032909d602f827484f3017c13c427780be09da0b4c05d02d1059602e816482cf01740b3416380ba058a241c0850905121e0428486812b01fc04a477989e612aa15ac0830569122604284888daf1dfc36b476f8efe1dba391c77f0e451dce3c08e4e8da31e0436847718f021dca3aec7810eb91d3e3a7877c8ed71d3c3b5476d8eda1dea392c76d0ee11c863b687248e3f1de438f46d58f061b5236ec7830e41005e36e80168db71b6c00b46d78dae005a36ac6d5002d1b4636880169c7703bc02d8e3a9bab017c6ea4ded823201746f64e8f83aa3a3a6dac08b1b69142604585089b63022c6d84d7980d235e274bc10b1b111276046849c8167021c05940af810e02ba6b5c0671ad5127e046849e89470234251428980ce0a22167c08b059d0b1e04582c68593022c16442cb81160b2a6b7c08b1add0b3604582cc888f)) (q (ReplayFast.packedGroup 6 0x44862ab8944a23f0cc4178511d8a56446e3468356a2330be488bc0f91ba544562b085631459444e2b18565121d444610585baa21f07a410d510d8ae21ae2760c25d1d8137a60ef8de89c47077c7114eab823a3aaa885c617219141b6079906c9f3f03e47cf4fd180be3f42794c0f31e5115de23885769e4707947914f3185fe3cc278ac4cf1e2938d61818e349e17138c78550a9808642a2858c05f216141460f09050849300fc1244b418c2e2d027e6c30d1f993c860208f2085630bfc1584e4381ea390a723c4c71c8d38861808e209c0701847014d538076354a857c041215d44260f5816ca0c7049483151078c2a3e2a7d7c3191f5d44161a083ba8b1f07d42c74f1783ea3c5a6dac63b1b6935be1888d6ea1ff43c487f80aea2070fe424f51018942127c01a84051ed60b3287fc01f00420b24070849ea1fb17d436950fb8d12162a87cc1a10b2d43de0d090f58b2a1a6c1e050f38102020c7a650f1819a033c1648035093d43be27290ed862a038a875c4e11e6943a60d090d4a1cf0d1c1cc50e58c421ae2871c6990c1d43860bd8610a1bf060401e8e3aa1bb0d041de504785a63a2a795c4df062a18f433846d39e561b4a7f1c227208d333e197826a9887310c7f18cce8f4b1efc3d285510f51436e311861d0c4e2eda86cc6b1214317243045097927e186c49c4bffa12e2ffa602c3c105c6300a22ed097180a11746045097a142425a7e1c6150c4618845a14b39967a3f0c59c458f825a163a86bc223060609c278dc0fb1e35435628d8594a1a707d40ad50d18d3a3a84867c5d5006d1426118850882d704940b550cd8bae124432050cb857e0ba2864c6a10d69431e19b868ea0bf17d482f4e5d838602b25fece5d17f943163948272a18716440d350c186de3e6a621c1b70362310a85fc4b90a0142f60f290bb8a82059285cc4b31af63e0c21550b783ca058a85ac32507dd42ce14b85e88a8b1a8c2a250af836e42ba858c083044e1b52857c0e9012942b61ba8780a1571b8403750a985b2025a853c36f1bed427e1578d58a13b03c417b87730eaa1b84002806e97fb2ff422780db0192141a5fec06900c6427c22e90a7213a2ff2853c45708b2301284fd0a7213e4272853c06900c62ffc60450a5844e3762851c24506b5428622c909f88b611546a64e1385fa384a471c8e3064a21aa84ec069212d426e0d09064995b1abc65650998d0e0d5a84bd09708be11846a250979a7e118c6a050958b9217a26f9c0811be5424e3af87288c230c0c732460d8c221a443065091801e10fa847c57d1a8942362498640a117088c835508987e6120a7eac1dd1fa9421e2a585b69e5700540038f2aa10b16fc2f0507b80ca018c83d4f2f9e5e0252841c1611981337609d852e99433924370826f0ee52fae64e8beb02f6335a5f7c06700ca018c5f78ca102f63372840d0810ab215bc43950818f3a15543d3507f97ea05f45ea507b99d241ec5e4806500c641f60ba8bd4a0f70194674806317c133a6674817b03023182674cc7502ee32325f3c2790e1605a25edc17b19d12f36032806317b62f9c0ba8bcca0f306840e548518f3a083c4284ce582c2322464b85f1191d32b6033806507b60d1c1d04bf380d201940318cad17e605ec672507780ce019419f839ca0eb01a403390738b92183a838c50d1b8d41be09d8f8ea0db1b9c3ab845508720024038506b85ee3762369c6d304e541a634b869b0475419e1679065868e0ef2831c1f102d94186111905f860a09ca82ec4e3088d416e2e88648a0b3037c067821ca0af19942e88608a0ab12dc829c3f90939163e2c781aca0a3160c0cb504f83ba04640b4504d80ba079437e504b880e1a72824c59116c1411e17e8278a08b04a40b9504389be18e4203849e9c0301947005041812206fa81fc5c10bc140f631285e0a077188481cc5e3206f1a0c35a503583da3ea27c2c5e900b23e12819c5cb0572190a818c345028e0daa817c64d0b8618c2816c0a905d940ae206841f006d3b86046808b1dc140a667f8d0b0c5a3452813c08701160994177502584ae0db2780cf0100e5408e2ce85b8a04304e47f9501f8d52170c347501d89e219ea80dc08d0112165a80cc59f0f55405e27985b4a02b11f46aa501384be17a2635cc7518d606cc60c501182623fea807c621201b1a9435a500b9ad2227a804c3372005401e19b8356a00b021c04481cea00704dc1ab500189963ffe32f876d0df93ff61228e2498e717042f14c69855e31160458c69188a06cc0da8c72988b31a4043808b182a06c46224ffb8ac63d9a7fcc47d0c613fde2b28c6c9feb04c40e747c9811a0224665478b8f161f243c8813d0f491f2609c81370ffd1e2e3c587c102761f221bec6ab06f93fce2868ff18aa614aa7f7c13106ad3fb62e082af08fa18da7f2c08701120732796c23d1c49332e28d859898d3021c04580891876331c0db8c6898ef131c7964c4984ae0bba61fc087011230fc7f28c77036a312261fcc3f19953fae0438089199230f40db8c6a9c6f141c25d477d807601c471b877c9fd30f1c1f54fe78ac6358a636c50f0a5530fe63681b7187d3f960d881b318353f8e0da8c4c9fc3014c0574fdf846e08e434e4fdd869a3f6e34e823907813f6604182f50df93f5e08685049fab04643aa4fd3810a13243b94fd18606079c70842498446) (ReplayFast.packedGroup 6 0x38cc4a3487194ee109c20d8413084228a41a0814d200a0dac12a927d17fa21c443d887508fa35544394a298842106c53b84ff0826128c536857d252628c494b8d471a9a28a45308a3308fa294a514ca311452189c941529789e613dc50e5295a45e08e41e05293a52615b42aa8a4aa52728b42ab8a2094bf167c2da4a31949228c4528901514bd4a4612f836aa51f4a1c35b528da4e2292c2ac890ea517170c944c64d0c654a1e35286a313fd4a162cf8a4aa50728745109015144549ce06c82c8a4e315c42ab8906a4df29246b4890ca4d30e7c1de919f83da072a840c627144d28a652f8627145129b65368a778a3643a40d085a724d21662536ca770842106c9368a6c9aa30ef41df808b24e934be480855913d529b62be84ff06a6354453683a516322bec2798d2e951b022404583be94ef109c20d841308424a042be926d151a42048cf92751a4649c493785350a1629dc8b39272a4e3257c2ac8b9294ef0f1453b4d238ae2155c2b68932951b49b41a983a50afa4a042518d2d151a465493a927d006205bc691926f82620d5c346833724dd348e658926d0a6a142c93792831a4629de93883df14ed4a0e1e28375077614246874a8d8d6e1a943518aa7151a11f45505281818e034493fc21d1fc949f693a803724f70674917526da4aa067492a926d033205b293cc47d0ef149de4f88e3313d549d61a6834f006d29c635b88e38d4a1a8c53847ef91c61fba536ca6d0aae15c44924a7783160e7e0e5839f039d29b66b18a7314da29c480a8a76a4e30fa4938927317660c944f852739ada38cc5ab527197820c944fc526f95662aac5488ac122b7167c6b84fdd86120b226dbc1a1091e1af43628fdd22b636da936c34707b61abc91883a0a4d70eec6da869ca4d310848815267869a173c34e52658c4e1ae2931c56f1ec949862b88950a4bf1ac414185c90c1547d635191f4a3fb47f41aa51478262451a92ec60f0c1647ce27184449feb0c948f9435982623e3a16fc33706b23fd416f525b848a353a7fac08f1fe949660ff81caa4af062c92ac34707b60ef2929c34707b60eea928c09122c5493e19291d0a0cb0f14832524d89e60244256524b864a19fa5c0c9dd16062d3c5c0832509e6186c34050d18d5a4342924c4f32221491e1fc84a2a48b091481d52438a961ae2920c6a30d6948fe12285e4a47b0584615523ba3c62aca91cc2930c1948de55991e313e148d635892338baa1a72918c509077548be1e083bd06260b22916c4ef0b6948ae0989098a4533e0c1fc80570859489e2e782510bd1426684c86b6a44b1a847ae52238b9e094c2f452218d620a0c1d0521f921235a4521521da39e0fa290dc1311f0548668038d630262485e2a58534a42b35545b843c3868e0f0a909c55716d5484618f91e6a41f14445b8520d9aaa28d2905c50f241314345c9520789be1282902c76d0eb1480e02c842ea4031a8435b51df8506477a8ffc2451abd47f619a83ba9ecf04ec7b351fb848a31ca8fcc6950d3218228fbc541184947d62ad86b69d270cdc7494a058d4228128f9c3ef23e60b827b4c5e9084a3da26e4c3c51b9147ce0db835aa3e3155c51a5183a386122c0d090f70b2a1a6c1de8313096e109416481cd2306009c81a51ef8d620e728f6c23d0bd1473635891cca307027c8c151eb831606e28f4cf8f1735479e0ff83ee9c571aa47154ef1848a3bc28f2c0510165478e1228e9aa097101482551e1847a42528aed15d16d9477e35890e6a3bb142c29551db81220b7a8ecc091095d475e02880aca3ab0cdc8e351d38aae2db24ccc5571331474610583eea39f0c7c17451cd8506183a8e5c20b07820eec0c583c51e820fb4047831f05d947261e283e8a38f08f41aa51c585523c6e78d82f0a387148c0d18594a383023c17851bf847a179a88dd11b0a5946f610584ef0b7546ee1ff84db093d46e634d83bca36f096c17451b5866e144434751b39aaa2a4a8d8c3c1077607cc0d351af811e3d028d6c55b0d6546ae105916aa35318843128a2aa34f188488651a5840e16ea89ad135130d468e2b691a18ae224da479c20b11e5467e8cf893b8ada15c449d519f968e15545d04e87811a14d41fc8e86a33b15f429a519b823e05428ccc5571ac5465e2b68d62a32b2ff44425193806200cc16780e1094946460c58f4ca31f13f4071518d83fe0faa8c5c31f07dd46262ab8b68a30f15345cd4a039fce280a8c2c3b90d39460e0ab81cea3030a0c306517f806600840ab517d87b645e28bdc21d039945e635786cea2ef04f471650fba1f618da8abc6ad0c2508e611c9156a2eb186c35a51738ab62dba8b8c39b22df07c409281a6a2db35545b7516b8b3e16da8b4c6730b75459e0c583bca2cb04f48b1c20b037d45862df86150bc12ffe15382e3054911765ff845ca2bf082c2db515d9ec62e228adc0d9006d456609e8ffaa2af08ac2f451558aa23d7a8a9c13d200d454609e852aa29f1a2c1ab514d8d1214a28a5c9b7027a2e2a8a4c1e901c5451e11e835aa28b04f41ab51438b7e44ba8a0c54d174144fe4ca8621132544f62b18b3ca277158c2a688aea273096c2f451378d1218da89ac207125144ce10584f70b7544c610581b8a25f1434863512d84620c44167512b827a082c63e512988d61832893c11f02b144961058b18a24715842b1854d1661))) (q (q (ReplayFast.packedGroup 6 0x4a1c35986210fc921d63f186db10ea27f451a854d174227ac54ac2451f7d28d64fe926d1cc648da517c18b24b216da4feca4b14a6444c2cf85b71f823e3c0ff894d831628ba43ac6db0fc621d40d09255129a153455591e313d5253636d8afe90eb292c8898dac8fc71b6c4a688750fc649540c589fd0aae359454a8a3493fb439493947e393fa1f8c2ab8d65152b2db44ec862123f521d60d092550db6253443a87e3a1ca1f8a4a6cb7113c228fc122894d24aa3a6c54f494d831606844a648fb85560b6a43ac571224121c62798f648db721d436d926d10e2062c47d8fe70ac62a5471990e515512a568aa8aa091f7062c47d8a95169a38cc4ac4b4d841e38cc5d190b513d52a564af89f1254a2eca537caab138338cc55948fb96222c2c2cf8fc090e349b46bb8579068221c486e92690d960f140988ffb11f629ec5618fbb139123ee47d89c112da3eec48049c19f1e3fdc5c948fb962224bc585859f0aca420a43ac6db24da23ec86e818b10ea2a547198a9290eb062c43a8d7516e225367198b7891f70f149368b4d11f635d454e8a6f1f76270247dc92311f63eec4a64b4d93c22c147dd8b8a8db70d040d083c121ba2d3436286da969b06841a08c03245e009c1e0850921ba0f7c5a68fa9013e07340818109054540461a3923121cd3f6e018927a85bf091416f4e61866e3982756ce3316d135de7ce816f00620d3c9174b758b3e2dd26b8c559199713cc2dd4baf8ab216d25c3c56519b92e061e28fba96eb15642db4b519fb648ba240c4791e7d11fe23f84811bcd2d3e2e0863295ff068457f4b4d8b4e122c2cb4aff95fe0d3c40e81ff0d363dac581c59d0b6d2bfe6b8922e95f313742d549dd8a9a36b24edc4df2096129227dc4fb231d27560348eac928f062c71949418342332a45fc13b200d22660d0926891230cdc2888e6090f72a5c4a4816116d121c691783c1006200d42928fde903b072c0e6804f02ad1b6e2cb910121fe43c406f917a8a2f1b6c28b81a106824a5228bc8bf1122145c438881d1132105c43d48998ae215b445f889110e2105c498481d913235dc6568d63103922fe4488517128235dc45f8cad1fce20924a0c8910a2e35dc89d8e62912b037c28048918db64a141a0826914da21c444889412022277444a8b4f16064a3c279924b1702192c356860b0c121a7413e927c928321c45d7929f170d2246942834104d229b44388b511282404444889db169a2bfc4a3928f09e6492c325864d16ea1ab412f860b06d609f40a1902a92832d4443892a924f2275457c832512812dde5378d7512452d46942887116a22ddc2b18d6324da2ac25a8c87125522d4423e916ca5534a14808c34104be40441b552a389ca16aa942d28510e22d645bc8bb3162213cc951895ea4fb100493e5285a50a21c45e08b8916ca2c5c279896b254715947b2528590e24a8c94289e0a54f042c10e80df0a094a169518871129e4a8c9428871160a4a9619292a0a5474a8c942927912854a8e1a0825f06d604c47fb528590e22e2c4b692678aca398a90ac6b105060e8c873520d8aca460a44cc8991aef0d0494a819d04d229b494785e9082235da4a3caff128e2d328d9c59f2307083c2db4269829209a41b55141a53a44de02981ce964314442cf8db2928f2c844a384ef24c544be279867ea22b170c354912e9ecf14241c183ba9b6f0c9433e4d71803e00c488a4a9b806a499a545d1ed05b528f68f68d4e93fb27f48cc8a34946f137424f4a2f8262072a3f1cd6315391b6e28b81a11b6e1b6c94a841f081a1a6c1a6834f1b36127c2cc46db8a2e36dc43881a123063e147b985988a2f145c36d8a5310e228dc8aa8a408db721c428b86db147e36dc519850f14c24a146b846db9b6e145c43886db253e1f8a3f2cd6314111f8e517847d24191b6e438929f1479145e4388db70a2e1b6c5bc87e30db62d645888bb309e616ec107895e8fc715345c946db8db6143c3f191410a9a2d5c23e8d710b5a12aa3f1ce630db721c45c48b5308fa485228bc51725321b6a381c22b1fb91b6e43889db15fe2ddc19283ef041e251a28cc56b1ecd145e6db929f10e206bc54592a3153611f49528571074e44dc3f287e313820cdc3528e9b06ae011436d86890a2e146431b8141044a1c0a36dce9b008a0cdc86385c70db544de23e92a5226e11f48d952a59aaa358c54952a390e24954929818b055638cc94d8b6c95372a6c8e98d62951721c49518a8b1ac62d2e2ab8b4aa54721c492a818b1c662d2a4a0c9412543083c1f746db9ae21a3c6b681e10b8a045436d529f8ac6398a89bc33706aa11f425584af0b5a0b5c89b85868db7064438b86daa53b072c0e780fd015d4a6e23e90faa533158c94bc6b70d0a14a2949c47d09553e8e2e48fa2a51f173c2e6927ca5071a943508a98a3071a642e7922ea22b055c9344561a22a28b42b08a3ea22b44542b68a1e9b6f21c494181a123061b141de83bf0d360d3c0458599084a36da8c1d18321f14a0e4388411082e10949418e37810e023406380d51c6d4a0e947927d04724a0a947cd4717fa21cc7af8884a50749d493e83bb0d7e499a3cecbfd0f3949ce5bb8e3316dd499e018852524cd448e93a83ba9a8f448c691894f0ab22dc253bd27324f929b6044802d245d28c62b1928e9453186c864487b96e215545944875928a) (ReplayFast.packedGroup 6 0x143e287928f827214aa946c30f1f954a1e2e4901297eb32145fa817719614a161cd828d074149f63498695025d49ee358828324b949ce07d80aea4db15c43cf52618d321a441cd52598e261b8a301c6030d393b1e84a85c90506183c1308ec68c1f1ac4307516da4ea45b2841c427210545b68b68036a47f07a40d6507d83a2073408f8fb09be7015c0ab4d1b806e06746a84cf783a207340a18cf687170e2c34e4cf9855e0b6a674cce917c241f45e44cf7811200da62cc08901160f0262bc08d1be531466288d1b18b20b5c67c4c5198a20b4c16c8c5698a3314416a8cf696d3067c5b4523786120c3c321489581962252918c34106cd483e0f981aca4130abc7a64df387f200da631c4a91be52f2e5ec8c7d179605ec6314be5822605925eccbe517b206046494be582ea05dc5f250f5a1ea26f28fdc40509393c3e1ce8f0f0731474e2a08fd4a31f148c0cf918f236b28dc2cc518f8b26165424f819f1b3546263f2920916f145ee0cd8594a2db05140ce9268a2771ac4867869ca2030e7487fc1290d3943d650882af14c1173e2f486990b9a173c1b590f1828600da873c343068a00da841c4132105433e1a490ce8203014c08050cf869600da84ec05f2139420e0a68fe69fef067c2cc4fe7a0620dac1a180369fb705341b64ead9ac200dc0a285349c4702a425d4db38242048c34e4d7783ea07bc0e54b978b9644e25b9c2271c452db6278868096d3148c2ca4b4d8b960afc3218b4d034243d436683be969b2d3415f80a904b60bba5a8c6c90d392d3615f8aff8b96191c3218afd89be414a491c9230aa2248c2b58924954f158c8e9492395fa157c4914aa1971625b42a98ba2928b159c2b98944952b27844f58553120129de30b862114b529be4fb824514b929b61fb8448946b298c3118a2c945f0a9c02582a08c3318645df4a0795421aca4e2c6b10c15252623f8364928f27ec1228a62927736b45d048fd864a479a46ec3df03320ef23f2c50f241d1aae30a864d146917162ab85178ae2254a09fc563231100a6936813f0a2e00a4191cf63154635d44a9413f8a2e00a45cd83230d3604fc28b80290b8a2964355833506ae04c429a854b17561f8e2cf8a2f1c650c8e014851713ea17143558bab06462e6a36dc131200d0c8e719832322cd1aae28b802914b204fc28d81a10db63dac2cc833514d917160148517068204fc0a6836b1fb6232c46785c4805300a41a7834d0d361aac09f87e30a9614d40a587e5127615c420587b30f6a49d23f2c8e111ba25ac01b856f08162d1a3f1c0290d561f943f18347066a0d5412289c48fc71f9435587e313f11f963558029068229841a38d63140d1aae3f286ab0b8200a41a3923f11fa25223f2c6ab00520d1c1a092710fc91aae4a385c100520d1c53789c913d61aac53b91b513e129de09f83350d3643a40d0859914db169c7f78a6c94df2a544a34a6d839e12dc8814947827e00a41a38341128e286c52990e90b3a4a348c1890e93cf174c86749d983420ef216fc23d0bc900a653682df13b2155c01489e723c649b455348fd8ae2155c47e4a6d85be27642b8855700522a5447e49c59ac627124ecc02905be47fc93689499ebe358c4e1402985be25240149270929349b416f80290fc921d62ab856313b11f8e12285c786aa1a2c2f242dfa4da171c01489470fc6062c16f47e38b0221d44a4824513d614443f148758d12170443a8ba09293160474d8a6e85bf00a42e3894707820aac16f85c1129209144e4889113d50b7e4fc82df158125264a385c118e618cc4a48e9b1391252616d86751699251e5058a4b0b3e14446d9890e8b8f49b42e3482587b61abc80845c7805220942e381a115fd171e09f85c7246d232610781611919209609f8a530db706842e3c3bd0a3643a43658b50805304fc0a6836706d6300c0c580290b8e3f6c53683a304ba093c36d8d631c6620842e246db8a96155c2b885350f4e35822e3c029029a0dac60181a106ce171c1d1814d06d6300c0d08fdb14da358c41285c48b8f155c9304029829a0dac12e824f1fb629b42e28a6d00521eec4358a77041e3aa41dd45c584ba093c23f8d610a6a1626205857c88ff093c12e803686b31ac414185d30882183a11fc4790b0d04fe09f85170db608fc2b1835908fe45545cb447f8ac611fc1ed86af24aa494c0c582ab22aa1adc34186850b122e3223fc56304850d660d092550487358c7af8aa2847f08fc5b98243152e49540c58eac848735d44a4423f834249545b49199152d04fe36d851716fe145c4fa835914b22ee409f8bab047e49544a38b9a847f27d45dc813f17562c4c46688c915720cdc74d8357048608fc098813517760c947dd83ef079a0f3c0ff82110396062c23f8f3c86472c4c1e28fbb177504fe58988cd1192068492a8b9b157215342868f8f1cc204c409f81350b8a171c0e586d703fe0fac2db83ef079a0f3c2d083231c210d6628b835917562e6c1a08f8f1c6604c40c58c0306d50d661a081a118062e6c1ac836a946312fc6f345898b1228c43194b4d94c6478c5614affa46e294a550c6830bc528d6639867d05a62d3a518c59d13fb192c36749e981f219dc17d8dd293830aac325863290eb1f8c2e08e3317611f8e73089c08db71f8c43a85630db6357c122915521ca27a236dc6db0fc621d49368a308fcb)) (q (ReplayFast.packedGroup 6 0x1a2c1aa4e719ce21f5a988c56b120d3cbe07687d709523cba987c1e317c94c3608482f0a61708ac42d5309921e09144b25307933a04ec4bb530596fe4c0e5c5861517094c0630a8964a5ff186c3108b7aa5fb2df430b8b82a5f71ac41d052f98ba2190a97bc5d10cc6190a97ac2e91b924412979c3c71ab20fa4978c2ab239d4bbe1ed92eb868e4baa976c64b169d4bae92a906307414ba618f88c8a5cf0abc6a752e585064b8633185d125c14b8e1cc839d03ee44040b652e18d5a182a8efc3db23bd4b7e2cc90d30b254b761229038a5b70aec1e052d98cc61822969c04f01654a36272928ca4e7124c87c4d0586020bf417a8d049c9b00d40168027003e448a61ece4d1c9126ae31089aa808f011c9394721a5a61c8461e52d7823e048c2ca4ef987463be296ac08b062a4ab2969c1b718794b465cf89690aa62e12967c30304ed396e2f883031cb54b3631e82c8a1fb133c87e52c981ce01ca83fc315059d332626a844a9957188481f4c71984631c40d98c7c987b311c0d88c3c8e4306d466446f38e421bca5f8d07f030e05ec6584bd397a6061c0bd8caa97a72f4c0be8bf0a58300ec04952bd8232059295dcfdf058d06a60f983b70351317e0eb817b18bd31960bd8c64a5733f7c6d84e4d9c9a0ca292cc4651da548161f984c70875431601d8070a163134c88150878122240283dc1f5034940ee0fc81708e6b0894169873499230bf46484f4396ae05845484f059836302c6068c131e0a305277fc03500660d447504ec382ea30624c4c1b300860252478c8f1041e262273bc1031ca539d61cf81eb03953956081821c9c9f136c1ff844c9c3f3cec21d8dfb801e00546ec4d298b321654693c3f9146d336e902865a995b13443304c91a1624312289c7090dae144c5f24c8f89261662645c05904d5322634c85e898f304c41b54a078c42281a5fbc14d1b89101e34b85950b32101c51b4be389ba12725ecc14d1f052a5643a8a9497af0aac1d64bd18936164a464c5c1257a178a42dc05918ad21462fa85ef1a51212e16182b7005120e60f48089021637ea419c0f91ce9206602d8e548e8b03e419584f90ed61d12408c03d022a06c4077819324b201c2400c10700c607ec73b47f981160c4407147d7898e0fcc21c479b88ca3b523cbc11503aa064a3c9c1dd02c91e3e0f28ec28f13198c95c45438b96190a06cc4f30b71006600c88af0f4e232406b80c900ce018c06c8857043a083c5f98ceb19b217c44509075054a229c44e823d2075036600c8801074a32b441c92cb10ae1e9c10780c901ae0874457857100ca018c5e585791d524aec96088a080331e5c3c9801902c21e5c3c783370a860dbc06d80d7019201a410e83a50f36339c5fb8d27041616ac1ab878901b204c483c47978aae3d0a3c9c01906de01942a183a51961150e2a585431ebe1eea3c2c0f100e5150e00c857906de035c064821d074a14cc83d4019a592035c06d80190b561674064821d0a861e147b1886a8f0b083c84345438a861e4c65680d88a870194031855917b2150c65687850f1f3d8c40847859ad2387a2a1c3a51032083c67340d98f1e1eec96687968033212c964885b17fa035c064806500c6087400c80d90b62083c4288819195a20cc716818102ea11c45eb40d9a59203646b4886a81b3212c06480d7043a4b2442d80190ab201a403180d90a8615045f18bf302ee0e9465686b71c3d036642580c901ae08740348065191e14fc964885b003232242ac85a11b82018c03280c901ae08745e88069191e2ff406d80d906061e1436980f301e2039c64886b7191630ac2828eff0fad1e162f88c96803315642d1806900ca018c3c287f9041e322400c8c8f17a214fc1f78e4f0d66204200cc20f00d2018c01280190a822f8c0bb8c790a66055a644c06900ce0194644854119b5216e2ac80d70192216c96787f919df08741078cee90b715642cf80d7019201940318025003208745e5815102ae33bc107883321d2216a677c06900ca33ba967c55901ae03240328063043a2f647164cef9926150467752cd9c5a04c47c191550f45212e42592c99ec61eea5e6c3c907d1212e9648d69105a32b45e6884b259704c471652c98ab23d7c4084c958ba23d525e6c0d70192019410e886b179a083c63f81771929387e716884a99e305ec10e8cf09a4f34cc29d8d269193232470f88c9115e3d0e2ac87ba99671a5434981a11e863daa464cf47115e3d1c43580d701920194357882d0f7608741d288c897ef01a40328d250a8232c22a3c5791795145608985150a8d2f6e6598bdb17ed395e26782231cad4b1e23c8640a58b18f424f52c3831a38ca960cbfd10e6106c885889c9c3f155c2b887a698bf03bc1098e1f00e11f5e3dd80d70192019401280190fae054410b8207026e317a5f4c17702ea2fa295fc33d078e0dea95ecb4f047a0aac17452bb80d2019c03286b10c1e1a641d052b980d2019c30652b7862a3f7c8334f9f85f63e7a798c1df1e6142a607590a89e4303a4790506d823a4422650c05f19413c0e0ef8f02a00302148004df580ba37d21e9c1d907a5395e2fa8e5720bd3c760bd906d08aa367c3c18013000a3c727eac0811fa94ad602b8dab02a54ace12d9094a563489c81552af80ae10aa956c10b1c4d4aae15b83bea5530c941f652958672400a245c48b0b25) (q (ReplayFast.packedGroup 6 0x1fa63028c1300d2309c011928d182e0bdc25384b3184203e433c86cd1836078c04680690c0a304c87583f903de137460d87ed181a164482484a50fd2199c3b780e302062f0a3f6cc1b0c0a304c87583f903de13740c587ed0fd21f7c51b863d182a0f0c1d48ace8fdb1dbc5e1846908891fa676a85fb00d20fe40468419082a1f7c89d81290b1a14923efc173208a049c784476f98163ee473245a38fbe3e7c2f6845305f619dc26085a30ede10ea2d1c67705f617b422984c10b4610f43b7c7590eda197a2d1c67705f617b426085a30eea197a2d1c0150012003c33b82fb01f21f7c19582d10bda114c26080610dca1cac3b7807304e618a45e18c13051e30441698c150a1218ac78a874f0dfe08042d185570b6d1f7e2f682fb0cee130439e87710cbd1f5660b82fb01f2115487e8c130faa1f761468c188fab305c61385ed08aa19dc07c8c11007e01cc79486e90e4a3d8c31447d383a605c23e8cf9d18191f3e82f8c1c8f9b008c33986751842305c1868e048f9702740e847218e4231aa3e3cce717c205fc64647c581de38723e1c7c305ae0b4c61947c3985a0b5464d47c1960a263c09e8a1a8f732a9c4b5856517111df6073877c8f430c1437a4013802610e23cfc3c103e60eea3ccc69d0766191a3cac23d21951e4609581a48f1b170c7fc478b8416372a0dec14d200900be14182a68047319c043808926521e2c3cc9319004606f40178803101a2024999861b0392201c3e085c9188a44e415787dc805f008c3cc932918ce00bc99987a11176186c84a88b8805f1e6481381bd074e4c64994802f18cd06f60119329037a39bc41d8c7f0f861e5441a41bd80461e2c9948c6710061fdc99990790f21008e994802b00361604011878d1fca0542011c0230f32319c73788470c364a1c42040238b02008c0de878da652021c04481c90f324c643c593350f3d06f69948023074e1e6498c8c67204e00be3e6861b250e021c04481c90fa2234463487e880471e2c9948023010e00bc00d802d037a1e344068cf70fa91e360de87990f164ca46338023010e00bc015801b005a189c3c693308f43097c3cc478d8f1a106c3fd478d829a106c3e241bd82620e9c3cc802b003606bc0c6815102a6409c21081bd0f721e84048878c8f7310842c093190ffa1f1c81387de8f33319c3e98e6f107e1e6445b87cb0c421ee43e787d5031a1fb409888690ffb08140dc47ed8f3222dc3e98e6f107e319c3e586210f9e1f540c687b9265221841028feb07d60e8c1e3882a8f9f1f4c9948c7e8f97319c80587ae8f334ca4633808701121f2499981c90f961fb431087cf0f321eba3f6c08701124ccc0e487b90f321f523e9c78b18ce203431088048f9b021c04481c90faa1fb462247cb98ce225c31088928f231f043e487ff0f321e423d4c3a31b891e6699987c9010e02243d4479598ce4ca473793330f2a1f2441b8799027208141d18c748f2b4ccc3e4808701121e5441b87a90f311e5699980d301a20f8c61f87c9010e02241e3881f0f2a1ea62b587a88f8f219442e8855106a1eae15787aa8f6b021c0458c488f570234043808b0112024462a8c3b08fa0634421479f90061f043fe880908fa1e7a3d4c579188631c23cfc08d010e0224625879f199a06dc620479f811a021c0448c4b18dd1e2e9948c67111e1e7c1a9801b0056055c043808903921e2c84c479f98ce22ac313888f113e4a043e493190f5642643e381370f6a1e7c20b87a90f42406473d47c7a6321f143e984170f8e11f46aa87ca8f571f343d58cc7826e426244fc88f18ce22ac31093290f5e42640438089026204dc0e487ce911f319c44f87a5911e1e9244fcc671156189c3108cc70f5e157c44f4cc7883649b2455cc670f7222ac9949337010e022409881c9198d4cde84c8c66a66b319c40686210c4e201420b87fa916f319c45d8621116d22ae2af88aa998f1ee409b87d490c3319c430862110d120fe633883f0c42211a447c55f0ad6223a633cc671186331c93f53338f92008c043802f0056006c0169330a4ff1efc3e4889b0aca034401180c7010e00bc015801b005a21bc10e820f24fe4cc60a98cf702ad49fe0438089039231f409c87da998f1f242bc4c7f8046021c017801b005a33da633c0d1018e319c93f87da98cf319c99888e098cf1efc10380d1018e06bc10b80870116022463f8cc718ce39bc42782af18921fca633c1af0f7e00ac00d8089102a054409b8c6698ff1efc10380d1018e06bc10b93330b020354015801b0b0606344278e6f102a054409b85ab18fd4cce0d7808d010e00ac00d8089199a0634625884f1cde0542998d319119e239c30a8ee111b10fb610583eca65f0e8c19f8f56a0b70234045905aa65b170c32682af0c654cae11e82eaa6530344063821c87cf08141f35327882e38da871c69521c531661a38c589f03023404586469cdf022c0448f8091b7380c73790508fdb1fb446d82af108d4c9635692d98ba24b62919c6ad24654c8e019852120f7166483d8592a643028417782bb084600da98fd31d0576448a98ec0370346354298dc5cb00660afc1a78f551dae0f0426f81a309394c66045808d1dad4c5e15f90cb06770bbc07f80ac82670cec0998356a62b13cc4a14a778c2e259a52aca7714aa186c52b53138b2236320b3c11302cd09d611182748d17) (ReplayFast.packedGroup 6 0x30646078291051a07bc60b8c27182230940788675007e134482688190eda116c230865f183a3084852c5eb1afd3c565e18c1b060e412460781e903de303461284d1214a00fc608828b1e2a03c460b50a583de3094268830700ba074c6f780f1209f402c60b50498e9a309a736ceaf03f6309426881f3181a020406f8bc301de02dc736474da0161d32822ce5f18191d368228c291786306c0e980dd182e0be461e836f0e9930f65e18c1b07ca0be407787dd182200fc61e82d105a630541188d6b1aae0b2460e85eb0c7a31dc60f5045978603bc60d900b182e19d472187410fba1b9480cce491821402e1488c188e9b03bc1f2874d07ad3fe61488c1707ca0cb633a832c9e2b02040e98f151c893fae06f81ed03ee07cc0fd8c0f1816303461280ef02f60204736d1d31cda307205bc0df0196035c5e180b706020c1c17d8c151836305c81a81f703e607ec6078c0b1f4e30940bd828b182200fc03786e10e0a1e0c85e85391db7200c60e4e6d9faa14e4401cf3518451966034802301c63ea41798317061a30546098c170106089c736827301e241ac39886590e9e118476d8c210c5a200c60f48ab860a12f432f4027846230541148c11005a009c7f58605065622ac60e4feb806a3e6460e8fe58a823e963668c249f3f18147ccc4e308993ca60fb81729e2b00fc6254f0585f20c1c60b8c29021a13647354e8382123a0a780c29310d2305a757c2951831223e6c58c23009a309c081807d1afa11a4610888f183939ee227844a9cdb008c2f885ef183a3abc6144e6586223054041830b182e0c64614805d05e603e426286771ffd38763a7865e97cf0ea40cb427983c601741ba8be71c22386c395801104f12f9e005800d17cd37c6041822720d533de13c870b209d2a9e605838f18350cae0418605183a018461380e5019e032c06680c706562f0c0838103188630846078c17098219e417a82d3154e374a195c605183a309c2f580e5019e00fc22d807318ee1b843748c1f0e6633dc3a18c1705ea0b4c159832b0c5619e41fc8c210966127a67bc10d184233dc26084c5183a18146144cf78212303c072808319ee0bfc1808c1b1bbf1b0c6144da9824e43fa67bc05b1be21dcc60581d503b2303460d838f1f3933366ef80729937307c7278c1c98ff05ec45b4c7185ea0b4c7538e3098df150445b4c6b88b6309a634c44f01ca30847db810708d6303c5e18c2318cf061c03b4c55898a3082625cc19051a3042624c62b059d31163b48c109887018c08280e298830e9c0d781a4987f076417c87729877020c17f8e108fbf02e406084c1097e130c2628c1d183e3094614808d1c9e4a343ef8c1698670bdc17e8c171cda3052616c0b901823edc08484c1097e130c2628c17183a307c6128c290fbe393a5f0cea11f492b3e60c838718152a9e0e981d703aa302c606812502d927a62298c2691a317c461347d183ca07843e88c0a9177040c7db8bc310ca00fc44f48b9807e31da45bc173181522ae6c991f68ff713343fd8c24913f03cc039488f8046040c03188ab001e00541f98c1f116e223c26f88b90be2304c18c80e303de227a45cc10310ca018c260843d0a7614dc6058c2503d6418c700928d1b26303418c8c171836077c60980f920d522ae45588b79852168c44b48ab82062194260888f087610e42f8853b0a6e304c6058c25063207ac2728e00911f008c08180630eb2377444784e5113f16b46124897982e224e14e8c18911f16b461281ef01c60bcc18a8319182a304c11385f104e521a62d18c2690cb11542288bc31b16308a430c2d3065521761c38c1890ab0fcc72387611c1a3e8422d88479afa2f0a421c1e9181d21061c18c18907f365c60e483b80be1bfc6ec8765002a122241bc0cf06260b8c199483581064292419cc151f363032415c01520bd207e07c830508aa43f2406c4b3216120266c988018046309a3fdc4c70982307c610808d1001196605a85ef1c261cc43a786590c5618b460f87fb16b9201e33a85ef00460bdc02f8221001a00540038227182a0c4c16482cf05a20edc1958c0d0e8238343728fa100e630745e18807184a13440f08804900f01a418984e103f620047d48c21020613144f481d5181d196633a85ef05ee1962165c6750bde0bdc40280830102003460a8c0d1b5209cc1db831305a21cc4165874f0c56196a402c2f700be376437e8dd30442089c3b682d1182a196c7cc8db10c560ecc91747a18bde1fdc3d047fb83a603040b584e710063edc60781d503b61fea401c4db00d219d42f782f71f52305470987310e9e196c31584b323751da614d8c1882d7030461085a3183a1da43ff816b18351ffe0f381df0ff730942c88c0c8ed30ffc26d867516c21294253862b09f23b6c3b6876882d730842d18c1d07fe01a42f780c103a6008c17b816b181a07740f08c0b184a1634727816d02e200741b7913b04ee174439884070ed6129c419416b8b2230940f28c0b02d630623fbc003001a3c023efc5eb03de138403486051826309c17b80230cde3c940718c2102062f0c23087e9183e1f7c6cb47e9810a12fc37a47df984e30840818bc308c2181460981ef0d9a306c3f48441004617ec2f580690fbe0dbc9678deb0dc201cc01c816d025244ea3f6c1e320c6302a3f4c3f70c0a302c3f48a37209218ac31e86cd1e09))))) (q (q (q (ReplayFast.packedGroup 6 0x9be1878e2680eb03bc0c380708097020c1698dd2804f01d45e18027089e012c1378c1c80eb009c03a8c210096307406f845f1005009e03a8c210b4a009c2618c2504f20e1c5e1427980ea308401384bf183e012c60e8279184611bc6cb427980ea308401384c3184a07bc2d98c0e804f01d46108793181e009c60d81fb016d09be06f80cb04f1009e03a8c210b4a09bc4498bc30f26303c0138847181509e6222802100f9009e0138c1300ea30842d2827903a60c0c7404e0782fa308a13cc075184216940258c1d004e304c06f8085010202f460f8c0d07fe07c40f981f51816306c61282790a7211142378c2291271e4c6078075184216941c380b68f2701d461085a504de009c60981d3111e07a40f68bc3181a306c04083030de9169607980f70b49112e4478c0e84df17ac0258c1d00ea30841378bc3111e303c225846f0e7b16cc611444b8096307406f844a84df17ac0258c1d01be09bc39e844a84df009c609830304de306c7368e8b20891cf64498c231da6309c3c980030e79224e02584671839012e03a8c210096302c0f58c0f108f07e405bc5b11849012e03a8c210982009c609805f03a6224c6118e07181e03dc4238541184a07ec0fa8c1b181a3e9c1818375010238446fa872b02f62f0c23a80271826032c02580b6908f01d46108e07181e03dc26080271826017c0e98e1f183607cc60680811c6a211c7088e0d13d210f2423c02718260bdc60b80751842381c60784c101ee3c744234e35804e23446094e1f80ea30847038c0f098203dc0138c130606234413c4e0780ea308426080271826223c0f481ef03da2f0c6068c25183603cc2a08e38912701d461084c1004e304c29d8893181e223c0f481ed1786303460d80f31c71224e03a85b31841211e4498bc280eb01d442348958896307205bd0d7182101d66138027182622540778c0f03d607a40f68c0b181a306c1ba80b71d3e38d43868d9f000e377437380750bd64b3a05bc027182602dc44a80ef181e07ac60581ef184a07b460d8e07183a037c0658dff1da5381e1ba85f108b6150472d80151c0d225605b80271826074c44a8c1d0be2116c70f8303183639b485d8e8b9bc201da736c1ed03ee303c0bd8c0a912b22546b5c0df0196141a3c9c02718260e1c61284630f2522564218c1f010a009c6098387184a02dc227846b18463b4c3c9c0770dc21b943828fd1183607dc0f98c0b181a14e47d38792908711946cb473d9da6009c609805f03a637bc0408c0d03e207cc39e47a1860a1e823c1cfdf059d030e2e8863d0c1502de05c8387184a132460f8843018630a405c8387184a133460e80b70dc2132460f807721623b4a1c3c0271826074c0fc81fb03de302c1c38c1a818702e406180271826074c26890ff184a07e40fd873d8ede306a05bcdeb0e221c140618027182602dc2f58e1304e609dc60a822100221cf46058375183607b40fd8c0f184a1e0c2648539183e365c2358c228e7b074c06f80dd03e207e46068c250992307c1ff863d01e30b3c25283a71dd902de05c80271826074c0788c1b016e30940fc81ef18160e1e8708c0e81e307ec61280b78992393c60f402783a6009c1c38c0f111e07ac0f481ef03da2f0c7dc8c0d184a306c05b808118523064148828d184e305c60880f105f200fc39e874188c23fe21c3c38720911cf6610873d183a116c26688188e7b18142358cc8870f009c0bd8c0b18320e1c1468c11007e07c460680810522305c0fb8c1b05f207e461280b7185203bc0e980df019616c4610873d208e30546ab8d6b0a0e17ac60e844f099a0de239ec05b03a61d0439e86e51fa601cc60f8843889e12cc44a4027a09e009c3a6c0f501e21696607888f1785009e8fb81d301ba306414a828d1786309c608805b23a63fac3748c250e86009c60d82f91fa6307c2d28c0b03d6303c1f290471d160cb460a82d1185208c496645a598320a540138c1b05f22f0c8e986e90e86309c7f58c250dca016c421828d182247dc38887051cda1d346148c0f03d216947d38329217a0b4c60e8d6b1829009e8fb87051086074c0fb81f32176302c7d38c1d1cda059461480271f5d16960e981eb03d207b474f8c0b181a3e9c60d83cd078e059404081970b4a384285dc1d303ee07cc0fd8c0b1f4e42ec61251f78dc2474c824432d85f60cb28e9cc27209e037c078807708c6116c76d4d7f9e6a3072421c7dd108501d6037807501e6116c6108d7f1839210e6088843209d3a7e0f581e9181637b460648439d5e2f0c01f836f01e201bc3708705208a30641c38c2718163a7c3a68843181941160f681f703e6303c8228c0aa377210460d4ff9898620627f5c1f903f607bc605874d181d3b4e6118fb9030e07ac60740b79da602dc6134ed389a243fc61281f91f7102de0e980df019602dc60983050bde3b4c6058fb902f6303c0f481ef03da30347d38c25183602041ba82771bee1cb40798d9f18421e3c6ff8c1c9da70c140e981eb181e03bc76987a0816f016c03581d31cda02dc7f58c0b183607c40f58c0d181e0204077877318321cf47fc50ff899e13142658c1d1842307c858c46b1b2d3b4e227845b08c230747698c209e2b150421e4e6d9e2a07b46078e6d02f641267578bc29e2b3abc5e18f15010230340f48c0f02f6412278acbc318360c1c0e98f1502f6) (ReplayFast.packedGroup 6 0x80c4ae43c38412306c1e18c19070a1f4a1e1c4bd017a304c02f8125181a020405b801d018a1bf470886ff0e2e3774706876506ee30a41e184db09a6307461085f5105613c625e80cf08761dfc27843c3824a303404080b7097a02f4609805f018a1c5c37f876506ee30a47088e0d019e082460d8111003a00c460f83c3059e0e9c8288c2509c2135c60e8c210bea0fcc72c843b09e32f0c227807c8787307c61484bd010202dc02f86ff0eca38443728e0d0dfa1db43158f6f0786160c61284e109ae307461085f507e6196c21d84f109090f0e25e8033003a122424383f3094e3074216844f08d2119c5e188ab00ed0dde25e81110062138c27284df183a309460f858320a20fcc1e14209817a304c02f8125181a020409380b7022200c41e281df0412180c396871706ee12f427184e509be1bfc60e8c25183e1d942c1905107e60ea439c848886ef1cb438b82090c06049460681df078a02f460980810252049c05b803106ee17ac7848c1d0c7630542ff85850c5618f46128c1f099a160c41d463b83be02dc0888033044e0ea441a8e13032e131c3948581183e3854252862b056916162ff863b10a90dde39687170412180c0928c0d03be0f1405e8c130252049c088803300621d8c6248377183e30042ff8d95182a16045f34377806608246248603024a30340ef80bd1826049c09487630e5a1d2c38b83c5022200c45b985ff182a1b1c1d48f310d3a065c1bb83710b7a16125b9c05f0c561b1c34e863b16e531261048603024a303404080b703be02f4609805f0066049c09487630dfe1d943968717078a04440188c251892307c2c19051075230542ff862b189712241f98776989330346008c338b2a1292600c05f0c5618f45b9cb7318291d8e3b18c25099a1dde7cc8c1c8ec73e6460e8c01098e307a396c2090c06049460681df017a304c02f80810252049c05b80c50e5a130425f8c1d183e3c24727472d8066049c09482090dce049460681df010202dc05e8c1300be180c062802b004a009c25e80e30eee309439683c500621d8c60e84c7183e30042f58e13182a18f42ff4c018ce222e631c88558d8e1a723bbc4c3099a30743b1cf0918d24172301c0250056009c07285a501c613646104209824a30340ef83c5017a304c09380b7022200940158031004e30a430180e50b4a038c61084d509ae134c60e8c25183e17d42c182090eee1d8c6568e470e7318ac2ff8c148413169461084d7184a134c60f85830e2e064c0d782091802303a301cc290e7204946068081016e077c05e8c1300be1e4c37e876d10aa3094301885d8bde309a301c0b7195a18ac30148558f2600cc76e8c1d207602f460985f5024a303404080b703be429a3c9c4cf0996326a39cc0270e721ac40b84603824a30340ef83c5017a304c02f8127016e00c430147398bd630a40928c0d03be0f1405e8c1300be04a409380b700621a742e886038bfe305411383a90c060ad43168c1f106a181e01980250056009c25e84c5099e127c6108c1d09f63b3a301c081016e044439c8e150e2e1bdc0cb84cf0996160460e8b5d183d17fe1de82ce817b217405e4379899e3c045e1845506f217f62f68c26817b04a40938031051202f460e82fd8bfe181c34e40bd8252049c0188289017e30a42f58125181a02dc21a80bd1d5e2f0c2fe82fd03c2309426e84d7183e30841ca87d48bfb133c08880310b4a308426984d7183e309461383f30b06116c21d88550ea63054389875f20a20f0e24483a718910bf605f8eaf178630a426785eb01020bf205ec129024e00c414480bf18520094015802701c602f45e18f01020e308205ec02b004a009c07180e50252049c0188289017e30a426785eb024a303404080b7017a0bf66358378817b00ac012802701c607840ea8c25181e3edc7e587d4816f0bcc05e82fd185200c405b83c30cc60a22225cc211f6e041c6078bc302f6116c03b43c3816e402c60b82f923750e5660e8289051617ac91c8c11178622e4613438f80663e7a17ec2fd016d0cae012802b020e39f205ec0b7017a30a417ec2fb209d05a61c78168817b02dc1798111006202f426c84e309ca137c6108c1d184a307c17e828906de27a41958c0b0a821e3c1c7cda10fad0cae01880b705e60bf4144812502520e541c78c1b256e1e4a17ec66d017b02dc1798025005600c401380e3017a0b3c60a86710656312a05ec02b05e6009405b8033003a49d405e8671017f17f430140bd806600ac012801d24ea0e9c05b82f3022200c40948523025a302c2528c0d183e02f42f58605183a0ef446d8fa4817b0a241ed9067078502de012802b18260c1418182f71852306c60b8c33184202f47e68c0f0d9a02da05ecc13060a30a426f8c1f09c630741f984e5184a00946198c2105fa305417b8c170606306c05f80bd05e60444018866905920b3c17183a7076e3044606822320a21c5436b803f178616c42254c33860a30a401384d9186522ae0138fb91c123062449c1e503c2302c6068125108f009c0b6474f8bde0c1413987310e9e22aa401c3050a8217d467b4749898a133c2658c21183a307c0468e0487af303c0eb836f01ca031c60b802700d605ec0878c190706306c78283e507ae1d24372828d20311e4e17f8c14871717ac302877f18390e1e26283071c2109e61a581290715)) (q (ReplayFast.packedGroup 6 0x2f460580250056009c23743ab80660eac226446f9dca043460d8e6b06ea304a236c0b71aae3054041881887570cb41b780bd181602dc08880330062038425e84e109b613542718289184a307c6108c291826079404285a507561d542248c0b089e181c2c28bc2875702f460584e1184a00cc29c844908ce308a196c0bd181602dc0888033065a12f427084db09aa309460f8c2103ca02142d28e1b0a72308c1d5846708910eae19684e1184a02f460584bd03ca135461085a5016e136c60f808500ba1bf43b684e3185217ac61386730cbd0cb60198445017a113c1d58d9f0dce11b45e1846f18260cb460b865908ce3ee232cc74d00ed0e3e262838e865b009c196830b0e920e3a237c46d17860eac6cf86e70e1a377422780b70cb6196460b80b9065911b6447846d08de303c39e8c208cb3113c05b865900e5196e3c28659800e09c21d5c0bd181600cc013865b1836196406081d703ba303c606888f025604b45e183ab182611343308f091f6e03c60788c288cc30cb460b80b7006611342f58f0904ee30a439886771c39196605e8c0b0222196232dc0bd181604440f1865982c6181c5e18f351f7118ee3fb8df68c0f223c2378e07181d0cb605e8c0b00ba02dc08880330c0e0c3c185830d061230a46098c1b182a078c041832d1c221694610844508d6309c2f78fe31bba11b43868bc31f723c4231cc70b1fc5181e05e8c0b016e0444012802b004e038c7028c4301ca04246108bc3181e05ec0eb81631bea367c00186e700e217ce2308c26875702f4605803303ca075c0ee8c25181e3034793812b075513c68058c12871f0e3c61443ab85fa1132196c72b1d723f8a101c7150e56089c1ba8270817b00cc1968c2909e21ddc05e832d18520c646098315182a089c05b820311a209ca101c0bd065a30a418c8c1300be0494606831b18360c5460a83a9044e0c3c60b874d0406038404080b7022200cc394872b1c2a1c4c70882b5032e131c31583aa89e302f41968c290632304c18a8c15044e0c3c60b874d0636306c0708125181a04a409380b70bd63c2460e863b0e3209ca196c0bd065a305c184830b182a304c27887290be617ac70945f389e21ca405e832d182e0c2c6098309182a089c3e780bd01c200cc22644f1824a303405e832d182e0c3460d8309182a0ea41858c13044e080c07080b7022200cc70a8713056a065c315862d075716042528c1e865b0cb460e83ab182602f4070803305021132196c3ab182613c45e1805b024a303405e831718360c4460a874d0406033404080b70222009c26786fd1bd21d0c0d7832d07ca0854607432d8e9a0cb461344f1824a303405e83ab18260c5c60d8311182a0ea460d888f181e0f943a68735051e30421d5c74d0406049460680810756309426884f1178621743a685f28bef1d342fa85f3a11631122c2c7a1184d14f603b844f08890eae1d584c5099e30843cd8c1c8757017c3a68203024a303404080b70dfa1d0c1d58c1b09e22f0c4478c0f1c8619d461344f1840604946068081016e02f40708033004e13c460e85f51dee37da278c44d088a17ac22786f487571d34104c2cb184d080e05e80e1019a049460680b7004a00ac05a80c103c207540ef8c25181e306c6c9888f062e30a45e18c1302d6307463590fc82d7009c078c659184d02f601980250056009c05e8c130406038c07283ab185214f460f84f1183a03c4607810b1d06305c1048445089e05ac613420980560094013820301c603c46078fb7075630a47418c170cee13140728209183602f46098125181a02042c2880481e314f460f83ab185202f4078879325c2181a078c125181a07542c2853d183e0eac614802b004a009c10180e301ca02f4609805f010202dc08880330062031437e87170eda20d43308c150c5603c22c2c4f1183a14f460f85eb1c9d13c61d58c2900560094013820301c603941048c1b017a304c0928c0d016e17d426784f08a7b0eac614802b004a009c10180e301ca082460d80bd1826049460680b7099614f460e85f509e3161460781d509e11616072888f1f6e219487e8bc28a7b0eac61484cb00560094013820301c603941048c1b017a304c02f8125181a04a409380b70066113422285eb0d5a113c34e85d1184e1f34800865f03aa1dd4607872b1d0609cc4038c1689e302046fb836f1d750f0e1d39050875700ac01280270406038c0728209183602f4609805f024a30340408129024e02dc088803300621b24366869d184a07841d58c1f0992160c06286fd0dfe1c5c6ee876520a20e9c1e182cf1da230521e1c62b0ba2312a1d5c6391865080e05e8c1304060f0c60a8227097a04946068081016e0eac60e84e109c6309461481e110ba37621d5c585184202f460982030786305411384bd00be04946068081016e04442788c2909ca137c6128c1f03c227a40628e111bb21c5c70685f30bee41443eb83ab0a7913c611384bd024a303405b801d20be17d439888350eb607842788c2507e6137460f458584060f0c60a84bd019e082460d80bd1826049460680b70056135474a84d7183a30a461285f503c220d2101c0bd024a04a401385a50c06308426b84d30b36080c5e180ef1c32303a101cc0d0b4a30842698c1f09ae30942c184d51852223c0e4860d111e303c60985a51842135460e85f5134a) (ReplayFast.packedGroup 6 0x116c5e1420386ee303c1d58c1702ca30743008c290bea02f460580b71832080c07785fa840707942a0820286ef0eac60b8165183a180461485f50c7202f460580270c120ddc195836f06ea0f8c60d463982ca307405e8c0b02220c241868c1518360dd431c878e8c130644606819d0756305c0848027042918061d58c17017a302c0f28165183a15040c88c0d016e0444013830f0c060c4c70d860106de0dd46078c1b02120f8c0ce82148627064460680330062020c0428c150626307a300c3ab182e0c3c30180bd181607940b28c1d0a8202dc088875502f63b0c2fdc29d178517de31e907e8a7b17d410143ab8e9a0dde05e8c0b03ca059460e8541016e0cb646882028627137c31e82cf03461292101cf3b1bf610fa0c8c203032108263668c1a84070c4c6148209182602f460581dd0102059460e80b7022200940158027061e180c10180e3188604240868bc3181e30840bd84c10cb237d2101c313185202f460581dd0102059460e805d016e12f426f84e509b21bfc60f8c2518421d6c1f9854113d210e20c8c0bd18160824609819106ea306c1898dde832f18f42524191982e065c1048c1302ca307405e8c0b004a00ac01381911836080c25e84c10ff6038c7db8bc30f02303a101cc170322306c3a68313185202f460581dd0102059460e80b702223f9470d4191832e1d341898c290412304c05e8c0b03ba02040b28c1d00ba02dc018802704061bdc71c832d03221c4c3af8541182a0e9c6128377059e18ac31e8c1f07e63c34244420382ca307405e8c0b004a00ac01384bd0982038c61081071f6e2f0c8568c0e832f1d341898c290412304c05e8c0b03ba059460e80b7022200cc070831b062a306c60a83750752080c1968197098e160460f866b09490c4e1048c13017a302c0ee8165183a02dc2fa84cf075617dc60b874d0a7a0dd41898c1a8bef0eac0708165183a082460980bd18160774088802706120c3460a8c1b044e0ea41ba88031c42309439487131e1a065a1d5c165183a082460985f5017a302c08880250056009c1d585f701ca169419580e318420dd426b84d31836309460f8ea711b517de0b28c1d099e082460985f5017a302c0ee808100ba02dc37e86ff1bba1d6c29e85fb182e17dc82f8bc3002a001c21f81611bdd17ee05e8c0b0412304c60c8165183a133c0ee80b70102017437e8ddd0bea0a5c8308c108a7b059460e84cf017a302c0ee80b70102082460985f51bed0eae0b28c1d099e082460985f5017a302c0ee8081016e0dbc6fb832b82ca307405e8c0b02220094015802701ca16940718c2109ae134c6128f23183d08260b28c1d017a302c0888025005600c40138209065603942d2874d1842305c1858e6b04de39e414484d3185230941b78c1f184e17b4791432b84120cac05e8c0b03ba02040b28c1d016e0eac6148c19052a309c5e185ed0db10eae04080bd1816077405b805d0316082419580c51b3e059460e81110062009c18c828906de0d2c3c7812f184a148c951432b82ca307405e8c0b004a00ac0188027097a133c26684c1185230946108319255a39e414480e3020e0f5c5e14209831602f40b282090a7a30840c5832b062e0eac05e8c0b03ba02040b28c1d00ba02dc012802b004e136461380e308961b843b984cd1f4914f60c5832b062e0eac05e8c0b03ba02040b28c1d016e0de46ef43ab82ca02f4301820886570cac6134191817a302c04081dd022202dc02e86f70e260f4c0c88e89181d0cb605e8c0b0102077408880b700ba1bdc3898ee9075206bc1e98219181d0cae0c58165183a02f460580250056009c10483190c060cac25e84c101c630847db844b021a041c60786e1182e2f0c3828e5f02f60dbc61e432b817a05940c582090632180c2f580bd181607740408165183a02dc60c82950db22f0a104d27d23f2182434b812e82cb02f4605805d016e0eac2f581650412304c3028c29184e0cac606808103ba0cb437e876d2016305c1c7c6750cbd0cb61d5820918260a04012802b004e03942d280e309aa3082195c12b025a0bf2104c32b17860eac2f5832d06de02f4605803306ea082460d80b503ca07740ae8c25181a13847cd8c151c2637ac370853c841300cc01580bd18160cb41ba8c1b016e0eac2f5816506562f0c189836f004e082460b8e051842169441a8c151f3630340408dd90dea088c2278c11106e1112104c32b178605941d585eb016e00cc3a6820909c6111422787f70de908263a68165017a302c1968375183608246144313861a0c4c60b8c150e9a20d2195c32d017a302c3648661004e0eac0b280bd1816223c60781d7071e0cac61085a50bd6306414e829b182e3044613908b059602046148c0d0c0217ec6dd438f8bd60c341408313182e304c60a874d1be105960b28bc3065a02f4605838f0d93306c1ba86619d5e304a1c7c165178612f401980250056009c1c780e3063630a46bc8c54871f01ec0838ed51842130c6124165897a0cb41b780bd181600940158031004e05947dc817b21fe303c6148faf18260dd460d831b185a038a0b2c165017212f4019853c82cb0cb405e8c0b02ca30842628c29071e304c32cc3750c0f1b0c60d4165806612f408880c1017a302c370870502ca1114013846b184614e461285ab1f0615342ab894e88df306c7d48c14889b))) (q (q (ReplayFast.packedGroup 6 0x43fc7e88c24887b111c01183791786009c735853f183a0a2c6088191087914fe2708443184a0c2c01180271c0a30842d6857d1845111e22384f0887b0de45e1845b007e12f4004802718ee01cc60f86e109ba1d44612843d1e2a2b3c6374447887230a41bc8bc3004e0c142268df9182a080c7098deb0dc2111c60e84cf08d9111e73d8379178601dc0ed8fb907ee119c223444d860a008c1bc8bc3004e038425e844d08da307470284e109b630846128c1f0ce611843f4874f03c2079c1138c0d183630541db8fc704463042236c45b0da511361bc82028873008c1bc8bc3004e02e41878c2101c6169425e84e309be139460e8c1f184a396404287591c1a377463b803f18220a2c6098fd11c26306c60a86691f8e0edc1d98c0487af0fdc01b43ab85f638421bcc379112d0e461b78375116d0de61bc8d7d18410de63308009004e08244478c0f004e16c46128379010a020460f839118190de64478c0f03ae1da44478c0f0b66308c2d88c250e9a309c608822306f20e568758c1c86f313042f8906a809730a426f8c1f09ca30944f483f3010a01842d284bd04da08a41188c11182a0bd41bc804b0dfa384433c873b1c1a0acc21c843b0c5e14fc2fc437986561f421bbcc170cf21d3427184db1852307c1bb8229046230447da8c1486ef136c60f84e1184a138c614874d00120a24195904906271184189432b83ca079c5534313810a0bec25e881900720fdc6cd427789c23afa00acdeb0ea2417c00a8fa0817f0bdc3a68009004e1b9439580770cb602fc7dc426f9816078c3b7420982da302a101c1911785076e0048846832303bc60785a51842009c70c4165835a3032096c1db1fa502fe1b781728173043413740b7981e2f0c0bd80b70c0e02e40608067017b184460940b79002009c05b830f1cf102de6078bc3182e02dc25e802701c602f460986cd07ae2f0c05b817b187a309a05ed0ad0c0d02de18c831b182642b460d40098066059460e8191181a04ac0968009097a133c26684c71852309460f859111721292004c0091826080c6128165183a009c05b85a50e9a0cac6108c1701c2113418783090b5630a460a85f51fc6424c05f40b782ca307405e8c0b0012304c1018c2503223034012802b016e075c0f18c0f1836223c3668bc3185208247928c21103e305c82c8fca841303340708d8d033e443a05bc009182608241b782771836059460e88d10012304c0c88c0d016e20d47cd8c148413059460e80090412304a13bc165183a02f4605800918260dd4104c20904ee30a418988d1016e00246fb8c1284ef00246098165183a02dc2fa8df702ca30740048c130bea192c1018c25032230340198083010a228c60a8c1f09ba1644252863f22ad08260048c13040630940c88c0d02ca307401980e10412020c0428c15183e0c542c884a5185218fc2fa9157114508260048c13017a302c02e80b71c221cac1048c29062a375460a420982ca307405b85f504ed00261018c2500120c4460a83191852020c05b830b182e1d3405e8c0b00ba0c5c60d81e30dfe1d9405f80e1004e16aa05fc191181a059460e85810b22391c60f4009840630940c88c0d025a04ac05e8c0b016e0444018832b00120ddc61480bf06260a241b78e1b03c608221bbc377072a2f0c0b28c1d20161f52004c377040630941958191181a059460e80bd181602dc004815f075630a41ca8bc302f6303c2258c1f010a0de21d5c0bd181600240af837709ce080c612832b03223034096812b02ca307402e80b7004a00ac0188027017e0c4c27282890ee6038c37086cd0d5e4a141cd8c1105220a5445d810e80130ddc1018c2506560644606812d025602f460580b7022200c40048bc3111e303c0eb8395185202fc189828906de37d21cac1651e023072004c165183a02f46058377040630941958191181a02dc0888031075600240eb81e3181e306c2258c1f0d9a30a40b28c1d06ee080c612832b0062309c42085a3072a305a225c4dd26250eae1018c25032230340138085183e0e4626e85910b55002602e8df50dfe39141b7875b00120a242f5877e86ef080c612832b032230340b28c1d017a302c02e80b7004a00ac0138c211e4a135c60780e303ae16ac2c88c1f010a1dcc370844b184d0cae012802b004e03942d280e309ae3082101c20318260cac3a6904e8657064460683ab06560dbc018820318260c5c144812d025602fc7cd8c15010630a42f580bd181607940b28c1d0a82017405b8111004a1d5437f83790eb6308478a8e0306ee307c7618839181d0cae1018c1307560c5c05e8c0b03ca059460e854103223034096812b016e0444018878f0e1e1d6c1958e1b010602140078c15183e10fc1db85eb225a0a2431f83910d390cae0b28c1d0c060caa1d5c2031826059460e80250056009c1d5846d01ca16943a68c21182e09bc185832b985217f4195446d983611b40b28c1d022202f460583ab0f1e1c3c3ad87090406304c0f2854103223034095805d016e00c470d8c3b001e305421f83110bd60a24357839a88db0eac0b28c1d022202f4605878f0e1e1d6c1018c1303ca150405b829106ee305c21c874d001e386a1d5c203182602f460581e502ca30742a080b706de402c60b8c190e9a0a5414683771786304401f80730dd611b440c875b0bd642421bbc295184e) (ReplayFast.packedGroup 6 0x1c1479a8c1d0f1e112c612416986f22f0c00280e50be601ca0b2c1631bc23922069c36f03b6302c0f1800501ca0de45e1805b0ee6384438d870901a603c60ed8c0b03c6001407283791786016c004802718423edc0868c0f182e397c1f283d3181a31043e240d383b6302c0f183791786001407280c9018e002460c83810712034c608803f0be62062069c22917c1012e0ed8c0b1836078c00280e506f22f0c308836f03b6302c60d81e3000a0394067837917863ee40bd8c0f1f6e042460b8f35183a11540258003001a3bec3c240bf88be319a00ac00501ca0cb2002c0d3183a001400a84e11126309200ac0d3183a0de45e1800503b6302c0f18c1b02d2009c0ee8c0d011201a40f28c251b2603c2002c16b182a022c0b480d3183a01a400a800518260bdc1bc8bc30e9a016c01383f7017e38440428c1f09b6038c18a8c2902ca17ac3fb8173889e365a0b2c0051826217445140bf81a6307405f8445017e0594610816901a6307400a800518261d3427184db1852307c33b8085089217ac1048805183505ae0b28c2102d2034c60e8015000a304c17b837917861d3402d8083106a3f6470885eb0eda0fdc05f8f8720ba307c614862d0cee197205fc379178600540028c1301a630742278467017d05960b480d3183a01a400a800518260bdc3a6802709aa0594613802301c60c5460a816b214a20d20b5c16501a6307403484d5004e309c01180e30636306c0ef87ed181905960b980d3183a09bc0b58c1f1852034c60e84d5004e01a40b9827504063ea460a862d000a304c1138169002a0bdc0048e130e5238543af82b5074e140c25384870b02063c0b2427582d6307c04280d3183a13540b48069002a001460982f70e9a009c13a8835041211ba13ac0d3183a05cc137c5eb199108260b48015000a304c17b874d0012009c1c88df68407306c0f381d9184a3a5c60741739852034c60e8169002a001460982f706f22f0c227846b017e309c3ba86750bde197a0b5c0d3183a393c002802701a630740348dfd002a0c7c614816b063a306c0b48c1305ee0de45e1874d0012080c227912904de05cc2c286b10ffe030c5ae420381a620fa0b5c0d3183a13540b4837902d62f0a0b4c169041230820b4c203184a00540028c1305ee1d341bc8bc303b605a41378c1b01a6307403484c5097e30a460f808d1b2508260698c1d041230a42658843183d08261018c25002a001460982f70e9a0de45e181db02d209bc60d80d3183a01a44044203802a001460982f70e9a0de45e181db02d209bc60d80d3183a01a401384c309a213246108c29183e0c6c6fe4169897a034c60e8169184a130c6ff8c2082d30e54069c009004e05a4060816d01a505761b78009004e057445b416986f22f0c00a874d000a304c17b88d108da309a0afc009004e057c10440d381a6308400a800518260bdc1bc8bc30e9a302c0b485eb040630a4613846d1ca2133460f8c25016e112c0e78d8084070de45e18015000a304c60580d318420bdc3a690fd099e14f422785411b1230920b4cc0b002a001460982f706f22f0c3a6805b02d230a42fa84cf0a7a228c6ec8df70ee6001c0b090aa82d3034c6108015000a304c17b837917861d3461384d90be2116c7288c1f1e5630547098deb0dc201dc7dc847109661402069c015000a304c17b837917861d3422a84c111a21b4a025c05b0ee6384440c86f90dc21cac003807702c209c2002c015063e0de45e18005063230a40b48c2100961f5460e404b81a6001418c8c29002a05a4610831718360c4460a82f30e9a0de45e18c2708c2080c1408c111f0e012a069c005063230a400a816918420c4460a8083062e306c17980d300ce1d341bc8bc30012009c2278203182208a44348c1d184e09d461282770bd60a1c0b98c0b03c6399213ac379178600240f3874100720f5a101c08300b600fc169822500e61b8437487330e860acc718827506520f2c327877282d300141888c15063230a400a874d184e19d43ee8c111c2e18ac316880d183d012e1148379178600141888c15063230a406980670012307c3168059006e0fdc1fe8c1d0c92116c2f68281167d00160338027000a30846fe8c1f02d2012c60e4169800a3084033802709aa05a2025c0051842019c013804b184a135c0b4c80101c5012e0028c2100ce309c00a83791786009c01180e309b230a42f682fb11263942002c067002a0c7c1bc8bc3004e309c011846101c6080c1bb8c1d0b4630a402584e509be0a246128c1f06de0cac567854102d21f5c002875b0dd60642101c3791786309c00a874d0012009c1868c1d0c0a138426d8c29184a307c141827d02e6080c189430d802a009c2d18c2909ca30942d8821d181d09d617a8860840707946054015802a305a0c8c455113d005661384f1002a008c01385ef0be230a460e830f13a900561bc8bc3040601940338069181606446098c1d08b60c3413a882706ea306c60c8297182200fc03986e1002a377a13ac20306f22f0c0348c1d08b6019c609819106de09d46088297183109d613a803f19990c3660c820300d2019c871829706d60062101c4391852008c1bc8bc3004e111c21e8c130c1a0c142268df901c63054101830d0106384c60d872b1bd61b84231807703b6302c7dc81e306ea43fc31d446386f22f0c2318c2321d6)) (q (ReplayFast.packedGroup 6 0x83c4c545fd91e624aa2fdc6b30d0640f22d2c5a514c117e6325925e867b0f1c19e45f5827231f22f9cebf08ed0df6142823a867b0cf41be45e38d5e49541a383db22e1169652386a30d6e157c48545a3a57e1dec6ac45858272410218bc3171aae0eea29fc13d037114f626c85068a07124c32386450d2e1b042c944f181220b82250c6631e3d121e3578f0e86a3049c1a8446f89264b7c291805702a511ae235846d8ab62512235c46b0abe15ac58f446b92621544499438f871e1f0c618431382c20c4a231ccd9193e05ec5f64317862e0a22113c227192111361028dca888f06c42db443d89e61a0221cc64b0cee408c36743d78d16178a1eac0390d2e323a1e9c17b02fa2f1a1d5c18110210e561a5834920550e462aa8a5e871f023c3e18c9905b232921c5c01f0062054a1c4c0cd1b0d0e0e0a4814313cd0e0602b8ede86f3073402781ca86ef015402881ce86eb0afc98d8b4d23610cb61328fe68657047c0d34329823e07a40d3431d81fa0c6e02780ac862704dc0c44311a1ce1a72186c64705de137c82a4007800e436c18686250c3e2ed2186d0db1776177486d8618860b00d416382cd062a4332165c2bf05dd0ad6279867a84c7052413142878292002213bc51d24f509d6873836a84e708141f5427186620a8a137c2571df1098e131800884531a8c3508b8e841327ec27989d6831f15c40c7420389a612d425041db8ac6484a0d2c08d09ba3f220c8c9b7026e298a0c7c5590aca2dc20b2c165129e15344ac416b83ea2be20b4cbf502d231840c28bd482d305fc0bc8bc882cb158c890415f80fe0bd416a8dd282bb04346c440f197e21f1a069c34502863df2060c64d017f187433d40bd9ea634a205dc029016f0cdc8e38f5280ef0b148154073857e191a036c0370bb20b1401c404b829e00fe02c80088073124c323402784c6053c1b540158192042c42d84ba801f018c23a8eac801b03d41d5400b861e0cca003cb3916823f0c5a4400580a6315a001c003000a304c0038c1b05f2413a003c0050016304a002c0030606306c1828dde800700140648003000e1f7c7db400780060de40078005021e001c60f800d10863072003c1db18160de426584c9000d003e00180c103b6302c00280e5019a0de45e18027021a04243a48c21181e30a4007817b18261b0c3088c1a801f003460e84c3098a3094614860504ed00360ed8c0b000a0de426084cf099a30847db8007985202dc6124003800e304c001800b800a03340138c1907060a341f183a500130d041b5400786f22f0c01380071822088c00280e5019a000c00486e11bd609c41b7800d0e66002c60b8c71182a09cc0ed8c0b001e3e6c65081dd181900360038c11044600243708deb04e2000c00280e506f22f0c02d815d001a1dca004c00718220de45e1803f03b6302c00280e5019e01bc7dc817b181e3edc0c88d7e800f001406480090072012c37080070e621cac6ee875b002a020c0428c152616307a00ac379178600140ed8c0b02f6303c7db8fb901ca016c708904d02be30948758c1d08aa3b140c84007800a076c6058379178600e40bd8c0f1f6e012c3708059000e042460b80031f72039413982710bd605740b08015184e307416583f708ce4174614400786f22f0c00280c9018e00241108007006e06441fb8c1c8097000c1bc8bc303b6302c00280e500b637ac006877303ca1b14612400d810602040068c15181a430413840398016305c00181db181600141bc8bc3001e00e40eb8c0f1f6e012c3708deb00da307440f8dde80db001406780c9018e002402c83f7006e088413985eb1d7d012e00281db1816075c6078fb703ca30940728379178601dc432845f183a43ac61140398016305c0ed8c0b000a039406783791786016c3b98e111bde4274370872b000e01dc139844f086e17ac44a400f83b6302c00280e506f22f0c04180810176305460690c11bc5002e00181db1816001407283791786042460781d71bc60dbc0058083010220ca005c1db181600140848c0f03ae043461080e5019e0de45e1805b0ee61b8403b80bf08aa3b6a001c1db1816001407283791786306c0f18003182e0424607817b017a413c001c00501ca0de45e1805b03b6302c60d81e30006384439587090ee61c6c37080cf0016304c1ba86111bee196c07885eb00da064475f8c1c8017002c0ed8c0b1836078c1bc8bc3001e00e401f8c110452001406680c9018e0de45e18009051217ac01b8c5707ee307c60e8e51184d003e00581db1816306c0f183791786016c00280e500061dcc3708009004e37bc63f8c0f02d23eda001c005019200240418085182a307c001930b1821000e18f8379047a0a8c0028c1b0016012c6078fb706f22f0c0418c150006076c60580e51aae17ac007817f184e19e423080730dd21c943148d631051003e2f583791786003c00280e51c921b843a88771071630a41c78c2680970de45e18081181a000c0ed8c0b03c600140728009004e05ec1f28e3b1c9206bc37081a50e8e0e9c1ea400b83b6302c60d81e3000a03940648379178600241b7804b1826034c04180850016305460f823110b630440b58fb7181e05ec0b2416b8012020c60a8231010a307c00280c910b630440408c0d0016000c1b781db1816078c07280cf06f22f0c273900b021e05947dc81690dc2) (q (ReplayFast.packedGroup 6 0x6446b49a580324c824c5c01925a9262600c912293070064956495d80324a324a4c0192561251600c8d1a8b9f00642e74933803245b2498c01918ad24ae00c8eac9217006487348f38032420a46dc0191fcd235600c90ce89f7006427d447f803211fa469c01924e9234600c8d509197006486848c580323da245dc0191d0d22e600c902a916f006481a48af80323f2a455c0191f51229e00c8fbc914300647e6489f80323cda44ec0191e49225e00c8ec0912b00646c9489380323b92071c01901c500de00c8036911f00646b04885840a0fba43fd063073521e61058341216a274c8e582bf05562d3c5a348779d36401c439c23d0262218e21992111f21215e3dd8f5490a3214459e4843857e140a419c8571066218c593483390ae20cc42189dd166121ae59e8f631655215e42b8b2290d309141eb4867959218845654865a5862cc2431cb290c421ad43518b1e90c3188441d485f81520bba42ed2e90cf9215e59e913d10a33d7c595484795ea188457b48439a8e4392420c64b1bb520fe33185d10d5a0a0c3098b610c8120ee81b85e090734c945b084a090672d248aa8b2e905b48dc07f8332903320341db8c8e901b124c366864483533db49398697092600e40d48596885b00643fc8bd1006d01b600c842d191e068c03647ef8d3a1eee00c8e8c8f6f198c64a426384c61e1a3d9c01912911eb600c824f08fe175c3fd47a396661e7633193251b2e3c7a3bdc7930ef51e2681d8f9d21a91e1e00c90f71ed60aec3fc4397a47e0742158c04305ae08940498e2f0561036e00c814921e1035e14289c4819336a40b640698a1a14aa033c5111f1901961b3869b0a69018e2c0849c8033019400c806301b6152c3d1406581b6489400cc063072e20cc06b80c900d2019c03288d50f76006410e88af0746083c672882c879b02bc0e440638032019c1e6883300c61eec10783ef063e0a8c12b87ee8d97095c7ad43cd9ec6036c3569075113a152c87288a6841b152c7af40db97fa01a403180db0d5a41d410683cd08ee1e7443f887310ee157c7a843cd841a01a403380db0d5a1e2483a860d0c96139c1e687870d9619ea3c3cd690f6632ac3d643cd8f6e35a445342df82c2324a106c06900ca019c06d82df0f121834871839717fa20cc0648063110a1eec3c388af08ee20342ac881910721c2c3668bcb17de4bec1d2882d06c6058464e8cb9197a32ec6498223079e0f34263820d1bb120e63dd80d7019201940318cc119e2301a40cc7bb1066035c0648cee8f63097c7a940db85be2354031806917fa21e423b88d30f6220cc06d80d701920874282820f0ae2105c679881911891e8e7af88a085bf20e43d188330f76083c46585bf00c620cc03382df23160a8a16fc2df119520e641c8063019201a423b841701b6141241cd1950f47442c35086b71072158c2b887ad08361e8a41ccbfd0f3a35a443948378b7e431a40cc6210c2a23523d3c43905691b2e3109075113902d605a8070872f0e5c3dd8f630f4d0e5e00c80d701920874419806700ca018c5f9820f191a206445781610a8220b45ed83970d9641da40cc06500c603c42a588191e8e41da40cc8190d6d20ce4198866906b193433d483390d628a443186ad1066490442b483380d2019c310907310bd20ae34d87f910530b141e0482780ae44da410c2bf1ee20efc34c86c31ea9207e34e83b92575206635186a5104120463208647062a4aea404c4791aa9201e6d985310c51009601980250f523b0477c480595da188c566480381124522400cb0f0b3e2c222c6c58d09ba47ea32fc4c505f619dc32f4165831e05923ffc44123f1133e03084cf1c1d1fee34e87f98a46148401b47f795862c641e38aec8fdb01cc26f8f548f2b0c7c3ca47e98ae6156c4ab47df9aca2a823eec57d24511f562ec82bd0c851f4e15f82ec8fa335bc6eb83988f9f137c96247cd834604be291812e8f8f022c877479183e60ed43c8405f80ba017c65147c59a6e214468947c3812230e23d0c51b0a46054a3cbc9f713f618544fa42f581060bd470847939a46156449f478f8dfe39a43eb4785a44640aa3c0c2bf0a851dfe34d851d0a3e11fc7ad477b9a4625642b78b308b1f163c86985348eef3cb484a476f857a08ea3b4c5550a22167c6e34765878a36f2060c4f7018115962b2850e8ec706341d74759811e4caa3aac479094117ee31285fa8e9f46bc175474d89be12720acc033004205623a4c18d0a7d199e3338f1e8e8f001c69a4741849a096401b473d8e7a4c1c09c8137147d1cf64a788f7027a243a0c8c19112d90ebe1e383ae8e7346a451a473599022fa464b4731869640aa181c30305fe33fa396c92d041623d2392d125136d1c66475820f13050c666ab82890632150a38bc1271e510eae0ea83aa8e1f123c991470d81d22622385c1ef0439196e018865a8dff131c844453d821a14f2005c10d00151be60f58e188deb039c86246d980764b22369c1b10f2d1b2603387f8863b071c18e432983820ca2345c0611e0519861a591008cb700748c74659803a3aaa324c3492469138e320864709c643b231dc0fd1e6518e62328eca8c5f03f472e416b8b2205aa314c0551b85186602b81508c23077495e460985aa4b020f1c05d03c61bf2303c05307f212dc216460383ce3ffa300c14b028a279a2fec5fd040e) (ReplayFast.packedGroup 6 0xe1619f838502da04741b348bb90f222ea4abc5351153053c51246018d2e180429a487f868e21fc1de487980ae14d2201d1f10aa24c420d5c11f0355079e20186170c42079c7b18b9c861f139418780e283cf100c0f388790c42255c1038283114a1ac45848cc714920cfc1d18ea9073121e6201862110f1079e20181e70c42268443cc8a51ebd079e2018621114a079c7af8b0883cf21e42018621114a079c93748a58ae2155c4ab41e788061884567820f1ebe22a445291ff0b6e16ec1f783eb03ce130c88c4acf9ec6255a52bcf63161128960a38036942f0a0c358833f12c30e8c1cc839d03ee05b408e8dc491930f6c84d412f833e04ba43cc6b1067e008c01283a305063c3a201c403144919be337866d01c5145e15d89448807100c28b861b0c4e008c3d48ef90262225c0a6887916f62e5430d8ff312c121e61ac82328a2f2bd420185c50a2e487c43c8f6312a6083c6658b5507de0c7c192843313c921e611e8f631c4a2b6228bc4030c3621e41ed92552136145a43cc403068e189c011828304664b9458f925324aa23741ac8029109606743a080e304e301ec1384517974a062c7198b948807145c4d68aef08062ed43508d7312c51ece8f583bc8dfb155c5cc44038dfa295c1d184028dfb1bf44b145e38d5e0f6c43c85e28a2f145c581460f93ce1fea28bcaef0c36145c1d18403159d145e3078f630a2d183e50b86fd1251145e28b88c88807367412e826f068e008c3588283073a19643d989e70806183a577cb0315de289457983a30d620a0c19f8399078a36f457acf63160d2bce5798f6315ea285c484857111912c7e221866d23012c6e286915096073d8c4cf4af58672400c4a94af39ec62b62577ca250c362b3e7b18b94944b3d8c5cc49d1823e054a4c8c49b0c811dfe0de877e90d705340de886a924302a40e6486b8efe14d2419c6791a711996332905709b63c7a3a2cfdf05990e868b783a08e5f418c86e471988fa14440c6858a8dfb04dc2b890988627081c2ac831284671d14419886b04661c6437e8b49127a15c439746fd906608cc490886b0e321dec37e47199242086489f8719132233ca4c9c9131ad22a02419c8330e8921964478534906708cc435883313262b345a4899523a2274419289d304de28b419c835702623e0c4328b369327264c43089da932708cc490cb3b167a46844904991932a15c447549219322232449048878a2235b2441d2d70c3121e63d690108e5f2d246de86b7198e1ae41e286a51456001c90a8a868dfb0e9c8728887110624fc10291111b9a36f46d783ef09da19dc0f382f910f21bf4516872f20120f62464c20b222219e41f7486b8a96289441982330a9621ac4c98acf16922cc41058ccb0b6e44448e88b1d0b3a167c33b831f064a19e459b89d30a363db44648b46959f21ac921862113b528965798af521ca2bda4e8caf7132a22046de4937865e0cc407149218d722cf2440cacd15ee0f1c544487d8d5a198c367478f8b061e3a1cbc397039d21469148940908f167c2dc47398b3e405a119c83304661ce459d8b49127a27442b891ff1ac628ac5648a868e731ce43a2caf315ee2484423910c8e7308cc3bd885121ca24fc95289d289d30534918423384662bdc4908d6915dd08ce16882330e722cec5a4893d0ae2083c27484a71ac62a1c1ed925524a6426c0c582ab057e2cd45a290fb169e0fbc1f585bb0b6e1324183874489d321f44408b1b07de0fac2dd85b705f213d427481e71ba51ce611989370e72494c15582bf0ef6439449f8b47169e083c8b4903e8e731ce449b8a250ef6439443b8a88944b1dec49b90e5163d24de59e89372346083c35c83ef0cf216ea433d06324411ce61198833144a219c51689030e724432512c833144a219e1a086ca84ef2f4c6714233a50208cc591827710cd276e7b18b2e84ef1dec423859d04ee188449e820f1605219e5798937041e2cf48d18b028c93124c2504277a30624fa119c233159e20cc591800710ce09dc43588470e721dec32489db084646740a2840f006d276e4ed86211656220443e893d041e47fc1f585bb0b6e0f2c1e484c3222d2cae31092a112792c8e3bd8acf0afa20cc59181310d722b347168a2c96473e0c35c8af7166224fc8d98b36963f2bdc4edcb49127e21c458e474784fa41a2119cacf10660e9458f82330d2e1a6c28d851f0a3a1dec2be816f19621d1c4ed814b111e09f492e49db8ef615f43a385eb1a662c7c64281131656198c8f989db1a4a34b4791854116452cae367920f14c20e7a591cd6316612c7e356877b0afa1d1a119c833163e05140a58acf1dfe00dc1198629074a2be61528af905412c7e8ce883295f3041403e4acf906605343bf919c95973e7473a486790ce2b32564c14d0f5109de34b8276954f0a8462182a494c307cc8cf4a5f87160daa4c9c99521ca264a523c0ff016120ae0488c4c8033006441548078032201a3e3c0190f8d200e00c88028ff700643fd47f980321fe2314c0190c511dfe00c877e8e8300643a0478580321e12271c01909c51cc600c87308c0300643004077803201da196c01906590e5600c839484eb006413a41a5803206924f3c01913cd0e0e00c83828623006418840058032001251ac01917c1216e00c885a8173006405c49e980324c7a4eac0192275271600c931c91af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc26219885f06121e0a605cbc31f05301e219902d1c4608ac045805907f2216c4a28b692325301611e9038952f158c54b4c0188220994813842504e92ff618f91b68bbf17242ef4bf5868a0d0c2088425006d17fe06685fe97e714447494bf187821e7c1954bef8a3646d486a4a938d462a4a47dcd9d220a08f447d48e9840a23a24c6c20513192cee209890a943f24c471142638682098c36289d892f3409c50f43cd86160a22134c2690b9d05c60b88f9d18f6032c0f583cc81a7409c069878491e7097c47948e991d225e24c6c20f13190cb681384132446109c19648ef91de082c89a4787a0361e1a131d01b04c518260738608945706f451547178a622cea06bc5d501ad196e085870a8a2700cc32d438d871a1c5a08dc11b0a250c361868642802b027c00a49a5818e26920afc0eb02bd003e026800e80ef022c03b4be781ea30fa4e2ca8d13892f860ed92d093d32a344f44989951a26224c3cc7b159523be4c3820f11dd23a610788e89333158c4cc4ad380ae3b8a479c1bd11e5154656985510ad624725edc0a1223d2f5612b90251f120d0c5778ee317a7029c167c2f1059e0bba577c85f08660b3e19782ce82b70e7424f80df02b62bba140c281065e0a825e8cea11793015c21849d58d5a275246dc41d081640c44a588db119714c4465455fa50e157a5e3c9b10d712f0e20a857c93ab279c4ea4bb582ee330a5c7c40f171d2e762ad8573201a24521c0c8a908fe0db201fc3411dbe0e0401f4b8f8846242a4b0c6b112c12dae2bc8d34968b0f7c1ee88a6936340344d84b4187f62ade35c86b50d461a942b889148abf0fec2af86b8942f0fec35c455f942e157a4b0c28312c1157e1fd8a930d061a942f0855e95270fec35a423b84fa08ea37ed1dd0d390fee0f383fb0dfa26c494b8f5f15250fee1fd81e7156e188437e8aa30d46157c35b4aa58b3a405a37ec6a50d6e2adc37e8aa492df42d44b746fd8dfa0fee20d83fa8bbf1ab43fd425584aa177a55bc1e7156d2cd60e7905910052c9e1738f92964b279c5244ab794ee246648c8a8f1ae529de3528b6a935b29dc4b149ab935a186c4d5423b857608ea4d8c563156d26b64d8861713592afe19284f0956f155c5494ab583ce2adc30b8aba8dfb05946b142858dfa0a1248bd00912a5157e551855f122d2a9631085c4953b155c5544a998d6e2a3e35186a515512a1e0f38a9d0c422a5a542c40b006d29fe35286a11569297e35b86850a524a0a52dc9930d6d28163528a0493271a844c94a3b8ac628ea3e6c56315311e461a787cc83e71e440f9815b06cd28ae0a6895786ce252e20e840b121524e64a5825d049e24e24a5c36506da0524485493981b6180e485836689a3134430145df8686297a2b3cf6313fd11ae19b86a506aa177c4a5868e87f7008c0f383fb08d6159c515922704be17a434b85cd12721a8459588a9166924e654289391ac615ac2a58957164928ae2b38232943f173c2f4869904d1264e35186a5154914660488518927b06744a281cf0782072c04e9059116d11ae235856707f6201c5158993100e358c596855f1279264e30d8b45066e407c4a5c50b2431159e30f862707f6079c55d86a50d6e156c5ce446b88d6159c4c9480783ce2a1430d8a868acf0fec30f88070ace15cc4a549939ac6264a504cb250c362c9a4c9c3fb03ce480454248078c3e0fec0f38d63252e2a621fdc8070d4a0fec3bd86b6900f0fec0f389928fd30e747c143fb943e4acc31387e9143e0fec210862703ce201c0148a5a900f287c1fd84210046201c53f825f11e5201e3138a1f07f6172421081e7004628243568413212a109c9138b41100e45044478db894ff189c0f38a5b9ac629e454791bd12f9282635b86a5157e271c504897d151e299c904922d031606342ce90d51561287e312862703ce465c55b43fb87f64a1c94c8a5b03ce29fc50f91d5212a0fea52dd2990c4e079c54e91731ac5146609c800287f708cc313862516fa45545cc42859ac62ada13cc9e70c15079e13c81e708360a1413c81e70afa109c52d8d231456008c913888f245614d213cc6af03ce008c13c85cb25ca3d4c89c922704be09841fd803306961a743fd8129250a0f6c6d885431dae19a424e84170a322caa1fdc5cb07f509e60f3932f04f126ee8319284927b425c49e47319caa011c0e8427982ca09e435b85198d461a8428c427983ce172480981e724be192c35782832566008c2e48b8f047a09440b28b1f0e6225249718279250a0f6c4dd4b8fa12a079a5bdc5431dae2dce334849c873704a41cd4a0d80a201540e849bb9abe169435b86830d4618cc50682af13752c7e2e4907307ee497252dc421163d28ae515861b210128ae515861f14b52dae45286b696bb1fe42c943fb967a216c51a83fb068e20425a0c023167f425459ed22704c200da59dc1231be52ce606680e10a090cb6454832c966b3d7429a4b2b9a8e1ada569c55715a52c8e234828f20e52c7e913802307460cfc12f85e906d2173445492ae91e3082c4784955804617a421388d6918b1044462428583ce008c35890950b9201644aa8413050a49724aac1e71d8e079c2e4841124f514665b58a450a322552579c40b12552bbe86a84dd073b146c96f4385870a0e724eac88f0d390a1614289d49493146c34e4a25831a35b24eac88f13a9) (ReplayFast.packedGroup 6 0x3be40ed427f8d5e0f8413f839891eb0594474455f8d620a0c47a855e92231a8c3508b9491ff1abc3dd869d25c609ec44748f98d5e49541ed89ba8f5b0d9494087ac91eb1744971480d867e11bc2498369049e30e434b8691191e3db478c880d24c1178e6ce8e6f067e178a474c1db03ce1ae2406d2b91019184e35686630ba2416c47489390c260ffc25048efa502328a474cd6f25ed0f561d783d51ab11f3635086a50f99236e28d814d25bd229628d86ad0ba229241a1834518d506f60de814d0816252c23f836a90f73e0c46d857c8e5b0e8c0edcb410e5a076c5a04803978621aa396c2851251090e09f8242850b1ab43318ccc83b70a140ed84e902ca48c46ce823d15320594503872c83b70a1443d800903b60b0e12e824f1cde21ac2c4893283b721ec0048d7f053608f41a0828503b6359452f41db91d20b0c88581db140d0b0e44c813f114a0f141de83bb03163e7416188ef0af22f2c5da90591006326c00348e99246281c6b18a74803332cc0d080190d3921ee142887b029a359454c487b850a2adc396c8e9038206840c5872d068223746f2814d026204fc2bc88ef041e324c7fd887a91df254c719895a91d31cb40a68341077a0f140b290e5114b37044b1472d829a04c449190e51ff62c02142c2850e5a367412e8341078a0ef4918811f07760b147378d8113a10a161a0872d078a0ef47ce821907760b1447488ef050a2294004829b1afe23d439a8d75156923d68858966914b0d041e283bd031604c447a898d114a06e40c4897d02c2268247ad13111e923be1a0872d078a0ef41dd82c505562adc4748f9d043223bc47c8009047a0a6c6bf8d4f11fe27cc30d873491f304c40c581b912dd23a64748a791aea24b2474cf9d11d2086431088f900120a6c39a891091f323a447c83411cde047c0a78d8193aa24a64c98d1a91f3248c87248e994ea35d4494472d9b021cb447c88e9131a0faa474c62107d6403447448f991de0faa396c96307d61cb43108fbb201a23e24b1c9631f7623fa6c0c9111aea29e48d38a749aff0a349704911925a24a480789109af31b140d44d699396240419e89ea9ac3259455c8ae5067a2e6a1eac2ab03160f526a8c20f1a7134ee58b9131136934e64978207131d1e0e06e82c90f3d09de49782771399034e12f841701a644e4911841f0d2e1a441678783067534ce30e8db69a5b2d1c58e847d166d34ae2e186329a532c5c35589cc9a3f2c5455e92f315d1346e66386b699ef175411d4cf19712278456b8a9f213e2c12677c72507d533961028970997304e44f048339a7632e468f8d7d10662faa666c5d10c8635bc3054333821a0cca664d315222224ba663c8a50b8a2ade3108ab69983102c4544cbd9f0e3acc3204c99a2063d823b7c5d104fa1dba61fc96516fe2eac28789ae97d732644b643d39b6e272213bc3d317d60b6413b4bdd92da3eec4974bcf987e23da39ac73517ba2f3a621c57d10d50cce91b83329677109c59d46678ba2199c6214cbb95220cf45ab4c0f8c46351c6078c16996b34d4675817d19690e3e53d892f139a0e3c5854cb7868a0e5c636929d015e032c0d64cb1971601a45d14caf9a8e253c731895e99570684290849b0b3132a681f8bbc98272e246098ad695df095c577485d8c2a217254bd00d152d329604683ff127114f601a803307fa102461c8257143e14f42194ca39272175c182c30518cd311623b8c4505510cee19d82e899433efc49d4c9da5fa2e2a64dc10b0be50f3615483cd054924ee49d8b889873191c61c864097d313dc5f44c6b8f9231ac1c049ad8c4226b261fc20b125d18963128c3e99332b0c0b08ba2992b3e5c47b46258c4e18944b14c91932e2b445ac844d15f531b61a0890b060a31b232cc65902dd31ae0198c6a991b03740658332990b3e7475883bc990325ac4af891f12ca250c7f6890098ff482c29544958b4e125263bc95913ba253a638c49b073916164fd858512d931be2db8f8b173e167c5d64c6d8d32319c48547a58f4a226c2a688b298d7126c83d458596ce2e2c2c289b698af2f8462b4c6992b201a44a74c678922191a632d10712c9318623a82a698af2eb46368b8482f72fe4675817b196915964db8b8b176615944b64c559b5a2e2a625cbbd22c22ee2624c9b717462bb49618bb2988b13647eb4c37974635545d94bb5990e2ed460447358e6a060463243d3986e0f4c6264be9969213cc58e4bdd97d22f721c7c161071d310e7e286469883365c7598f6e987b30f45f64c3f92da188c4b24c1f93e2272c4f592c312e11dee60f877a983b242c60e4c1f9a46307a0bfcd0f02fe327a2f7cc3f0bde17c46954c3f9a1217b468a4497892e038a61ecd0908aa3432397ce0b0e5d30e618a82c69863190c322808d0f7530b602b842e892b12542cd4c29806600840a94c279dc60db2612c341001248bc02b89d08dfb04c41af86fc984739bc1a087fa8e070b8c3814385867e1ac41c24783815a03343c14c21807a00ec0014c1f8ade15544ac4c1d91520d9a60dcb7102c22a7a60ccb31132a2ca4810893e982f2674606894e982b256410389a298270abc4f04c1189de2d9a10fc36506ce015410f457382c215ca569c23d220d09961328ad306d9303e8a685e0981b13dc8d24573996e32bc33b8ca88ab715cc2ad895297df146c5f783f90b31)) (q (ReplayFast.packedGroup 6 0x5ec0989139065a1a4402b8efd0f66034a443c94312b2257c80a896a8f6731c4107888707d60f143d94735800e15f43bd873517d6330a4b1c1310f5e2a6464a8c50889b246c49781fd9ab2247a0d5c3a300ce31ec09880b104ae05ec7a984970f5e06ac4378c950e6a07f468f844d18ed07f610c835f04ae0e8c013814706761eec15e8d570572223c454869d04e207f239ac23309fe15f43bd84f71a9911368b0844c80cf02c412b836b0746019c1a2816f02f61ed439a89550d911cd67c1894b0af9019e0588257001205ec1d1836b068a05bc34c9139066a086454c8c49192a255439a891b12d225644af86a900cd255614e8f1a8e3308644e6898f14f61c6457d4887841e268c5ba89a88f87331c4974719961634e4048923c8b1335a44e444a3992226041b9c20f2081000e1a080091806062c127878305361cbc0bd83730006250c4ac895f110e25aa1b9c72f1cde3e0c2c487908007062c1d1817b034e00cc2518b950432083c93b8373000602444d18e3313510dce5ab8e3316b10dc628c818f1302083c6268c7d012232e2001c003178a05dc615418f99762b420c4c98f15f62c2c5628b110e322c5a058c3a302f61f0c0c78131016230d418b816503110c5e4b18b1881631f0c0c7838b074631ec1af836302f602c47a9895512da240448d892f128625a44ac894f12d623dc55b83250b86143480f8091062e0fa41b98371185d25560bd83a3026205940c48928831f05ec3e183a30162255461a8519031e32a42bc821900121cbc14d8bca8d5725c44da89b30d5626ba61ac96d16b725a48b089648b0b26dc1028584948f26cc30a89ae92ab05ec3e183a30162097c7a98009156e146462789ba8a3327344c78afb0a322c12474ccf31aa22ada3e1c3a3016205ec474813118f61f0c10c8929198e083c62a8b5b148e30d23e1c8e9029e051c1b187c31cde235e46b85e88f8705ec4748147074631ec1b180b112aa325c5b38beb13f61f0c4db4c9782620e3c4944c3597d630d44fd4c55841e31545f58c96998f24044a1925111ed31561078c55216a34ba654c38f137726ec4b6444d935e2c4c5d5844d15c9313e4968205130325fc4d1833d130123a665483a302f608644748f830f9215f43c484750816313c3c88cb7992a27ca3c8c0090f2211fa64aca990c2a2ba458a8b9f157a0cf44b44c4f8e6a25b44808943262a3252474c21902f60e8c05888e916b6313c5f589fb136e1c9462480910e5e30aa627c17b148e4c044b44a47948e185458a92a513ed291e58992a513e923a610c88e916ce27ec4db87250122313a058d1e5148e02ac05880b30546033400f82889953097c6449290994b2dfc5cd920b1fe1328e3268dda98e32c5c57d8b0b202a2c420c4c20f18aa2fac0c44c55841e06246658f4298a345846544c39841e24b25fbcbf7163130d64db8091185530c610485ba97ef2c4c6948b14972b27344c78a7b162e2bec5858b110122058423e8c3496e731545d14b35925e2c0647b83e11b7924ee81f893a8a8f05bc0b28546956f247c480891b125e427c4b54a999ac22c4a4ddc9bb15d929e68b18a7593024bcc4bf496f931e2b145888d391b9524a649489cc871f25bc0f94275831605942bc8c771796070c10e80cd058e314413a838e94b727dc8b089f4946316ec85a820883e73eec0f983ea91d323a4503c92f14f62c2c5908b1091d323a448089c913e22c844f548e991d2356a4f9caed12da2c644ddcac3067a2e8a4c6c2c71b620374070866b131926868028cb693233eec4b7c96f125926362d586ce8f5f26dc576896d0f5e2c624b7c20f07c1259e49689639626458458a492d87d642d44e583c7139121be3ed87bf109e21bc22688c29253263c57d8d39208123d64e689cb120225c422689f091d34a9498a47af889a2eca396c021003e19ac33482c7093a191a364c21902ca151c63b453d8c8619142eb849c87c3247c1e3891a84eb272c1d789c883e73394480417b82f609bc12b8b410f6a0f84331827506ca40940f990cd00ae242a0f9c17b04ae09d41b2869b04de2d041f084a10d5a1edc3da92e1264a199441c8ca5238a0cc473585a910fa07cc2ca427582f609bc5a083e10cc61f542e886ad0f6a095c29e90cd25c20a4417880a704ea36cc01b453d82f609bc5a083e109421ab43da825725c24c94332883907fe026e04d82f785220bc204dc6630faa1744356809b06be013c3fd409b8cc64be41b582750d36026c36485a910fa3e6c2ca40db865e0af417b814901b64334248853c85ef2cd40e842239ee20714165405f9a32017c67e8cc3190e34846a68d4b04460bdc022811301f20214518455f8b5245ea24bd317009e0b2a1f0c3e102f609bc663817b04de296a0fec6bb0d7a1afc32081fd092d0ff619d86470c8600845b943e182f609bc5a0830584ae3d4a0bdc17b265e05ec12f8f5316810a3e0a38dc484ff1eec182803683b730c404587bb132200da0bdc72d03b60cfc2af817a842b079c35a417b8e5a076c19f827f0d5e23d45fb81e711d20f84127825d07fa4b8c34e828f0a3a147c4478d9b018e0344700821502f646fc3d743fd87fa176a474c8e903b61cb447a8bf70d5e152c0f3833f07c208f4127825d125200ac06380d11e1e08540b6828f02f6179c3d74929867e23fc44781470a69248e63888a887c3) (ReplayFast.packedGroup 6 0x42cc22e8697096605742c940bd93e631fc60b40ab931e24bc09c8b0480bf31fc5c28b7f220e2e2a013c05f01560d040138f891b3a48c40bd825f026213a418b80bd065a30d205eca9515420c945c088fa8157017c055833f0d5e4cbc3d48ac917a102ae05e825f047a05ec055805f004e2a640de8a2b02ca32820dec05f02f61dec2be886b194102f60bd802700be3f6c1b6813102ca02f41348b0b1b5a2c12055c7b104ea017c013817b037a0cfc35787a91df204c40a48143047a1eb405541bd8f6209d40bd81bc815702ac138427580be009c132ca2b1885063e0dc90b5136d017e02f80271b3a0d047c49231031e097412f817b13a20c5c1de83f1078a07ca0c7c18f004e017c6ce9231049e39bc660418f804e017c6ce825f0852017c1a080271b3a09747c49231028e097c0bd85e30cb21cd20c4cb71170a10dc594415b95d226cc5d68763157902ae2f286890b7e14b45c240658c8e19043358fc480bf062402f80ab067e1abc03280b30af205940bd813104de4b4c3e18219004e1f441e6825f1252083c66f8c4d19ae0b5c61840b382b6412c1ce406580ca02ae055805f016615e40b2817b004e27cc0c782651532325449d418f843204c496987c3125216244c0818f041e20aa059c05f015606240ad8035028e053c498839c8157009c812818902f6086413a81650af202f41b880ab016600742a34275804e1f247c189570af9062613a81890d5e017c19f827b071630a46c8869d265e176a13dc17b00be0624137831104ea1abc013833f028e121c13d8ea111510c4647087db109e1fcc44687ab118509d60138dc50313062413a813102f605941888269017909d60c4805f18f604c410c802702f609d444389f3192231c464a820f196a152c665427582f604c4437814f028e097c46b418980be009c812821902f606242c4827519022604107818f01220db48f28c4684eb009c7ba4065804e371202fc367067e009c02f836106860d14032837280bf01941b38345067e05bc1a1869b02f6017c83d808d093611fc01b8f53085201e4364405f86ce009c8128065067e017c013836c80cb0d9c1a283430d36009c63583670d32019409883611ea609d41fe82ab02f60cfc1a2816f0432009c3d78c9503fa152c65a844c83fb07f457d8d39199507f60d581fd123509d6032817b06ce0cfc24b406582f60d9c19f83430d2a009c812898d09460db411e80650a962a644f98c9518de09d469c44a388262dea1b3c3670f620f360138f8902f60c5c1f884a3043e08640b2857918ee083c52d80f1064a0a64671437382a601241e643678a32009c7c4817b0f920d9c0988147029e23fc4948589198e26041b9818e8b0b25b4480892f12862afc47b4553982a34e421b88f08a330d9c09885190f62009c7c4817b080e0c5c1f88c57220e08f41b2451986ce04c4013817b028e053c28c886f11fd14661b380271f1205ec24bc131092e23d2251c02706c9125e49484a3198d101e5cd8965187e154c5bf43f18b0a25b21b3c02706cd017e8f2825f047a05ec02f8565189e05c2069c17b01a50cee53a888516010c464978b0524ce2c4213ac20f02e1088e1f5892d0fed05c64b68c6512d1017e28c892e804f0e8c0bd802700be04c41b1835f18f605340a481711cde0c6c19d822304ea32cc0d083c1080e0aec3fd427582ca31dc13a831116ce2ecc5e0847d186d0c46625852f06210cee0b8802700be05ec1b1831b029a05940988c77062e0cb61078a3119610c6e7a9897900510c465bc8c1b16a62e1423e86150c9a32fc9038cc484eb47a45bf4171804e017c0a68363074605ec0b88979037909c6652896484d314bc0e9ca9f16e20cf456b41bd82ca31dc4f98317035721c40c74171804e017c0a6817b074605c463b89f3062e083c4b34171804e4a0402f835f06c609a2058cb0b1fe62c1202fc027074605ec058825712f200241b5869b068a05bc03381650af231dc4f9805f192a157c6618c87176a39540ba8cf280bf05ec1d180270162095c1b5834500ce05940048979017a15e40b789f3192a330c643817519e605ec1d180b104ae009c4bc836b068a05bc39a928100ce15e40b2800906861a6434a869b20b248fc1cf81cf01ba032c0e98a6101460a2428283110be60fc41fc829d00be20cc64a87f68163009c0588171068222620b8c3a302f606ac01380b107462b2c0bd836b0d360d0c1a2855f00ce0e7c3988c770af205945e58f0704e902c601383a302f602c412f825d05360d740b881bd11ba0b0c63b842902ca15e45e59059193608720dec3a3016205ec0d5c25f047a034e54c8cb70bcd02f64ac8dad129d02c60bd83a3004e00241b58699068a019c2f4816518ee02c45b98c3917ed02c61b583430d2a00244c6836b0d320024321872d1341019e0de8c42804f0e8c0bd80b100ce31ec0d580d3017a1cd40138c291791009e1af802704324ccc12b833b0576330205ec25722720cb434b805713a202f2069c17b0162125c1d1806701a6248c0bd83a30162019c63d849701a61cd40d5835f04ae009c0ad803506760b3c6ab82710635034e19680d32569125e03381ab04324ccc1d1835f0162095c0bd8f53092e1ecc491c16518ee0c5c4dd818f249226023d9c497004e248c15e833a83570e8c033835f026202c40bd81ab110e2e543d98962972b))) (q (q (ReplayFast.packedGroup 6 0xe8c013817b00be0d0c1af835d013602943da8b8f06c21c3c1b38bd31215029605280bc8137009c1d1805f04320d141ae835f02f6034c4aa809b0186151c59a40c38f9221ea04dc17b0746017c069835d013627cc10c835f0d3631c4580831702f6485c0d5409b804e0e8c35686631dc24be441c8f1f0186126424d809a81a705ec1d180d3004d036e94380268167014c167405f8746009c0bd805f04ae0d8c05e80d3014b302c058405f82f60e8c01380a500be1c3c05981650162074c1b58131060a01a458540b1850a2adc65480b08167146c60587c9246622a202fc0a502f60e8c02f8219004e1ab4069836b2666036c0598bd081b70dac01386ad0ba2198c3b792f91e3e1a743fc80c3009e0bda069c9f3050a2adc6548afb161634e46b840a582f60e8c01380a5017b27cc1428161195206f455b40a582ba0daa04bcaeb12d62c5c5d0833d1581017e84a8027812e009c77c834111f1009e04b834102f6009c02f82570d960024131813102b5017e04b802700be00a2013c0a5012e0d040bd80271f121cbc10c80bd0af20594069892f14f62c2c69c82de81a7017c013809704ae0024098834102f64bd415580d307d60f141de818b1a7606e44d9928b136d009e013817b014a017c5fb80970af2059406d813102720f140f98cee804f05ec01380a504f504e604b9105055643740c5817b01a606e40c7897080bf025c02f80270272029473781430492088c44b4249812e009c02f8341014a04e40a18e6f24d2067423f8223a19a1aec204803e82870d0409c8e6f02f60024143813102861eec00c815b82ca31fc54f894f16e22c845bc413986820b0c7ad405f814a025c1a08027017a017c12b82cb1ee2002405389d080bf05ec0528027012e02f42bc816501b604c4614838b02b604e411e805e82b735e402b89c482730d040bd857902ca036c64281310432056c1e290dd065627446468dcf009209dc63f813882b731fc0ad8b8a8273253c5c592a513c1036e10c817b2462002414d872f1796240447b892f249e25b205ec02702f609ea052c09704be0c6c3d8809704be36741a080271cde088c21084170afe05ec12a8c191852112405280bd02720bc405389d1138a1e843628594817b2fc41558d47026231fc5c28b890b8602f2069c72511e24a2c2fe40bd970a2e2c9448b88814b108412a825f1849025e06980bd004e129c0bd8353014a036c168826f04ae2bbc3da80a90866007c5ea829d052215e44f981650b9e325468c8cfd18123174124804301ce1bcc04b40db817a036c3d481430d5e0cfc77c824f0746034c0b28b6b004628d206dc17b014a034c06d813119e227cc0b2837306e1036e0bd8027017a02948028223156e2fdc10780da8447097c5fa836a81b7088c5fb40a5817a009c06d88ef0746029206dd28104ae2f6c054843301b6217a052c027017a4a04069817b11de15e44f9816506e2261c3d88c95014a04c40a4814304fe1eec01a81d318fe124c281908d058219a436085970336071407184bb09fa30b20e9cb0503a6253a052c17b014a0dac14d8297176a3484192892e814b1a6c34a8699068a31b440880a509260e5a069c027100602f605e80d3204a04c47c4834304ae09bc0bd8c7b04320b5c613857902ca01240788c6885af05ec13780270f6a04c412b88a90e1e0c4213ac8b311361e940344171933a3e3c4d140d381a61abc19f80bd004e05ec13a823d049e097c12e82d702e2203438785db0af249fc3fd4171880e159419d81711f1626cc5c28bad17c2143a16bc02702f609d412f827b882a29b4003832c84eb3be4069415b98fe2c144ce89e1129e0c941f340d382f60b5c05e802713e60dc454c80d30af2059413d815b0e1e49fc1b2827504ba180a1b2c131071631ec23782cd06e6304c4a78c1b194d09d6013870f06d21064485415b82f609d4069c2d702b608f4069415b804e05ec16b89f3192a02f41b6815b11b6393c20a832d843208cc2be877b065a154c6a2415b817a0db40a7813102f60b5c4f98c9506e221bc503817b0262009c6db815b0c9a0d9463686ab15d61e2c5d8433b880e291c30a8b85175a2f84287896885af009c2108417017a05ec16b870f08920cea1b9c069173e2b749968ba086e316244e6433b843215ec6a38c1919ce154c69242d782f609d20aec131062102f60ae821904ae0e8c0bd80bd0676059416b830502620c5a1b3c49308de0dac34d834520f50d8610c8311015704c418b80aa867705ec1d189f31532009c3da8257171e0dac09883110a364b7c23c8493060a2c546518b16865b15f43bd8cf2862325bc182c33b14f209a618f91c0817b05740138257074605ec20b8c010842351c60c813107160c1416780a702a602f409184b725bd05761d1817b062205ec0ae83630746009c4f98c0b195209a20aec15d074605ec188431782ca15e458081d3041e17d44c0431182ca32a416bcb0b160a02ac034427b981e08ca13ac565071e24bc058c0ab016109c62b78c0c82bb009c20a815c84d3058449781bd8ab22c2a0b0cc1f13222c2c69c916b162105760ae83a3004e05ec003857d02c21fa410c877b092623a20b0c15d046605ec1d18ca9125e2c2c2ae892f14f62c545858b110d52058421b854882bb322401384170842351c1d1817b13e631e41c78b0b00d22c1209cc417053a) (ReplayFast.packedGroup 6 0x2d2a14ec6af07b621fa14dc2bb1c990536051814c852f1a6c43c4295833a0f02147c491006d088e14786210bba088a147c5dd0d7226c420a8b9d0465009e0d08026850f169c2454281911e1fba13dd0cd0c860b1401b42779c5a2534714426f84f62512053c003014e04e641d862114ed029e5a0883b014e17743108567156a04e43db89c6827318841228276814f029c09c883b0c4209bc5a0828125ee128499282ab092610d41438d591ec62b6a143cb09161e200428885570a890a0630b86210bba26ac5739295135904e641d85dd0c4209bc5a0897d156a299c33185d1211a2aa49618ab0814f20ec3108b4104de25d42b38a19141e0f5409c83ae81430afc16580a7014207dc04388d313121e7c5a28051091a191213fc5bf1d2509ee162898884df000c1378255047a40e4310827684df093c13742779abe3a6c54e426f980a0956061825504de3d8c5aa426f84de079c92080c304aa09bc13b81e7133e082c6de86af07de0f143d38b9884ef079c9208b0684df3d8c061825504de2d044cf8aa3041636f41f783c7063e2b6486589e5216a2e62137c0c304aa2bd2132c47904c70aac323425f9e9e3724865425da4e21ae212ac25504af079c41d4255800620ec127825504ae11ac5a080c30c42093c35291e304ba454c1058c9d13be1edc7f48ad484bb3ddc4cd42578c42246212ac62114ad093e310926e849315b42fd423b848a0b6a111ca8f1a35087e12284f083a717540e941498baa05220fec521092907de2eb8c668237017408d41f380063ada0edc30709a1074e1a6823a837b1abc97741aba03610b20d4c8190351003e205800e831f220c7c1417b952e1ae20b8c0730fda12720b0c4f50b7105764988b5c8187030c20d8f5302ca285a061cd230185056e80e8e990c964b1a0a7c6410b1a1b3a0a6c01d02960e5a0a4c34906f9051e469892b006e14cc49e4143858a24ca09cc18d14a104be15f830c81e3124c8468039057a00dc3fc85991eda04ac42a40dba62e014c16540d383ea038a061c0b10d7102f61d083bc81633d4c1fd40ab8a863dbc16380e120a502964c682cc812f198c2a1407b92be11f44a1406788f21de202fd2f71f3621f2028c66b0cd2038a027c6c103b5012e0288b2680931ae43e686b4803300645a9403f855611e476b402ba30e2dfa013c493191e165c34b86c1211900964f5809116ad00662a68b56801326742a689a28007009c012834112c2009c3568025068239bc001802b0706052400480190ff6093c67b80288057000c00480270d5a00fc2bc8049004e4acc356803f071630a4012805700560f744e2404982f6009c3568003001200fc1c58131004a0d04024922f031605c40dc820b1a7101260bd80270d5a000c004803f02ca15e410c838b18f604c401283410ba2198c611869d211a013c28587c30e32083c6498529183500fe01283411cde009c025814716490026001813102f600240ad402b804a0d047c48257004e1ab4737803f00ae2f444e88bdb077a0f7c45384fb0cda110c306829508ed002601380251cde0d04001814f028e232a001c0270d5a00941a08e6f24620024397824f04ae35fc601802b0006067451a402b804a002412e824f1cde009c61185d30f21000e012800902f648c414d872f000608642bc8165179623dc49789592356257a001c0250012095c1a09231004e35fc601824f0f06359c0018bc30a69000e012800904ae48c48f28002804b017c012833f004e0a0c8f786ad0055009601386ad004a017c0338049250224e401a80330042174c29087fb0abe025c12b92b3014a0c242bc84290ffe1104140866d188a01ec071409782f6019c0b281d3012e04c4297409782f6017c01380490c26034c04b409b847a3efa024c06700be05ec04d825700924092052c66303b501262bc82191dc631ec027804901e20bc447b892f07c20c7c1f6409b82f6019c058802680cf017c132817b00be00943e480671532146c013809b04ae3e2481290310686236c635838108f2025c38787dd1bb6192c3ff409b80be009405580250a36009c35680a50e8a1f240a3814f11b6026c1a18930815708643e4817b1f06302c2be878908ea252c6748369047a1612052c02500be2294013402b814a0e62012c05f004e02f4055833f050647bc243802b004a087a055c17b00be02f405592811272030c04b815b0262034e1b6823d04be3efc54c40c3804e1ec43318613219a3e243ff8428815705ec05e82190156056a05ec02700be02f419f8283051e121a05ec05f04ca05ec0618027017a036c4c78b0b01a62b1206dc05f204a04c47c4834304ae05ec167808f22c6260447b40d3a5862c42061c17b00be009c331905b13e60a1412b8f890faa4be481883810ffe0aac866877b03f902960fb83848137009c4f386ad13aa1a74127874680cf2cec7ab405f80be0e8c0bd809b0d360d141af806702ca074c052855f073e062c294850d16162b741d78aaa814b074c0b2920b0a51026e02f802707461ab404d8987250202941b5812f049e097430740a582f60e8c02f809b014a05940e99281004e1ab41c186fc814b0e8c4c3814d025e019a04dc17b004e0e8c04d816501b62a64052836b047a35fc65040a582f60e8c0e98165026231fa04dc17b00be009c1d186ad0efe23cc7ad869d153208f42de85e480bf)) (q (ReplayFast.packedGroup 6 0x19e4689451981fe03ec1534453821a3434067844f08a6343c2288ec91a1113ee64184fb1a15114e0678f35021a343468484531a25145e6689063193d143e5f68d090a0f116c68944fb835e06cc668811f21850436083810d054d13d63668d0689d3118c0c08e411905134637a8463030239fc64143ed87da3a6a266c1a5113a388a24bc1cf055646421d4c3c7075110663fc8ff7006d10260cf8523191d0dae013802886bf452c53142cd859a24840448f91023e096c46242cd972e0b32196cb41162e2b041e38aea859b02a49939059059a1044252842524460dac3fc819f16d2157c0e786c51e0e087409085ff20590b36711810b1c46105c28340dd962a037457482cb13660a5c5c2820b0006297419682cc84d3082c1f7826922c50b366de90070a7e0f141668abc852f2c5416589b3177e0d7c5d682970a9646ac5cf429788122d8c16589b306be2eb458a80dd15d236f41e282970316125a14bc40f077a0a5c4684409962a0b2c4d9820b06be2eb42798847173d0d7e2688b15059626cc06e8ae906be10242a58f83026244c40c5882117dd10265df835f16c60b2c58a924913650d7e58a84d101ba2ba45df82cb136636f41e2835f0a9644cc20a8b4286bf146c207887913d10b2e06e8ae905962c545df89f7064a0d7c5db800314ba29bc11d83e906370aac1e291fc85970d7c5db80dd15d22c5446c800314ba0c6c1658bbd0b8240fc24885e5000e0f1411e84190812145c42f42cb863602a406e8ae9162a0afc0fb82ed05960c7c02c83e9078a262218dc4cd177a0c6c5b144cd977e2d8c279800314ba037457484b10ef2023c23e84cd175a2e147bc813122350c6e5df80dd15d22364033807306360e721afcbbf09f62d8c27980dd15d213d401484e905762ef446c9293175a068428988b917de0d7a27dc0dd15d213d40148b1511b2000c52e842d10ee2af2274c0dd15d213d4014800314ba13ec42f823d24a613a227dc50f162a472427d450f81ba2ba427a8bfd005113ee5b180dd15d213d45df8bbd077e068493c8bac89eb2efc06e8ae9162a2d344fb832509ea150c32584fb225e2d8a27dc4f50a86037457481f70d8610944c444f585562c545df80dd15d22d344fb85cb147913a674d8abc899b0374574847908fa25045d6449187d60fa40ff831f1f22451c21940dd962a000c52e849101ba2af41e3818c81bb0374248c9b30006297419c849081bb13440018a5d06722c5406e8e2510e60d5a06ecb150006297406e818d899a0faa06ec18d177a2d8c0018a5d06722efc1ab8131078a037427a80cd043a000c52e833906ae04c427444f5977e2d8c0c684d1177a000c52e833906ae04c41e280dd1c4a08f446c84db01c64164274c1d10396023c0c58f451e9a18b415584e889b7027498687ca81bb1abc06e80df0ce235dc36743ad9c4a08f41f492f1075906360c683c500062974712823d17ae13ea1d4d2cb231a3e420c6cb1509ea26cc0c682ab1b7a0ea426d44f589ea1abc367859d162a2efc268800314ba0ce47128357047a04c44318b6309e6140e2dc81ff09fa074227acbbf09ea0634268864b162a000c52e83391c4a0d5c11e813110c62d8c279867f063e0bc427ec08f096106360018a5d067226cc7a6818b031a2eb48a28357170a06d428d8599191e11e42578b6289eb0aac27a800314ba3cb427dc4d1243a2c5227ac2ab0c962efc1d484db09d313440018a5d1c4a08f442f82e916c6138e18f912e89b72c54268800314ba26cc71291d1047a0c7c3a744d193ee2c545df90b5041e25a2266c1ff04ed128e27d8419143d125e7198b9e892b07fc665449186ae04dc4b4448ba29e18ca23fc97f027a2a7a23bc59117c511be2998df2860b0c1452c425d80060972235c0831ddd10d621a846b05260a642f78cfb1a26395c69b446b97f617b45fc432b865626f2203c425080d11767b78b61214111364ed8b488893030c119442d87b6494c2128407058a0aec014440788222512200cd5d0d6904be2e58b4d057e04bc01c80da87fb096c061435d86ba2cb45978a2916610fc62e591ed1c490d76119835d212a08f454080031d3628821f6c23d0185099e22a83e084a7099c129803687cf044c85b43e1984201c2004c99900110d46116835087ab1a746cc812b10b50f4e0308085098e3842059c05901650e9600183a4879b351c2dd43a386ee0e86115800304d503c656180f11572124c2509161157903c653d849309422af41a4864b1062105c2088a8901e218741e9439d9ee21a64039439b8c9a21721ccc8430b961e0415f842503ee26244698f710f3e359c5a84397848a000c505438f92020abc48f40138e0a1d442a084cd002642f21b3c1d106ce073a1c2cda71b110e0e7168acc87034c24480430d8d260c321bec4e50df50dce35191ac86e34c544b6436d913e0bc21b5d223006e099c4624369884e223a1b3c1e91e0d03c62e5842501e10d962cf907086c70e6c34e43619db2393c22484010b250d7e5a18b9f0a9e2e121aec6b105062c7a1a4c5cb21190d1626d84e2868711e4323433b936a04f45c4432d970a04f44d9432b93c204f44b8431b8bae06743dd874101460b2a18bc94f040e2672188c24525cd0c3634b869b25c50c16531861514b90bde8898a3e85bf2fa46088b4885af0d1c1ed8f4e859b0d1c8b342c38ac6) (q (ReplayFast.packedGroup 6 0xbe468a88951a0d040e5f6800f1d4903fe2bc80578a66343c02b8d0d01fb00ec2d985ad19b203463858d10818f00ec068405780ae00ec06380d189a61412063c0d108e62fb402b803b0c7234242998d0f1a16031c68880e589ae1412063c00f0a6e16bc0638cd9063a314a068c05709fd031e22c8e710de901ae7ea8c9e80bb115c689405780ae33642998d0f082a00ec2d78d891a21015e20a800f0a6612cc6878d0b0cb614c42c98d11065233442c189350aaa2542007c06b19b201745f680fd001e34342bb806b19b2003c686805d17da015c641405d801e35f4686405782ee1be464f400f801e01ac10c8cd8801f003c0358cd90076071c641805717da05dc7298c9e80af00ec007806b19b2071c6418057193e05e4072405780d639dc66c400f81fe040c06f810d17da05fc79a8c5300d6336408181e919a207bc6888d09021a139c61e80ff193e15040878d0b17da05fc0bb8c830a66015c08c81ed1a0e003c06880c701be0174076807f1a26041408e81af1bd232345ff8cfe823b341c668815502a60e2c61490dd024630cc2fb862b0d1633fa086c06b19b2040c0f68d0703de34440f48cd101be03fc64f805d001e314c076807f0076362c026829900fa343c689800319ea113c23481790a7234240828c830e2e04340aa841521aa414c685810f89521e3a086c04301be03b40d7917b1e5e0ac46858cff07f2065a082cd150bde19cc0ed4103801e01ac7838cd881ff01ac66c81eb20c641b401d8ebc801f340462980ed00fe01ac66c803b00060a9c6c5804d1a1e344c51782a10cf211a46848061098203fc64f81791906003c0a881550062047c20d8cd1191607741688dd305f23b9c683400f80d633646c58d0f02f2320c2348d090982018468986790046314c0e08cd103ba057c67f822b001e1f7a07fc03b00d6394c66c40fd9a1e05fc0c2906d190503ee8848c9e818f13142618d1512ba3442035c03b00d62fb40638c9f02fa0392063c06b17da00ec0638c830306039668780cb88ea013457c8299145d031e08e8e3f00d62fb46888d7d012501ae063806b03fe06046418463023a121c0b740c780d607fc0c38d0f0302320c231811d018e0cfc23740c780d607fc0c08c8318f6118a01dc03b0a89024e2d88d0c807703f401d8cd90192114c0868d0d01ca031c5f6810501f601346808c5300fe03fc68790eb08ea342403084c10196040c0ca8c830392010427d80930dda153c3b98d0705f6049a081c03b19b2031c5f6804d01f6314c07f8d0f019611d408280fd08a6040c1c68c9f02ae23aa081cd0119b2399c68340cb81fa032c0d781b3036e33446418f130a66449a07fc03b09a23362064c1d903ae341c1c68c9e818f00ec66c810d1a1a031c2d98d0e818f00ec66c80c9193e075c03580c700b603f40868d0d01ca43ac68484c1021e03fc68081750dca0bd467f8237020602140408d0b19a204ac002410380d600ec66c90eb1a12043c07f8d0100b6032464f81d7021a343426080c702ea1b940818d07001a049e3668d14820701ac01d8cd921d6342408780ff1a02043468684c1018e016c5f386e109d1032607e81271c7d031e01d80fd0d321a5406580c908c500ee07e86990d2a032c0818bed0076032464f817f02ee320c29985788077031c06780cd115e3404065889f18a6040c5f680fd0d2a1a6c229810d1a1a1bd437087330076129c2548d0b07f211dc51b8cd10c5605646a981b51906048402b80370c5208dc67a82b319fd056607e80cd018e0b4416c82d519ea33fc116805911a60b1a01dc4530dea1b8c377803b01fa1a5434d80e5019a031c3be90a9012a0b4416a84fb19ea06bc67f8cd1045a01640f982c7036a234c209834102b2320a27dc0fd0d321a5434d80cd05a20b5440f8cfe89d32fb40bac4531c95055e07e8157020605d466c415781fa032c0668bed02ee320c09080570a66055c1a0833f07c505d60ba8c83032b000c090846e81fb146429780c7019e151406684e919b222bc680819517da03f46878453021a343427d86f50efa1bac16882d905aa1dac67a8cff1d3a3d2c68a863d0a8e12fc685452f818e033c2a280cd09d233644578d01032a2fb4229810d1a1a129c2548d0b1a4e18ac2978d15098a0bec33b84fb0dea1b843b8865c89f706545f680fd1a1e05fc0c284fb190514be2538545021a34342548d0b0b1a410c42a44fb819639fa274c0fd1a1e134608682138b6634320cac0fd1a1e043468681030b66336207ec0fd08ea04146808453021a34346898679089903f607e8c53021a34342a48d090982151406780cd018e2fb40878cd9115e34042a3854501fa043468680c7019e03342a48d09021e3364457845309e63184226410f98a62fb401d810d08a607fc268810f09d21bc438a871d0ec20c7c37a86e100fe043468684c100c203946d3858109f612a4685859119a206cc0ea8213032a2f343b944fb81ca032c85780950dfe13ea07ec54508a603ec07e8bed19b213a4725810d1a1a15142a480fd19b203fc68086e10dd21dc43a1852f1a26390c68386cd1a2a17bc32f452f81fe3404086852f1a19153e1f2885317cd13a666c84e917d9146628c8c528a9343ac2a2454788a6043468680e51a261b6433c87668a8b04346868d110b6233640818109054d134603581ff08a6032c37284d08a5f) (ReplayFast.packedGroup 6 0x464370400d801a004c049404d8bde344a009c0131afa2fb40bb8d12802701346688089002607c409180051a16003426480571906003c01d805b007a03bc03886e10ea21d7409682f301c6136426a8d151a120fcc3eb92050b3e19542444013801a015c641800f193e35f45f6803d01de01c4370801302b1013600680051a16015c64185830756048a006c0051a16344400684c7097e34243cd8d0c801b0034687804d089e344476a805c809b013468a80cb1a0e07640068d0f000a342c0428057190603245f6803d01de01d407e86e30dce0be418186ef0e3e34040738c530b660b940808d0c819335f406440e783b2015c641800f036e039c79080f505a2002c680404d8196341c0ec800d1a1e34440028d0b010a015c641800f0c960c1c0268c53008203a40db80e701da03f43cd8d0900c20fcc2678f39086a1c6c07a8d0081fb016c07e40ed809a314c073800d1a1e34443cd805d80ba3422026c00d1a2200ec076844f009a343426b90be81db032c683830703b2003468780051a16021402b8c8301da2fb402d803d01de03f66e8807481db00346878d11007616cc68684d7097211cc28040cb9a2207ec01d80c909ae22ac67f800d1a1e0014685879b1a120fcc689802308ae22544498d15205234142f78d011f4219d466d40c9801a084c687404d9a1e113c2288ed51a110036688803b001a43ac68480cb0a0e2fb2006cd1101da015c641800f007605b45f6803d01de01c437186ef001a135c28084a70972055a006c00f00ae320c688816d17da00f407780710dd61dac37087110e0a1b940028d0b21d634242638061010a34340738c5300a6013464f811303ae058c3b9800d03ea07ec6688d0707a23a3a026cd1101ce314c02980871a1a03b41ae90eb1a12001468584c707e6003c02b8c8302da2fb401e80ef00e21b843a8843b0d4e1bac3b586e500c2152c04281f9001a075406481d919a2341c0928f9d07263a8401b82210a2a1b42006c087000a342c26383f30ea210ec030808500761dcc179800d01c634042728d1508d6194c67f804d09f1039e02b8c83036e039a07dc5dd046503b622780051a1643ac68483f3098e018402b8c83001e00ec23884751a1a2fb468980f7007a01c401181030dc21c543a88705087617bc44a8d0703b230ec67f87c703ea07e46688c9f022a06c47478c5f1ab2058a063c023007619e43398d01061e3452056c581094901362538fce8023015c6418111022603ea002c04d00ae320c007800518a6057c68480c71a1a039c07681b7036a33646688d8b17da30f41f086e10022327c009817280230494884400587f2013402b8c83001e00ec25b8053015a06bc07e8bed007a004422784711a1a03cc03886e30e020014218852702ea0502002c03b096e3f849118005023a0134008844f08e2343407e815f1a122fb407981030eea13046898053007612dc05684dd09be2da468a85ef248e19cc3158656823b0134008803b096e3f849118005001e015c64180fd17da00f422784711a1a03cc03886e100a602b41fc9055093e2da40cf811c802300ec25b80111a1a134c2804011807612dc7f08053015a0fe421586070bba149c02b8c8301fa2fb401e81af009a057c68482d1011a003c22a80f300e21b8c38086dd028204440088253049633d207ec03b0196013602680fc815f00ec10d404d809a314c25b80ae823b18ac0d78cd100ae00ec0e581a5057233fc77586c51a0d02be2c680af009a314c046805700763f8402983f91a4e3ccc29a81cb086206940f780512065041646983c0815f013462980af1a2213742c89054815f043401d804d18a602bc07ecd1108f20412057c4b5011a16440fa8477040600cc01085d7035a02bc0288f54809b013466c81791a2205bc0268cd900ae320c0db815301cd0136687808d00ae320c007804d17da03f468484590dea05f466881b5023a049c073417d88f204140b9c44b1a2103f623c804d020a34445f680fd02df05ac66840fd87fe015c64181b502e605ba026c057009a343c02b8c831a1a039c0da8cd1089603f20bcc5af1a1d04166878d0b018e04120bbc45b02b3496468440e780ae320c0ba80e681fb16b468840e79a1a039c07e8d0e81cf3434076805719060104007816d17da039c6858ea31f65039e0b68bed0a963434076805719060104047800f02be342461e826701ce1b8437187110e0205040bb815f1a12152c0ac85b682ef343402b8c830b6234440b58e630da633420bac113022a145a0b7c08d00ae320c020800f0dea039c2538b6108ee160408e8cd082db00ec0654159801e16c40098cd9193e4424092815882bf119c6cb40c78966031a055cafd0155047602b8c83036a045437086e30e221bbc0c98057190606d401d81e103be344468384dd116e228408e4159894e015c6418cd1036a003c2778e7717da354c16881eb00ae00ec0b68217003a4a720a9c0571a1e054c0268bec82af42bc629404d87f2013423990b882a7015c64185b31a1a16bc688879b1af634242c084590755049e2c08d7a81eb03d4739407d809a01f2091cd7d17d9047667f86091a0104660ee800f0e0a1c443b98ded1f5a0bcc1e8836f074e0f8c683407d88d201f2073c6f501ce3bd207fc40305ed015e07f8d0f00ae0592087c03b0439043668781058b5a3432006c03b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x61601b88d325b5060e45781cc83030234147417f8c861d34323417d9c4a00720bcc73d18e905de6a88bce82eb189404c4173853600a20b7c0290e7a401a0b6cf1710f2466c29a41678aaa1e4a029c42f00a60bc20b1c01d02bf38b40a0415d800605741fd85c5018608f4200927082bb0fec41d415b993a4bfc98241598c4203720abcb450775054e71481b11c59053e0ce81f70f7626240a1c6c30c85050648f8f63123904be057857c81330264119893f025e08f420081e71d36244a097c0c3127d04b6209892a824f475486541238a3625047b581a1023a0fe451b8821228104767bd836a823309340e94115a4de298a089c08b02850446349814e821f406c0ae410d85b2458a081c54302030aac6a740fd95ee0c944e940f98bc216f40ad40f5859a0e62079d021003903c68ed826523b103be1228ff481db3c5c8c240eb8e4a0fbc58c4025804a268a073c61b0c3e1132068c5a709be3d82065c0cb015e03441078b1081a3032c5d9854b082a0342072d003135103466658b588197032c2a585b70b3e2e8c665841516ad032e057854b041e2c64585859f082a405c57d40c980a2215a02bc0571391031e315895f00f63552057c0af082a250c4b6854b202e02bc4b680bd0b3a25642cf895f00060074874891f018e25ac7b0847921aa062c8178e2905960f1420d86ad12ca210436740c79ec211e428d8f6d0ef2250a05ec0af12da152c47b841b12ca02f428d80c70b3a3d8423c80c912d63db466440c99bb6192c32682970d5a1b3c3b2892e818f02bc2a588f722be24ba05ec0af12be02bc4ac859f0a9616d420a8370815f2b3c106854b0d72188420d89528133000c00ec01d015e242200ec90d121e026400e8904815f243c4868621015d02d63ac8f408133026420d8902815f241c35192710d6502663138373120d024e5a38437174101f628d8f7280f701ec4b5407592be2de42b48b3680e3000c516406f80b217a2035c3470179018623f8a0a800b0dbc6988bf91a6a316c68e800108be001202ec943210e23da02dc5ef0f89015e1cb8ab8809b03c4559403d84b604ba01dc18b20c900768aa8906802702a424b885e802300d4010826a801f2954182400d864a0abc31583fb0cfa0b6c35a86810c9e19443418687216a18dc16e83b10086318a002ceb50db1000601d800f00ae320c0028d0b001a3364000801317da00f4008844f08ca0fdc6868d1301e6008c03886e30e02013425384a918a63f8431d81af00a618bc66881150282149c218801d2446344420c805a803b00040088465003a043202dc00d19b2013425380010022119468680051a1612a4629863b00a6003c0098bed089e015c641803d01e601c43718701035e18bc66881150282344c01184bf003a343c01d81ef09c2038c6d282f30a9a01aa026c00f00262fb4008844f00ae320c01e800108ca343407980710dd61dac0028d0b097e344c00e8d0f001a336427c85ad1a2207bc063401d8022119c000401180020fdc22284e11a22496468691f314da004c5f6800d19b20014685800f00220074831873f061a33442cd85831a26118449a401d8002138468892591a1a12f42f58c9f003a004c5f680f31a2a0014685808519fe40a4180904d0eda32b200ec00109c2344464f81e500262fb40798d1501be038402d80051a16021402b8c83001e007437086e50e0a1c441c383e71a0e0dbc7cd83e30786334200ec01317da03cc02b8c83007a003c0374013800200ec03e4001801a336400081eb021d0006684800d19b200ec64f80010a820342000c0130002015c6418c9f022600146858d0907e6131c030800d19b2021402e87d700ea1c1c3af86ef0dfe12142c0862b009a34442c18cd1003a06bc0e18c530082025407580990daa34041688221055a3f7467f401d801a33640f4844f034e00746d1404d993e000403a87070dde1c4c0268093035e02d40578cd0816b06bc0068cd900ae320c04481c312ba314c680804101d60252057c00d19b207bc01d87c719fe015c64181131dd213d2026cd09000a342c1f984c7193e000402e804d087d024e0068cd903de02ba03ac0051a16342464f800100ba0fcc263843f00ae320c089800f007642f4308930f1a2233446838089112a013202ec0571906044c0028d0b07e6131c007803b0ea61d5c3af8d9f090a059c85e8611261e0dbc6888cd11a0e022444a8f9b2051004e64f8d09000a342c02b8c83001e2fb401e805d0a1e004c3eb405d97da000464f8d090a823444283800d19b207bc02b8c83007a00146858d0907e6131c007805d1a1a03cc03886e10dd61d443ae876b240a1bfc242807509f10176684800d19b20014685800f1b1e01742c084b90dfe314c3b086e50de901d632685812546345202ec03b01c9004e3ab875b1b3e1bac05a8be48003327c0008d0d094e00349538cd88003129c02b8c83022600146858d0907e601840068cd9010a003c01d84a918a6014c31d8fe10c5e06bc66881dd002603cc07c8bed1a02362c17282e71a1e33fc67a853b00020894766401383ba015c64181131a12003466c80051a16004c38387090e260f4c0c982f30b0634440f7889f09ca345417d83011a020b9467f401383ba139c02b8c83022600146858d09098e01840068cd9010a003c5f290bd0a76344468781ef1b162fb461e803d00e2) (ReplayFast.packedGroup 6 0x105c05540c78006294c51180d300060fec310861b018e293452784170d5a1172069c00314a6034c3518a4081a7000c35a8a52818f000c1fd861b0cc6293a04cc4d701a501ee4978027804e25b202ed09501b9009e02e896b000600740138965013201ec4808381064a03bc67c88f70052050204cc05d0006031c00e407b80ba25ac01389650006007403d813101320504712823d10c6046204cc07b000601744b5802712ca026408cc73d082a05d481f4099804e2594001801d00ba25ac1cd80dd023201ec09887bf10ee40fc2488863123605d41e2825906b2251203dc02712ca000c00e805d12d6058c803891b07360374036c6b105064bba013c003003a01b401382cd11ee01ec1ad823d04d101ee16684210e79009e036805d12d6009c03d8073a05e05e2036c05d12d6009c480832500da05041c78d59123633e4039807b251618d42fc80dc80db24041928003003a01b44a1807317ba0c6c16d407380ba25ac11e9095082e037404c864d1a6501b6480805d12d6009c4af847d205e03748f08003023e007202ec0270006007402e806d028225b40398c351ea608f41aa833506ea24045ee8f951a9d01ce013805d00da05044b6812f12ca4c942e88b611ea63b5c039823d0556353c480412f8ba2000c00e802700ba25b403681410bba4c945b0807312020e0408fcbdd0636353a036c06d023e25b2036c003003a01b4013805d1c4a0e0411e92f3107e246a08fc06d16b502068b080dc80bb020447b896d00ba0504013895f000600740bb8749129e10543bd91330131020602e81410006007404080a9023e08f4716843302620d9a08fc05d0282000c0be408180ba0504001801d02a2009c2108417195d01764b6805d004e257c0018081129e047c0978901015240b442f831f23ce41f2097cfbb078a0efc1dd818b0d320d0c79e411f80ba000c3df82ab057e240419282db1f760e041e28425082209ba040c11f000600742ee808112020e04192823b220e0aac97b80dc8103017415f885f047a000c2e3801c80bb000c00e87bf11ee01744a7896d01020374097896501de441c480823d034e097a097c05d0842253a040c05d129e047c4b6800311ee007407787b71201017647b8003003a04f488d4027800600740af8141010201744a78165025e009c2bc8196825f020402e8165129e057c0a08003003a06ec47b91450d1a454202ec08100ba047e21089648103047c0978003010104be0b68003003a047c0af81410d360cd41a3835706aa246c098873d047a05bc83c855f09b6087208fc94302be0504001812f02da0d3c1a383a5023e06840b2881d092a25b20b6c94f000600740b28579032e057c0a08003003a232444c86db123504be0af814100ba25942e587bf084e104c4698a49025e486c001801d0d5e401c48d415f8006007463b92cb025e3e0a090c3c51996405c1f2859d13fa19fa082c1651b5901b600183f10039017663b806d000600742ee80c70a3601740978535026238b40a0810510a1017609788f700da000c00e80c71f06063c0b681310c32458c090805d1ee2057a036c003003a061c036814106723fbc605406d825e146c2ee87bf082a103c43c817500da40fc4b54187800600744a7818712d619244ac81650af2037428685bf0d4e3a140a08027032f23dc10c81552255061e2ee8003003a18ac0c381bb0282065c0b1823d0702070609880128377000c00e88c9005221dc48d4187800623dc0bb873d023e06e40b19257074905e695980dc82a30e04712411f82aa08640bb8178818f31dc1a9808192d6256409780c70a363e0c5f788790262047c0a881a102c501fe03f8081042a1a8445192e5030d02060c3807f037607040e186a51ac61ad430d8627114602040e387b70fc2106c43a41c78102070403f81c30d4a1ad430d88a30c4206ec0c387b70fcd02060408f7f038307040e1c07f1ec6208a0e0c07f0382228c8858003118e0fb493741c180fe06ec0c380030f6e49bc3f591e307da231a0ddc1bb108a01fc0dd88170d4a1ad40c386210c3620f445192b3050906ee0c3807f010206ec35292bf0d6a09b4879800325c2202c30d88a28377000c87987f4834f103c21188d2834b0aec1b4418780fe02161fd815d0d71020e0f38400810301fc040855710b1020603f8d630d72079c40d407f90da020c3ec808100fe06ec10287bc8107020c46080811c6622c2041c083105e069c426909b078a21b46e087bc810706940c387f1010a020c0e088df1e7e2334166888b1e9223920e0d0f3109a2d3446687b71146458447241878102020c0c382d100523a6c8f1823d1ea623320dbce4f00b506d60c9885a835b3dc415f834f077e0f7c06441a7a1e606960018812830f3d3442641718afa21e209cc6970a3e146c28e818702e2053401b40fb849203ec0d28557027229c20d2c13911c635cc49241399682029c0d28113034e04e47b189c3074a24545158571041e27fc1f787951abd04169408104834f3d8c0d38a651aea05020d3cf63034e24542b886b721ca2a3a0d3cb410c5606943528e2b0b45044e5e3862125323d8c5b74105883a32ac0d08113020906960d282451abe155c96e81e70c42478c55441a58006093c12e419786b6389448f813b15ad06563258278832738f41784187806a17640c3417f811605fa0c3c2bd02fd)) (q (ReplayFast.packedGroup 6 0x1abc0928ab31cc62a7a094c5bf0b862ee2092c10523120cdc34f868e823f046c8c48165082e047c2948b28823f1ab406e8165023e04940608ba0824b03045c483651761047e5d187691765046e08d86af15862e8c5d98b2100f5046e8c481050d5a03740b286af0d3e046c54f8337023e3e345bf411f96e22de42cf84170aea2ca40c48c4109ee350c1c28d3e8237462408286ad01ba1abc34f8117155620dc5cd811b22a6268a08dc2cd00d62c2a08bc105021f41bc03d410d8d221a4c84686c71ed901a62cf8fc1088e01a2082c003147e0414525410397420cec7c7404d809a2b02080caab163625fa00cc2c3003103ee5728245142103de0db8f6e80a7480c02940ef821a0d6a059c5cd0b96488c059803681d3470c08740e58102281435b856d1476106c51340d3810203ea065c285069e177a062cb0501022dda041cf6725d5020610a86a30d42000c12b8083148a0204521408383ce1ae40ae92e504ae085404189108103079c35c815d0cc6174410a869f012e03146a390d90186105c1158080818b079c35c841b1a45020e061823d010501fe03f80c4818f01fc37b404b80fe37da017cce900f500162e491cd0d624254591840d000a008c20f88d51f46079c2e48467018e2cf2002c5c9239a497c2e486b108821814330800526322cfa002d25f0c0a105c232846708d20a94017804b0e060012063c1291b6605a403d408182ba4c647b7841f072a1fec5b040779c5a04dc03d406b93d62e8c03b8b9b010242d40ff8325082e3d4c5ab823d09e201aa040c07f064a0fa485a81d9115a0d740408033018e1a046db8b6d01ee13ac325830716ae1bdc2a18f6f06921bbc15584791726353c16e870d08423cf45b840c786ba172c30e8f5301ba08f493d8e9b1555020619285cb1ea608f4128885b04c60b6a03bcba313d642d40ff832501de0914035c9a306b60b84098808f03a10036279924b1ea6192c11e8102800300040068bb2804f02448b2400d9ec62e42000c00d00020ff40008861002f3d8c5c64001966e00340638001004e2b8c19c835716222e5c5d58017047a009c571813100d60aac03b82f1010202a44d4813d082a2de2040c017047a2c445cb8bab004e2b8c098806b055601dc1788b59011e13cc2584077863e356455991d11352004c5ac843d0c2a034a035cb9717564bdc06e861505d20bbc18f843d23a22d6405489a8804f2e5c5d587b70101005e7128027057e2b8a000cb37001a031c0008016804f389474d8ae324a62aca00bcbb1002e3efc5d5400180fe2ec40638b37002e2eac2e08b11117a230c16882470482009c1558b4f251618dc32580dd0d5a03945ac847b01d22de40658b93020226a409986d50e5241840008283225a2acc1d38337200e01dc73040018d5a182c0008697022e04c471683a515c60f6c0354117819614d2080c41d15e61804118860a81d301fc328864f207e19cc33a911b09620fa41f7813503b203a46f340e5847a039443184150262446c5bc40e58d5a26a420a8b7922ee454c5718ab307b60a0c0354027818e2cdc00b8bab047a2ec4588810115c60ce41ab81171566009c06e86150c9a473c33e402782622b8c19c88c30292009c072813b16f2032c0a68864822f0ce41ab8131078e3fa41d781ff02a6062c0e589a8820301fc5d880c7166e005c5d58241048e170458882d1074e494c5598337200e458408b86311e7e193c3288e310e6e1cec395906102021a141bd837f079e046c6d781e28203170408041179762401c19b80171756090412385c105a201dc080ce61172501de03f80dd0d5a2c4445e8685022e0fd436b86d50e6e1d843948077169e192c327865120c2120c1bd83c5079e1b3c6f3859d0422058203bc2271c620bfc1bd401780fe2ec445e82d10bba4acc06e928b055601dc571902f24a62acc19b8e9b200e407c02282250496045c1fa801680ef4acc06e8bb125160aac3268e25047a0404166807716b104064d4917708362de203bc4e305d100360068077166e2c440808125023e27c4192854305563d4c11e82da82a3105c82941259622049408f8ed7082e2bf2092cdb513e20aac51e411f93e200a492789a8820327c4588800d018e2eac91d89f1048a040492940aba542009a03bc00d018e02ac922811f024a192c03b8b0d02a2079c6db4151a48a2d045568663201a186c5d24077818601dc5a0866302a101de357834707b64a149298db5062a1a747a5812900ed04960af86af18b20d1c1ed925502c6030c4a481252509058e9228b0d064a4a844ad415fa48a057c55691991719057e5a08f6f082e2d84992815187da2abc1149174823f047c1fd80e70f45047e57882331b6e192c35a86a50d422a0c92f8b328157273c08f89ed01560fec30d89ef082e1ab4331845c823f1884055c6b50d46278a006c0c7023e003405589f117562b8c5888245064a3a6c67c9107156604be5d880d3a5ca0372006c0c7023e02ac0699245161a22d456f812f21922e94142800d174d04be1fd861b050a2e92069c9ed01a604bc885883913dd04be111910b25ca27ba069ca9313c502ae05580c315c62c4419c841b16f20d5c09d8026815708f406989f115c62c441928cf901562ec208fc0c7158e3cb42248b3681a7030c11e825101a6100208cc8bf00f502ae12880aa81a70fec055c5cb00ca) (ReplayFast.packedGroup 6 0x2eac31184f70d020c7c19289f10f6e432c56980dc81cb000c52986a5046903861f6820b007a42d44f840cb934e03264c2800109ee498c47640c181022ecc0408b11000213dc4d4820b0b7602c62aa8b92812f189c20d805e81070dbc0538b0300063d8c48b8a4280ef0d1c3579253034a1a72039c61502b100ae09f802a80e30d1c1ed808280bf017c042823300be0204038805f089a01cc00c8077137e00342108a7c80ef0ff402f407380e2017c226800300e6030c12d8077016e26e203bc05f00060fb40068a1c80e7017c00184210d4a01cc35b407180be000c038407387da1582038ca6b07da284a02fc071046601dc58e844d15ee025c02f8acd1c5a0eb409888810d5e0b7c1f881210a9601cc7c18d4680e72d1c58e9293166d017e226805f132a025c03b8b4d168e02c469680728163017c4ca8077012e2d340588b29021e0d72058c1a117dd025e2268af713a623f44e9844d01fa02c411e8f53168e025c02e8acc812f11344e9807701fa025c09880b1047a3d4c02f8995163a41e40e88d2d011e12ba058c44d15ee38947dd82db06362b3204bc35b0706017c4ca823d00ee2c74803835715121a344649255166e062c6b68f53168d01de226805f132a2bdc4448077159a08cc16689d31f7642d41e281ff012e04c4803842d1511025e0e8808f1eb20aac726840680ef08cc3bb80dd012e2d1c712823d00ed025e02f899504660b344e9932d089901de7a9823280bf01dc2268acd006a2a2402f89d305ae494c5a382ab012e4a2c06e4097889a06bc5668233006a2a2402f89d324aa0f6c357925305ae2d1c04b82bb05560d1c4448fa306d22ca409e848a812f192c32686cf01ba1724076405f95ee493c226405d9c4a08f4996805c806b402403d402da2ba000c2d281030033021400d8019006a000c040802d00be26ac8ac815a80bf029c53f86b4805b029c5018a3880330204061823d005a0064060402d806a297a00cc019058a006c02685cb153600e412882548033172c0269319006a00642a18ed70cd201bc1fc88d313261fec0a88b2a80333d4c11e8003006a00646a389931abe00b48ba80e4803300d44c9801b057e172c061823d082e1adc43a801901e2002201ac04d006a02143318f6f00be021e6cb90a080bf025c331905b212a105c115845d083e22e412d80ca806b0214972805e8037020408982430036030c20b803480b30d3441440358036020401a8059010e000c6c1837704d6104400d8059006a360c040808700060ddc1358b410b9638dc0268945167a0f7c024cdb3073d006e01a808100b2021c5a0804d0006032411e801b1b0602c42e5826101c20404019894907ee4c94024846d020b49940164101809a02045a080590006021c064801b006a02c42e5826101ce2cf2070ccab11a61fea064c0c30163020402fc113048500d601a805f014b0984061405f80b206640d080811682013405280c9046602c402f85ab08864b62058c11301c1024e6c283a5055100d602c808116820134058803501022d040448059033a06840268101167a3a841dc8afe809302040008049253e024a080c081022601640438b410742029497b80e08193044c3138ba9253e2df201ac059033202240408b41009a06743dd80c9020a198c334866b034200d43238d570201041632183b70772044434e403596822d84992866b0cd2127401a828902030e9455340c9810201645a0804d0161002e04f8181051212ec0058107054502c60ce8089029e0b141dc8ea1006d021e5a08065857e021c17787d306620964032839d011a06b2032c2bf010e0bbc12c87d3066202240324087810e027405181ad00cb06740cc80c880b30204089824300b202045a085cb26320ff408084930c9210240328993129202c46a386b282030134040805907fa2d0498c85cb0186019424d8b3d04c2067c073cdb32539030600185511c4a100a02cc05907fa020408980c1014a1adc3528a871cc62ab2060c081022604fa02cc0811682044c02c8100814b02040604059814a02045a0800300b201347a98eff1f8a2dec20b8d46814b02045a0800300b2013435c80b1050a3f1477f8b7b082e039c6b188070c4e2aea02cc08116820134001866b00b204142a182c1014904160018081168219ac02c81130203030414280e194fe3ddc0ad40c1822605ea02cc0e10faa0ae4819853d205a217c02c8cce817f3164216402d9abe49ba00dc02d00364c6413540939412039c3138b82809b01340b28f46809b05943568105022e046c086804d0202030408c80930d5a0374326811f1736105c1ae84f7017d047e356911501b9024e06e8bb9082e15d45a38361012618746a241198182040402681170236043408286ad01ba1a7c08c91431741046635680dd0c2a40fa060c101022e046c08686ad01ba2e240608b29082e45845bf41019716041408c804d822e046c2c0810502ca1abc54f804d0d5a03742e186af1556143434f81250201046e0b286af0236047c54f412599663a14534411f8d5e36b4555411b8236041408f810f16fe1ab406e93032109047e35680dd0d22047c5a98b8b09e604945c4864d2272278492580c4824b02dc082411f93ba046e082816516e2337403d411782ca462408b852916e1045e08d8165022e2de45a9859f202e2e2a08dc6ad01ba046c08f812902ca))) (q (q (ReplayFast.packedGroup 6 0x645c5402d80322c5c04e8035068e0f6c1de8867003203b401a8045136a01dc0168ba1013a0f6c1a383bb05760ef45e0820b0d5e2384055841516ca13cc4238001034629240278a84815700645e08045136a2e8402f84f70aaa444203bc0190006169404e803507b60d1c1de818b008a26d410580770a7e2e2203bc019013a00d41ed8347077a062c5d080c1003203b404e803507b60d1c1dd88e100ee173415d836913d2106c0b8403580322b0402289b5000600d42d2409d8032000c2d28aeb067201144da802d17422f041ab8131026e4b0c0008f830a9602f4899805e808b006405589f9162e000c2d2809d15d60ce40658355065a0914022802a8157006405580b3171102ae00c8ba117822c5c00185a5013a2bac19c80cb06aa0d5c1e2832d047a04c435780e116ca13cc281859d0b3e1b3c00080d119310276055801911c2068401480cd12420de40e68513030a1e1c04e81fd0b521b1495580e2819b00644648bc1174206840ff80cd024604743dc8ccb16c9033600c8ac102623a447c78b8921aa16a4360807b0cb60e947838572816727745d040ab803200040148bc10006169458b80e515820cdc43b835716ca04c407880d2808b02ac00080e5008902ae00c88c90156006447082cd0a2602cc89c4045803203b41668b6505a22bac06683c90bba000c2d2833917820d547168045026203c43918f4c81e3062c0e781cb011e07fc7a2858301b103b600c80ab93f22f0419280aa81cb0064464800124aa062c069ce33174103361d380030b4a032e00c8aeb17823eec1d689f8812b2da400040818a36000200dc3470d39006600d801901a6020419140198836006202ec05d0129032628d851d0d2e05fc09c40c790be0aec04bc40f012d030e0ce8df2818338cc00040b18b260002053d0d5000101be1908bcc807707b4450836c805701ec0018a59005626bc09b80c100f600ac037800314b226bc09b803b162501be03d800314b200ac03740718d5e01c2015c02b000201ec589820f16ea2e6a015c0a7005602c45728b1301920f1c55c8bbb0d5e2da40018a59119e030c28d8f61018e2d7c0708423091e366401b402b9776032c5af859d01622b94063802b202d032e05380b115ca000c0428a588193000c52c80b115ca063458940b19626068405880cb078a03243c3918d06f1032606583df07ba233c05888c91572000c0648a588197233c05888c9157206840018a5913b20efc34d884b1ed6157c064c5a701c6027436d8f78818f031c2a590170b3a019c7b040c78a3614d45ec81311c5a2962061c96516fe000c5c38a58818338b457240b180520194053c9f516262eec19292a112c9029662c83471d42025e21181468037020400d40839616020c49240859c4a38b411e81c0810702040418b070036238c20d80a68107034c585407d92ee28449618a4a80eb1afc34e406f95722e6c18989ae80b7292c09b89a2809f007c01085da8037348c00d823d0006041402f40398afa24aa00dc0c30036092402f401b80be006c8fa8aa280371a9402f855b0d6d00160008005003612643348f6e8037006c98c89490036106c00c80dd009a172c03793190062148c3fd839502560c642ca8ebf0d82016a00dc01b00fa00e42e5806f00ea013c0d540759ea608e46cc86bb0a8500e600d807d0b9632f47a980311b5600e42c9859511760f542a5869f0d761abc18c805b0d6e037201ccb97003636ac01993190b9601bc0188c1d00fa3d4c36086c50d7a190c32089c50ff636cc1ea92bb1ade23548a080cd0712475c07b872101ba25ec1f689728037172c0378f5326320d2401c822b0ff21b047b640058002001495985cb00ea006c209806f1ea6489c04186671b2e4c92041d31911a6177a03ac5cb00de3d4c98c84110926199c91389c50ff206a200dc5cb1f0a1282002c0010b9601bc7a99319081a0014913913912924c943fc8003047a119c234801b1e123c2c469835102d205f40a0401b8ff24be497082fd11a635ba00bc61d00bd000600b80850001005e00080d30002005c000807500360204558401b80ea000404180a5016208f400d809708020002058c0c3000102960018081140101d600080a52632020c00d80c304a2020c0008d630a9604b202ec6ef018d0006000805d17562ecc311807516b240fc07c8bb080bb017412d80c11766017495980dd04b6193469582ab05d20c7c33e861d000101760018a5313e202c45718bb300ba0fc45d840b1810600a44f88bb3162201d40068b5880eb230c041800100ea02c45d984f7019227c416680a91756188c340831f0866064c12c840f1265032600080c9176502c65d9800314a62b8c000808301622eac31180cb13e22c441d48ab301c208f48838c73025d03860e08e2c81970004064c0b11756188c001886914a502c621080758006294c03d8b790276000422780752239029e35b856b018900ee139803b0ff9020e0018083016229445708bb31c4a08f406180a7175102c60588001130a09c449340b18192082c00080e5016103067a98bb0814f020405340b587760efc19a818b016a0d52041c083019603045a08b1117660004058c0b12265020e00180cb018203845588bb3010649ba070c00301c228545888a7301070fb404140e180020384559820b01cb13dc2b685ba81c3000407280e10106) (ReplayFast.packedGroup 6 0x76c0cc898b0d9e025e04b804c83b7000c1de81cf0d2a0d3c36789831ad610547d841c585760adc54681a1077a24841bb834f002a13340a6407d805e0aac0328003007a00ac00c818d03420ef434d807c831b006415580b98b823cfc23e81251122047a04dc02b003201942e089c1005d02660158019169e0192017c02b00320194017809b05d100be1dd8695077e0664726818d151a0264148830b05160a4c49b828910be0bbc33680a30c5e071401786ce81330eec34c8695077e06840cc8a8d00560064032832f126e0cc404c86cf0cde137c05c80dd1c4607741cd811a8133062c2ce809909ba0df471180dd03ba36fc08f406580ca00b20b9c85f1d421d020a6c095000206a40c2407d89020702015cb4d00fa00ac12d814d24a645f415581570c9634ac016414d80fa2d34001802d007a0b3495980dd0b8607740928bf3023d00ae9408173005616745a6802d029a11f48178fab006905365a6802d059a046c326814c82e72d3421384130d8a05cc499407d969a0b340d081db0d8a0ef434d807c83b7068406f80950002023420281da83bb11f43c6864d01e50536166811b029a4acc12d80dd25160aac0c682e90f0a0c7c00b867c83b7209c0c240df8342070a06ac0df019e03541a241d788fa00b20cfc0cb012204920c4d0070181051e09081370231041e2e085e5207e072c0b740f58816103c27f40f39aaa04e206bc31f01d50276040853480df04bc08280f30139010602080ab013a082c85a81148083027408a801d0242043c06b924900de051c020818b000101060878115003a048404e803d021a010406b924900de051c1d78f41020e023c3578dbd23a202c41e2831f036e1b3c3e782ec81af045400e80f50241010601e809d022a007409085a5033e062406b8040833f00f4086819f1449062604e8115021e00740909249028e019c0584147810203fa06bc0810b3a405c2a5858f00fb349c0e04041822a167406b401d813a043c097801d0b3a457c07f841502cd0076020809d00de00042858081020a03fc947801c80df00f403e4041894e00f40868115013a062c1688147021e44c41058f41008206248e8806f07960c9c39384ed0b721684097405f89ee017a0eac55d00bd074e21b805e8397188c02f41c78b021492000c5950001070e2cb80008383166400041bb892600020cdc19b000106de24d8000835b169c00041a1834200020d4c52100010266044809882eb0d2c1b141119f0209ea03ac697022101a603d91131ec900f601e806900ea06aa034c00102ea041401e812f01fe167c034809d0b6a139c4048e2282eb00f40ba8114834f3554097403d807a04843bc8114807b045409084f3007a00b423c847d0002069c07f810f2492027487c859d025e2ebc03d41a7824200f4016847d000211e408a89411ec203d604e859d021e036610580d8807b03d40d3864b0f6e00f40a4c121022a003c15a40f5829204543db80dd01ea02845698018834f1edc06e8781034b00648b0811482eb10540d24043834e010c08a81a9000205d40d5c12f01fe36b408241a9822a06a40d2c1a500bd06a606e81a9082e003a0d4d085082e00620d3c04305a20a120d2c4f7072204ba0bac64901ba108402ed1610031010e0d28115005a194432782d102ea04342538147021e0c9416d82dd00863eec92790b50796084402e41a585a205d40168115021e2d3c00c83250c6616f45454157a12a037206bc0ff202d012e089924b0c9618ac32680dd0d5a012c27f8b3901ae013c8f1801908ca428206bc0d70592494a025c1132496193406e86510c9e18ac325832502ae0dbc06b9253216a3f7428482010422012c68141578226013c8f18e9b23c2006205ac35302a2082c6de83ef078a0c7c05a82ab057e00b494580dd256600645a7804d087103a6803812480eb103c28d828701d2007c018834d057627a40ab8075045e2692074c42301d21b144e241a38226082c07b419f8a2204ba0cbc33d00f5064e19c833701c106460559007019500be779802e831f13bc02f418d869e0a520c4c3eb021d061e0948b87024106062a59183015d05fe874800080574acc06e4019803200aa03ec01900f9016e00c805a81f7006407d417d80321e5a035c01900d500be00c802e80c30064030407b803201ea02bc01900ad009600c802482ef00640bb40eb803203aa0bdc019065505e600c835e81bb006406e4175803243d20b7c019128d05b600c831682d3006413a416380320b7a0b0c0190fed057e00c880482bb0064392415b80321cf20acc0190321054e00c820882a300643e0414f80321f920a6c0191119052600c8814828f006440741418032239a09fc01916e104e600c8ba2826b0064555413380322b72097c019149504b600c8ac48257006458c412980322d4a092c0191521048e00c89d682430064519411f80322d5a08ec01915f5046e00c8b66823300644cb4117803226da089c01912e1043e00c8a1a821b006450841078032282a082c019147d040e00c8a7a8203006454f40fd8032278207cc01913f503de00c89cc81e3006456840ed8032272a072c01915d9038600c8a6881a7006456b40d18032213a066c0191091032e00c89c88183006456140bd8032263a059c01913d502ae00c89bc813b00644bb40778032268a027c01912fd011600c899c806b)) (q (ReplayFast.packedGroup 6 0x19c250405f8032000c002803d05ae1edc02f807301ae049c060405f800600f400c83d7047a036a02ec21902ee339a02ccceb19da19d467040558102485a029c04522620312024c353200e493c0a84047825204f408c404383960062020c05f022900ee1228042804f046c1a980f9004e00641228e2501ca001408b815d012205640df4027804e00ec08b40278256046c07c80270836058c7cb4027804e00d201fcffd01f100ee00283f101c900de1ab81310a0614d40c0818e8067010c055402f81560e9c021401180220062015c041021d00a67a9823d249a00fc8ed4021809e01840cf91628037167c06c4015830e01ea008c32500e610f2007c55900f5002e0248082800b0004014800503420164005800f011a209c015400f8342037c0e086c52371002e0d481b703810016000800f009a00a4008847900361a6c34c834d0c82191c3cc808b07720014005882712890016000800f0052004423c801b0d32191c00a8005069e0ee4010808b009a1a6c3cc8949005e109420888d2805f351c0a781af09fe058c01781cd008e16ec2da858319a62f7c66a90df07ca14ac062402f83fe0f32010c64701160aac320866b0c96053c18f8333105a361425d81c9007604c44a481630a5a19fc01a401b800200a40088479001e053c002801500420ef436180dd00063dbc00c8055220e015c13f801a8043062c7198083000200a4001804880230044000800f029e00a42c5818b077e0f0434c8142802300540028d570002003c0a780290b0e16742c5818b005e00dc01985d70c82002c00880dd08223acc27f81631a9234f42f88d168023022c4a4400b8c960084019800100520b14425808b0556003c0a7800501ba000c00a801900760044005805111ba0cd47c686a900ae441c0604037801e00040a7858b031600540028d571096022c02988d306ee00da029c003001e00040a785870b3a162c0c5802f000a037400a8029077a0f143618f6f0c8216f402981031d26043a029c01901ba0154883805300ae3a4c0554055818204540b78e9a80a701cc95485b11ab50126035812e807703740018019029209fc06580570182353c081403786f21b7c6c283a5053d00be007804d000a000401482c51096022c0018f2b0c7e1b3c1ef83b30d3a412c017848d01c6027c38b81ce805f018c04d80e71b350016007804d000200a497b84a108f200140a785870b3a00bc43e83b3209500be000800f000a053c01484a108f23b84026802f0b16062c33185d1006e234c08888dd009100de2c5818b104d00be3328062800b0004014800525ee0b1442584a11dc2003c00a81a1037606dc1d18429005601e40498378805709bc01b86c50129001600080290cc612842e8800f009a428406a83ff0056018c9709095051a0012015c4171b2d003e00a80010052000c00792f70d5a1284331802b0836021a015c479000200a401581a700320aac0178245047600ec1928e9b018100ee8f18102805f000423c802900563554059400f800200a400a80dd001e00bc07c80cb016e0172017c00f000200a400a802f0032108401d80c102060034092403b801e00540178019000202ea017c0dd000200a401582450b7e441c0608bf3027100ae94081a10102070402c8827036e24ca007c003000200a4097800f0d8a1b0c0bf85110b3e006c11f8f6e8037037400181a4801f00040148003250204bc00d8059022a03741de8699104e2514015800f081632f402f81d301ea3502015d281000200a402c88270826251200dc18b1c66068200ac0010052000c92a83db0316068400d80151c6604ba00dc4a102d621f200ad255000200a492982c518b200540ce86af068e0a041ed81bd10fe0a342118f53005601d4325801b01f2054c0be867a805710740b84015800200548be86af07b60d1c9359255033a068475081c68037006477880dc802b000c00092550342494c155818b005216743608015017e00647e080fd018a00d492d8104802b000c1ed86af00ea3f0400d80fd006a04142e585d1003201cc434400180021abc1a39253057631641ed801501463a844a2401580021abc1a38ea1000231641ed92530576251492a819d0e82000492a801524a60aac04c864b22fa0684032818b0b3a033c0a5836705e10056000925305760adc1559255033a0d1c46e86af18b20f6c01580a9014a128c7508a35012e014a000c02f00021afc00a8089033a0edc1da8172802b000405481cf124200bc1ef83dd00fa00ec94080c7028a038c6c18014807701f400080a9039e04c4490802f0d8a0f7c1ee80650c56000c0b4803b01c60154085917f029a02b425d407d800241644904001805e1b14032862b000600f4015807d0342000406f8095035202340c2849f013741641bc407d8032170403e813924f2047a03ec51122b63984092402f951a00bc15582b700fa0b8c1728097018602e404d40cf9f824a6c09440b980ca000c01e802b003202e40d081ad0305030e01782ab056e01f417182e5012e00ac0328003007a1a541de818d0341026e04d86ce812f2a34015801900ca000c063804d012e4bb43674097812e248406181d0812f0424266407d805e01f421981c5056e2a34032862b012e066426681ef019e3c320ccc199180d025e21982bb151a248450683b9128a025c7504199886602a415d82b7151a) (q (ReplayFast.packedGroup 6 0x1dec6a2400597860022001c005000600640058083025e04cc09c800d050a02cc188802c801b04cc001812f001a38b402d807a801b00040018085025d002e356800900021054006800b001e1e74016400f8002000c0028009082a0064315800f02ce167c3f1903f0b6a04c40af8e2d0081003e0008009082a38dc002808108460c242078d990071002e00280090002105400c8285001600b481f815f039600fa006c003000a00240008415003201ec0ea879d001a00740bb82190afa33cc0af81cb02b238b2006c0090002105400181070059002e0008003006500160048001082a00143ce8005000600040048415003203740038a6d001604bc09c910710d208f405080b2801701ec0048001082a002a002c0010012105400c802d000a001c81f400b83a60754847400580f6000c002800b053a003409a812f00b6401a006c009001601ec0008005082a07542be805c801701b41d240098016000c004806e80170004002800300160024086400b800600240878105001602a403d80ff00d24a849068e6309ce0c7c2ce80951c4606d4219400b800600ba004c07b001204ec0b2911c801304fc03d80010012007c01a800b059a03f495280c48017007c2bc81650006002a004c07b003241bc2bc816500060024005c15b02aa05b410c8c7c80130004001800501a638b47128131047a00ec00980fc80030054008800b00120004007807b1c5a04c4029800d0ab21ce2006c4f301063d94107854b216a14d405980c90019003e00a80090022000c007812e802b004400580090002000c040801508f202c42ce90170a960274098807b0ab238b4097401580221de400440118022058c08e80030242000408f81672222046400a85bb03fe0f9413b4015802a047c008816702c613fc004801701ba29b40e9857d1a7d005e11e8681212a010a008c0110836002a00ac00100063894090401180320004004811d0022049408f916101ba4b9403d802d0ab24a8481f86791ec900460cb811e8017002c0018014801b4a4c016400b8002002c006800909e64a4c01683f100c20062006c00d018a2774041400d801200342ce8165202d003600484f30002002c0268e25047a00340c58e291e9a0f1415586cf0c96492c33f831f07ca0ba454a8cca801b019c0e1400b800606aa004c009006a04e43ef8dac80130024001811500020ce41ab8131025602742a5800b0b3a06040b185b48017002c0048003022a000404083a7014e02c40c591031c52137c1e2917902c1002e08d812b00060454000833906ae0024098800d06aa08f40a0802725e60eb406083c50d5e002a006c00302b1002e040803709b6167405386cf03360142004c003022a000419c83570262046c09c80f3258611f408b802d004e1f8c2a587df019214d2000c00900060004002802b001603e408b80eb02560564077400b8012002c0018001000a00ac0108025001a00b400d80230d5e0f6c8ef80dd00e6005c00c85cb02ea2522006c00b00120004315882500020024002802b004200440068053007a0112012c00900160014010843d056a0c7c325821902ee016200dc0530049002e004800502ee006c00080030016008403d85590056332c0134025808a06441ad90070052015a006c001001200140158021001a02cc0d180cb200e04c402a400d804200340048005005600940818063200d00960048005005600842798001249e012a010c009000a000408d812300be046200dc001001201c41d240118006000400480050056011c0088021020500460048005000600ac000900702f205ec0a884f30092012a006c025003600040188113023201dc80a802d009e02f40068010809f20242504031800a0022012c01b0012001408b401b800206bc012802b00ca013c00d8325023a020c01888471c6600640d890a2803703dc091801b0165013e027815280cb000408d802703ae03ca027c4f3064a0472012c001035e03ac01284f300be054a012c1af000203ac0278025108e06cc719404f835e0004015867f0c96013c091805fa49e0472027c003035e12b423c847d005a002c7b788470032087c0d1402b800600aa01ec207026e401c0cf81be806300a40eb924c803f41bc03d400981e200040768003021a03942798009032603841aa823d01f602dc01681570c9a4a2c169867e8013039427980cd06de04b47dd924b216a0c1c0ec83d904221d2c03f84cb0ef1000602f800101e200b407284f300120374945864d106a0aac33f8073063e006412d84fd05d5002601680e509e6034435692b30032170425885e5011e08f417882cf063e007c018827d032a19fa000c001000600f40168009009e019492a925303160aac245806d01ba193408b815d03710196001803d03120194001803d000201140359007024a405489880d903161674053406b800600f48038102809f0004029804e80c704c4040809d0a9602bc0b184ab08f22a94058405589e6332c423805480a7000c03d817702b235c402d404f8002000c0a3807a80130004001800902b649540c58001000600f488d8052808b401c02740098002000c01e806302f202d4000804500ee00246d64063800600f40318f8f00cb401c09a4063a00e0402023c04701d1003e007873880c345843bc875501b9017e5cb801900be018406e916101c9018602f80f101ca) (ReplayFast.packedGroup 1 0x800308420022001c0190012000420a800301ba00140e99161027100160018009000210540038a6d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33136 : (runProg 6 (evenMask 217) (s33136,get4 s33136 0) p33136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4278 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z768 48),Z5319,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1700 65),(R Z6867 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4503 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z5445 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1888,(R Z7080 u116 116),Z1888,Z1888⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z364 71),(R (R Z4782 u76 76) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5611 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u112 112),(R Z7578 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3413⟩,⟨⟨Z557,(R Z4977 u124 124),Z557,Z557⟩,⟨Z1369,Z5779,Z1369,Z1369⟩,Z2295,Z3866⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4334 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5354 u107 107),Z811,Z811⟩,⟨(R u98 Z1755 98),Z6896,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2677⟩,⟨⟨Z289,(R Z4602 u107 107),Z289,Z289⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5473 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1921,Z7223,Z1921,Z1921⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4826 u76 76) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,Z5664,Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R Z7728 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨Z635,(R (R Z5026 u107 107) u120 120),Z635,Z635⟩,⟨Z1393,(R (R Z5812 u107 107) u124 124),Z1393,Z1393⟩,(R u48 Z2406 48),(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4404,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,(R Z5382 u107 107),Z873,Z873⟩,⟨Z1794,Z6926,Z1794,Z1794⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4643 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1062,(R Z5504 u124 124),Z1062,Z1062⟩,⟨(R u7 Z1984 7),Z7287,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z462,(R Z4849 u76 76),Z462,Z462⟩,⟨(R u121 Z1268 121),(R Z5699 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R Z7825 u116 116),Z2207,Z2207⟩,Z3547⟩,⟨⟨Z679,Z5212,Z679,Z679⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5869 u120 120) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2512 57),Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z5413 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,(R Z7043 u28 28),Z1837,Z1837⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z332 71),(R Z4716 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5563 u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),(R Z7434 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351⟩,⟨⟨Z503,(R Z4889 u76 76),Z503,Z503⟩,⟨Z1322,(R Z5744 u120 120),Z1322,Z1322⟩,(R u48 Z2253 48),Z3665⟩,⟨⟨(R u7 Z720 7),(R Z5275 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1597 127),(R Z6783 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4300,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z773 48),(R Z5324 u120 120),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1739 98),(R Z6879 u116 116),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4508 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R Z5452 u124 124),Z969,Z969⟩,⟨Z1897,Z7189,Z1897,Z1897⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z368 71),(R Z4793 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5622 u96 96) u107 107) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7590 u28 28),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3425⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4986 u96 96),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1376,(R Z5784 u124 124),Z1376,Z1376⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4359 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z5359,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1759 98),Z6900,(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R Z2691 u20 20)⟩,⟨⟨Z293,(R (R Z4611 u107 107) u120 120),Z293,Z293⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5478 u107 107) u120 120),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,(R Z7238 u28 28),Z1928,Z1928⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4832 u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5670 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R Z7752 u28 28) u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3500⟩,⟨⟨Z649,(R Z5034 u124 124),Z649,Z649⟩,⟨Z1461,(R Z5825 u120 120),Z1461,Z1461⟩,(R u127 Z2443 127),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4413 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),(R (R Z5387 u107 107) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u107 107),Z6937,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4685 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1072,Z5526,Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z7297 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3255 127)⟩,⟨⟨Z483,(R Z4862 u76 76),Z483,Z483⟩,⟨(R u121 Z1276 121),(R (R Z5705 u120 120) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u171 171),(R Z7835 u116 116),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3609⟩,⟨⟨(R Z700 u110 110),(R Z5220 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1555,(R Z6738 u28 28),Z1555,Z1555⟩,(R u121 Z2535 121),Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4460 u96 96) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R Z5429 u124 124),Z910,Z910⟩,⟨(R u98 Z1848 98),Z7056,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z336 7),(R Z4736 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5579 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 Z2032 48),(R Z7450 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3357⟩,⟨⟨Z519,(R (R Z4896 u76 76) u124 124),Z519,Z519⟩,⟨(R Z1338 u122 122),(R Z5755 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2257,Z3694⟩,⟨⟨(R u71 Z733 71),(R (R Z5282 u107 107) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6791 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4306 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z778 48),(R Z5338 u124 124),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u98 Z1744 98),Z6887,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R Z2664 u116 116)⟩,⟨⟨Z267,Z4558,Z267,Z267⟩,⟨(R u84 Z1001 84),(R Z5462 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,Z7197,Z1903,Z1903⟩,(R u121 Z2955 121)⟩,⟨⟨Z387,(R (R Z4800 u76 76) u96 96),Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R Z5630 u96 96) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z7594 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨Z620,Z4996,Z620,Z620⟩,⟨Z1385,(R (R Z5793 u107 107) u120 120),Z1385,Z1385⟩,Z2336,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4364 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5370 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1763 98),Z6905,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z297,(R (R Z4615 u107 107) u124 124),Z297,Z297⟩,⟨Z1044,(R Z5485 u120 120),Z1044,Z1044⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z7253 u28 28),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,(R u121 Z3059 121)⟩,⟨⟨Z440,(R Z4839 u76 76),Z440,Z440⟩,⟨(R u84 Z1220 84),(R (R Z5678 u107 107) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z2171 98),(R (R Z7761 u28 28) u116 116),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3506⟩,⟨⟨Z653,(R Z5048 u120 120),Z653,Z653⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5833 u124 124),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u48 Z2463 48),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4422 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),(R Z5394 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1823,Z6955,Z1823,Z1823⟩,Z2829⟩,⟨⟨(R u71 Z324 71),Z4696,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,(R Z5540 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z7322 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R Z487 u76 76),(R (R Z4868 u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1282,(R Z5714 u120 120),Z1282,Z1282⟩,Z2245,Z3642⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5255 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1564,Z6749,Z1564,Z1564⟩,(R u121 Z2544 121),Z4104⟩⟩,⟨⟨⟨Z163,Z4470,Z163,Z163⟩,⟨(R Z938 u20 20),(R (R Z5434 u96 96) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u98 Z1855 98),Z7064,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z340 7),(R Z4746 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5590 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2042,Z7483,Z2042,Z2042⟩,Z3375⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4935 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1352,(R (R Z5759 u107 107) u124 124),Z1352,Z1352⟩,(R u48 Z2261 48),Z3799⟩,⟨⟨(R u71 Z742 71),(R Z5290 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6835,Z1659,Z1659⟩,Z2623,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4318 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5349 u96 96) u120 120),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1751 98),(R Z6891 u28 28),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2669⟩,⟨⟨Z272,(R Z4582 u124 124),Z272,Z272⟩,⟨(R u84 Z1008 84),Z5468,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,Z7203,Z1911,Z1911⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4810 u76 76) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R Z7628 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3447⟩,⟨⟨Z628,(R Z5012 u107 107),Z628,Z628⟩,⟨Z1389,(R (R Z5804 u107 107) u120 120),Z1389,Z1389⟩,(R (R Z2346 u110 110) u125 125),(R Z3996 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4386 u107 107),Z35,Z35⟩,⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R Z6915 u116 116),Z1787,Z1787⟩,Z2757⟩,⟨⟨(R u7 Z306 7),Z4632,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,(R Z5497 u124 124),Z1053,Z1053⟩,⟨(R u98 Z1963 98),Z7261,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z453,(R Z4844 u76 76),Z453,Z453⟩,⟨(R u57 Z1242 57),Z5693,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z7787,Z2196,Z2196⟩,Z3522⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5196,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5858 u124 124),Z1490,Z1490⟩,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z4040 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4435 u96 96) u107 107),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z902 84),(R Z5406 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,Z6988,Z1827,Z1827⟩,(R Z2847 u63 63)⟩,⟨⟨(R u71 Z328 71),(R Z4704 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z5553 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z7413 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322⟩,⟨⟨Z491,(R (R (R Z4874 u76 76) u107 107) u124 124),Z491,Z491⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5730 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u48 Z2249 48),Z3649⟩,⟨⟨(R u7 Z713 7),(R Z5268 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u63 63),Z6760,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2551 121),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4494,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z943,(R (R Z5440 u96 96) u120 120),Z943,Z943⟩,⟨Z1871,Z7075,Z1871,Z1871⟩,Z2897⟩,⟨⟨(R u7 Z344 7),(R Z4769 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5598 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,Z7518,Z2053,Z2053⟩,Z3385⟩,⟨⟨Z550,(R Z4953 u96 96),Z550,Z550⟩,⟨Z1360,(R Z5766 u124 124),Z1360,Z1360⟩,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5308 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z6846 u28 28) u116 116),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R Z2635 u179 179),(R Z4262 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4284,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z769,Z5321,Z769,Z769⟩,⟨(R u65 Z1701 65),Z6874,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4505 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),Z5446,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R Z7097 u28 28),Z1893,Z1893⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),(R Z4787 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5613 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),Z7583,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3417⟩,⟨⟨Z559,(R Z4979 u96 96),Z559,Z559⟩,⟨Z1372,(R Z5780 u120 120),Z1372,Z1372⟩,Z2310,Z3868⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4335 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z5355,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1756 98),Z6897,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2678⟩,⟨⟨Z290,(R Z4603 u107 107),Z290,Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5475 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1922,(R Z7225 u116 116),Z1922,Z1922⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4828 u76 76) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,Z5666,Z1196,Z1196⟩,⟨(R u121 Z2128 121),(R Z7737 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3491⟩,⟨⟨Z644,(R (R Z5027 u107 107) u124 124),Z644,Z644⟩,⟨(R u84 Z1422 84),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u48 Z2408 48),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,(R Z5384 u107 107),Z881,Z881⟩,⟨Z1797,Z6928,Z1797,Z1797⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z4644 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1064,(R (R Z5506 u120 120) u124 124),Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z7288 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z472,(R (R Z4857 u76 76) u124 124),Z472,Z472⟩,⟨(R u121 Z1270 121),(R Z5700 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2208,Z7827,Z2208,Z2208⟩,Z3550⟩,⟨⟨Z680,(R Z5213 u107 107),Z680,Z680⟩,⟨(R Z1499 u125 125),Z6713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2518 57),Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4450 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R (R Z5415 u120 120) u124 124),Z907,Z907⟩,⟨Z1838,Z7049,Z1838,Z1838⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z333 71),(R (R Z4722 u120 120) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R Z5564 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z7440,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3352⟩,⟨⟨Z514,(R (R Z4891 u76 76) u120 120),Z514,Z514⟩,⟨Z1328,(R Z5745 u124 124),Z1328,Z1328⟩,(R u48 Z2254 48),Z3666⟩,⟨⟨(R u7 Z722 7),(R Z5277 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u96 96),Z6786,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4213⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4303 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z774 48),(R Z5325 u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1740 98),Z6884,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4547 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),Z5454,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z7191,Z1899,Z1899⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z369 71),(R Z4795 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z7591 u28 28),Z2083,Z2083⟩,Z3427⟩,⟨⟨Z599,(R Z4987 u96 96),Z599,Z599⟩,⟨Z1377,(R (R Z5786 u120 120) u124 124),Z1377,Z1377⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4360 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5360 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1760 98),Z6902,(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2719⟩,⟨⟨Z294,(R (R Z4612 u107 107) u120 120),Z294,Z294⟩,⟨Z1023,(R (R Z5479 u107 107) u124 124),Z1023,Z1023⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z7244,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4834 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5674 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7753 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3501⟩,⟨⟨Z650,Z5042,Z650,Z650⟩,⟨Z1464,(R Z5826 u124 124),Z1464,Z1464⟩,(R (R Z2449 u107 107) u112 112),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4414 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R (R Z5388 u107 107) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u107 107),Z6940,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2825⟩,⟨⟨(R u71 Z320 71),(R Z4686 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1073,(R Z5529 u120 120),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z7298,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3256 127)⟩,⟨⟨Z484,(R Z4863 u76 76),Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5708 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R Z7838 u116 116),Z2242,Z2242⟩,Z3610⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5233 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1556,Z6744,Z1556,Z1556⟩,(R u121 Z2538 121),(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4462 u96 96) u124 124),Z141,Z141⟩,⟨Z915,(R Z5431 u96 96),Z915,Z915⟩,⟨Z1849,(R Z7058 u28 28),Z1849,Z1849⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z337 7),(R Z4739 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R Z5582 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2036,(R (R Z7451 u28 28) u116 116),Z2036,Z2036⟩,Z3359⟩,⟨⟨(R Z540 u76 76),(R (R Z4899 u76 76) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5756 u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2258,Z3696⟩,⟨⟨(R u71 Z736 71),(R (R Z5283 u107 107) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6802,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2613,(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4307 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z779,(R Z5340 u96 96),Z779,Z779⟩,⟨(R u98 Z1746 98),Z6888,(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2665⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R u84 Z1002 84),(R Z5464 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,Z7198,Z1905,Z1905⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z389 1),(R Z4801 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5641 u96 96) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3443⟩,⟨⟨Z621,(R Z4999 u120 120),Z621,Z621⟩,⟨Z1386,(R (R Z5794 u107 107) u124 124),Z1386,Z1386⟩,(R (R Z2342 u110 110) u125 125),(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4370 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5371 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1764 98),Z6906,(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z298,(R (R Z4616 u107 107) u124 124),Z298,Z298⟩,⟨Z1046,(R Z5486 u124 124),Z1046,Z1046⟩,⟨(R u98 Z1951 98),(R Z7254 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z446,(R (R Z4840 u76 76) u107 107),Z446,Z446⟩,⟨(R (R Z1232 u96 96) u120 120),Z5682,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u98 Z2177 98),(R Z7763 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3517⟩,⟨⟨Z654,(R Z5049 u124 124),Z654,Z654⟩,⟨Z1484,(R (R Z5835 u120 120) u124 124),Z1484,Z1484⟩,(R u48 Z2472 48),(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4423 u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z897,(R Z5395 u124 124),Z897,Z897⟩,⟨Z1824,(R Z6961 u28 28),Z1824,Z1824⟩,Z2832⟩,⟨⟨(R u71 Z325 71),(R Z4698 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z5542 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z7348,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R Z488 u76 76),(R (R Z4870 u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1288,(R Z5715 u124 124),Z1288,Z1288⟩,Z2246,Z3644⟩,⟨⟨Z705,(R Z5256 u124 124),Z705,Z705⟩,⟨Z1574,Z6753,Z1574,Z1574⟩,(R u121 Z2547 121),Z4108⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4478 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z940 u20 20),(R Z5435 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1857 98),Z7070,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2884⟩,⟨⟨(R u7 Z341 7),(R Z4747 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5592 u96 96),Z1129,Z1129⟩,⟨(R u48 Z2044 48),(R Z7484 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3378⟩,⟨⟨(R Z545 u107 107),Z4947,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1353,Z5762,Z1353,Z1353⟩,Z2262,Z3818⟩,⟨⟨(R u71 Z745 71),Z5298,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z6841 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4319 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5350 u96 96) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1752 98),Z6892,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2671⟩,⟨⟨Z285,(R Z4584 u124 124),Z285,Z285⟩,⟨(R u84 Z1010 84),Z5469,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,Z7204,Z1914,Z1914⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z402 1),(R (R Z4811 u76 76) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z5660 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z7639,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469⟩,⟨⟨Z629,(R Z5018 u120 120),Z629,Z629⟩,⟨Z1390,(R (R Z5805 u107 107) u124 124),Z1390,Z1390⟩,(R Z2347 u125 125),(R (R Z3998 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z5377,Z859,Z859⟩,⟨Z1788,Z6920,Z1788,Z1788⟩,Z2758⟩,⟨⟨(R u7 Z308 7),(R Z4640 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,(R Z5500 u120 120),Z1054,Z1054⟩,⟨(R (R Z1974 u110 110) u118 118),Z7274,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z456,(R Z4845 u76 76),Z456,Z456⟩,⟨(R u57 Z1245 57),(R Z5695 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,(R Z7792 u116 116),Z2198,Z2198⟩,Z3524⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5199 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5860 u120 120) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4438 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z5409 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1828,(R (R Z6999 u28 28) u116 116),Z1828,Z1828⟩,Z2848⟩,⟨⟨(R u71 Z329 71),(R Z4712 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5556 u107 107) u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z7416,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3323⟩,⟨⟨(R Z492 u76 76),(R Z4877 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5738,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2250,Z3651⟩,⟨⟨(R u7 Z714 7),Z5269,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1592 127),Z6761,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2556,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4498,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),(R (R Z5441 u96 96) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1877,Z7076,Z1877,Z1877⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z361 71),(R Z4774 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z5606 u96 96) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R (R Z7529 u28 28) u116 116),Z2057,Z2057⟩,Z3386⟩,⟨⟨Z551,Z4961,Z551,Z551⟩,⟨(R (R Z1363 u28 28) u155 155),Z5774,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3824⟩,⟨⟨(R u71 Z751 71),(R (R Z5310 u120 120) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6847 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2651,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,Z5322,Z770,Z770⟩,⟨(R u65 Z1703 65),(R Z6876 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4506 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z5449,Z958,Z958⟩,⟨Z1894,(R Z7133 u28 28),Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R Z4789 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R (R Z5615 u96 96) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7587,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3422⟩,⟨⟨Z561,(R Z4983 u96 96),Z561,Z561⟩,⟨Z1373,(R Z5781 u124 124),Z1373,Z1373⟩,Z2313,Z3911⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5357,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1757 98),Z6898,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2680⟩,⟨⟨Z291,(R (R Z4609 u107 107) u120 120),Z291,Z291⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5476 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1923,Z7227,Z1923,Z1923⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,Z5667,Z1197,Z1197⟩,⟨(R Z2131 u107 107),(R Z7750 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3495⟩,⟨⟨Z646,Z5031,Z646,Z646⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5823,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2412,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4411 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R Z5385 u107 107),Z882,Z882⟩,⟨(R Z1813 u107 107),Z6934,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),Z4674,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1067,(R (R Z5519 u96 96) u124 124),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z7292 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z473,(R (R Z4859 u76 76) u107 107),Z473,Z473⟩,⟨(R u121 Z1271 121),(R Z5702 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u171 171),(R Z7828 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3551⟩,⟨⟨Z683,Z5218,Z683,Z683⟩,⟨Z1553,Z6716,Z1553,Z1553⟩,(R u57 Z2524 57),Z4076⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4456 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z5422 u107 107),Z908,Z908⟩,⟨(R u98 Z1845 98),(R Z7051 u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2863⟩,⟨⟨Z334,(R (R Z4723 u120 120) u124 124),Z334,Z334⟩,⟨Z1105,(R Z5575 u124 124),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z7446 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨Z515,(R (R Z4892 u76 76) u124 124),Z515,Z515⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5748 u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u48 Z2255 48),Z3670⟩,⟨⟨(R u7 Z723 7),(R Z5279 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z6789,Z1614,Z1614⟩,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4304 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,(R Z5331 u107 107),Z775,Z775⟩,⟨(R u98 Z1741 98),Z6885,(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R Z5455 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1900,(R Z7192 u28 28),Z1900,Z1900⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4796 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5626 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z7592 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428⟩,⟨⟨Z609,(R (R Z4988 u96 96) u120 120),Z609,Z609⟩,⟨Z1379,(R Z5790 u107 107),Z1379,Z1379⟩,Z2332,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4362 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z5361 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1761 98),Z6903,(R u98 Z1761 98),(R u98 Z1761 98)⟩,Z2735⟩,⟨⟨Z295,(R (R Z4613 u107 107) u124 124),Z295,Z295⟩,⟨Z1030,Z5482,Z1030,Z1030⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7250 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),(R Z5675 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7755 u28 28),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3503⟩,⟨⟨Z651,(R Z5044 u120 120),Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5830 u124 124),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u48 Z2459 48),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4415 u124 124),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z891 84),Z5391,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u107 107),Z6942,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2826⟩,⟨⟨(R u71 Z321 71),(R Z4687 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1074,(R Z5530 u124 124),Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z7301,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3257 127)⟩,⟨⟨Z485,(R (R Z4865 u76 76) u120 120),Z485,Z485⟩,⟨(R u121 Z1279 121),Z5709,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2243 48),(R Z7844 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3611⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5245 u96 96) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1558,Z6745,Z1558,Z1558⟩,(R u121 Z2541 121),Z4092⟩⟩,⟨⟨⟨Z156,(R (R Z4463 u96 96) u124 124),Z156,Z156⟩,⟨Z917,(R Z5432 u96 96),Z917,Z917⟩,⟨Z1851,Z7059,Z1851,Z1851⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z338 7),(R Z4743 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5584 u120 120) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 Z2038 48),(R Z7452 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3372⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4901 u76 76) u120 120) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5757 u107 107),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u48 Z2259 48),Z3756⟩,⟨⟨(R u71 Z739 71),Z5286,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6808 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2619,(R Z4244 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z5344 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u98 Z1749 98),Z6889,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2667⟩,⟨⟨Z269,Z4574,Z269,Z269⟩,⟨(R u84 Z1004 84),Z5465,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1908,Z7199,Z1908,Z1908⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4804 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5645 u96 96) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z7596 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3445⟩,⟨⟨Z623,(R Z5000 u124 124),Z623,Z623⟩,⟨Z1387,(R Z5802 u107 107),Z1387,Z1387⟩,(R (R Z2344 u110 110) u125 125),(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4372 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5373 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z304 7),Z4625,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,Z5494,Z1049,Z1049⟩,⟨Z1954,(R (R Z7255 u28 28) u116 116),Z1954,Z1954⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,(R Z4841 u76 76),Z450,Z450⟩,⟨Z1235,(R Z5684 u120 120),Z1235,Z1235⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7764 u28 28) u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3519⟩,⟨⟨Z657,(R Z5052 u124 124),Z657,Z657⟩,⟨Z1485,(R Z5854 u120 120),Z1485,Z1485⟩,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4428 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z899,Z5403,Z899,Z899⟩,⟨Z1825,Z6976,Z1825,Z1825⟩,Z2838⟩,⟨⟨(R u71 Z326 71),(R Z4702 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,(R Z5548 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z7365,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨(R Z489 u76 76),(R (R Z4871 u76 76) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5719 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u48 Z2247 48),Z3645⟩,⟨⟨(R u7 Z707 7),Z5258,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u63 63),(R Z6754 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u121 Z2548 121),(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4482,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z941 u20 20),(R Z5437 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u98 Z1859 98),(R Z7072 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2885⟩,⟨⟨(R u7 Z342 7),(R (R Z4748 u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z5595 u96 96) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2045 48),(R Z7491 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3382⟩,⟨⟨Z547,(R Z4949 u120 120),Z547,Z547⟩,⟨Z1358,Z5763,Z1358,Z1358⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3821⟩,⟨⟨(R u71 Z746 71),(R Z5301 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),(R Z6844 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2632,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5352,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1753 98),Z6894,(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2672⟩,⟨⟨Z287,(R Z4598 u107 107),Z287,Z287⟩,⟨(R u84 Z1013 84),(R Z5470 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z7211,Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R Z4817 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5661 u124 124),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3471⟩,⟨⟨Z631,(R Z5019 u124 124),Z631,Z631⟩,⟨Z1391,(R (R Z5808 u107 107) u120 120),Z1391,Z1391⟩,Z2401,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5378,Z864,Z864⟩,⟨Z1790,(R Z6922 u28 28),Z1790,Z1790⟩,Z2761⟩,⟨⟨(R u7 Z309 7),(R Z4641 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1056,(R Z5501 u124 124),Z1056,Z1056⟩,⟨Z1977,Z7279,Z1977,Z1977⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z459,(R (R Z4846 u76 76) u120 120),Z459,Z459⟩,⟨(R u57 Z1248 57),(R Z5696 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z7818,Z2200,Z2200⟩,Z3545⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5206 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5864 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2507,(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5410 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1835,(R Z7032 u116 116),Z1835,Z1835⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z330 71),(R Z4714 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5557 u107 107) u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),Z7419,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3325⟩,⟨⟨Z499,(R Z4878 u76 76),Z499,Z499⟩,⟨Z1316,(R Z5740 u120 120),Z1316,Z1316⟩,Z2251,Z3661⟩,⟨⟨(R u7 Z716 7),Z5273,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),(R Z6762 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2560,Z4192⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4501 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z947 84),Z5443,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z7078,Z1879,Z1879⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),(R (R Z4775 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5608 u96 96) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2069,(R Z7562 u116 116),Z2069,Z2069⟩,Z3388⟩,⟨⟨Z553,(R Z4963 u120 120),Z553,Z553⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5776 u120 120),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z3825⟩,⟨⟨Z754,Z5317,Z754,Z754⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6864,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2652,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z771 48),Z5323,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u65 Z1704 65),Z6878,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2659⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4507 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R Z5451 u120 120),Z961,Z961⟩,⟨Z1895,(R Z7168 u116 116),Z1895,Z1895⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4790 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7588 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3424⟩,⟨⟨Z564,(R Z4985 u96 96),Z564,Z564⟩,⟨Z1375,(R Z5783 u120 120),Z1375,Z1375⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4350,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5358,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1758 98),(R Z6899 u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2683⟩,⟨⟨Z292,(R (R Z4610 u107 107) u120 120),Z292,Z292⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5477 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1924,Z7234,Z1924,Z1924⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4830 u76 76) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,(R Z5669 u120 120),Z1202,Z1202⟩,⟨Z2136,(R Z7751 u28 28),Z2136,Z2136⟩,Z3498⟩,⟨⟨Z647,(R Z5033 u120 120),Z647,Z647⟩,⟨Z1447,Z5824,Z1447,Z1447⟩,(R u127 Z2441 127),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4412 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R Z5386 u107 107),Z884,Z884⟩,⟨Z1814,(R Z6936 u28 28),Z1814,Z1814⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4683 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1070,Z5524,Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z7295,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3254 127)⟩,⟨⟨Z476,(R Z4860 u76 76),Z476,Z476⟩,⟨(R u121 Z1274 121),(R Z5703 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u171 171),Z7833,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3606⟩,⟨⟨Z689,(R Z5219 u120 120),Z689,Z689⟩,⟨Z1554,Z6727,Z1554,Z1554⟩,(R u57 Z2525 57),Z4080⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4458 u96 96) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z5428 u120 120),Z909,Z909⟩,⟨(R u98 Z1846 98),Z7053,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2864⟩,⟨⟨(R u7 Z335 7),(R (R Z4724 u120 120) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z5578 u120 120),Z1114,Z1114⟩,⟨Z2030,(R Z7449 u28 28),Z2030,Z2030⟩,Z3355⟩,⟨⟨Z517,(R (R Z4895 u76 76) u120 120),Z517,Z517⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5750 u120 120) u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2256,Z3691⟩,⟨⟨(R u7 Z725 7),(R Z5281 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6790,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4305 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z777 48),(R Z5337 u120 120),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1743 98),Z6886,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R Z2663 u116 116)⟩,⟨⟨Z247,(R Z4556 u107 107),Z247,Z247⟩,⟨(R u84 Z999 84),(R Z5461 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,Z7195,Z1902,Z1902⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z386,(R (R Z4797 u76 76) u124 124),Z386,Z386⟩,⟨(R u71 Z1165 71),(R (R Z5629 u96 96) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z7593 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3430⟩,⟨⟨Z615,(R (R Z4989 u96 96) u124 124),Z615,Z615⟩,⟨Z1384,(R Z5791 u107 107),Z1384,Z1384⟩,Z2334,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4363 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z5363,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1762 98),Z6904,(R u98 Z1762 98),(R u98 Z1762 98)⟩,Z2738⟩,⟨⟨Z296,(R (R Z4614 u107 107) u124 124),Z296,Z296⟩,⟨Z1032,Z5483,Z1032,Z1032⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z7252 u28 28),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z436,(R (R (R Z4836 u76 76) u96 96) u124 124),Z436,Z436⟩,⟨(R u84 Z1209 84),(R (R Z5677 u107 107) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7759 u28 28),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨Z652,(R Z5045 u124 124),Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5832 u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u48 Z2461 48),(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4416 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z5392,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R Z6944 u116 116),Z1818,Z1818⟩,Z2828⟩,⟨⟨(R u71 Z322 71),(R Z4688 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1075,(R Z5539 u120 120),Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z7303,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z486,(R (R Z4866 u76 76) u124 124),Z486,Z486⟩,⟨(R u121 Z1280 121),Z5713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2244,Z3613⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5250,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1559,(R Z6746 u116 116),Z1559,Z1559⟩,(R u121 Z2542 121),Z4100⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4464 u96 96) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R Z5433 u96 96),Z935,Z935⟩,⟨Z1853,Z7062,Z1853,Z1853⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z339 7),(R Z4745 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5589 u96 96) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2041 48),Z7470,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3373⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4931,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1341,(R (R Z5758 u107 107) u120 120),Z1341,Z1341⟩,(R u48 Z2260 48),Z3795⟩,⟨⟨(R u71 Z740 71),Z5287,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6814,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2620,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4315,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5346 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u98 Z1750 98),Z6890,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2668⟩,⟨⟨Z270,(R Z4580 u120 120),Z270,Z270⟩,⟨(R u84 Z1007 84),Z5467,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1909,(R Z7200 u116 116),Z1909,Z1909⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z396 1),(R Z4807 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R (R Z5648 u96 96) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z7618,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446⟩,⟨⟨Z625,(R Z5010 u124 124),Z625,Z625⟩,⟨Z1388,(R Z5803 u107 107),Z1388,Z1388⟩,(R (R Z2345 u110 110) u125 125),(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z5374,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6913,Z1773,Z1773⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z305 7),Z4628,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R Z5496 u120 120),Z1051,Z1051⟩,⟨(R u98 Z1957 98),(R Z7256 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z452,(R Z4843 u76 76),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5685 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R (R Z7768 u28 28) u116 116),Z2194,Z2194⟩,Z3521⟩,⟨⟨Z663,(R (R Z5054 u120 120) u124 124),Z663,Z663⟩,⟨Z1487,(R Z5855 u124 124),Z1487,Z1487⟩,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4434 u96 96) u107 107),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z901 84),(R Z5405 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1826,Z6978,Z1826,Z1826⟩,(R Z2846 u63 63)⟩,⟨⟨(R u71 Z327 71),(R Z4703 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5549 u124 124),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z7407,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4873 u76 76) u107 107) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5723 u107 107) u124 124),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u48 Z2248 48),Z3647⟩,⟨⟨(R u7 Z710 7),(R Z5266 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u63 63),Z6759,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2550 121),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4490,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R Z5439 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1869 u116 116),Z7073,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2888⟩,⟨⟨(R u7 Z343 7),(R (R Z4749 u76 76) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R (R Z5596 u96 96) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2047 48),Z7508,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3384⟩,⟨⟨Z548,(R Z4950 u124 124),Z548,Z548⟩,⟨Z1359,(R Z5765 u120 120),Z1359,Z1359⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3822⟩,⟨⟨(R u71 Z748 71),(R Z5305 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6845 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2633,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5353,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1754 98),Z6895,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2674⟩,⟨⟨Z288,(R Z4600 u107 107),Z288,Z288⟩,⟨(R u84 Z1017 84),(R Z5471 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1920,(R Z7217 u28 28),Z1920,Z1920⟩,Z3018⟩,⟨⟨(R u65 Z418 65),(R (R Z4824 u76 76) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5663 u107 107),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7701,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3472⟩,⟨⟨Z632,(R Z5023 u107 107),Z632,Z632⟩,⟨Z1392,(R (R Z5809 u107 107) u124 124),Z1392,Z1392⟩,(R u48 Z2402 48),(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R Z5380 u124 124),Z869,Z869⟩,⟨Z1791,Z6923,Z1791,Z1791⟩,Z2764⟩,⟨⟨(R u7 Z312 7),(R Z4642 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1058,(R Z5503 u120 120),Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R Z7281 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z460,(R (R Z4847 u76 76) u124 124),Z460,Z460⟩,⟨(R u121 Z1265 121),Z5698,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,Z7823,Z2206,Z2206⟩,Z3546⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5210,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5866 u120 120) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2509 57),(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z5412 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,Z7038,Z1836,Z1836⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z331 71),(R Z4715 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5560,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z7430,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨Z500,(R (R Z4881 u76 76) u124 124),Z500,Z500⟩,⟨Z1317,(R Z5741 u124 124),Z1317,Z1317⟩,Z2252,Z3663⟩,⟨⟨(R u7 Z719 7),(R Z5274 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),Z6774,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2564,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4502 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z5444,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1885,Z7079,Z1885,Z1885⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z363 71),(R Z4778 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5609 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7568 u28 28),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3390⟩,⟨⟨Z555,(R Z4964 u124 124),Z555,Z555⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5777 u124 124),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),Z3854⟩,⟨⟨Z758,(R Z5318 u107 107),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,Z4276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33136 ok33136)
