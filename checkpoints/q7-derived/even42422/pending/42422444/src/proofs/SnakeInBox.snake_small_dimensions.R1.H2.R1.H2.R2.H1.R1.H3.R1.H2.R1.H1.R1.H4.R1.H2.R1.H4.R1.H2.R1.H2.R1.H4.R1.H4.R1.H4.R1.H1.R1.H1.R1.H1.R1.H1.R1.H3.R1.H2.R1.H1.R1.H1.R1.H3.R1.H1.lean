import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150593983432754987092) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 8191327221019652587528) (lf 97318390243469) (lf 97318390243469)) (lf 9003002018649834406036) (lf 3227927)) (node (node (lf 1695889) (lf 1103464382010146836) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 8191246171619522560036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338139) (lf 3440987)) (node (node (lf 14563860617) (lf 1103490771363348516) (lf 14563860617) (lf 14563860617)) (node (lf 125907571876035) (lf 7674737351848366751806) (lf 125907571876035) (lf 125907571876035)) (lf 1071983720075411622) (lf 136349911810076)) (node (node (lf 15100780689) (lf 1130525565012131902) (lf 15100780689) (lf 15100780689)) (lf 14631420107) (lf 206716307046488) (lf 8265006136212335362102))) (node (node (node (lf 1409359877) (lf 1103475376321282056) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 7674512144379207122956) (lf 4228243499) (lf 4228243499)) (lf 6510288969) (lf 3178801)) (node (node (lf 1187977) (lf 1103512760522489876) (lf 1187977) (lf 1187977)) (node (lf 532543) (lf 1071957877524906022) (lf 532543) (lf 532543)) (lf 123710025179345) (lf 3285391)) (node (node (lf 6107127827) (lf 1130514568285077542) (lf 6107127827) (lf 6107127827)) (node (lf 127007486189767) (lf 8191327254005001420868) (lf 127007486189767) (lf 127007486189767)) (lf 1941613) (lf 109963377180726)) (node (node (lf 15235080355) (lf 138001997692998) (lf 15235080355) (lf 15235080355)) (lf 14966989007) (lf 1941725) (lf 8265042170506912530496))) (node (node (node (lf 11074183301) (lf 1103503963624030216) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 8191120062033862934548) (lf 1450033) (lf 1450033)) (lf 16711950553) (lf 3375425)) (node (node (lf 14161207443) (lf 1130525562327777302) (lf 14161207443) (lf 14161207443)) (node (lf 21475369022) (lf 7969849220534656024624) (lf 21475369022) (lf 21475369022)) (lf 15504007363) (lf 3375485)) (node (node (lf 86322065875085) (lf 1103500667370799146) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 8781650092559614853200) (lf 48933166964745) (lf 48933166964745)) (lf 16040730801) (lf 123158724870216)) (node (node (lf 1324114368627269666) (lf 1130534362850115672) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 15101206729) (lf 3285391) (lf 8486484164185122619456))) (node (node (node (lf 1206988890464952324) (lf 1130496974353940492) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 34638307581975) (lf 7969849206241004863510) (lf 34638307581975) (lf 34638307581975)) (lf 1810525) (lf 3195211)) (node (node (lf 954848892909928580) (lf 1103496268250480666) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5570617411) (lf 972886383511928902) (lf 5570617411) (lf 5570617411)) (lf 61029942616103) (lf 125354795368476)) (node (node (lf 10671579287) (lf 134703731900490) (lf 10671579287) (lf 10671579287)) (lf 114912455614601) (lf 2023603) (lf 126458870415456)) (node (node (lf 95669055742114) (lf 7674701293364533772296) (lf 95669055742114) (lf 95669055742114)) (lf 1744981) (lf 3195149) (lf 123159530176596)))) (node (node (node (node (lf 548883) (lf 8486511200076538052698) (lf 548883) (lf 548883)) (node (lf 6936768500368374268044) (lf 8781650052977196253192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6376071239) (lf 3162395)) (node (node (lf 113261375897744) (lf 1103473178103300116) (lf 113261375897744) (lf 113261375897744)) (node (lf 16711688377) (lf 972867686445547556) (lf 16711688377) (lf 16711688377)) (lf 123710025195727) (lf 3490145)) (node (node (lf 1777813) (lf 1103500666968145956) (lf 1777813) (lf 1777813)) (node (lf 125907571875973) (lf 8781541996272953114686) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755045) (lf 8486529180390187106332)) (node (node (lf 1843393) (lf 1103496271069052996) (lf 1843393) (lf 1843393)) (lf 5436465227) (lf 136905708437720) (lf 116560447045686))) (node (node (node (lf 2483134469) (lf 138001058430984) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 8781316788803793485836) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3326257)) (node (node (lf 1712273) (lf 1130494776001740822) (lf 1712273) (lf 1712273)) (node (lf 516151) (lf 8191246172719034187814) (lf 516151) (lf 516151)) (lf 15101305049) (lf 3424627)) (node (node (lf 120407060603027) (lf 1130525563401519142) (lf 120407060603027) (lf 120407060603027)) (node (lf 126457260597442) (lf 8781650085962545086532) (lf 126457260597442) (lf 126457260597442)) (lf 1941733) (lf 125356540198966)) (node (node (lf 6778298403) (lf 1103500669518282826) (lf 6778298403) (lf 6778298403)) (lf 16040714443) (lf 7449862207) (lf 119859653066816))) (node (node (node (lf 1122313) (lf 1103512759717183496) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 8191264177221939052564) (lf 11879702701) (lf 11879702701)) (lf 51133398212635) (lf 3547567)) (node (node (lf 1220629) (lf 1103472078994309146) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 891817192172601406) (lf 106115691389105) (lf 106115691389105)) (lf 57731139018789) (lf 3506557)) (node (node (lf 8117414155484147122316) (lf 138001058758704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535120437257) (lf 130857723101360) (lf 1736788)) (node (node (lf 127005875298467) (lf 5460866824533992112136) (lf 127005875298467) (lf 127005875298467)) (lf 1728595) (lf 3350935) (lf 119860189937736))) (node (node (node (lf 85771571798148) (lf 1130507969470382092) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015777091751) (lf 8781623039076013375510) (lf 105015777091751) (lf 105015777091751)) (lf 6510321749) (lf 3244369)) (node (node (lf 12282159251) (lf 1130525562596212762) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 111063023288394) (lf 13624713411) (lf 13624713411)) (lf 13208364209916567371846) (lf 7822239228152575868956)) (node (node (lf 14966579351) (lf 138003206307928) (lf 14966579351) (lf 14966579351)) (lf 119310502109321) (lf 1859795) (lf 136354877866086)) (node (node (lf 1417261) (lf 7305793433487435923464) (lf 1417261) (lf 1417261)) (lf 51133264076821) (lf 3162383) (lf 123159932829786)))) (node (node (node (node (lf 1335429) (lf 1130480481410842632) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 6124985642184786214924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1540282755513466950) (lf 3178789)) (node (node (lf 5435957261) (lf 1103486372243030036) (lf 5435957261) (lf 5435957261)) (node (lf 21072691226) (lf 855785095410728998) (lf 21072691226) (lf 21072691226)) (lf 1008928926708908190) (lf 3457381)) (node (node (lf 1515657) (lf 1130534359360454692) (lf 1515657) (lf 1515657)) (node (lf 1026930679425286276) (lf 972881980096708670) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1621353597059760200) (lf 1409068)) (node (node (lf 2885984291) (lf 134703328591940) (lf 2885984291) (lf 2885984291)) (lf 5302214727) (lf 2056411) (lf 8265096208204882935862))) (node (node (node (lf 4630814725) (lf 1103490769484300296) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 8191120057635816423436) (lf 16040468655) (lf 16040468655)) (lf 123709622493385) (lf 3473717)) (node (node (lf 1812111379) (lf 138001058545686) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550638) (lf 828759099868315690) (lf 105565935550638) (lf 105565935550638)) (lf 1859683) (lf 3408249)) (node (node (lf 119857371906203) (lf 1130534359494672422) (lf 119857371906203) (lf 119857371906203)) (node (lf 44535120453701) (lf 8781623065464292442182) (lf 44535120453701) (lf 44535120453701)) (lf 909415) (lf 116561118134336)) (node (node (lf 125905692565637) (lf 1130534361910591562) (lf 125905692565637) (lf 125905692565637)) (lf 8781650092566125297862) (lf 210014103650366) (lf 136352327729216))) (node (node (node (lf 145140366778372) (lf 1103464381473275916) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953460881) (lf 828753600967917590) (lf 12953460881) (lf 12953460881)) (lf 12765570287955625000986) (lf 3342661)) (node (node (lf 5704425477) (lf 1130500273828397082) (lf 5704425477) (lf 5704425477)) (node (lf 12953559217) (lf 999903583229689918) (lf 12953559217) (lf 12953559217)) (lf 130307497435301) (lf 3408255)) (node (node (lf 6375596059) (lf 1130517867491098672) (lf 6375596059) (lf 6375596059)) (lf 57730333810761) (lf 2023669) (lf 1884262)) (node (node (lf 126456052375714) (lf 6272640657369000624136) (lf 126456052375714) (lf 126456052375714)) (lf 680003) (lf 3383707) (lf 8265096218100487585864))) (node (node (node (lf 253969) (lf 1130514566540247052) (lf 253969) (lf 253969)) (node (lf 105015642841255) (lf 855785094605422618) (lf 105015642841255) (lf 105015642841255)) (lf 14832853205) (lf 3490133)) (node (node (lf 1237141) (lf 1130494776941264932) (lf 1237141) (lf 1237141)) (node (lf 14161600707) (lf 118759604682840) (lf 14161600707) (lf 14161600707)) (lf 131407143526567) (lf 8265006121918684200988)) (node (node (lf 15100797085) (lf 134706147819630) (lf 15100797085) (lf 15100797085)) (lf 972888033719779464) (lf 2040053) (lf 116559775957036)) (node (node (lf 26941055082509) (lf 882780300735184904) (lf 26941055082509) (lf 26941055082509)) (lf 12544200349672429731860) (lf 3293455) (lf 125359358771296)))) (node (node (node (node (lf 1597603) (lf 1130488177992351752) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 7010429357724455305228) (lf 3288719399) (lf 3288719399)) (lf 1777753) (lf 3227943)) (node (node (lf 9731940489) (lf 1103496267847827476) (lf 9731940489) (lf 9731940489)) (node (lf 12684992669) (lf 936849888703545382) (lf 12684992669) (lf 12684992669)) (lf 53332690018385) (lf 3228009)) (node (node (lf 972878684649324680) (lf 138001058676774) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1630279) (lf 891820485338775620) (lf 1630279) (lf 1630279)) (lf 7449894987) (lf 125355869110316)) (node (node (lf 12013838499) (lf 1130517868967493702) (lf 12013838499) (lf 12013838499)) (lf 7449731143) (lf 2056381) (lf 8412724203990356328502))) (node (node (node (lf 13221568645) (lf 1103496267042521096) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 101164465848332) (lf 12819226791) (lf 12819226791)) (lf 14564368585) (lf 3522871)) (node (node (lf 10403094675) (lf 1130514567211335702) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 101166479114282) (lf 105015575691422) (lf 105015575691422)) (lf 843875) (lf 3506553)) (node (node (lf 15944730714125) (lf 1130507971483648042) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 8191327257303536304202) (lf 48933703852103) (lf 48933703852103)) (lf 16040911023) (lf 126456722931776)) (node (node (lf 125355399856260) (lf 134704133898320) (lf 125355399856260) (lf 125355399856260)) (lf 1513262256791076880) (lf 3219847) (lf 8486457142587358347328))) (node (node (node (lf 109960827576452) (lf 1103472078054785036) (lf 109960827576452) (lf 109960827576452)) (node (lf 2523172) (lf 855785094336987158) (lf 2523172) (lf 2523172)) (lf 9224371956933029675210) (lf 3260743)) (node (node (lf 117108525670547) (lf 1103489671180615706) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 972885284000301124) (lf 4765294659) (lf 4765294659)) (lf 9003074083391570215076) (lf 109961632350236)) (node (node (lf 1302683) (lf 134702926594110) (lf 1302683) (lf 1302683)) (lf 114912455614661) (lf 2007219) (lf 126458065109076)) (node (node (lf 368683) (lf 972878683709308936) (lf 368683) (lf 368683)) (lf 14295916691) (lf 3260681) (lf 8486484168583169130568))) (node (node (node (lf 647215) (lf 1103503963892465676) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 828753601907441700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832803997) (lf 3424599)) (node (node (lf 1237129) (lf 138001058660388) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 130854232637544) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 116558702215196)) (node (node (lf 1286289) (lf 1130512370872401982) (lf 1286289) (lf 1286289)) (lf 6107553867) (lf 16712130743) (lf 8265096202707324796972)) (node (node (lf 97318390292621) (lf 8781541966586139164680) (lf 97318390292621) (lf 97318390292621)) (lf 121510599237829) (lf 3227925) (lf 136354877866086))))) (node (node (node (node (node (lf 286725) (lf 8486529211176512684116) (lf 286725) (lf 286725)) (node (lf 103915728511117) (lf 972852293282758664) (lf 103915728511117) (lf 103915728511117)) (lf 9002984002601856041108) (lf 3277079)) (node (node (lf 1433759) (lf 1130485979774369812) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 891802893152731172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794719) (lf 3318163)) (node (node (lf 14564139159) (lf 1103492970386636836) (lf 14564139159) (lf 14564139159)) (node (lf 125908377182403) (lf 7969885257028256448574) (lf 125908377182403) (lf 125908377182403)) (lf 1108012517094375590) (lf 8412670146501176623132)) (node (node (lf 15101075613) (lf 138001460822078) (lf 15101075613) (lf 15101075613)) (lf 14631395522) (lf 25233924200) (lf 8412580088802280210486))) (node (node (node (lf 2483101701) (lf 1130496974085505032) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 7969660049559096819724) (lf 7449468971) (lf 7449468971)) (lf 8120967257) (lf 3211569)) (node (node (lf 11879456905) (lf 1130534358286712852) (lf 11879456905) (lf 11879456905)) (node (lf 4362592311) (lf 7305766428382346068006) (lf 4362592311) (lf 4362592311)) (lf 15101321433) (lf 3482023)) (node (node (lf 10404368998033204142098) (lf 1130517866820010022) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 127007486173379) (lf 972885278631592004) (lf 127007486173379) (lf 127007486173379)) (lf 893029) (lf 1490998)) (node (node (lf 12013887651) (lf 1103512763877933126) (lf 12013887651) (lf 12013887651)) (lf 16040730831) (lf 1941693) (lf 8412616123096857378880))) (node (node (node (lf 13221666949) (lf 1130525561388253192) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 855785094202769428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16711885001) (lf 3408193)) (node (node (lf 12013756563) (lf 134700241584150) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 8191327243009885143088) (lf 175926223028272) (lf 175926223028272)) (lf 15504007331) (lf 3391869)) (node (node (lf 10537312397) (lf 1130525563669954602) (lf 10537312397) (lf 10537312397)) (node (lf 57729259986953) (lf 999917871512141912) (lf 57729259986953) (lf 57729259986953)) (lf 15906513073) (lf 125357748158536)) (node (node (lf 1324114369164140578) (lf 138003608305758) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 14027399313) (lf 3293443) (lf 8412724209487914467392))) (node (node (node (lf 95118293082253) (lf 1130500272888872972) (lf 95118293082253) (lf 95118293082253)) (node (lf 170428463505446) (lf 8191210135125922136086) (lf 170428463505446) (lf 170428463505446)) (lf 6510321755) (lf 3244363)) (node (node (lf 1237015) (lf 1130517866014703642) (lf 1237015) (lf 1237015)) (node (lf 5570650179) (lf 108864000032838) (lf 5570650179) (lf 5570650179)) (lf 57731273252903) (lf 126454307012636)) (node (node (lf 12819095707) (lf 138002266783818) (lf 12819095707) (lf 12819095707)) (lf 119310502125705) (lf 2056419) (lf 136354475212896)) (node (node (lf 11678351531) (lf 7969849198544423469064) (lf 11678351531) (lf 11678351531)) (lf 51132995625029) (lf 3244301) (lf 125358553464916)))) (node (node (node (node (lf 548899) (lf 9150593986731289870426) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 5534689831825006821388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6376071191) (lf 3195163)) (node (node (lf 1187857) (lf 1130494775867523092) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 999889284209819684) (lf 136352328261814) (lf 136352328261814)) (lf 123160269373646) (lf 3514795)) (node (node (lf 12416360585) (lf 1103503965503078436) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182341) (lf 7969903271426765963326) (lf 125908377182341) (lf 125908377182341)) (lf 57731273498697) (lf 9150611967044938924060)) (node (node (lf 1008911880251736208) (lf 1103500669115629636) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 5436465223) (lf 136905708437688) (lf 119858981978166))) (node (node (node (lf 4630618117) (lf 1130507969201946632) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 828752500785184780) (lf 11879702699) (lf 11879702699)) (lf 66526426865737) (lf 3375413)) (node (node (lf 14027202705) (lf 1130496975025029142) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 8191327237512327004198) (lf 106115691372719) (lf 106115691372719)) (lf 15101305041) (lf 3506547)) (node (node (lf 120407194820755) (lf 134701315325990) (lf 120407194820755) (lf 120407194820755)) (node (lf 126457663258823) (lf 7969930297422576746566) (lf 126457663258823) (lf 126457663258823)) (lf 1941677) (lf 126456051843126)) (node (node (lf 6778363941) (lf 1130522267282505802) (lf 6778363941) (lf 6778363941)) (lf 14966972615) (lf 25636487262) (lf 123158187999296))) (node (node (node (lf 145136608681988) (lf 1130534357481406472) (lf 145136608681988) (lf 145136608681988)) (node (lf 12953460911) (lf 909808495569223700) (lf 12953460911) (lf 12953460911)) (lf 52232909840411) (lf 3195205)) (node (node (lf 1946329107) (lf 1130493676758532122) (lf 1946329107) (lf 1946329107)) (node (lf 12953575609) (lf 909831590682116158) (lf 12953575609) (lf 12953575609)) (lf 13134568226422340206660) (lf 3539325)) (node (node (lf 1302559) (lf 1130507971886301232) (lf 1302559) (lf 1302559)) (lf 57730333745221) (lf 15973613744) (lf 1785946)) (node (node (lf 127005875364007) (lf 6124949611188743929864) (lf 127005875364007) (lf 127005875364007)) (lf 696403) (lf 3449251) (lf 123158724870216))) (node (node (node (lf 94567664820356) (lf 1103489670241091596) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015777091735) (lf 999881587628425238) (lf 105015777091735) (lf 105015777091735)) (lf 6510321693) (lf 3342673)) (node (node (lf 12282224791) (lf 137999044902938) (lf 12282224791) (lf 12282224791)) (node (lf 14161584323) (lf 972891881070067792) (lf 14161584323) (lf 14161584323)) (lf 13208364209916567371814) (lf 8264961085922410414108)) (node (node (lf 14966841503) (lf 134705074077790) (lf 14966841503) (lf 14966841503)) (lf 119311039013001) (lf 1859763) (lf 105564659515436)) (node (node (lf 26941055131685) (lf 7674728314962298044424) (lf 26941055131685) (lf 26941055131685)) (lf 48933972254741) (lf 3211535) (lf 125358956118106)))) (node (node (node (node (lf 1597573) (lf 1130484879457419272) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 6272559594774731063308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1540282755513466902) (lf 3195173)) (node (node (lf 3288473609) (lf 1130507970007253012) (lf 3288473609) (lf 3288473609)) (node (lf 21072527386) (lf 882806693175001126) (lf 21072527386) (lf 21072527386)) (lf 123160269275294) (lf 3457383)) (node (node (lf 1777801) (lf 1130496976098770982) (lf 1777801) (lf 1777801)) (node (lf 8412670170696942895236) (lf 1071961172301643838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1621361843598295112) (lf 116559775957036)) (node (node (lf 2886000675) (lf 1103512763743715396) (lf 2886000675) (lf 2886000675)) (lf 6375989323) (lf 893021) (lf 8412670160794827784246))) (node (node (node (lf 9463472261) (lf 1130512367248523272) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 828759097855049740) (lf 11745452199) (lf 11745452199)) (lf 136904298930389) (lf 3522869)) (node (node (lf 5570207763) (lf 1130507970141470742) (lf 5570207763) (lf 5570207763)) (node (lf 105565935550622) (lf 855785095679164458) (lf 105565935550622) (lf 105565935550622)) (lf 6913040483) (lf 3424633)) (node (node (lf 119857237680274) (lf 1130500274902138922) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166964805) (lf 999907975907491910) (lf 48933166964805) (lf 48933166964805)) (lf 909391) (lf 119859653066816)) (node (node (lf 94569074278532) (lf 1103500669920936016) (lf 94569074278532) (lf 94569074278532)) (lf 1712209) (lf 3162371) (lf 8043735284817523802176))) (node (node (node (lf 145140366835721) (lf 1130485979237498892) (lf 145140366835721) (lf 145140366835721)) (node (lf 864788446912544912) (lf 7010510428015306260502) (lf 864788446912544912) (lf 864788446912544912)) (lf 122610379350171) (lf 3162439)) (node (node (lf 10182981046450943836164) (lf 134702523695130) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526449) (lf 104465953521726) (lf 12953526449) (lf 12953526449)) (lf 1099008066820260036) (lf 3441023)) (node (node (lf 4228112407) (lf 1130525564072607792) (lf 4228112407) (lf 4228112407)) (lf 48933703852041) (lf 2056437) (lf 2031736)) (node (node (lf 126456052433063) (lf 6494001586253917896712) (lf 126456052433063) (lf 126456052433063)) (lf 679955) (lf 3178761) (lf 8412670170690432434248))) (node (node (node (lf 647185) (lf 1103496267310956556) (lf 647185) (lf 647185)) (node (lf 100617327796375) (lf 972878684917268506) (lf 100617327796375) (lf 100617327796375)) (lf 14832853149) (lf 3539285)) (node (node (lf 10134659209) (lf 1103475378200330276) (lf 10134659209) (lf 10134659209)) (node (lf 15235342531) (lf 1071975470918910040) (lf 15235342531) (lf 15235342531)) (lf 127008828350631) (lf 8412580074508629049372)) (node (node (lf 1581215) (lf 138004682702958) (lf 1581215) (lf 1581215)) (lf 972891882211819656) (lf 2007269) (lf 119858310889516)) (node (node (lf 59926672416805) (lf 7674737322161552801800) (lf 59926672416805) (lf 59926672416805)) (lf 12544200348022960848916) (lf 3326223) (lf 126458870415456)))) (node (node (node (node (lf 106663500726404) (lf 1103472077786349576) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228259887) (lf 7231790286609372577804) (lf 4228259887) (lf 4228259887)) (lf 6510288981) (lf 3260711)) (node (node (lf 1187981) (lf 1130517865612050452) (lf 1187981) (lf 1187981)) (node (lf 105565801250972) (lf 972878685722574886) (lf 105565801250972) (lf 105565801250972)) (lf 12986944728738600517712) (lf 3309929)) (node (node (lf 1269787) (lf 1130507971215212582) (lf 1269787) (lf 1269787)) (node (lf 6912811079) (lf 7969930296323065118788) (lf 6912811079) (lf 6912811079)) (lf 7449698347) (lf 126455380754476)) (node (node (lf 15235063971) (lf 1103500669249847366) (lf 15235063971) (lf 15235063971)) (lf 7449862223) (lf 2007277) (lf 8486529194683838267446))) (node (node (node (lf 10000375941) (lf 1130517864806744072) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 8781541968785162420236) (lf 16040452263) (lf 16040452263)) (lf 16711885013) (lf 3359035)) (node (node (lf 12013707411) (lf 1103496267982045206) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 8781650071668893925418) (lf 1581121) (lf 1581121)) (lf 15504023779) (lf 3539321)) (node (node (lf 10537361557) (lf 1130512369530224682) (lf 10537361557) (lf 10537361557)) (node (lf 57729796874311) (lf 8781650089261079969866) (lf 57729796874311) (lf 57729796874311)) (lf 131407076245678) (lf 1638472)) (node (node (lf 125355869642884) (lf 138002668781648) (lf 125355869642884) (lf 125355869642884)) (lf 12396644407632502259728) (lf 3227907) (lf 9150539929242110165056))) (node (node (node (lf 1155085) (lf 1130493675819008012) (lf 1155085) (lf 1155085)) (node (lf 2523156) (lf 972878684648833046) (lf 2523156) (lf 2523156)) (lf 9224371956933029675162) (lf 3293511)) (node (node (lf 14295474325) (lf 1130511268944838682) (lf 14295474325) (lf 14295474325)) (node (lf 5033730115) (lf 999906881764573252) (lf 5033730115) (lf 5033730115)) (lf 1099008066820014244) (lf 1277980)) (node (node (lf 1302679) (lf 138001461477438) (lf 1302679) (lf 1302679)) (lf 119310502125765) (lf 2056439) (lf 136353669906516)) (node (node (lf 385067) (lf 999900281473581064) (lf 385067) (lf 385067)) (lf 14698569923) (lf 3293449) (lf 9150593976835685220424))) (node (node (node (lf 1216014783430770704) (lf 1130525561656688652) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653869361651925158) (lf 828755800930730020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008927827197329564) (lf 3490135)) (node (node (lf 1515671) (lf 1103486373316771876) (lf 1515671) (lf 1515671)) (node (lf 55531042054213) (lf 7305793463174249873470) (lf 55531042054213) (lf 55531042054213)) (lf 135805189808295) (lf 119857237147676)) (node (node (lf 1581213) (lf 1130514569895690302) (lf 1581213) (lf 1581213)) (lf 1486237360290619458) (lf 16577781943) (lf 8486484153190006341676)) (node (node (lf 103915460059301) (lf 7969930263337716285448) (lf 103915460059301) (lf 103915460059301)) (lf 119311307415701) (lf 3277077) (lf 8265123246295321624660))))) (node (node (node (node (node (lf 548869) (lf 9150611997831264501844) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 8781623031379431981064) (lf 103915460010125) (lf 103915460010125)) (lf 9003002017000365523092) (lf 3293463)) (node (node (lf 1695903) (lf 1103466581033435156) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 8191291207615796346916) (lf 12953526455) (lf 12953526455)) (lf 6510338079) (lf 3408225)) (node (node (lf 1220745) (lf 1130514568150859812) (lf 1220745) (lf 1220745)) (node (lf 125908377215173) (lf 8191246185913173721150) (lf 125908377215173) (lf 125908377215173)) (lf 1108016365720617126) (lf 8412697168098940895260)) (node (node (lf 1581201) (lf 1130534361105285182) (lf 1581201) (lf 1581201)) (lf 119860593516738) (lf 25233924184) (lf 8486367065097252634678))) (node (node (node (lf 4630585349) (lf 1130500272620437512) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 8191020978444014092300) (lf 4228243495) (lf 4228243495)) (lf 8120901705) (lf 3244337)) (node (node (lf 14026940553) (lf 1130488178931875862) (lf 14026940553) (lf 14026940553)) (node (lf 4362592287) (lf 7969849215037097885734) (lf 4362592287) (lf 4362592287)) (lf 15101321425) (lf 3359091)) (node (node (lf 87421711769747) (lf 1103500667102363686) (lf 87421711769747) (lf 87421711769747)) (node (lf 113263121064130) (lf 8781623064364780814404) (lf 113263121064130) (lf 113263121064130)) (lf 892973) (lf 116560447045686)) (node (node (lf 15235113123) (lf 1130534361642156102) (lf 15235113123) (lf 15235113123)) (lf 13893198023) (lf 1810621) (lf 9150485886046581620800))) (node (node (node (lf 13221798021) (lf 134699302060040) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227842879504) (lf 101165002719252) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1117015867454554312) (lf 3440961)) (node (node (lf 14161240211) (lf 137998776467478) (lf 14161240211) (lf 14161240211)) (node (lf 21475369008) (lf 8781623053369664536624) (lf 21475369008) (lf 21475369008)) (lf 1876069) (lf 3416479)) (node (node (lf 12684861581) (lf 138000118644778) (lf 12684861581) (lf 12684861581)) (node (lf 48933703852101) (lf 1071978764487688286) (lf 48933703852101) (lf 48933703852101)) (lf 15973843152) (lf 126457259802696)) (node (node (lf 1324114369164197927) (lf 1130534363252768862) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 15101206673) (lf 3318163) (lf 9150593972437638709312))) (node (node (node (lf 95118293049477) (lf 134702523580428) (lf 95118293049477) (lf 95118293049477)) (node (lf 170427993604118) (lf 855766399552307222) (lf 170427993604118) (lf 170427993604118)) (lf 6241869909) (lf 3178833)) (node (node (lf 1252030385236402194) (lf 1103500666297057306) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 6644392003) (lf 1071965575314260038) (lf 6644392003) (lf 6644392003)) (lf 61029808365607) (lf 136349911810076)) (node (node (lf 14966579355) (lf 134704134553680) (lf 14966579355) (lf 14966579355)) (lf 119311039013061) (lf 2056403) (lf 126459138850916)) (node (node (lf 11544125602) (lf 855758702970912776) (lf 11544125602) (lf 11544125602)) (lf 46734814781461) (lf 3293453) (lf 126458065109076)))) (node (node (node (node (lf 1161964990027153412) (lf 9150612001129799385178) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8707655931444491223180) (lf 5682263784414951669772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5973270551) (lf 3244315)) (node (node (lf 1140957193) (lf 1103475377126588436) (lf 1140957193) (lf 1140957193)) (node (lf 4228210715) (lf 828755801064947750) (lf 4228210715) (lf 4228210715)) (lf 1008928926708908190) (lf 3391845)) (node (node (lf 14563844233) (lf 1130525563267301412) (lf 14563844233) (lf 14563844233)) (node (lf 1026937276696404162) (lf 936853183077679166) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 66527500755017) (lf 100067101294636)) (node (node (lf 1335331) (lf 1103503967650562116) (lf 1335331) (lf 1335331)) (lf 6376005711) (lf 1121531563521802424) (lf 125356540198966))) (node (node (node (lf 2483200005) (lf 1103489669972656136) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 828753600296828940) (lf 11879702695) (lf 11879702695)) (lf 66526963769417) (lf 3391797)) (node (node (lf 1204243) (lf 1130500273559961622) (lf 1204243) (lf 1204243)) (node (lf 106115691372703) (lf 999890383721447462) (lf 106115691372703) (lf 106115691372703)) (lf 15101272273) (lf 3252619)) (node (node (lf 86871888846994) (lf 137999850209318) (lf 86871888846994) (lf 86871888846994)) (node (lf 126457663250626) (lf 936857581124190278) (lf 126457663250626) (lf 126457663250626)) (lf 15906676909) (lf 109964048269376)) (node (node (lf 10773348923200854310916) (lf 1130525565817438282) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040714439) (lf 25636487230) (lf 125357211287616))) (node (node (node (lf 1188989885118226436) (lf 1103463281961631756) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953460909) (lf 936830093333495828) (lf 12953460909) (lf 12953460909)) (lf 50033349713947) (lf 3227973)) (node (node (lf 5704425491) (lf 1130494776270176282) (lf 5704425491) (lf 5704425491)) (node (lf 12953575601) (lf 936853188446388286) (lf 12953575601) (lf 12953575601)) (lf 13134568226422340206628) (lf 3359103)) (node (node (lf 2080595991) (lf 1130512369932877872) (lf 2080595991) (lf 2080595991)) (lf 48933166948361) (lf 15839396016) (lf 1835104)) (node (node (lf 100067236438178) (lf 666607518621007880) (lf 100067236438178) (lf 100067236438178)) (lf 6107603027) (lf 3514795) (lf 125357748158536))) (node (node (node (lf 94568470151309) (lf 1130512367516958732) (lf 94568470151309) (lf 94568470151309)) (node (lf 101717107859607) (lf 828753601236353050) (lf 101717107859607) (lf 101717107859607)) (lf 6241820701) (lf 3375445)) (node (node (lf 100615985488019) (lf 1130534358689366042) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235326147) (lf 114361558171728) (lf 15235326147) (lf 15235326147)) (lf 13208337187768711561254) (lf 105563585773596)) (node (node (lf 1302685) (lf 138003608961118) (lf 1302685) (lf 1302685)) (lf 972891882211819716) (lf 1728691) (lf 109962706092076)) (node (node (lf 26941055131661) (lf 7969876220142187741192) (lf 26941055131661) (lf 26941055131661)) (lf 51132995510293) (lf 3244303) (lf 126458467762266)))) (node (node (node (node (lf 1335443) (lf 1103464381204840456) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 6493920523659648335884) (lf 1433647) (lf 1433647)) (lf 1540279456575832086) (lf 3309861)) (node (node (lf 5435957257) (lf 1130512368053829652) (lf 5435957257) (lf 5435957257)) (node (lf 12953559213) (lf 891813892429758502) (lf 12953559213) (lf 12953559213)) (lf 122610177917086) (lf 3539303)) (node (node (lf 1777849) (lf 1130500274633703462) (lf 1777849) (lf 1777849)) (node (lf 1026937276495052932) (lf 7674737355146901635140) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449976907) (lf 119858310889516)) (node (node (lf 11208532131) (lf 1130514570432561222) (lf 11208532131) (lf 11208532131)) (lf 7449731147) (lf 25502253148) (lf 8265123229802647207990))) (node (node (node (lf 10000343173) (lf 1103492968507588616) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 855785093665898508) (lf 12819226795) (lf 12819226795)) (lf 15101272277) (lf 3359031)) (node (node (lf 1812127763) (lf 1103489670912180246) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 972878685991010346) (lf 105565935485086) (lf 105565935485086)) (lf 827491) (lf 3449251)) (node (node (lf 119857371898002) (lf 134702523826218) (lf 119857371898002) (lf 119857371898002)) (node (lf 57729259987013) (lf 8781650087062056714310) (lf 57729259987013) (lf 57729259987013)) (lf 7449927759) (lf 123158187999296)) (node (node (lf 125355869642914) (lf 1103503968455868496) (lf 125355869642914) (lf 125355869642914)) (lf 12396644407632502259728) (lf 3187075) (lf 8265096213702441074752))) (node (node (node (lf 13490004101) (lf 1103466580496564236) (lf 13490004101) (lf 13490004101)) (node (lf 12282388643) (lf 7969741119849947774998) (lf 12282388643) (lf 12282388643)) (lf 122610245066907) (lf 3211591)) (node (node (lf 10537312403) (lf 138001058578458) (lf 10537312403) (lf 10537312403)) (node (lf 869299194305118384) (lf 1071961177267748926) (lf 869299194305118384) (lf 869299194305118384)) (lf 1099008066820260004) (lf 3506559)) (node (node (lf 6375596055) (lf 138000521297968) (lf 6375596055) (lf 6375596055)) (lf 57729796874249) (lf 2007267) (lf 123159530176596)) (node (node (lf 1035927981531652258) (lf 828753600028393480) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14698586323) (lf 3211529) (lf 9150539933640156676168))) (node (node (node (lf 385055) (lf 1130517865075179532) (lf 385055) (lf 385055)) (node (lf 105015642742935) (lf 101165405372442) (lf 105015642742935) (lf 105015642742935)) (lf 15101305045) (lf 3359063)) (node (node (lf 12416376981) (lf 1130496975964553252) (lf 12416376981) (lf 12416376981)) (node (lf 15235375299) (lf 122058139566174) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 9150449837458353291292)) (node (node (lf 1843359) (lf 1103489673596534846) (lf 1843359) (lf 1843359)) (lf 972891882211803272) (lf 2007253) (lf 123156845821996)) (node (node (lf 97318390292645) (lf 7969885227341442498568) (lf 97318390292645) (lf 97318390292645)) (lf 12544200349672429617172) (lf 3178773) (lf 136354475212896)))) (node (node (node (node (lf 1089541) (lf 1130493675550572552) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 7305577262904345001996) (lf 7449485359) (lf 7449485359)) (lf 5973385289) (lf 3309863)) (node (node (lf 11879456909) (lf 1103500665894404116) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 999900283486847014) (lf 1564735) (lf 1564735)) (lf 1585320401457348696) (lf 3342697)) (node (node (lf 6107144219) (lf 1103490771497566246) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106405347394) (lf 8191291225207982391364) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 6644391979) (lf 136350985551916)) (node (node (lf 11476983971) (lf 1130525565549002822) (lf 11476983971) (lf 11476983971)) (lf 14027448523) (lf 2007261) (lf 109964048269376))) (node (node (node (lf 11074117765) (lf 1103500665089097736) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 8191264172823892541452) (lf 16040583343) (lf 16040583343)) (lf 136904298930377) (lf 3391803)) (node (node (lf 14161191059) (lf 1130517865746268182) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 855785096081817648) (lf 175926223028272) (lf 175926223028272)) (lf 15369789635) (lf 3187075)) (node (node (lf 10537361549) (lf 1130514568553513002) (lf 10537361549) (lf 10537361549)) (node (lf 44535120453641) (lf 972891875701358672) (lf 44535120453641) (lf 44535120453641)) (lf 16040960209) (lf 116561655005256)) (node (node (lf 1368103) (lf 1130534362313244752) (lf 1368103) (lf 1368103)) (lf 14027448521) (lf 3252619) (lf 8265123235300205346880))) (node (node (node (lf 9887652997286160605188) (lf 1130494775330652172) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 20669825044) (lf 101165136936982) (lf 20669825044) (lf 20669825044)) (lf 9224362949183415074970) (lf 3342663)) (node (node (lf 14295408773) (lf 1130512368456482842) (lf 14295408773) (lf 14295408773)) (node (lf 5570601027) (lf 107764488405060) (lf 5570601027) (lf 5570601027)) (lf 1892455) (lf 116558702215196)) (node (node (lf 1564831) (lf 134703329247300) (lf 1564831) (lf 1564831)) (lf 110514274869385) (lf 2023651) (lf 126458467762266)) (node (node (lf 352291) (lf 7231979435594699227144) (lf 352291) (lf 352291)) (lf 14698569875) (lf 3326217) (lf 9150611991234194735176))) (node (node (node (lf 1302673) (lf 1103512759985618956) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 828759099465662500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3277145)) (node (node (lf 1777815) (lf 1130507971080994852) (lf 1777815) (lf 1777815)) (node (lf 11953868501719538221060) (lf 7969876249829001691198) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1108016365720846534) (lf 123155772080156)) (node (node (lf 1843357) (lf 1130517868430622782) (lf 1843357) (lf 1843357)) (lf 119860593516738) (lf 136356019617974) (lf 7379562420672666271798)) (node (node (lf 95119232770189) (lf 8191291192222633558024) (lf 95119232770189) (lf 95119232770189)) (lf 121510330671253) (lf 3162391) (lf 8412697198885266473044))))) (node (node (node (node (node (lf 286739) (lf 9150621005030519259220) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 999873891047030792) (lf 130303739076749) (lf 130303739076749)) (lf 9003002018649834291348) (lf 3326231)) (node (node (lf 1695919) (lf 1103472078591655956) (lf 1695919) (lf 1695919)) (node (lf 16711622839) (lf 8191327236412815376420) (lf 16711622839) (lf 16711622839)) (lf 778331) (lf 3440993)) (node (node (lf 1515669) (lf 1103496268921569316) (lf 1515669) (lf 1515669)) (node (lf 117111478853765) (lf 891817186803892286) (lf 117111478853765) (lf 117111478853765)) (lf 9076870067985174806694) (lf 9150566931048665137180)) (node (node (lf 1843345) (lf 1103490773510832196) (lf 1843345) (lf 1843345)) (lf 1695823) (lf 206716307046488) (lf 9150449851752004452406))) (node (node (node (lf 1409392645) (lf 134702523547656) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 666609717644263436) (lf 7449468967) (lf 7449468967)) (lf 53332287332425) (lf 3309873)) (node (node (lf 1450129) (lf 1103472078725873686) (lf 1450129) (lf 1450129)) (node (lf 4228309039) (lf 855775195645329446) (lf 4228309039) (lf 4228309039)) (lf 123709890961617) (lf 3391859)) (node (node (lf 120407194837147) (lf 1130522264866586662) (lf 120407194837147) (lf 120407194837147)) (node (lf 1035941177416278210) (lf 999906876395864132) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7315693613) (lf 123157516910646)) (node (node (lf 1351717) (lf 1130517869235929162) (lf 1351717) (lf 1351717)) (lf 14966972619) (lf 1126034063100707004) (lf 116561118134336))) (node (node (node (lf 7231862348606289805445) (lf 137997836943368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474381430800) (lf 7305766418486741418004) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1794139) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 1130534358420930582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575613) (lf 882809992917844030) (lf 12953575613) (lf 12953575613)) (lf 59930430971973) (lf 3441021)) (node (node (lf 14832345229) (lf 1130534359763107882) (lf 14832345229) (lf 14832345229)) (lf 57729796874309) (lf 15973843120) (lf 136352864600136)) (node (node (lf 10847144912193109418018) (lf 138004682096744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1008921229322158224) (lf 3326211) (lf 116561655005256))) (node (node (node (lf 774704907479523460) (lf 138001058463756) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107957927) (lf 972859989864153110) (lf 101717107957927) (lf 101717107957927)) (lf 6241869853) (lf 3211601)) (node (node (lf 10671546515) (lf 1130522264061280282) (lf 10671546515) (lf 10671546515)) (node (lf 13356277955) (lf 999910180299456586) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 100066027552796)) (node (node (lf 12819095703) (lf 134704671424600) (lf 12819095703) (lf 12819095703)) (lf 114912455598217) (lf 2056371) (lf 136354743648356)) (node (node (lf 11678343330) (lf 8781505937789120135176) (lf 11678343330) (lf 11678343330)) (lf 51133264076869) (lf 3326221) (lf 136353669906516)))) (node (node (node (node (lf 1204357) (lf 1103458883646619656) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 6051198665889813790732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6375923735) (lf 3293467)) (node (node (lf 3288473613) (lf 1130496974890811412) (lf 3288473613) (lf 3288473613)) (node (lf 21072691242) (lf 828759099599880230) (lf 21072691242) (lf 21072691242)) (lf 123160269373598) (lf 3424613)) (node (node (lf 14564139157) (lf 1103512761596231716) (lf 14564139157) (lf 14564139157)) (node (lf 954873085387358340) (lf 8191327250706466537534) (lf 954873085387358340) (lf 954873085387358340)) (lf 66527500738633) (lf 105564659515436)) (node (node (lf 2617548835) (lf 1130525565414785092) (lf 2617548835) (lf 2617548835)) (lf 7449747535) (lf 136905573990584) (lf 126456051843126))) (node (node (node (lf 4630683653) (lf 1130511267736879112) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 828755799320117260) (lf 12819243183) (lf 12819243183)) (lf 12691900407449987481672) (lf 3424565)) (node (node (lf 1543675923) (lf 134702523662358) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 8781650069469870669862) (lf 864796144030826654) (lf 864796144030826654)) (lf 1013431976714764496) (lf 3375481)) (node (node (lf 981871590655615122) (lf 1103512761730449446) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1646665) (lf 972886378143219782) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 1572928)) (node (node (lf 125905692565667) (lf 138002266128458) (lf 125905692565667) (lf 125905692565667)) (lf 16040845519) (lf 25636356158) (lf 126456722931776))) (node (node (node (lf 1188989885118226436) (lf 1130484879725854732) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879686289) (lf 972858890352525332) (lf 11879686289) (lf 11879686289)) (lf 12765570287955625001034) (lf 3260741)) (node (node (lf 5704491029) (lf 1130496975293464602) (lf 5704491029) (lf 5704491029)) (node (lf 12953559225) (lf 972881985465417790) (lf 12953559225) (lf 12953559225)) (lf 13134568224772871192612) (lf 3383707)) (node (node (lf 4228112411) (lf 1130514568956166192) (lf 4228112411) (lf 4228112411)) (lf 57729259970569) (lf 24831082578) (lf 1867876)) (node (node (lf 126455515504802) (lf 8191093033839028895752) (lf 126455515504802) (lf 126455515504802)) (lf 745555) (lf 3547567) (lf 136352864600136))) (node (node (node (lf 94568470126724) (lf 1103492968776024076) (lf 94568470126724) (lf 94568470126724)) (node (lf 135802102669479) (lf 8191120065332397817882) (lf 135802102669479) (lf 135802102669479)) (lf 15101305051) (lf 3391829)) (node (node (lf 100066162565266) (lf 1103473179177041956) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624729795) (lf 999917876880851032) (lf 13624729795) (lf 13624729795)) (lf 131407143526599) (lf 7822284264148849655836)) (node (node (lf 12953313437) (lf 16443179112) (lf 12953313437) (lf 12953313437)) (lf 936859236700815496) (lf 9224480056518695862450) (lf 8486403088396713525292)) (node (node (lf 24741897609229) (lf 8191237149027105013768) (lf 24741897609229) (lf 24741897609229)) (lf 12544200349672429731908) (lf 3260687) (lf 136354072559706)))) (node (node (node (node (lf 1597587) (lf 1130485978969063432) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 828743704692031500) (lf 3288719403) (lf 3288719403)) (lf 1540282755513368598) (lf 3162407)) (node (node (lf 5436219409) (lf 1130514567077117972) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 909828290939273254) (lf 12953559197) (lf 12953559197)) (lf 1843297) (lf 3178857)) (node (node (lf 14564139145) (lf 134702523793446) (lf 14564139145) (lf 14564139145)) (node (lf 1026937276696404100) (lf 7969885260326791331908) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7315480619) (lf 123156845821996)) (node (node (lf 11476967587) (lf 1103496271203270726) (lf 11476967587) (lf 11476967587)) (lf 6375989319) (lf 2056429) (lf 8486484158687564480566))) (node (node (node (lf 11074084997) (lf 1130514566271811592) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 972878683977744396) (lf 16040452267) (lf 16040452267)) (lf 136903762026697) (lf 3424567)) (node (node (lf 10134659219) (lf 1130512368188047382) (lf 10134659219) (lf 10134659219)) (node (lf 864796144030826654) (lf 999900283755282474) (lf 864796144030826654) (lf 864796144030826654)) (lf 6778806339) (lf 3473785)) (node (node (lf 1286173) (lf 138001058709546) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1071965570348154950) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055) (lf 125357211287616)) (node (node (lf 1026915284114751620) (lf 1130525566220091472) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1513254010252492816) (lf 3195139) (lf 8412670166292385923136))) (node (node (node (lf 13490069641) (lf 1130488178260787212) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 8191102048734865047574) (lf 12282388627) (lf 12282388627)) (lf 122610245001371) (lf 3227975)) (node (node (lf 14295408787) (lf 1130507970409906202) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 936856486981271620) (lf 1597507) (lf 1597507)) (lf 1099004218327990436) (lf 3539327)) (node (node (lf 6375858207) (lf 1130534360165761072) (lf 6375858207) (lf 6375858207)) (lf 57730333745161) (lf 2007251) (lf 125358553464916)) (node (node (lf 1400875) (lf 855785093397463048) (lf 1400875) (lf 1400875)) (lf 14295916739) (lf 3227913) (lf 8265123239698251857992))) (node (node (node (lf 647199) (lf 1103500665357533196) (lf 647199) (lf 647199)) (node (lf 135802505322663) (lf 8191264180520473935898) (lf 135802505322663) (lf 135802505322663)) (lf 15101304989) (lf 3408215)) (node (node (lf 14563860629) (lf 134702523777060) (lf 14563860629) (lf 14563860629)) (node (lf 8338874188302428700867) (lf 1071978769453793374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 109961632350236)) (node (node (lf 15101075615) (lf 1130511271360757822) (lf 15101075615) (lf 15101075615)) (lf 1663051) (lf 16712130791) (lf 125355869110316)) (node (node (lf 103915728511147) (lf 891787499989942280) (lf 103915728511147) (lf 103915728511147)) (lf 119311307530437) (lf 3195157) (lf 136354743648356)))) (node (node (node (node (lf 872488965) (lf 1130494775062216712) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 7453151215494289850380) (lf 3154468903) (lf 3154468903)) (lf 8120901717) (lf 3326247)) (node (node (lf 14026940557) (lf 1103503964429336596) (lf 14026940557) (lf 14026940557)) (node (lf 4362592311) (lf 101166210678822) (lf 4362592311) (lf 4362592311)) (lf 1585320401323098192) (lf 3391851)) (node (node (lf 6107160603) (lf 1130512369261789222) (lf 6107160603) (lf 6107160603)) (node (lf 127007083520195) (lf 936856481612562500) (lf 127007083520195) (lf 127007083520195)) (lf 1630363545496207434) (lf 105565330604086)) (node (node (lf 12013854883) (lf 134703462809670) (lf 12013854883) (lf 12013854883)) (lf 14027448519) (lf 2007229) (lf 7822320312737077985344))) (node (node (node (lf 13221601413) (lf 1130522262853320712) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 828753600833699860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101272265) (lf 3350935)) (node (node (lf 10403111059) (lf 1103500666028621846) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 972878686393663536) (lf 175926223028272) (lf 175926223028272)) (lf 15369789603) (lf 3219847)) (node (node (lf 12684861595) (lf 1130517867088445482) (lf 12684861595) (lf 12684861595)) (node (lf 57730333745223) (lf 999913473465630800) (lf 57730333745223) (lf 57730333745223)) (lf 16040960177) (lf 119860189937736)) (node (node (lf 1324087980348203042) (lf 134704670769240) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 15101206735) (lf 3260675) (lf 8412697187890150195264))) (node (node (node (lf 1206980094371930116) (lf 1103475376589717516) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1499191) (lf 7305766419586253045782) (lf 1499191) (lf 1499191)) (lf 9224371956382669815962) (lf 3162443)) (node (node (lf 117108525670533) (lf 1130514567479771162) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033746499) (lf 1071964475802632260) (lf 5033746499) (lf 5033746499)) (lf 61029942616135) (lf 123155772080156)) (node (node (lf 1826975) (lf 134703463465030) (lf 1826975) (lf 1826975)) (lf 119311039013063) (lf 2023635) (lf 125359358771296)) (node (node (lf 95669055742114) (lf 7305766411889671651336) (lf 95669055742114) (lf 95669055742114)) (lf 981901281160872082) (lf 3178765) (lf 119860995244116))) (node (node (node (lf 1433745) (lf 1130534357749841932) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 855785095276511268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338139) (lf 3391835)) (node (node (lf 12416376969) (lf 1103489671851704356) (lf 12416376969) (lf 12416376969)) (node (lf 117111478853827) (lf 882809987549134910) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846502) (lf 125354795368476)) (node (node (lf 12953297041) (lf 1103500668712976446) (lf 12953297041) (lf 12953297041)) (lf 13826089154) (lf 2039929) (lf 8043645207327418089526)) (node (node (lf 103915728511141) (lf 936823496263729160) (lf 103915728511141) (lf 103915728511141)) (lf 9003002018649834406084) (lf 3211543) (lf 9150566961834990714964))))))
set_option maxRecDepth 524288 in
private def p25313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d42de85d30cae307e60f804e988701ec18e85ed18831ab432b4c3f831a079a5f1cbe312d930f60c981c0987716441c04c398b22125261bc01503cd30d611a81e6986316441ca8399183b253c5ca894c981707b40478c1c91f32e544ce486791f22fdc5f38c0b10ce24da616c8dd172a237a433cc2d037623e4605823902ba0ad415c82751862219a619c04b00020392618c8b11862053404781ed0576088c6198089070e2f62619c59701521522618c8d5185f05ec5f74c2d98162522607c39d0111302e11c89c091f308e447c8195181e05746054c25984a01ea615c6ad0c0130a63008c278d5a17b2612c1dd0bdd302e11c809b11f2065401e81bb056a0ae404482bb04ea302460581e9039e30944a483870ac6156c27e839f0642016410e8c1717b1189e2e28626984b22c40a688d498472d9c2a44c21829a05444604c1f800a0c7260ec21d17b1306e28d88b8982f025c049883a9817065401e81b291f308e460581bb0b32165c105815d056a0ae415d826904ea026c0448c0911f224dc458894911aa088c0a6838717b2024c60b88289833233c0a688aa91f3252447c81eb126d17f635e85fc982f00cc0354c158096304e03d8bd597aa174a608c239181f09a40e64c0d8a621c6a605c19d03cd300e164826905612ff612f82bb180106ee0dd8bf312ad170630d81dd8b82180c07241bb83ba06ec2cc85970482082c11a89c112e52fae10c807b17b217b415d85bd0562186412f81be83bb05740ee42b38566185a5e9c59117a62f644de8bd117c907765fe8c0911da2fac12f81bb0402255c0fe8947042e300c2da85fd0c2e2f844988275118e0774603c14d01c9300e5f58bfd037608044ab8c031096024c0fe8947042e07a42b3855b0ba618840258c070486008415d88a3056a041c11c827e981304f45f74beb97d60ac2603c0f1180b012c01088a2980704444b94c0184862e2c0df4bff8d7a185a5fec1bb17f72fcc5fb4bf98d7e182a5fbc5990b2e083c1098235032e079a5fac3a70929194e35e865297e705741178bf1859a0ad20ddc1bb12e52fbe2c88130837706ec4e04bed80fa094a5eec5d3009527060ae82cb05691a7e0b18bc483772f745f38947037608bc4ab81eb122207b443f82391262064c10a808304be09ac463803d036600545e288ed029a02d40728623837e180c350861a8b630394025851f8bfa0ace35e85d283bb02b405a89c083b7171430e41bb8b221c540dd816b090e27120ddc1bb17ce251c0ed81dd05661ddc29184b50b221c5431185670ab60a745f582b1056a097c11c822f126209fc4ab81bf0c3216f42f6851f00f6024c088884a8a3f2f441bc85b10a3e1b44362869e97d70b2c4b94be98c3a01ec2e285f097b716445ed4be7846a078a5f2cb671389188e31188ed029a231c0ddcbe312e506d60da801103752f8e1358bdd85960ac2311c14b00e21644098813b026e04f4451887f004e01742f085b90c46052c03a807117ba0ad415d82cd0486255a5f0c193037d2f760a58591010e2f745efc49513892f762c8815502a2231c4768bdb817e04d25ecc24317af01ec3108bd58d7a17a25e9c591012e090c31085b50bd201ec1c4838b179d2f462c8839707262f3e4d28b9513610ace2cb82b3045e151a159c2b302ba0ae25e0c07d00fe0ae25b4c1950399271e5a8858085670acc2cb85630aa6135426989c70a8a0d943b649c78b2e15140228b69138e158c2ad8343134a2dac5e084fe96d32da44254bcd85ce0ca25e5c013179300640d94bc780722da24e0cbc511d9174636685d10d831b042ca42b3856627025e2c591026927064e088c70b22102c20689c5134a05ac5e1c3ab09292f061348972856709ac4b942b18566020c1584bbf847a14ec31cc0850569173e2e7863897632ec431d41a1833e06842b745898ae210dc2c445cd8b9a1ae25dec5750b4d2ebe5d7863a8c5b1b143164bbb8b6a19941db4bb98152062a5dbc16b056a021c2494bb58336006a31ac6cf0c6918be2218baa8b9718bc16085cb0c892ece3668bb18d9e18aa363c5950d8e18ba598c42106362cc2354c6a90a9d2ebe36786ae975b029c1294bab8ae2162233ac6cf0ce92ea635a862e974f09441258088974b0a5c2d341df846a077a5d1c23303c12e862c0849b0d0f1acc35a8686973f15cc26985a107fd2e761518262973710745ccc3cb07dd2e5e0078017061d2de61d58b78972b0e94177838493e727cc4fd833b13e927ce5c389ff067e27ca5c9c003172308645c7c1c1171b09145c5c6170d7a18825c4c3ab02d212325c3c351067227da32cc659170b1a84301468f8b2a1a3c363c6b50d8d066e0cc819b0add2e0e1d2832497030e9c1c24b7f8b1215dc1964b7d8a8a15341188b7b875e02225bcc15f09192dde00b80e08b1f10f42c74b758ae2163a5b9c08303152dc6051805896df12ac2d34b6d906e112c421437d85d20df25b5c39f06b2123e17383268917123c042848a96d302941b3805896cf057c5b2c4a5074212425b1c39f06c20c9a1bec39d06f92d861cf836106492d7e2ca82bf0d861b143214b5d8532169a5adc6cf0d812d662c184cd16af1ac4346c6c50d192d2627c8b4896ab160c5a9c5ad16a31abc5a7c6cf0d992d36062812e96970f5c1ec801a9693067411981d4889f118c23f83cf089d2d1e21184250f41) (q (ReplayFast.packedGroup 6 0x87c17288c70a7613740e0861d0d0617c403d85e581260254456854111790b960338d0318350af662e88b282df020c0c6819303ce22aa033c5670ab6038c68782bd00ce0a74130828302de0b940af82610bca09840bb46438b52251a0bbc5910906121c3bf81770f29183e1308225000d17964b6895305a617943bf42e59a1e0af4033826102de089404982e50c1e057c4e282250c862f4e14689428c87052c04280830b22079c0f1801903d20e145ec83951359183e112826101260b940ac814b010616a45e98ce703d2078a172c085010614ec26e82e3038905be112815901063444648861d0c2e1a0c35e85f10c4216a4476816f11a2024c123416f82b2052c2a088e3012a0e3403d406782b2346446b8d0f01c6159c2ad82830106057c68a82bd0e46256c033816f130a0214041853b0b22158c2ad860f0a0505be0ac88d71926038c0a58083044e0e6c0b78ceb0c86070430e86830be201ec172808d12f621a46708b8b8a3624e2321c59109ce25e4307cb9512f6112c399416f844e024c67740679926052c03e808302de0b4c67580930432183c4c2839b17b207a40f18939181607ac434806711f9183e10c8085010614ec26e81c105c72e2c12342bd81c6056404182a102be0af462e88d6857b020c07182a11a2a343c04285911a320af410f893903ce00641c28d1712f50af664980b505c6070430e868305ca25ec1c9844b05790b962c88cf485c7021404184dd0a7626142708982857b052c2f885c30c1e01ec0918093026e341c15e800d0c860b8c17286a78d8a1a9c2a74d1981c6020c62e4d1788961d2a68acc5d130117961128083051a04744a181e703c633840c681e910f606fc046801f00ba179430e4d13892e0eea688c15f11d1343e071808318ba246c150815f1252319c04180e318ba246c2b3855b05060564466814b010a1644687891303ce078c00c81e9070a2484225877f049a2454049821b17b11dfe2c882a90efd343e04180e318ba246c0ac828d1199343617383fb061d342e011804a9a13175c3124d0780fa007400f806910d1324e041818d0326324a488c94719aa2442682c53b12ad340e0428c3a9a03088410b894a99ff13e429d4141803e008442e8141111533f61a7804c98cf16446334cfb8702265267cc229128d33de2c8897b19eb2e54207897899e70cdc18e45b189ba073a003cc330d0618740df8007000616c2619c5db0c0a30ca5e8c39b17a1309e61381c499e30e044d64cef80f617a435e8621048d214e670885299db16441c9839711722e5445b4ceb929609844564c85845e3212674c2310a75339e67388ec99ab065c66a4ce7851a251a672c385129d1936356864c99c7065c107465d8c7e1972670c1f903c5312e625807a99bf065c0d94cdd8462151266dc28d1295336665882c499af02741294cd583ea0792669c23b0a8d30460ca8c1099a3023402e804d199f175c2f14ccd816a0392665c463079e11fc2284cc5814e3312664c163198f08bc15a4cc582b22f1400a8bdb0ace156c5f98283045a02240e78cc38a6e158c2ad859709fa0e7c2a24cc185420afa65fc22b03cd154e2b185530b2e135231ec6c50c7932f6335863f0bcd32ee1cf8cb985ce0c922f2c6830bc932de04e820104a532d604e820100cd32ce5f988d099631acc3224caf833a08cc0f34cad892e122a655c22d039932a62c18ca78b2a1ac436286c2994b01ec5eacbd5009917362e68670994708b45b44ca185920ac264fc15d17e61a7c6048015001e2fdc0d94c9d8da219fe362867e8d671ad43594c9b8be201ea64cc8d717b622ca64bc8b1192b2f6c46a466f8d8a19ba649c1e7127132465f081bf187e233a647c2c911a932365f08c8b8546091a644c4830b5d321e4bd8395130932160b182b8990707940f1801501062f12640c34f18ff00940274bdb82c22f6a0a0c591028131f62c8801f004221a444981418172050409946cd8d9e1b342d745f78bee1afc2ea4b6d919e146c46f48f596da206238ac8f504821c542c8859716ce153238ac5910e2a121c4b64c7b8746022263cc943081e24ea63bc2df0019319e1cb839318cd09ae0b3826b057123d647a823d138131d61448287056131a61c28b8d873a152229ac507172a2e320eec1dd0bde186c03d8535038d23d61208c6090b723d442d88608b7b164449e8b95127516d610e807b0bda16f430c85e90b6a18846344beb846a078c0f381e9031a2faa634cc6917c131ce356861898e303944554c6f8126023c40848f583e207b447a45d78d5a175a636c591106e2e544194c6b8a362482634c25f05620aec1234c6792422e5448f4c658b22103c24a89289763025c03d429184b22ec4148463b8d9e18ea4d0c4e109ce2682631c085057131862cb854690b707ac42d4c5f8042012a62ec5670ab605744e0827f0571316e49084e71329316635f85e097af2f5c1224c5784be2f8262ac591119a237c2738b9511b92d6e2a7859516b61a92629c5d10b5d019e01e806698a3059c6268943089605442dc807b0126313e07c88228b7317ac2f685b90b7a198430c81c100160dea613cc270c3131361d58c38971b248441b8c3d01262e32625c5e90d7a177a624c39d1875307e1ca83991329172632e807b0b9217ca2e2c6170c3a16d42e285d30cb6307a623c5ed00f5311603d85e90bda) (ReplayFast.packedGroup 6 0x13962c88b95133a0cdc19e898f06fa26da0f9c11f090e27144d681f3012602344a9887b09ca33861158ce083e7047c24389c5135a07cc4c08d4109c9300e4948c0310cd35060338caf046a2f9c49481e705720ad40f48227031a097c15d81bf0c2e1af431082431a8107ce08f8487138a07cc65784e483e7047c24389c503e6139628d894283e7121c494811f138a0e540a7822900f611242268d6112a608a45eb81e903ca06340cb85f1121a13940f98b5a9ac317a435e85df090e08ac67081e310f607a46ac4d5f873a0e026aec39d1ab702ac044498583762612135cc79115609ac49b4d2f80ce022c049808d012a34bc044839d12a2338443a4d59803e01826abc28301f609ea4e0c0931381355605480889aa716a44d84c5798ae0ae26a8c5970a89353e1d48c3a9a9b024c1c88d069a970e2416f8d49867a0c72171c2e317c1351e1c48bbb80f62eec2f44d1b995e079c4948197044a346c4864863812602344314d4581260e5c2718d069a77165c2a649c197e6253a090c5990b2e078c0f38089032e351208fc11f024234ec4e0823d18ee26024e0cc77130227044b64d3b8b2234ac69d844b12f608f44e089629a832fcc4a94c7780ce16642cb828d128632bc11b81e31a86079c49489ad031a065c112890d004631dc4db83a31a8d31de04a83890be201ec26e85eb0a761afc1d685b718ee267269dc44b023e019c2cc8597051a34ec6818caf046e078c0f3818d032e350c4ca8d41073e351e04485411a8b027c1094d43846e079c00c859107520e126a0c995134e24841d68095071a089469fc53b1a7b13742f84d3b851a112c08f8591063234ec1cb844b0b2234ac482c93d134e32bc11b8095120934ee1d18d39070224f269cc3a30ac6156c65782371a67140c29d4d2b87520e02482c1e7067a24840cb8225120a346e03d802317a90af62eb804e80cf056415e8093012a019c46888e31892150468d40679a72020c0428067057a024c04a8d331a6e30ec0ae8d2a9a73020c0428067057a024c04a8d331a6e057c0ae8d29995e34a269bccff129a15044cc4d3382be05740ad8067195e343c1468d329a6b271420788c69a6733d44c04d31989226da697c943127e112c624893c9a5b24cc2a0893e857b019c0ac80850106164415e8d2d11ba2e5467f8d1a9a5b0af40338caf010a020c0ae815f1a4e33fc2c88d27172a34a4695cd2b051a33ea695c28d130934a649c86438c86250a693c93b051a25e2692c123016a0a344594d23800a0132690c8c1089622e268fc32f064916ee35685ba9a3b16f41ca894692ab33e44aa4bcf8b222f3a681c5bd0896250a15ec2bd1a060574678ccf519e1255649c822313090af668182bd00ce32bc0b38939130a255467dc51b12f525560338caf12aa052c68182bd130a24e4111807b010a020c2c8838519f60ba44bb4ce799ce0a346764d15867a0132681c067195e345415e8d03051a346e0338caf02b234665b688ec9a2f01f40344d1582b6057c687c8ab1a0b103c4a14cf9844233e267dc5ed0d5a195c16b8019066e16c418e4955857a0e641cb815f13890af64aa80850b22150415e839107160e044d342bd92aa021404185410a7613740338caf0296164467d82bd128a26ec110833d00f617b4356865707020c7416f89ae857b33ec04280830a7613740338caf0b220d0c15e8d05063a103c16b82df070a056c45c4d058296195c35685ed00f608840ad85f3881e22aa15ec0850296019c65780830a76137467d83431a0a25542a0815f128626dc11083bb00f6125c2f9865d0b220c7416f848b057934162c886690cd61ab431f86570be60c7403d82d705be08841c2893c99f733c40ae815b19eb103c4594cf182be05744c04cad995a0eea601cc0312d9324e2eb866892ab019c0428083192625544a5816702d6219c456895319fe103c4a6495580ce324c04280830b222554618895719fe25341c88381129d25560338caf192624cc04280830b2225544a68b95129e33fc672c51b12ad25560338caf192624cc110814b00f617b43568657010a16444aa834319e20c7416b82df19c933c6042808309ba137c6824c9380ce052c0428083192614ec26e84f919ea086c0ad815f19e233ec68388c59386103c4624d078686311267dc15900ce32bc46e828d127533de61d899499e302142c88cf1133a0e4c67d4cf1810a16441cb839119e133d60af8c9300ce0214041853b09f2056c0ae8cf3916633be4bc840f1301324e0338caf10ce324c0af8067195e33bc0ac85a917a63442677c15900ce32bc67342bd810a16444d68b95070a267416b82e9057933b62d4894299d72e544d64c9382be261449c898102b622cc28d8cf6983f307c4d28391136132462f4807a985b340410d893880cf056c0334c1b810a020c29d85910ac6156c2a08503136e2e541c489ac9817233c5f4c1930be123e62c88393072e30b2429c59107260e5c4bd8795972a25e22f2c5e5044e08a448d45e5926208944c242e591f226b215eccf3131d05be2d4893880cf057c033814b010622a4460816f19da0b9445581e700320af446382270bca17c4049808d10a622b22f2c08509ba139c19688b6857b019c0af88c1010a020c4548ced02de052c29d84dd0bca17c411282bc8be32fa40e042e580ce057c4608ced115205bc0a580850106))) (q (q (ReplayFast.packedGroup 6 0x19c2f485eb0bda195c35e86bf0d5a1374332860b0c02074c12f826d0776125c169818b026e333469288aa8f83260411089428caf17b435686571a963524482897a8bbf2fcc2ef47959a82250a3bdcc2700f5195610f8be08bbf047c03385910bbe19544be80ab0f820e1c2a08c870ef61e523e0c5df0caa25f403385910f822d944c047c18bbe19544be80ab023e019c2c881510f8215044c2877b12f22e544bd808904562e2a3bdc985123616442b1855b0632139c2838089045624e412481d90ef51f062ef865512fa246c1ce839f074625ec4bc85e5130a0b7c273807b0bda1ab432b831d0686260a32ac5df00ce164432a8387092a1f0261fc591070e0e0460f47c18b221f045e889c507320e546758d8e8f830e1c2c88d69172a15044db8393134d195632a85df1872047c2c885630ab6021c1d083ab075e0e9c6b38d7b1246269c28384e70a360a846b087c1111709340f14655829e177c32a888b0bca30fc03d4c458b5226dc4a180ab10d930fe0338d97051a16a45ea89429117019c11885411b36248c49f8225032634fa32ac5df0caa17944458d8f073e26be4db85a91379222e6ca814f00f617b43568619010e222c273828d055216a44a18c3f038d222e0a78d9700f519560a785df07520e8c1d689a71246266416f822500f617b435686570caa0c741a189ba8cab138c4dd45df9116177c1c38c388bbf177c48d888b00ce164424a811f07560ebc1d38979130a25ec27382df0caa352a2efc88b00ce177c1c3838b071e0e246b68bce8bbf222c03385910bbe1252436c22b0111177e0a7888b07560ebc2f2807b0bd21af433285df195a247a2efc14f00f617ac35f86610bd21af42ef83a70756021c08f89af067a35ac4ca837b0a36001443649af829e01ec2f586bf0cc217a435e85d3075e0eac1d3811f135e2654691837a935f0a340a7807b1a62139c622488b823e16444458ce71b2226bc4c0891b12f205445ca897b1b3a179403d85e90bd61af435f85d30cc20dec16b8d1f1a45367603382311b36260c49c8355043e2eea6c8c591071a0e2417249af99ce222c4d785e51b22363a6ccc0a7011136462c88b95029e01ec6c88d9d051a17ac35f8661023e36646984d9d865e0b5c1924d919b220a342f586bf0cc2047c0338bd506f616f25eac22b1b3526be03385911ad208c429d8b9509ba366c5ea89af051a244a4d7c14f023e089403d85eb0d7e19845dd835506f626ba6a9c07b0bd21af42e9804f000617c25eac14f000a354c496835512262f54110807a9b37078c6c9c24f0111354e005814f044a17c2673c88b023e164404383871aa626044bc8151172a0eb44bd85e5130a01ec2f485eb0d7a1afc2ef866106f600145c58ce103c6339c4344d53870e222c08f8591029e354c2f2807b0bd61afc3308d8f172a365c6c98d998b520dec4d64d939116047c6a98387029e179403d8d8f1b2a364c19785ed0d5a186416b800b0652137415481c69b2f0a346984d95925216a44984d938bd21af43328387076d36462f486bd0ba6348a6c7c99d0b5226926a9c14f070e021c1d483ad132a247c112807b0bd217ac35e86bf0bbe19841bd8005051a21b649d8ce103c621b4673c1e900c1222e18c838b067a222c6b485e519ce26040a88d8e99cf0c644458d690236019c05380890456339a42ec91319c2217263bcd531359222e19e838b1116260448d815118ee17946c7c07b0bd21af43328483077531de1c5811f075225ec16f86551a96138c4c146558caa249e35f866106f5228e4348ce11271222e19e838b029e249c2f2807b0bd217b435e86ad0ba6195c63b80f1009a00140108d491146139c4454d1b802e0e0a63bc14f010e046c6738d351a36079c207818d1a5e22a2493c14f071631dc03d82251252103c20488a901fa249a63bc14f067a0e2c2f486bd0ba619941dd804d0002120c63b48c5918a138c494840f115124160a782df051a24126bfc59116cd047e08f859100ce35fc24a4d898b2236226c6c5630ab608546994d8b85ae0b7c6c089a69b132d9c4be4d8784ea0ae26c2c09d1af1360e2c88b6717e625f26c0c591070935fe08f83af074235426bec21d044e2452333c01f00be178435f8667195935ee1d083ab133135e611680889aef16445b389509aeb16445b38d7390ea338449f4d71928e338443f4d698ac6156c6b44d6f86920ed267fc23b19fd35b62b1855b046214ec62685029ad70eac1d789a493570d0419e89ab0942269a6b4c2311a65359e1d083af137932b62c88cac9acb16441d383809873019c61c4cad867a32b2478c5e90d7a174c0f381971a1623c26b1c0670b22139c24a808703ce06342f84d618452053c03d85ed0d5a195c0338591127a244c6b08bc312753586033859109ce352c5b2893e9a6317a435e85d31a162442003c261000d3086601899512760e2469c899898070c641c8838b127a34e44d34be38436089448a498f8b2e08dc090854c83e7164403381f2920b0c6449e8d39120913962c881f3875e125208fc591023e121c0f98b95133a13944c7828d1302300c5f18c209807271460182230732064c697c4e70be1263e04a8d3089cb047c24389c50b2207cc5ca899d0732250c6578929044e139c4c78d411302053c272498f890e250c0f980931a5e08ac4a944e589ca16445ca8c451339) (ReplayFast.packedGroup 6 0x21fe604887e83bb064c13081dc918b251c273891290eb01e4429c8ed0fb316a447445bd80ce08c443a823100ce16f46cc45c9844a302a2dec54100f216f43ec85c88b7b01e41d7816f075a0e1c2a0885d0462019c2c885bd11ba08845ed813500f622dc05685ed0d5a1804072885304c2247a3ecc079075e0ea43ec88c5195e01e41d7816f070e150442e823100ce16444788bdb026a00540e784dd023e088468748f1918a32bc03c83af02de0e1c2a0885d119e088409048c580f20ebc1d487d900f20ebc0b783870462019c2c888f117b604d400a81e7118a08841128912918b150442e88c5023d23c603c83af02de0e1c2a0885d119a089408f88bd89c623aa43acd9900f232641d783ad19dd217603c8067011a025443a8c0911c5214e03c80670b2223745ed8135116e005405680e504be32aa3ecc8df135a2f6c20788b88f2b029c6bc477f8ca6174a1cbc07900ce164446b839712711726471895517b6103c45e45bd80f2019c2c888dd072e24ea29ac07900ce164446f893d072f30dc09a416f82a6055c4608bdb11d1048619e8bba823f17246a5407980ce047c03c808b01260254090816f12a231244e081f3037630ec645894c83e708f463d416f97e604860f980790126023404a812102de0e5c4c28c4919f50e5e14681f284d703ec14141f380f2024c04a812103e635dc4a589570b52254a0f9c079011a02540908d75114634a403c808d10ba02546ba81211ae2019c622811f00f2024c0468095024205bc2b1855b073e141c6c784e703e616a41a189c283e716441de87d8824301e404a809300ce07cc1d1854119b604820f9c079012a0234049816f92a225f41468d7280f3047c033816f04d60e1c03c81f30efe06ec43383970b7a0e6462185351a391dfe4a281f384d60e1c033859103e6214c24a898083e70a340f9475d85421dfa0f9c26b00ce07cc5e885bd0be60e641ca8bcf05cb164417245f38b222f922dec26b17a616444de8395187e2e544d343979862255a0f9c26b02de019c2dc83970b7a0e4c0f98942872f0e5c6018d65128516e61c3898e824325444998237024109ae0b7811f129224144bb81bb10ce17cc1358535809216442b1855b0a62076428d85350eb909ae0b7890512ee219c2f981bb12922f4c08f811b00ce16442b1855b123609ac62189130a621d7428383190b7a314460c85b900f509ae5e98949120a246c0b7897710ce17cc0dd83a104d601ec0a8879484d7019c48280870572097c15a82bb17a6252448d839f074205bc4bb88670be609ac2ef88f0923724fc11a891a92ef24144a2c16f00ce08f469d892387463552171c23d0572097c15a82bb05c5246e03382b904be0ad415d893f195e2f9c0f3892303d2063410c8c00920b246c5e98bd9129205bc4828caf185a08ec4a2828d12fa0e8c29d8cff09ba25e46838982928b08ec657893f074614ec67f84dd1276341c4a2492798d624c2482c905123705bc63048f1810e23c2482cbd317b205bc48289271a0201ec2f486bd0ba6309c14689791236064c69e8b6b12ee32044c14c8d80f617b435686190bd21af43108c8c984f2f4c5ec816f124e340403d85e90d7a18844a48c2712f9249e5e98bd9120a249c0b78067195a263c49c4cad97a62f644a4821b00f617a435e8621184f0a841234bd9829e36243054905920a05bc680894900f62f64146891a97b317b435686190bd21af43108c3d09c6091c1508982920b0c644a48bd9074634e46c68939029e24141a1894497b325245e98923127e25f4112823703c6053c0f48bd892932f4c0b7811f00ce2544613894912ae30ec4a68c1d19170e7c621851b1265310e11a81209877219c48a89570b22158c2ad831909ce141c3ae4949984e2f4c0b7895100ce0e8c11e8121057214ec499825f09ba252469b89151afe087c4a981510ef52526033823d074614ec15c85630ab60c6428182691291309e0b78c6117a605bc4a883a31296019c4c7828d126530762c88c1c97b30a845ec4bd382de0ecc69d490580f617b435686190bd21af431085d3122624e40278003191606fa330c953081e22b22f9c5e51afa06ea2efc08703ce078c0c681e9180105be03382410bbe32bc116816f070e17cc4828d3717a626141ca8d5b0cc12f4e5e8806717a62f3e6268c3e920b17cc1c3822d06320e443308d5d0a82307a330cc3b134d17ce1c3838b071e0e245e78cff19ed05be2f9816f029e2fcc6c1860a82df2fcc33085f30bbe08b4657824100ce309c69b8c43120a0a340b74c439ab625f20b7c16f128d309e5b2828d12fa0e7c4bc4b8b924e26f41cf89a496cb24fc1cf893a924f0e8c1d689988cc32fcc2f985df045a32bc03389270cc2090429d85411a5a13744be8d8b137608841a18c4292ab0ebc1d189b6924f17cc2ef822d195e047c03389270cc32554330893912fa26146ae8cfa8cc301ec14685eb0d7e19842f985df045a32bc08f8067127e357432b893c924f0ea41d189a712fa24fc16f822100f6249c2f54905995e019c2c8849517a517ce2f985df045a019c6cc45f397e617cc3e0c3b31aa1195e16f837a8be7177c65783af075a182c2f98d268c17053c0a889808be717cc2ef8caf126e0a344ad45f387520ebc04085df045a32bc305807b0a6e074c13687c10be6088467a460b8bbe0cf41168caf023e)) (q (ReplayFast.packedGroup 6 0x22f461e411f823e0504657887117b6246c08f8141195e21c42c88067026a02e40568017002a0b9442e8bdb19f204842de89951172225c01085ef00f60e1c5e88495135917be2f485ed0d7a1ab42e98601009a0394197825f0bdd16f608f8141195e21c42c88067026a02e40568017002a0b9442e8bdb19f204842de807b070e0e4c1ca8bde8b7b32bc2f485ed0d7a1ab42e986010b7a146c49d888f18e2008412f804d065e17be0e68087064916f62f486bd0ba630120a0c121023e0b9403c80670b2217942de8bdb0282054c0b78bc3116d0506172811f024217942de885d17b6220c08f85e505ca04842de8bdb10ba16440338135002a02b40a085ef0c3a0e4c1ca83890be626f230ecc830b22019c09a80ad10ba2f6c03d85ed0d5a180430e88ad0a6a24522f7c5ef1872249a2dec07900ce23b443888d111be23741ca85bd189a05ba2dec09300f617a435e85d30c42024c2de801503ca07a412245bd80f2342c02588cb003a00940cb801b05ce236a090c11f05ca0484657887117b6217448d88710b22019c09a80b919f20c6460f87c10b7a225c010807b0bd21af42e9804d067a26ac4a284908b7b1644033849519f201ec2f486bd0ba61644033813501722fbc09b83a1128a16f4333851b10fd1f064388bdb0f82214c682851b1a69214e48288c68f8322e4330c40f13590e5e4a78ce51265048608f82e500f21794090839702de21840ee8944872f0b9408f85e5024216440338135015a00545ed885d0282125408f85e505ca04845ed885d0b22019c09a8015015a0504429811f05ca17940908bdb10ba0c6460f83970cc2320c30ec1e917ad0e5e0908bdb10ba16440338135002a02b40a08319183e1f0432189270326316c2f84141810e079c47841218632307c03c85910b2e23b443888cd0242308c0b7412180f223440498d630fb1047e1728067023e0e5c08f8861023e019c2c8849505ca047c44a885d17c604840a0892918ce3052090c2e5023e048444a8bdb00ce21742c8813511d608dc00b8be3113622a419688630326137469e8c3d07261874460868304c230ca475c06711cf165c04480a90a9922a600388b69137001c455489597c601e40338591119a125403c8067131e233c468809302de23a447c8c8c8243047c172806702420e5e69d823b1aa9048608f812117b62184172885d17c60e5c11b87c111072484431c0071171218603c80670b2212540b7485d80ce302443147c185be0e445f1806717b601ec2f485eb0bda1af435f86ad0ba616dc30c87950f82214e63288a88f8316440338135017202b45ed8193001a0084441826117c11e562c88067026a02e462f888e872f0c642b1855b1a65048608f82e500f2164446888df0436048469d823b0a7613744758d4d16ce05ba090c2e500f223440338591092a01e4466821b02de23a46a288ea823f0b9403c80670b22021c1c383a3075e0eb442e816f072e04d400a80b903ce180c08f889500f617a435e85d318bd047e17280870b22019c1cb8135002a079c30180b900f20ebc0b783a30242073c26e811e8c0734046168932823f047c4dd89a71a9a25422dec85d111e24fc0108d148243164403382e5072e04d405c8079075e05bc1d1885d070e2f8c03d85e90d7a174c090885d18be226a090c38705ca2f8c03c83af02de0e8c42e8120872f01e41d7816f074621741d6838711a2238c47488dd04360cf403d85e90d7a19941dd8499081e239c452810311a90b9603c80670b2216f417288d71932261409a8c7d002e0e5c111851b12f62e541c28979070e0e741d3885d12fa260419e815519490e5e1728397045624e2172c0670f821e543e0807900ce164442982e5172a0e1446e801702690b9642985bd0bca1f0403385911296366424a822b00f205bc49385ef0b520b922f7c59100ce04d40568bdb072a146c48988ab04c2039430186a10bde01ec0468c0910c1249e03c816f0b22019c09a80ad17b627144938bd10c061a842f7894900f5252e0338bd510e1214e3e080670b2212542de87c100f2019c2c8894b070a005c5e28852929716f43e0806710ea366411586431296146c2d489ac92972f6c69a4949811a21fa438c0791a311f060338591010e1f044388caf12922e2c5b2851b129a26541cf89a69293021c2de8caf129216440338135002a073c2b1855b063213f24a4c07900ce238c4768d5d16d921c603c87c1128a05bc04385bd00ce16442f28871171625245ed8135002a02b40f38b650a36252c4a6cb951aba26624a5c8f110ba0e7c4ca494991c60e7c46e4945810e01e403385910742359c1d388e3134e04d428d801503ce24fa438c5bd0f82021c03388711aba26ba438c07902de16f42f2808700ce16444a28bdb026a005405681e711e20234321887f0a3630244384945870e021c03c88ed119a2db467081e710ae06340468d2e91e30e1c478807b0bda1ab430089270a36248429a88b8924f231c29a893091e30e1c48988ab04c201ec6148c70823f0cf404a8387023e225c0108ca48f8316f43e041dd810e16440338135002a079c0568bdb11e20e9c0ee891b82a6231c45c89058a3622aa0eeccf9012a0e1c0ee88c500f617b43568601124e139c463853584c203920eec095070e021c08f89b1124214d40ee88b891e30c642c88067026a005c1d983830761) (ReplayFast.packedGroup 6 0x21ec1728c1b125226dc11280910ef506ee08f815f0ace156c0b7828302820c642f6828d0b22244c68182610f15050608f814112f2056c67841418ab6047c0428d690ac6141c0418567037624844d88c5b02b605020ddc11f02be159c2ad816f0506047c0428d6903760b940b9875c82df056c08f4141850622e4130828d054224f44458784823f05bc08f88d711da050462687d88283047c0b788ed119a235c2b385630ab6141c46e84e702820a0c2dd88a48283047c0338140823f05bc08f822b0b2e17a408f81d70892228c66a88fd005205bc643897b0bca08ac0f3818d12f20b7c22688b3016a053400685b70d7e17ac03d840f012236244c0444d80ce1134415444982de047c1158597089217a62a285df815616d61cf8088889b047c11585e903cd11260a7816f023e08ac2b385630ab6141c2da8283089217ec2268921117226c462d85bb84c21e3a226c22b03c607a40f3855b0ac6141c0c681d7089a0aa4298878e889b231c4de8d711222269405a85ba889305bc63b816f029e156c2da856705060aa40ddc55b0ac6141c2c881bb1262247c494892d0896137c3cb41bb8b2206ec3cb89a11a6a26920ddc44b089a11240dd89c48b6b156c0b78c1f023e08ac0f3801503c607a46708cd50ace17bc2fd85df0b6917ee05585f3874202222f7c16f023e08ac0f385e903bb019c42585a9108505be08f822b03ce019c5ea83af075a05bc47488dd103217a420788a482df047c5ea83ad075e08ac0f3806702de20ac4c089790bd233d20b7c16f0a82047c11581e303d2079c6708cd503ae077461085b50bd217bc45c8661132917be0ee855b0ace0a0c67085410456079c0c681e303d233542f680b50bde112c126875c8bdf26dc4ce890d10f616ee16f80290122018400685bb0bc517b62c88d2105521e2a2f4c0150ace156c2efc0ff04f603ba2dac067103e20ec40e8811044a00a40488533989601820b7c5b511ae14cc0b745b58c1614ce62681dc85cb112c69082611251047e033811f024320ac088895a823f048408f828d1a31047e0908d190ace156c08f82830b2224e449e89131156251c13082e5178633b2172c9470b22158c2ad893b0a0e23143cb844d089206ee28c851516b5048608f80670462048440c80a305c622940ee88dd081e23a2090c11f03760b941d6823102420e5e051808885cb07741468cf2837708c40338823014606ec171c3ad011106ee45581dd18f1047e033811f028303e440c411f823e03e4090c067051a20aa08fc067189d01e6225896c80cf047c03c8067195e05042f48c0917ee048438a8c9f10b5048603c811f0bd2219c033814104722fbc15a82b902fe02241d78275024222b40aa89528283047c2da8079823e019c2c882e500f22f6c09a8017070a021c62e407985ca0504090807100ea047c03c80670b22233446881bb119e08d415a82b903ce0aec12f80190bbe0e120ddc14100f22344466859105ca2e5446e8377024201dc0388075023e0b8c0dd8c55187a1714624833d11c50b8e090807100ea047c03382e285cb047c033859105ca04d400a8c350b220b940338135001e00540a0811f0a660e5c6048bf70e2a06cc42d45bd8d4217ea299c11f17b608f462e42e5828204840388075023e01e403388cd11a20b945f3823503ce07a415a82b9031a2ff2172c079024201c403a811f00ce21c417188ce83bb0ebc6b44121823e077417281210bd2353c43342e58a66047a090c1dd00ce16440908135002e0e1404382e4824307740a08591172a047c03c88cd11ba234410c812103760e642738beb1815077608f81dd0a6714cc5f9885c83bb047c0ee806704720ad465785bd185e047c03c88cf042e32ca2dec11f03ba019c11c82b50b2216f45f78135015a05fc044838700f6047c03382390572097c2f686ad0c02039408f806704720ae41348079192d17a65f9811e8b7b047c0ee85b580ce08e415c826900f223520eec11f0ace156c0ee853317b621746648c85059209fa299c093023e01e465941dd823e077410a853317b63172299c11f00ce085415a8079119a086464788d083bb077408f85b50a6606ea2dac1dd070e019c08f8141047a239a0eec141023e07741728235047a0e5c0dd807b0bd21af42e987950a3616d449042e597b6317408f41dd828201e446888df119a07741c9838911d235fc47141dd80f2047c033807b17d617b443888cf0d5a08f430c8c568283047c03c80670ace156c11782b505720b2464a827e823f01e408f88d70b22019c09a80b911262fbc09b82e510ba31f462f85d50d7e1784604805f10d1047e172807900ce164408f8141195e180c6a781dd0b222e5403c80670b2e16f446e8135002e31a22dec59100ce17bc2de8d1b026916f603c80670b2222942de840f092a23a22f7c07917b623444768093073201ec2f486bd0ba616f46c082e911b6009419b804c8b7b165c5c641418b22047c03c8067028207765fa816e82830b945f18591023e2e541bb80790282307446e891f01262f6c454414185ca047c5f181210b22019c0a08135002e0e140ee839d074e26ba0a0cbe302420ddc03c88ed11a2233462a8399012605046c082e911b60cdc6a94141874e21d2090c591172a01e403383a91a86360400b82e9178a236c46888dd119a233c01283370126013c2e986bd0c2e)))) (q (q (ReplayFast.packedGroup 6 0x6040b88088916f036c20048b3994e1602458c24d0a9122b60cb81e08d67329c2c2468199961a0435985849157026c04448a9801e06ca452c2e706b60c92451c03f00d1226e0a6889a906f02a441b489b82a2053c531488f85be0d0c3bf448d8756056444784550302123244bc15f015217ca44ac5730371224e012809319f91dfe18e877f0099223e22a8b4c8a6b054c29a488b812200ac0304883825a04c4062845890ff174c027487b807e01aa29fc53f0b4d13d61d0849289df13bc27a856e90eb168c2a2462388f2169a179c2f305e215ba30ac6150b85170613086230b8121c616885a690d30e7c1934867845e029c166825290c7063c68582b3037d21860b380889087007c1a4884290bb0d4c42dc04d10af177433583ba90a704e402f484b85920aba423c23104a5210e40f804c8a87150c2d3483f84a620ee04383c6906f12940c54833807601a2417c09d007a20ba2fdc22f02d617ea417c20100d520a60b588289057011418741f382ce07ca414c23d16f52096173882387560c9240fc5d518b2017a40ec0431a1920661cf8324840f0e7c1e34205840e08142d3481785ce0c3a409c5710b4d20462d1854c8fb30fac06945bd8b7a16fa3e0c2e706591e5e01e8068891f0eb4247462b8b8e18aa3cac2d906391dee1cf832c8ebb00cc034420d87821532104c20d0b460822367c09f00d11b2e15d82ae8d9301742f185d700951b1604f806a8d870b9c18945958b2a191c1604145828a051c2d342ed85da0bac2b746bf82a2197a24ac03d09291af61c783b6850302a41e3427984f2158414046b580862dda356c0951add1aa62b88b7e8d4b0e2c6a446a380ce23d2350c04103651a761a98b868b1f15c42c7469b8d6a1aa233cc6b50cf118de35a86368d331b14352468b8d5a1a622fcc6ad0bf1197e35e8c908b671af42d946498d7a197a323c6490c8d18ce32486328d131a2c344467b8d1619ea338c68b0ce11a4e35186928d231a8c34845c78d9e171a31fc63f0d3919ae31f866a8ca318fc32846838d061a6a30ac6830c2919f6350867c8b6f1afc2db464b8d7e192a309c6bf0c25165636585948d571b242ca46a58d8616522a7c6ab0a9d171e352854e801b171c00645c38b8600322dfc5bf001916de2db800c8b6716cc00640b5816a301a26ac57309a910062ba840088b7164422d445d8b22117222cc59108b1134e2b984d289b715cc26d44d78ae6135a26cc57309b1101e2ba8406880715d420143ff8aea0ffa202c5750809162e2b8858a8b1b15c42c6445f8b22117a38ac37700f5199e0338c6c8ccb15dc5d5466185de2e0a321c03716e11886033884a8c3b019c421461980ce20fa30bc0671075182e03388368c13019c419460380ce20ba300c067104517be033881e8bdb019c40b45eb80ce20aa2f4c067108d178614a820a8b83053c1308ccc892b026c03443b98cca0ee20bbc15f092905be251813b82be124a090c6bd0c1101ee5f9807980f6258c03c807b12b501e603c8bdb00f605642b3855b04fa04846578591026a00540e6823b02ed048603c85670ab62f6c03d827d0242166416a816e80f7048403c8067022220dc415815917de04ec09b8c0917b6019c2c88825102e31bc40888130436054c01385e900ba178435f85eb0b8201ec41d839316ce210a2f4c06703d207b464188228243048403c859102b204d400a8cc51955179600b83148b77005c00783670625048603c8bdb0ace156c1418067024205645f78bdb0b7605ec0b745c980ce20a22ddc2d30222019c40f881704c206ea0bbc9370a3625ca0b7c8b10376098448c407982de01e44ad817700f30a3403c45b982b6022203cc07900ce32bc4118111126d13960ca81b8889b03a406341b7832a06da0eec3ad19fd01e603c816f91aa019c088881880f301e40b7417780ce04444154141846e14ea08fc03700b101e603c811f0b2e1644611814100ce17220a0c141023e019c0bb85bb108505de2b3855b08961134135875c8283047c2cc82d500f204440ee407980ce050403c85c88283165c08f8141046e079c00c85670ac6156c042815b0a760a0c2f2815f02b6019c40f884302ee205a03cc5970b32047c0a0823703c6079c0cb821301362f8c0a785b901120e8c1d784e50bd2044403c844c8bd308dc0f181e9182e2f5a2f2c54d16c2140a0a0c1410ace156c0ad8283051a057c0ad8913128622ac0bbc261054205da0a0c0670282172641b811112c516ee088896c89cb019c41285bb12a50b9607f82828283050427282e48b830e245d842e5851a0b922ddc44b022211362cc85670ab609ec16a875c85cb16442b3855b1286112c154811104f61e2a0a0c067051a208a08fc11f0282235c17288ed0b523442172c8cd044a237c0a580850106150429d88e309ba0e241728ce103ce215c0c6844885cb237c2a088e30712020c042853b09ba233403388190296172404882e510ad112604885f0828305040b742e582da00cc68b416f80ce04820a0c11f02be156c0b78141023e020c2b182e503ce00646a881dd09fe2d8a172c28d0c8505be08f814b010a020c2b3855b0a7613740b78921044a056c14188b9016a098417281930b82071a172c93d03c609340ddc2a10e3d05be08f80830ace156c0b78283037633840f1824d0eba057c2258083010a14ec26e85410296) (q (ReplayFast.packedGroup 6 0x33a42a649818796260412d48f1850e23c2649c9850b090fb62c286b10d1a18b449e83ed04b932462978544991f09042a54c8d96ee14042a58b7f1945322e291877697bf00640098bde990f02ac1294c85878215123bbc5250eed2f7e17a82e917bd320e2148999819e266263ecc7d0df211ac3f04c7d88d211b437e4c79873a12ba63bc5230f5930c61518c3098e3148c3f84c3f873a30fa637c39d06fd1aae24186aa98db0bbc635c3a506fd1a3e1b6803906e5133634784cc98d308f42a44c678a1a1d92282c5050b09319647e849a8d0f12743438580919f1064467411d823a0a4a62fc16305693176064825a98b733642c24c57854616b262ac16d0111314625c86a718652ebe1508583175e0a3a0d2c1a5032e1352627cbb30b59313617c84d282c3058405f812e933326642c2498193020fc2618c5cb04b52b1625d8ac38aee13f24f9cac3158a16a456045058a0a1ac234ec9f30d392cc661883f2900f1f5459888069897148c3e14c45802606e2621c5510b4d30fe1d48548987b0c6c274490d819e243261dc89f112216a44504c3982b20222619c6b10b050a4615082909863260412e4c2f86be1402616c15903152cc62988b3098530a2c4b34c0b88461aca44ac59b1129193616d864c8b8308942e04bd1814e302a5e7c0b117a12e7e0148bce971b2e345cf4c278122017a4a6c22f1299210e048884297c3007c668443188ea10c21bdc38906f512460b28490948705945f0493d8a4624f20b3c1671485308e15185ae921b11a44864963813e258a41bc15f106d30860468d58937716440998017026202141c2816300f111560b28454806700cc4dd4c1f89ce171260ec3ab1149306e06d8404983308b40e94c17802a003c0dc4c0b85a6062a3bfc56b0a0517163bf85c4937b064c4de4c0988ca11b437d4b8b88ea10025bfc57b097613f24f9cb7f13e51a765bf89ff0d3a280a5bfcb8b16fd1d7617d873a8d93007c3644455818a115204cc0990eb9301e1ea845a980b05944764c038ade0bb4600c4c30035271e4e385aa86f70b6c1bd4ba3833a2e8a364c08d0d9112461d3845709212ff6295825297ef08b40e74bf580260c925f7c465079a0fba5f5c465079a2f6a5f3c5ab17cb2d442c24be383b607025f0c457025d2f7e0d984d897b719bc1f74bd98abe2eaa5eac55f0ada0a0a57bc6190b4d2b9e2e485a6956f2bdc573851b156d232e208867b11952f4e46d830e97a3009c09c80d28c1b17e43064bcf83e201825e2c529135d2ec6319825c93d30cfc1a589e897530b3c2d34b9f973e2c5c1ab8b18973f0d341a78b2e971b0cdc1a1834116452e2e1a08343067a2cf25c3c21f187927de4fb833313e125ee4bd825a93b7043c4ed43b98cbe0ee25c1c7150c15260e232898296ff2dfc1a98355165d2dfe595835716592dee25a852309992dde25d84d48a0b18b412e45018a0a157428048e38ae6238a5a2c2a10b5d1dfe00580030efd2cd6129854c966714a42694aaf8a5a169a315c62b04b12ab6684824495570a74141464b8c960bf252bcaab081a295a554cb33155a2aa426f8aae96672d1459984e116692d1627184e716892dc615f8b6d8c8e1b5a5b2c5a708f20c3a5adc4730b4d2d5e08a858a969b12ec28148958b3e22522e2c5c5038129c60c782270381291623c83fe857b0af43344663802600645a584028c9b0e241bd82fd0c9a198a521c2391b0d28be1748384938b02c409c812288ab115409a49c3834207324e0c457172926f610f81c69377026402c49b787520bd41bf477b86e21dec1ba44cb896a132a4d8c15d126526be25d84d291bf1354269804511bd26b618083090035179600785e493570a8c16049a7886a236a037c03f00dd26964ea8a93066e2a522c6c43b0b1926860f88a2e933b15dc2c546ab8d5612724ccc6b10c5a096a218c43107fd26563488630931f1b1c12c49858d6218b412c4983879a0fc24c0c6330ce5225644a8210911f0e44447497b8c6625ea2e7c5850b9e1aea4bec01f009a333c6ac497b8d76160a4bcca71146a04e45214977846606740e7451f9902147c07246c1845a25b231dc52503b21b0431d828e8347068c0d2856e92e7085c64d496d832a073a4b1c6c5053201a24abc18f0b65255605382d304a5254e1c9865e92a308940ab8c46929f058c096494d814e252e0ae80889293029c4a3c15f011125161d6832a928728e40138a44927f2d5c2c1493d896a133a228cc9d08a124ee054809b14410abe11782ae927308bc129493799260eda355c6890d551f6601787d8926708d404445f7869a0fac02685f701a524c60618134925b011400d49298af615ba493c39909be0c72490c161017e03ba48fc163046a0aba035c09d00d5246e5d48644922b0aa4489c58516a216ba488c44116e924361e5841b07e124162418c89093a23f634486d491f311d42d348f588ea0ffa478c5790b1523b605c812c91d715a426948e987aa0ffa473c5290a99238e29485a6862f15c414c852b0b4d0c361868013062d237e174830e91bb2eac2ae84d491b711c41ea840091af0f5420248d5814e12bc0af8b7c91a315a426a84d3008a0bac18746858cde120c342849a919f0be41ff48cd860a2e7a465c6b90b09231e11a82b4918b1ac42c248c1897e12f400d48bd87aa116245cc2491b25060665882c082e3) (ReplayFast.packedGroup 6 0x2b7c61f4c4f853214a41878011036230fe10882130492079a31dc63b178a30fc181852916ee011425d8d391ae206cc0ca84191a6233f261fcbc90c7520fe1508c4f04b11e7e2c181818542060231dc17d0c751c7620f879e8c7718ec38e8d390832036c46d471d883a34e231dc17b1a7210646b8871d19ea18ea38ec71d0a5205ec6b78d69107d1c760bd8d391ae218ec20c8d0f0e3a15a445b471d8a5213544548135010602145f68c3e8c77109c64d8d590c761c7269cc17b0ea6161435d86471a721cbc590c5850d76191c358863d0c5a2c8269cc2050ed533a618183d708092bf629485850d6218b457e463b99d218ea590c2a1057e09640f5828e907f21d441f8d6e8c770a8431d4afd89b62b7e0d3825895631f9c23487f494f72c8457e49a19562268453d4adb958e2b6c2d48ade8d3f166403c86190d3e34f261fcb9b1a912f7e2948c3f17bd2c96234849e96432c842d48b24825304a469c4d6b8456078a5efcbdf06fd349e0438d26979314a45e44d599ad635466a88d589ae311e423b8d710a5235bc5e4cbc517922dda6b8c47702f614a441f8c97175905e601c8178973701f45cd4d6f96ca33642a34d6d99b22d926b5c801085210ac3a04bed81062fb241fc0ab107d35a666c88469acf14a426a4d278102094a613c02b184d06662b581991a4d35960b18134915300544544d6385d2006a6acc7751951354621487711951335e12682129837151c1df860a80d701ac0198147052e14a42b985a70b22172445882cb00f12efe6c0807890172d2c60d46c5890e120c40545cb8b960962310c27b02060a0a0fec239039d01ae0fe806b0a52335c01e81b3097e134a305c23d0a750b06141828a840b0a8416041fd80d62f1401985290ae60a64362820508ee34dc2b1859109b20e0c0fe8bbf0c16180428d8620840b018c0358529040a136a4fac33513e9335e0358d108e6711cc1ee81290e661cd668c845c8e6711cc22d812900351b1629484bd00d6134a093c12708b508161008b6482e31cd4240873280d714a42b9806b16ee1b1423b8cd7040208142a38cc302e11b162948d590d8a35426acc06b0a522ddc03181af0402356429b83c70a99358620e8c929abb15ec6adcd430add35662a583c7010e0e7c2808b7f03991e1e150878699af1b142a68c9719ad354643d809d0a9906ee15481ba8f8b01fc03e82b480d700fc3e2806b0f8a1b144734915890624526a1c2551aa12efe5df85a68d8b00fc3624cd980fe020429d47c58f8a08046a18cd91a09354612b801a9a9f0e841e34d438f8a080403182990a5215cc6a14d498a76152a6a1cd4316cb2d942a64d458476073a6a1cd370a8e2efe5df807896cb0f1c1d185468f0f0aa43c347fb89061fea3edc30f097a13523e2c03f0f8915261e385488f8b0a64294857309aa158c25e8b648f7711e45a5801b01b210023d2c14902da04d23d0c56d04f5109e3d087a50f76109c3e247a18fb610ac21487a08ff7121c3fd40bd8c6e1b4a05dc0bb017a15ba6a0c479022a10020bcc17900b131560bc8c549a7f057415a4d3d8212052269dc47308b12ece5d98c569a730f7422d4d3788ee169a69ac3ab06e51e7e212879e9a6706ac4c24d318abe22da697c2a3057d3006220866497cb1b4c62b48cf96da16b2348c2fb0f9d18c62608c008c572f9464444cf8356149c31583c90356096431886330d221aec26788cf0b091a06211868087db025c1db43e98a121d821f3c41f192509761f683e707d20972228c3cf090e11442d74d2d98462ece5d982589a53036c21d84009a4f134c692c04503652d4e5a98584973702141e34685884e1a145cd4d23888633c2690c03f029134764d684d29a3713542698bc9808a2f241874d0d9a1a117268cc3a706fd345e17c8b3289af12ec26b4cad8a522dda64dcc9b1959345617c8d118a52136a3b8c5250ee12fae0088019061d201e5f58806925315cc25d8928900f14943b947758a4a1dd2400c7590a1a1cf23edc7b5085a1e7a3e8c445100e200220ec41d0836108c688441d8fa2107c20e47d1900210943e8441d883a1f6a688c4210fa9343e23c80db02f221ec0a44d0d874e124a683c22510c53416174837e98cb31942d54d0388f2036c21c840698bb0f2462e4d018a52204a1fbc55f07ee2eaa67fc4870b5533f628184ff19f70eb41924b7198ae0a8c5b84c5d98ba10120cdc19b036533e617a84d299ef0ba41c14985930a160a67ac0db080d33ce21d8cf185122dd24c7c527131d0ee60ab83b899df0a8c6444ced83561c5a675c22d0a8d33a63f784630fe9263e0d5898e99cf15ec261856e99cb11e460d45078ad2157c2834ce18b42151266ec7ab08c61ea2396c50f0e59141e0e48506962b0d441a5833f162924f623883d507fe236c17480430621097612e893c99b710e42004cd9873a0ea42a54cd18fe211ac37f4ccf8f5611ac3764c038af6300a5efc52917bd33362948544995b32b43ef4ccb8a461f8a458c52907020e0c1ce83a911622f7a662c52b116132ce2a28cb197fa152a0b8c53902e124fe291893f099532b623187e08e1f06ac3874ca78a56151264fc5310b55231635388c4993b30fc1c04c9b88ca11a43f4468388862dd232dc6830cb532660088caa987b120c2d546eb88d21baa4cac4b90a6230f212ec99504b9325e66e854c992b))) (q (q (ReplayFast.packedGroup 6 0xd5c19785710aea07a46108dff1bfa262c0ba8444984317fc62c8c209bff15cc2ba830d10d536be6fd832f049e016400980391b5e20644c44daf865e37ec1278059002637fc1a58daf1366045c4b24dff903226e26fdcdfb068e0d141a489bf108a045c4b74dfd807e1b0a6fdc32f0ae615d4186899106aa0d44416898b022e25726fcc5730aea0c32229c16508a604c20ccc283033206d236ec46908d61b72387c70f0e6d37de1d08b9b092537d62a68df3814637c601c805896570d1c59547e588da1f92475c35909a50fc61e5841f07e110c618288eb08612db65b68c229bdf08846124ded8aee18ba6f5c1cd09fd37a62b0856b09f9144e00f85131b7618fc2ee4de7811a25f25abcb5717551dfe2b0877e9bcb04445ba4de397fa1512377c7b508d61bba6f0c211013a01a2467c2a1119e08126efc0cb04b5338667084ae9a13342412342c1814e15442ac8571129a0b4c6bc82c09bbb063c12c464b8c9617526edc28b12dd216e04a885a99db33b43af41978ae600dc0dc8197036a167c2cd80330c86083a6ecc5750ea9375e04a8c688d8715cc2ba86c29bab16742cd88d49ba72b9c2a248d58782235410646df819e1b7a36cc0cf0db137461e1854c9b9f14e44914dcd8af60a0a149c1d90525372e63c8c190a8d018e03182128c4715d414c86229a1714b426a4ae7875e2b9a601cd431805090e1218d0a9b9315d42c884710b4d371e24085aa974311fc5d04d7f88f235fa5dfcbbf05d201e26e2c04307fd0a3e154828e9b8711e42024dc1846e248a6dfcac909c62a426dec22503891e862af87a08f0b0aa43c24c1f8732307a6ddc08d009d36e611b81e69b6f0e7c1954b6d96da26aa6dac0a9095d36ce23686989b6310cc5d54daf903236b60098058833700dc0cd4dab804601320d0c1d3039e09bc0d0405d803e01726d4c447025d090e68482429b4f24f422e4da589c617126d1c3591975368600f804c9b3f0e746824d9d825a366e00780170621365e10b82468bcf19442f34d95806e06e40d98d938a5a134a6c8c19d046607326c7c3a505de0cb2538c4e114e2187c31f85109b1b0ba468c45e18a56178263cc23b03a512262448c7908b1362e0498aad009d36261c483b69b0f011467e81c9036518ae211862a9b0715a422d845d05ea34626bfcb4b07fd35f60228d629af7107c6a0cd410b0935de2258a6c9aeb139c2708ae29ae705640964bf182ba2fc2364c1230d92013205fc0bf148517de01085f6858f0b1c2d34c0788e2301a1e9c0af07a6104a45bc479116d35c61bf845e9adf322c3594cdb88f2036c66d4d61879610426adc439153535661828b32817b315c05e8b9c90ff18b42e3869908c231722e7c02312ae21fa132c5cf04c93526295824d0a8d35063588d3d8cde2e62698c57b052215ac1414d298a52343e18289ae992b13e46a24c7f88f234a2265c52309952e7e0478b9e825311cc09446c58a5a1b12474c47111d131a61a48c7e8937126c47e85ae97f713041924bf9819e096a5aec43517152bde1178c6895cf08c44a4449d88d61272558cc950a8927d65c689ed13ea280a342c4690d09202e074827e900f14e42a547db8abe15840634303897a0c0c26946cd8fb6136a364cbf90ba918ee27b856e8a930f341f944278d62201c3b842918af6140a0bcc549041d01ae31d84270d9a2f14185852916ee06bc4058303097615cc0bc85c900d605262bd8b4b1ab501ae21386cd178a11e431d829900d6036c0bc817b061614a45bb81af10160524158811b034e07a409b86c905520a4438f480b81b62d2c6a046cd8c7601ac14c86cd1a6206bc21381b108f2202a366c4270c760a6403585290ae60c0c3668d370b222fec3fac38300f11b36366817b0c760a64213852900d611e418186c506162d2c00d80d9029202fc6a087f5010e0924140820f0282152a3facc5f039e09e2366c17b084e0a2c0bc85c908f215cc2948b5d0c751b1625f81af09a91a7e657854909fd06960d281e68a9314e40f34427884e12ec29488df178a18ec5bb81b1061e0b9c4688b97035e0a640bd806b0ae615240be8d3d041e190c57386c5083a1a7a2a4c427097614a45e2863b16ee06c418782e7035e069c14c81e902f601ac09b84770a92092432186cd19462dfc3e8c53718a91b36281857b1ac23562362c28b0af6300c1338502826b056409a44278c760a640358529084e083c109819702fa3522213c63b053201ac3e884271a6205f4321863b053214a457b44278482109c0bd847308ee1ec4362864185420afc36686408fa3109c31d82990a5215cc6878643035e2e5c0d88d63170634dc558830f05ce0be422287f50f9e1a741d985410d0a1f426acc28b05621e1c3644d0f8a5218ec03582991a1d2bde2b98445083a2bda213c17d084d34f666a81e700fe021c11b8d3c9a730e0403c442780d618ec14c84271a7206bc2948573088a10746a4820f0c862bda6a4ccd50a9134f61e3854a9a7314a4687c2110426343c26a4c4f897e359a364ca350d92275a213c63b00d60a646278d31035e069c0bd84770a52109c20e85490482316a2a4c20f03ce01fc04382370a91109e2138c929a6314a4108821309b2343e12484bf03cd33d606a844c989f313c23b85291ade090420e8c5a989f05ec23b863b053201ac29484270b0a1ac43168c4f0032) (ReplayFast.packedGroup 6 0x234c0ac86c2891321cc5f08137027223844a78159025e30b44b283b78b3a15442ac85710aae0a2c08a80fb050612246bc4201832e208404a8201049220e4364886b18d2177433583b7070e0e344a488788d93080440d86c8907320840f4809512f920860cb8820905b07a44be482184021b240fa8895104221cc4168c6f10dd20b62a0887d03ea146c42f482183d2379a364c20103d22164046819712f9112e1c684990b9d0806100882d08961b2419783491bfa23fa364c44b105a20e4100824f049214ac364813d02862324443802101620ecc2a283ad15ce013445585b9129a242c2e9814b114e23ec1c685fd0cbe0a9c07246c9889620b441c820103f223cc01885750492038444380210d92004441083ad15ce3254455890b11de01340a5838d043e304a410c8f3121e31b428d89028d93093c034444b905a0ecc41c8201009200c42ba824f12020cf4422844b06de1b243e9888701c300ec07047d38aea0cfa364c201049207e4479813d11920a34410444b867a08043e98903114604dc09e814315ce2324443890b0162008422581510d91211641683b3194d1f4e01f85730aea1f4a416c201049220b241cc20104920254416c9070a82243c44b890b0b5220865f888fa903707d444a85730aea011418a480f808603823e9c2e906291d6e3e987448203089c6a940318202041c01840b78e7a10a43a04031820200c4126824f0ae6305c47b8023016e22e41c380d50212062c4b38313892e0efc2e78964816f021408080b70172234c2b98c1711ee0054124894d02d322bc2a8855904fa25640e68917031e1702080c5590aae236408080fd0ae6305c018810111721d6c3b18387002e003c0b48907110e008440783870ae615c42ba831311fe0d244108c6882d300c408088b90eb61d8c1c385710aea008c0b4881b032e0134410c5dd0cd6344c222481b8062008c1c3880f865e1e8e49b804c82d3040445c875b049e14ac45d87a3132e103c0b489b48f470eb42a24763812a04544b2475b8ae215d41de83bf088904060808031009215cc60b80ad049a2424011861304be03a408c88bf00ea03945c285d9032e014203ac25f00ea01c40a9886312fe09a449246138ae230a2080c031049e09240808613011215642ab88d88c2715c42ba83bd077e1072080c4190ae6305c2ce80e7092e12bc4a483ab074e0e1c08080fb0bca221c44c80230b9d179601085cf132e103445d45cf812a2172080c419009215cc60b80ad002a046407481cd12ca23dc4af8961122e02541a982df0b9d039e2b880e71bb2107c3b140e78ae215d420d84230eb500c6127800f0c2601641268573182e15542a885710aea092429580310a8a040429b808901ce1e8c40785030bca0d741b1828b11ee25744b384c90eae107c3b3480f8a8a039c29b80150aa21564655894d022209f23d1c14b09ba0cbc05689b91bb6230c12f80e50c0e19742f284f9133e0e2c18e840d05b226fc1b489908bcb15442ac85571b9a09fc0b185bf8216031a080c2490a56093412786130062151400b81010b770eb41964101849209341278613006214ac2dd8117020204340b4896b115e103c4af45bb84920934127800f0c2600c402c85730aea17941b64031801e01642b980150aaa15442ba854106c216ec1de836b09fa02240e7814b01ce00c445a8987081a262a018c573182e02b401888a71212103448040318aaa154427e80310f46376c461899f1256097c07282d9031e2e142df47a389921e8c3e9c7d309c2138c4d147d3925e137c48e47a38ae61d92309c24d049e09243098839032e21144c48573182e206c00780170ae215d4120880f062620b426487a30fba1f4c20f8c5a901f03a42a88559077a253462a827d020e25d2309c5750ae617941d9824d131203a440a825f0ae6305c40d80ad0a5607a44168031108a15142648ae71082055407285ff18b2184c445880f03f220840c881ac931315c4145882682d315642ab8b7d02d2059406349758ab2155c36188d982b605640634849997a0eda361c18b087e3752250c5510ab203ac141433f8db21cf20cbc24f065e37ec0cb84a1067e26e44c48997068637c441c433f849a37ec0cb84a10d860cbc2aa85510ab2167c295854109fa21244c88987067e0d0c4c5882d022e00cc080883504fd21261978df8906b25dc36082108d8715c41458ddb12be25744b28343178e209a250c197065e15542a885710492093441a854109420a2c4ae86c316d600446f54835832e37ec19785730aea0c344c444a19b5e065c19784a1197620b2250c25f094220d412485df073e065c197824f10c2058c6ff8c211c0202d446c44a1906a0d5c2a08197065e093c2508cbb132512862b98575061a081c4c58975094216a44c64835832e0cbc2b98575061a26420cbc197069a0d3c4df8115032e0d3c4b741979bf60cbc2aa85510ab2167c126852b106a26e44228ddb0a82065c0198daf09fa08444cf8977066626fc08b810104fd20d62b8824d066a20d4145895f1b5e209a41ac34b066a37ec19785550aa215642cf852b106a265c418899b0a82045c0cb8033020213f413f8977042120d66fd832f049236bc41c8541073e20d4192801903ce225241ac84903f22084636851b1069376e2b88dda912b006400988949c03021465c4dff8ae615d418688b49843)) (q (ReplayFast.packedGroup 6 0x13ec2b7404f8d4a085400a81cd0d4a013c51482290f09013e02783af144a0eb450e86a5042a00540f38a13044228640b38821881e282a027c6a5042a005405a808903ce284c1108a19039e013c32d463b89e218ea352ca11043e284c10a8c368bff05542fec1f914150c4e27082270382187c33583128a0f15ec0e484fe838f005405a85ff09ba00640e38a11033a284c28d8c6b143d071e2838227071e0fb40c680b5188e31cc0e38261142e2864117884a8a0f05540a98a2514320eac4a641b784aa141c673400582a60fb400288270ba6175c32985fd01ca00244108a2903ba28741c586a50caa13740db482787da0134303c355144d00160a983ed000a000401180e5141e181c61586c10cba13743528a1d09f228a4410c38f0452311a3e9c23118f50c7630f8bff0cba174c18e800500a117060f58bd687db02540cb40b5832e289c1f68a1102b605640ae8a0b141a286413080b50b8218145c2800303b617643e984dd1b79206e2d0854c902b024c0cb4247843a091a3e9c04b00a202541a783431442286c5b58a1c816b056c0ac80b514151e162ce8a1887db057450c815f144a1e141f685a914511e160ae8a1902b228340ce828d14251e0e042807d06c62fd402c43ed992a287404181cd01d6282c20783ec8ec70e641c78395143a288450f875b86be19822f8c5f10cbe000c5ee44859266284c28d8c6d143d0c4e113838707560e7c1d28a251442287c1aa8095062612141dd43df881a045451142ed84e615bc17680c116960f7a365c3611b5a2d8a193c32f069e0c9c1738a1a8d9328942528492809f013c05089c8809f13e450e8a270116008c1a1804f0bb6029c3138a150d87085c2dc4243842e07ac36582428cd3103c2ff416982aa282c07c81691391196e50b8c11141d19561108c468c5324ec16bc38b07120e341c78a1d143e289451482d71b1d0ace15980528c270bb44964489942e09b4505420189c6289a0b4c4a1142a025c011804f0ba62ffc1008a110432063c24481bf1452097c1d783a9144a287c4a9815502a205a450542018942285404b8023009e176c31385d30ca6080426e861314520ebc512840f0812282c07e8a228c27285404b821d12ee09140f58a128403352c50f83a9040228a22ffc0ef1415179604a804e8b6f16dc18e44a1867a0ce425089c88b7307ac12245b78cb614422cfcc9900b116761348a168aaf198450e40b5816a28322a8c35d1be112865118117142d122604b8227067a307a1f6c15f1449077e10c85f117ae06340c981e903be284a080c4e102010ede0ab814f144a115c50642d782be0eac29c82d701110c4e1c48d5285af057c1d5818709250af602989c8800f001c50542018016289a0fcc0fb142d06de4bb8a12832f27240c8c111142d002e26f833b0716002c18e8c410321002e19d838b0016064633483ec80170b6450d800b000a087404b8191048a07a426f833b0bae31cc345804f038214444e48a11098a00e40db8a0f03d62e8c50941918676025c1c586250c523104335892707760b5c16f8483143e34645124169924228320a1c2a105521e0a097c2a10f09049e154878081cf11cc09340e1812a0af46c440318062039c097811501f620f440a840d081620c40708840825f00c441380e7849a039c09781130c2504be126857101ce0a2c07c88af081a102c4af896b01c3057c07040e78222039c089896681cf03e42a88559115e09f4206840b02ba257c4b580e1875622e203ac2d9124d00c6126857101c20a2c12f812f03f20804018859d0aa215641278249020e045407d80e7092e05d40be814317e20a0c6bc8387077e12bc1d585e5117e01d44bf89b3015e02546f789408287223444081431ae622120a1c25f016a18140ed828d02d1039e0708115020e050c073889c82d3224413486551111050e0708571049a03ec08a828b04be04bc0fc82010046093c0738941117e0644057807501ca17fc2db814317a230b40ae88e5051a25fa0a1c2d70ae615d4032831513160b6416d899b18da26a2070c12f03f20924126893501c204f40b688d3056a065a070c2010046093c124824d01c203f42dc815b12ce0e1c189818a81c315d4018812f01c207e449a82010092093c124824d0232050c256818b185a05744698169058300440344143915e012408c89650ec6050c0c58c2d02ba234c0cbc28d12b1050e251896b071a050c2e98196828725ac0aa865f081e0884111895f12b225c41d6894c81c3050c07041978ae615d46d58c69065e0c344ae412f8402008c018824f049a065c1608095009a174c2fe83b710ca045443b80e702fa15c4145825f01f604bc42880b510a90ede1608095032e20b2097c94f02b230b41db812e8583065c295859f0402069c108824f049a07a41608109020e03c42508489026e05f45f080e710ed12862a8855904fa3644457886512b2245c04682611a0d12260ae893303160efc6f388728583065c0188249049a07a41608899109a15040468be11b42228409b85d3106e227c1cd8489110a054432f822917e22242244c837129e30ea160c1970a56167c10081a7042200c4127824d03d212242ab824d0ae20a2c2a085550aa2167c124852b022a03ec25085df09fa20d4160875b118626fc206899e85830ef416044a182ba32bc250455790ca2f8409b81390fa6) (ReplayFast.packedGroup 6 0x27240fc800714320e3c4148a28818b02d403b8a1d02d228a41ca8a1f070e00740058a11043220540c889c903f2001c50c8933142613745c3866117fe174c062416981c2289400e800b1422086440a8191139207e400388291431038600e800b1422086440a8191139207e40038a19016a0e341cd8393144228a450f823d181d01de0b4807701c105a60058a11040206444e4801d043220541ef8a2681c300740058a11043206444e4881501c228a427383990be103860708a21003a002c50881911392205405a8a2709c60d0c6e08a1305662e1a070c01d0016284410c81911392205419e838b04021712056c1530bf9002e005823b003a323c0058233142608ec514801d102a06444e48a27015a283c361851b0c4a287c2eb8d9f1126286a056c01d0016289c0c889c90466284c10a8815009e06540568d7d1436224c2ed862703b20912056c00b0466284c11d81db1451002e05a800b1442303c50f80e1015a2872070c00b144202d42da40ad8016288405a80ad0be62892056c00b1442289c00e8191139202d404483a31452137c10e85ff1a99002e00e80b5144e022405682d7143a002c5148169075e0754512840f091102b6513801d076609040568535143902b626e819113920d5400e8815001628a41d484ee803b285400e8a2680e73644651821080930d24070401d8322272402780b5003a13740248a1104c201cc50e84df14520ebc1894073845a06444e482390159012600e80b509c2138c5148a1d04620b8a00ec229145206444e480b5009200745088501032621b40448a1300e608bc5c38a1918e62ffc2e98053032227241a783571436288c60e876312a2289200ec049045228a40c889c9016a35e400e8a1d1bd20d0c0e38a21073a0e8450f8a2505be08d432e85dd053e328c507802300a10a7e0c889c905be08d432e85dd068615ec1dd8050838f06444e48343009e213c42683ed064e283c65181950af6184c50d831d004a19742ee85e4803b08b402780b50bbe0e941918a21143e0a7c00e801b0392071a14fc191139208b405a85df053e2882024c191139202d415e8a1104c208b43608a0f00920c9c50e85df04722882193c1911392008c02780b5111e287c1d38313944a103c2448668857b08a45148191139202d4113819310da02245098073170e2ffc2e982bd143a0e641ef42bd8322272419382bc8327089c0c889c9070e01241ef8a1d0626064c5098cd5031e283a1efc3430b8901260c889c903f20122114c191139202d4114823114420f7c04444ef943e352c32e85dd05790f7e1d48a1f075a28746a5865d0bba0d541f682bc877706444e4804f109e213401280231436283c65181950c2609cc41042bd83220af21c2c0a50d950c761c583310f2905a61208a29075e28941f68387032a06745078a13042e05a42e042d7875a0e945148a1f039e0674165c51b142508e63608a0f004608e41d28a1f144e0a7e1aa80e0847308e405a808884db0eac196801905de287c4bb8d451426146c5144261816a35e411ccc1901562884002ca1704be09b41348a0b000a2862115c04f016a1034505827501dd077e40a85d700a5001e5058153000d012640a8a1507da288405a804900e6177c0ef8a1c80e7272440a8a1500e608c4116822b1452284450984e1170e08e450e8343063908e64e481f91416205450a822d142208bc50c8261046228a4270822b14262e1c5ff85d30c362e141f68a2100e203940008051065e0d3c65d8a1a846b0d0c493422981561f4a027c04f143a07e40efca0b07be285a0edc51b143d065e1d38457070905be5128a23075e05ba061ccaf142502b61cf8a20809f06444e480c309ba02b412f81f91416013c00b81db1422098450c8a17032e01c40aa814d144a28341d582cb123e284c0c981c117fe174c114419783b628440fc8a0b015a098450c804f018613740cb823504be02d450b81df109628520efc815032e030c26e81f9141602b413081df143108d61178235142a284c40a8be883b7065c056825f03f2282c00a8cab1b22073450a8a130472205450c815312e60a7c3138d96832f065c0ed8073070e005c11441db83b60b5c51041db802e0e1c0fc8a0b064a02b41af8a23081628940ed8a150c52176c31385d317fe01cc1c380c3015a02d404483bb142213e411c8a2914320a7c12343bb8186137405681f9141602d41308b87143224cc50941db83f2282c05a81da8187005c061832c83b717ec0558a191af2098450840c3873e28841f681f914160e1c1d58a2502aa013c32f85d3002e102c1948a2306b60d8c50d8c69139102b606183ab144a07e4505838702aa0e7c51083ed015a013c61240c3802e0c9419780c3170a17640c889c903b6285440a8052818b0d645138c811435030e19781f91416005c05a884f109a181450c878500e201dc0aa814d144a283406180c50d4a284419683bb09de24ec2428a288777013c00b80b5065a13740e2861f0cd60eec24b84928d4b08e4352478583f2282c05680e48c0b07e450580ad02a6039229ac4f90a95076e0fc8a0b015a1e14118822d045e08ac5148a111432284c51384e1137a076c30285348f0b02d46cc46a5816a02240fc8a0b002a213c4268155029a2894506848d0186059c0e744fb9126289a080c101144d08a668f8052844302d4242416789e6))))) (q (q (q (ReplayFast.packedGroup 6 0xae439f40058ad615845e28cad00d614a4185806909fe21d42a58d4300e6001215cc439064a19841d58435057217043f442b9887610e4330881919f60c941d585e5010210642f382b91682271c1a38355165237c450442b98872198419283ab0876206467d85e50652179c0428081010e17042ed84390ad615842b683e103ce17ec49885f3057217c42fc849b0bbe17fa2f8cca70bf90ae62e085fb083224c42f9856d07c20ae42ff849b0bf217f466285f08bff03f444d45fd90f6339403645fb9482146c52445f9947a146c51845f394de146c53b45f18b0a1abc5a7878b19de1ea22f3c5c10fdd179621c83250cc20eac2e084350bc3120c3f445df84e233f22edc0d701ba006a2cec0e918050ace23882b2802b00542ce459f8722195a27dc35f09f50af621c82bc8147028c2cf45d9849a17822e2c01f1b75170623888bc853f02a414f409f813e228a2dcc597198616441c085b580f6151a2d8c52b187d167600787328aaf143c633453585ce0bc420244fb873e0982277c4830fad128604d88a2893727143068bce891b01045da405d83da0172244c03f05d20c42242c237115901d619a807487df0ef42948537064232321f6c0df01b218c21efc22104250eee1e485691a2e0fba1dbc48309350e6e21d8bd918fd0e6629586228727120c5b6438391fa1272193c1cf0d8212fc26a431d9b461402128c251062714a46e842f58a5609341108cd685af15dc5628b4d16ee08ec5b442cb86ea1f041b942bd81ba0c1c20142bb9a92070429783b318c90ace4748d9f11790a962b98aae853f0e8c00342778aea23e20b4c29502d109be6dc820884db374c2a64261895a0a02123c2b1159d090e2198b74847300ac17e85e700bd08ce0c085848457002c27f422985423222110c1b5037214ac671421b8ad6095c12a89ad166504ce096813302ca11620fcc1f90e9d016e02d81ed13410806179832483f31d743a441df816217da00ec2950039076e01d86ce83ab0ea451741c7885222ca0e2c2f507050706295824d0a9906fe5698ab9051a29d20c9c52b0a9906461d3894682ff168c16a416f890620220b4c24d05a9055e5008a050b52278a080c21f17d1038618284030ad22cca069c5f901a5030e20c88b6816b076414740ad8a5e013e64782be809311e420083651b85008e14c801d8a563722005c56b0aba09ea003c23d129500160ca86c1036a34945e24003807e358a000c001000e029c50a821b143208745148219142207e45058003143a08ac207816e8007000410d8a19042e284c10e8a29043228442ce8b488003001c3148001003a176c31385d30ca600140018a1100162854011827104ee02b450e8049141e030c003808b0d850126003893b00fe013c427884d032a012450d85b1063902b600381f914160554512814d141a213c426826d091a059a011c007000207e4505814d141a00140018a1100162854045807f0322272402780b50046284c121865a8047253c0bf891e8003000c50881f91416001c0458191139230540008023184a283c12f80ac8007001c045800b142a038415d8d09003a000a070c005000e01fc05a82b4803b001c0fc8a0b12760554512808b032227246348053143612841a98a1d183a288a001c007011602040c889c90cbe311c60a85d318e6000c02981c1065e0c6c26e832b14390016003808b032227240fc8a0b1432054c002860f142100160028191139200740118a0f015b0654003807780fe073200ec1f9141628640a981911392001c0458c14800b286400e80051421012e2518490800b07e45058153000e022c0c889c90cbe174c03b80050096285427d8a1a80ef24ec003404b83f2282c0a981911392001c045804f109e213450b826704de012450780230c0e3292024c1950c2500160c88005139100760fc8a0b1432054c003808b0322183c4e4400b814e001e03b8a1d000e002c1d585ff1449002e03b8a1d003a002c50880070092282c0a98a19016a24cc5098219102a02b42e985db17fe189c5c382450b7213740f48a0f17960cb2024c04b144201dc50e801d0016284410c81911392013c05a80ef04be02b42e98bff037e071400184dd1b1e1f0450f8049143502b60258a2100ee28740c889c9003a20546eb805314360cbc65c400780962884003801d0016284410c8191139220540568a1b004a0d2465240ad800e01dc50e801d0016284410c881505ce02b462340c5865e1982056c0ad00ee287419484dd020102b60c889c9003a0cbc0ef404b800e01dc50e801d0016284410c81911392205405a839f0096289c0448237142602b46238be90bae13744498b6b143502b60258077143a0e7c05a8089047a02b450c404b8096287c5148077143a0e7c05a80c501c224cc16540c5820201dc50e80c509ba36da080c007003a002c50882190322272440a85f081c328641cf80b502ae1b22062ca2900ee28741cf8007003a002c50881911392205405a832f03be04043128485048e0a9450c404b801601dc50e801d1452012c50c8007142206444e48815018a0cbc08083b71729031603b8556809701dc50e839f0441001e03b8a1d003a002c50882190322272440a80b5070e07e40038a191266284c0708a2102d203145148b6b1436009402585d3144e2ffc2708b8681c30384512801d0016284410c88150322) (q (ReplayFast.packedGroup 6 0x37a41338661034608041d5848b09de09c6249816508b908062e08067894e2ada027c45304d215ec02782710396019c2bd82710aea13bc10084fd0916124c0b28d82840319841008bb700f1019e04083a11965013e22982690bca15ec2aa8419009e072c0e48067198632bc2fc84fd0982176c2b485e5057202042e08471073a10142a588751b360c4401f8d7d1a4e2ff410845f98b0a1abc33a8575063219840b385c10792129c20840678bca114c2aa804f083209a42bd84ef00ce13f4260837f0b820ae625382b880cf15d433083250402170429a80670226129c4ed404f8832161435d86470af6188414e804e8aab15ec134855508a607242fc8085010218e427e8569116e062a31cc08501020c8c1cf85db10ea04d40c545f989de166c27e832507ae17e22cdc5690982176c20044ef8b421de42a28b9b0d95114e134843508a5139604083bf1965114e13484ef0b3614dc272847502fa114c3be81768b3715ec2aa81cb09fa166c1eb82e711e913be23a856909821f7418888f489cb11d425784e50a7205d449144e588ea12bc1df87d30af615540e5880a894f13bc28782f189061d7a134c2690a5e1f2c40a8b5284d309a423e87cb094d09d6287874e84e3140427f83ab17f509a62bf82f1088a1f2c2f2857b0b0a1aec32384e5053a244c02781cb04e209d4134896914b6259c31c840f15c118e631c8200809f140427f84c11032013a272c2f109c900f6105803d041d13962bf84450f960c340fc8a7a85e31f2c178847d094f205448942f3883e1cf2178c57b0aaa072c25384c109fa0bc419184e505e609c413482b502ce203c3c185c885e715ec26084fd0aaa0c8c272866100f20bcc1338808894f15ec2aa81cb0bca166c27e85690f8e0a744078419094e16143e086bb0c8e05f415f82410a8e14ac40147c78af615540e5859b1bd21f1c40d827c8f8f1f1c07583c5077e022240dc57b0aaa072c08a880e902b0a842f2480f8fa633841df880b82ea02223e5c7cb0e75166e40c859b06491556280856109fe158c2aa84c104022064043859b810232ca272c4e50b36151c365803117d9200e645880290130c340fc8ada894f1684253854490071ac43a48c090d311f3629187cc8fbb371420040b78f9602da3eacc8b0d311f4e05383c5103636d23e5c50f08561d5a246c48d08091f1e07e8ce08f83317c22d47b98a72022220bc53706421402071c5850d5e19d45a7862b187a120c14e852f0ac2140418c8dcd01c6105a3d4c39f0401131e2438b44882b1acc2638d7a852315ec1e485690ada0a44141831901c61052382c46d08ca1c123cac25710151e2e12c891b1981036606c86568f0b03ac04447638906108c5f347099006320c38446f78ec61bda372c6e50f8d1df61ea8da68ef316842a344ef890e13ba240c48116d91da615082a90ef91d063a084630e7d133e25a84ce8ecf061c044476388ce1f223a3c6f708d61f2a399c07f16e519fe6dc820e826b11e446d8401080e0f641eb81350cfd1cb617c8c5d118919fe33f83108de3118c5d046ef927a1702372c46d0ded1b5628487448d231f5434887dc8d9f10ec5d546cb815635e2364c47111ad10ce6d884330abe2e2a311c52d0c4518a63148a628d8711d425746a5881e29a234fc62914c119fe0218d208cf71d1c3b3850b0ed110de2ae855f086e233233bc43901c119a625f819509a9197e31682590d4e069c2588d668c3f108c20f87788b1b00d402c44e58b3615120f5c1eb145501de01b819509ca016403f808112da01dc65c858c89a30cd4595417996462cbc1988b3c80ef00dc0ca84e500b201fc4b680770c8602940dc858d09a206cc01985fd02f10bb613983dd05d901de01b84e500b201fc4b681950c3e01da272c19509ca351401b81b917ee06cc296854680c30e241da8cbd00c1196e295820c8caf2d2c20246298c52103c2058b028c532c142068b0e8c4f176c2014613995e083a1eec5910ade0f6e1ee83db0035139627281950b1b00dc0dc84bb1b2913965e3819509ca2fdc6a2854a89cb184c27280570b1a15ec01b835d0c3e0c046a1811104fa0fbc003461f832a2dfc0dc458d978e065401b858d037203a44d6461b804e214a309cbc7032a163665181cd0476152a272c03709c90a1e14385790b1900f601e81b88c1f08640498b931b1518360498aad1125181e2c28b5118ad181637285090dc501de03b80588bbf2be46ba8a9e88ab14b42ef86c51359114e22a8c0508a610022ffc4090816297a2b0c5610ad613fa2fec5a3195a07fc2a645fb8b4a168c21f88d48bf30b9c1ff45f38142047a2f8c09f04dd179e57b82b48bbf177c26945e58e5a1cda2efc8c10362136a2b3c6c51a3914ce5cb880e8a3b0e24299449b8b46126a28cc6ef08da11a4378449b9172151a227c5310f710f3e3d389990dd90e0e1c18c2285730a8448941a38ad615842b3856d03461a7a099c13308b900162b5856108720ca4002819f19f9001615c8435087210ec192849b08320eac0438cfb10320c6400283cf198a0782002c2b9086a10e421d8004879f0f3c23f84110cee19fc353844f0a32147455d449b88320c64002849b079e11fc465449b88fe0f3c20887b10cf61b545a24005864a02041948cfb1032106418c83cf090e104433b86a7096a00143f842b988720c9433083ab0b82) (ReplayFast.packedGroup 6 0x11c142816902f615d42bd8005010e02141ce8cc30a6e0e841de839f03c613f40db84c10bb6019a002c0470312001402384ef038205ec0b3cc8b18fa1aca099c6df0ea900160238173008e001415581330a6e0b342a54133830a0222002c047050a15ec0998ba70a6e08ac0e4800501e2176c13e83231bd100162bd8047050a04cc5d385370a8a16840b381c102f635ac002820109fa198403388db1785019e0b88066800b15ec07e827d1bd214d400241718d923674603416788720c8410084fc8267204416a40b987aa11c409980b908b90596234874c81eb0a5417a406d855a0aac1084055891605dc043853709c901262ba859107aa15ba023c04702ba0122027c5ad0da21b5c34c8647057e1d8c6254049809e01b402380490a720ad2024c15d08720ad42bd81cb045e13fc3bc8200808f013c0368049008e14dc1f840478ab2072c0e480550a9610440e581c900aa152c2dc84390af60b1402384e509fa122c238820080ab10e41e08211091605941ea847108ba23a446d82bd01ae358a024c04f00da10e4024853700aa059c07580f50d1e0db469882ff177e0724278814882cf013c036804900aa14dc29c84390aea022402b837306ea0c7c0ee80f5060e2efc2ce80fb0f41015629c84390a7a150410882b3193a03ac03c80f51a620724278805516960b940a4405588720154183837081eb0c7c0ee8dcd0ada0af46a14049809e01b415c81cb01ea01f4659804f00da03d403e82b9039210e42bd816709fa15a4260820100920af431385a50ef2228c0dc850e82cf013c03680f5010a114c15c81c9039616e421c8575063e0d642ed862711d2101c2b6838108c21de40f3824102e20f4c0b3417182e2071432084230f5507162d4842318e22d7c0e2417182e216ac55d8b3b0da2145c34c4171919e05c20e2c4870f7903d615c81cb0b7210e42bd80f50a96011c27e837304020e5c23881c50761011e0e481cb063e0c8427985db117236141cb8149036a0c1c02342b98af613fc2b0856905060af4074863081eb15ec10881cb09fe14042b0822b0ad20a0c07a82b885ef004c1bf41939172064a172c2ff05ed01262b483ed00910ae66178359080505262ba8148845715ec115406d80da11f415c852f05c9143e2d88bec85cb13bc5f342b9809e0ae40e5806d05ca020404283bd0a9610565fe8b7c882301f46f142e580da0ae40e582e4857301b40278417082205ac15c853905890ae620882b9009e105c209c94d0a951046027841700da15641f8c53905cb057c162c76709250ae6027841700da0f0409d4211877a0f0c04440e59a7a1b42036c04f09de0ae407185850d5e19d4358825f00da31f43ea819304820b1417280e5079608444898153082503962c286b118fa0b1435786750cde0b9410880e4858b332c34c42118b0a1aec32385a909061acc15f8c4a80db01b465782c50572072c027857b02520fc40408537064221d42a584fd1a4e2ff4318805500ca0dbc0228210858b013c15c80e309de166c0c98241058a190439743f180da072c62a43b18a6e0c841d840e3887e038a15cc04f09de0f041de806d03960f0c044825f02da052c63e82e505720f4e2418c710d650b965a987630d660a8462542c5890e178215cc5850d5e19d4358866f18fa1d24072c3f107962e641e984110826039432c807481c7114c29b8ce080db01b4071829d0572152c297855485731f1414e84ef045e2ff4148cc9116a5038e027857b01c6015416282e504f5038e036804f0af6038c3bf862106e5038e15c8291048210542b6804f082e114c636845908c213bc2c286bb0c8e038c3598cc1189510562bd8d5685230ae427785850d5e19d40368291032631b46b7846108b10b163bf831f1a850ae6027806d082e114c27785590a5e168c1208c9b09de161435d86470d5e2d3c28782c5082a0ae22d1c1930b37326c6b745598af613fc2b0826b84d6002a2aac4ef16a5095608a80fd04fd039e211875480db013c20b83c300da001c2bd804f082e01b414e845309fe14042b48c6d0346326c073894d1ade08fe295854681cf107c66580e68347116422f8cc90ef1039e64d87fb18a501b602783c3082e15ec03685010efe14e43c2828280db013c1e183b3082e114c636806d0ada156412a8561034614bc29c853d0a82022411f855501ce116463e85a5007a35ba2aac5850d721a2464d86b319962c94638423f883e332c2aa80e718fa08fa2aacc9b0ba2143e3fd85aa847f1cc40abc2a10b2901b6027857b18da0d641af83610786105c229827b050603a407580f5011214e427f8569098618c42778157117206d4645804700da34ec0f2cc9b0d65055e10a823f03ca07a40ab44ef883e1d22229c3c1087e061c67081750f71059e18c81670792232a188c5a30a8d055e0ab8a7b0c1a27ca15cc7c31b8e1efa134c1dd1b99095e668850f0e8d013e1348453009e14bc29b83110ada095c12a82b908fa122c2498be708e2059420c87dd07fe358c22e42b9809e14bc2f282b908320a845a94311809e14bc22982690aea15ec188847d09162f9c2c883d508e21064100856e8623013c297845304d215d42bd82b908322f9c5a984a7053a16441ea863b0c410ae6027852f08a609a437784a70b562f9c36884250f9a1d0434c42018986166a027c45304d215d4027856d0ac2))) (q (q (ReplayFast.packedGroup 6 0x13542b5855d027e2d4c14e826a8207011c029857f000a01ac06a8529077e040c2a381190362049417c81491002058e09f8d40824b14a4269855d1182182c07482b882331b142f884da8207011c1df805302ea22e206ac0050a5223445e284bb0a66072c18f88df05ce2dfc29b80d511ce0f1440540d5800a2f141738b7f0a6e32b42bd8b4d00ee07fc4a6857b169a01e449482a504ce09cc254811880a700142948053000a14a4023857f00d62f2418f84bf034215742b580d5024a239c2a383c503e609ec2b183290292058c002852911a215cc68881a7033604fc0814125800a15fc0358bc9029204940b1c2f9027e09120a4c6e50a1a1f943714125800a011c2bf806b17920c7c06a83291a22069c321813f0292040e0818124829300140238bc9063e04fc06a8529097e0684005829d045e0a441e283bf10c104fe21282f2824b27d437286b30a0a1b643b840d58a5212fc0d0855d0ad607f414180d51836239a06ac2c9045e094c69383c51561014e00c801303661b32023c0470292001402980c7860a340a029c053034e039c649406d80da11a43a4406d82ca1d52029c0050292014c023852909b60c14073806d0602062c00a8c9b09aa12fc2ae8569043603a406a80c7024a04fc5588087039e058a09fc5850d721a241d9813f027a127c2d887750d6501b629484db09aa0c24142806c83471de412482108343073c6a28cea831714a426d8c4f1359011e0a480050a52011c087c30508720b92023c0e718fa011c029810f05f216143578b4f1a821d5461e8229089d043e0238053000a052408781a1010e25b4042821b0a5215cc26985690ac6157425e81a3031611520d1c3bd1a4e066c2a585bb06dd06860878085010e00140a4804700a6086c29484db09aa313c184855d1182073c0c5c0e902c70ad4141410f800a14a40a4805304a21b140878163034e011c10d8455034616143578b4f05f203a428280c9031606843ed828304be0a7464487548343005c1bf82f90236068409588b90926220c3bc8ab10282027c10741a184be1d5434087de831707fc0c5831082c725b44bb8d450d8201fc18882f0821f00140a4821b00a6094422a81a304fe0be407480170d8a31f402385290ae613542b485630aba0dfc0d082830a5213542b48455021e058c06341a1834225dc6a2822d0622082a087c5850d721a24358866f0192043c08583f505961d541d9849e84ff0524002825108aa03a40238053000a1b14176873304fd068e0a4800504a211540748017001e1b140238053043614a42b984d31a2215a42b1855d05660dfc1ac80c70346058c14141a383420da403f806882c7182c0b18131176e068a1b4c1a112ee351436080830936083a1acc10f02161dea128cc7d04a22bf40024323834e324a13fcd3f04f1097e63e8d40808f014c0a48005050a011c18280e7000a052463e8053050a011c13e825185f209166a087710d6503ae14282ad01d609e2036c2b301d22302023c27d04a2086c294857309a634442b485630aba12fc159819b008e01b415588610a8a0eb41b740538292001425d81cb07de315402941cb8af614e40e584fe80a700140a48d2900a6039e20f80e681770d7403b8b4c80df108c20f87b480a700140a483ef0a5226bc10d857b0ae612ec18480530d8a0f745178d290916159c0748c7d064632b4180806f01760f241ac85850d6219bc1dd87fb0d66145459c40bb9aba26ec2df861880df03a413f80770c3202ec08c4053800a05246948cad0a5226bc18483ef097615ec10d832f098a01bc0d98cdf031a19a42838b4d0a5e14e41ae836901d6022404580fb00a5070e3ba84290ee1014e2bd84dd04be09ec43385110d2e1a2c31f8bff0c4a17740e1805313a2272c4e9821703da09121b4cc7d1b9a0a745a9861f0b5a1b442928698864705240028d290a5226bc18484bb0af6086c2b9841906d20d6c5a68b7f039214bc4d683dd01d2122c191892907920d6664d82f90b0a2f9c3588bdb0ff50c8e2f68609081e187218fc529166620ac26a418b8e6633640c5853a85eb2e6c5dc42f18f2e083a176c733039d0ae6294856b05710b9618184d30ad212fc31342b38ad60aca0a4c14905ab1cec162c50d0ea10af626d84d506162302023c27b039e35141258046857312fc1418d450d82151a159c55d03f909f66a481c1053e05a20fec27f03fa09f212bc483093907f633481fc829315fc002806b0a522f146568045097615ec12b830319fa350c0e4814900362d2c2ed89bb0899095e02284bb0af615cc5f5830f11a2111420e82e7169a01dc30c89290d6a0bb41338118845702040c5c0850315078e17f87ba83bb11bc2d341c585e2120c1f441b788521d5a0bfc50907d210a43ac40b7816e1d7c6688c0a800b00140b8c0b70e9d059e60383a7017102de284875080cf155c36a85570e85011e0bf8546800b011c0c48005008e05dc0238d49191605ec023800500ce0aac15680b70af613f42b4806d053a059c0c282cd181e1de422c84a7036d059e23e81b6816f0e7c6aa4067808e00140b880471a9205ec0338005077a02dc0b34067800a019c14f804700ce0ab415580051aaa011c6a4800500ce01b414e839d0742170464584a702f606de12b8c5280cf0014023806702e205de29c8173124505c614082850456072c0b9821080cf) (ReplayFast.packedGroup 6 0x7f41098d910132040e0958a90806313bc05681030a5e00c40e08124828f36440e681950415040e0188ca70159038e2a580ad049207040028d91039a00641bf825105622b2c56a80b78a362aca018c0b702f602dc01880e3000a15fc14581b7015a0a6447185410d8a14ac6dc8147041d038e0568177016e0ef4071816d117100c605b817b006205c2071c23f015900c62bf8005051605dc05680b70532040c01885410b72150c23984ef02ca328c61780e282cb357c26e857f000a0a2c0bb832f04a20ac40718125159629fc1af8365072a2b2456382df099216da081c177015a02dc081852f09de049201ecdb9007904ae30789d6820713bc2958299078200142bf828b0256040c0f482510562038c55e89d715aa0d9410e860d158d04ae0f480050416364461785011b460d84073822e82070d8403b8500816f02b40bb80b700fa02041e18192816f001405b8085010e02b42958177077a070415b857f0516040c20c80e7190a2df41d6837301f209445688ac9081e2962081c177015a040c22a800f00d2001405b808700e6074c042852b077a070415b83870afe0a2c095849716fa10fc51b8aeb15362bbc5678091044a0ee2095c0b7015a05dc1de81c10455040e00280ad0a5605dc05b8073077a07041228275020610640bf865b190a09041d6836d05f235ec10d8ccb05462d7a081c0ad02ee02dc0028073077a070413a80ad0a5605dc0818c850a5e181c0b54073877a021c2958537082e152c43a81cd058201ca05dc2950a560bc42ec40b7815a05dc05b8165017605dc056852b0306039c0028177015a14ac0c185850d5e2d3c2bf828b0562115400b832d0d8a0744007825116a616bc6df852f08fa05bc1ed812b0a961de463784588257115400786c507b6005c45c812b1ae102ee0bb80ad017602dc0bb80ad08aa003c034800502ca32b40d3818b048207120c5c52b031614e412e83110c25062e2bf828b178a14ac0d2820f0bfa0d94073818a838b324c3c5806e82cb115400786c50a560a541268d4900d219fa05bc0ad0a5605dc05b818301ce071408181650dba0aea05bc0ad02ee02dc05dc65b08a6057c45c40b7817605dc056822d016d08be5798abf15b2276410e860c816f13bc2bf8005051602b4295817704a2038c5a9852f016e09042a58c2f1b22082c0ca803c816f09442778913000a161435d8647016e0afc1298483189502ee05d80ac845b00142bf82950516094415884ef16a62b3c2c2852f0d760c4443a8647048207fc1b282bf14fe2b1c264873683070f04558410384ea00140bf85850d5e2d3c081850904c61ca2081c16502fe15fc384860513321d62071c00504a2091a070c25f0fc502de0718d2f0a3102b60bb80b701c2031c07080b70a5202b40bb8103190a08340c18d6882df121c0b7410381ce01b408140e1815a05c205bc177015a02dc11683c111ce14a464281891ad102de11780ad02ee09cc20c80e1016d09d639b85090e7103866ac830501c212fc3508d10816f322c05b427384ce040a131c53118ad08be0738c7d020506de2b185c9178e2cca0bfc17f036e05961f4875e815b08bc0be8177015a05946948275000a0ac42bf81b504a20a2c53f842319d905960b585850d6218f414781d904e502d62948573174902b6277822f02fa05dc00282750562094405680050afe0a2c5a98585159e14bc3578c2f0c6a06f41318164815b09d41288b530b0a1ac435d863d0c8e02b4002862b0e2e02d43c0427582f608ba139c9150e2d09ae2a58ca30a0109a63d3846d0dd9038e071879108d61ba2133c74d08d61b6a12fc46d0dfd097629484bb0a0223ac2a5425389de1aca128c005037508be0bb822d0ae614a46948cad034e08bc002825118fa3214297820d07ce1be423084670fbe16445d985a705a21e9a128c78908da1b9a122c74908da1b6a117c71104b21494363422d845a1c443a784610356133c12e8748845b1c444c7874e8453108c3af421b800a1c92081c58502061ac20bbc1770e7507f6178820a82ef05dc16241f38172236a0d9c5250ed905de0bb873a83370a8c2ca418b856206ec5674177884a09d41918cac82d70014391416584661c7a0b1c4670fd505262c286b10c5a1acc2908adf16ed049600285850d5e2d3c0dd85ac81db0c742a240e388da1baa05dcd4902ee0702023c977008d014e2588c4c808f073c116820a800b02ec002804700a6049422a8529190a005c2dd820d0782325c19381c10a5e090410d8431087e03a41b98119075e038c25781050222118423781fd04f21f6c14e811b0b5a1b5c32382c3083e11443d940e3887e0dcc1d7811115c2296c2078aee81770014294804700a604941e08455190a086c4d7857b195a0fbc05d819301da0f04071843f02d609a41b94125800a14a402380530782325c1068bad0312011a08cc5291561014e02380050a52014c23a8303024a04643628b4b0bb62d72092c00f0616049415e4119800a014c08c82d4824b0c0c2b984d30ad2158c2ae848c823314a4181857b178a32b425d8d8682071a6406ac5250e21014e2bf800500d6011c02980d51002052408182f902c5040e02980050a52011c081811903621514297857f00d6035436281a109a615ac2ae88c1027e2d4c0748aaa8233011c00285290206151429780530afe01ac06a86c50342)) (q (ReplayFast.packedGroup 6 0x13ac27482e1031e014a0fbc1f70e9906ce21681b281ab00a40fb826701aa32a20fbc189009107d621286f683cf160c358862d0e9210ac36c825a83c3091445941dd8b262e643a4417f82fe20cc03f81e683b735a464241c78a4a1dc45f78772838b23041ee41b9820a0dca0dbc5290419018e2958062815702ac1e341ad87960fca0d4cd35059505de0bb8690824f0a84093419f928a36dc2a2408f833e023a0d2c335158d067e0cf89dd06862bea0cfc34f066a277a0cecb1316120d0c4f3419589c2137c551418b8b222d6a0bcc179162a062c58f8339163105e60bc84d116360cec58b418b868a0ccc596418393ca2c3419e8b0682ff3784105417782ee201417d87f682ef0bec3f341718b2207720b7c46b0fd105ae686845a82cf123c34e41658b2234e20b1c69d102e046e0b1811b06ae0d2c1a889ea820727d45c689e90205058e08d8163069a0d144ff416393e20d4c58f411b8236058c1a383491405058e4fd834f1679052629484bf09b104ae09589d4828f051c27084e315c9051e54a84df154104ae54a833d1531049611b81e082372c8c58d835513d9043e3b086850eb1040e5c689f68203185c30183310c1103d60438c6281db2b9455084e315f103763f684630fe503663ce89950f5d032e38287fd08ce1c0a064c4670df901260248722816700a465440978a461e32037c6a709621362031c8b900c60222029c6150359012602480290b061aec32389aa801b00a40068228809300a402980490afe0a2c2c1806f0f4e1ac41e5865e80df14a4218879d084a10d457840498092025c01485830d6218b403786f317f21eda037c52304d232a2024c053012e00a42c186b108ea10d44bd80c9134e101c17c893f009201ba029c053012e02cc2628029168e160435b86930d6218b43578259034e32b40658ccf1951032e12d802d0a4a1e743d786ed09720c6c2e380cb09da0f444ab8ddd0c2206b2059c029168e16043588ccf00df31dc34c4053812e00a405980d700de16043588529199e01bc02987a681af19dc6ac80dd01ae2302059c0970052333c3d680ad8a4632a2029c66f07962e6402986a6812f05f43d580ad0052025c03787a708d20f2c0a48c510f5d02b63d5809700521eb429180ad0f4d025e0148097168e02cc6194097812e036c2bf80d90d6603d466e40d981b203b207ac47919d200a407a811b0b021ac431e857f01b20a4c3b540f587aa1cd4603409780521eb423c80968167340c17c868d0996031c3d6400d8b061ac4316825b130a00b429184b5127e06a40598db30d4e377c16e800d0ca2109417e40b3805a160c35884b5127e06a435380b305ba16f43ec40d988f201ac01b8455060a1b140d880d881db14943b5403180621bea033c0670cf5038e048861a80bb023402e40b988461bc205bc4c30a0d005600b8014815b11a40e340998686369202dc24100b5025e2c386b10c5a1a3425a872d0995023e58389e5066e2bfa039c0b906fe0214476816680ab0be4265404f896a24fc1f185c680931bcc23387be80830c646b0403d82c61bfa018c4630df900a60568177006214ac087802902e100de1828d10805302b401b81c1006214ac0bb8d0f09ba15d4002857f051600a414c8479011e14e412882b112b614fc01e4029815a00dc0e0857f000a0a2c018852b02ee343c26e832f04a20ac45668029008214dc29c803d03fe32dc0fa8ca31172372451a8ab31522052c1c08091043e351c565403d959a14ac0f488110079010656681c1065e152c1358ad50492093c65b81f506420e3c0448a351566052c0488223177500a600280ad006e070415882510afe0a2c53f804f1022080c51a8029159a02440fb8ab3008214dc0c9814b09ba07a40248a91043e040428e838b159631b45644049800a02b401b81c1056200c40bb82510afe0a2c53f804f1022080c51a8029159a024402085390a6e07a419781bd039a13e427884f70032067c564804906fe01545658ad100c2103c0b5849904c9013e02085390a5e0014056803703820ac4018852b02ee343c128857f0516256c56684dd0aea09dc03982410a7e1184027407383d200f655e8147007a025c548818d1721010600280ad006e070415882510afe0a2c53f854b00820014056803703820ac42bf828b02ee09445668ad5071e152c12784dd00e6038c03488b9152228d40a58227031e1122020c24915aa00440208cab159631b4280408f815a14ac2a2803782ee02b40188037053211e4047856519b5023e2958bbc806f05dc1e18031015a14ac6878037052a09346a4803d002201a407a403782ee0ef4056852b09ba0cbc002857f0516094415880370492150445c8ad5029602645488501011e0d846368a7f13ae2b2c65b81f5072a28d4559808d020102666c881cd15660064637851b1595023e56a80ed15222b1c2648a70808300440f380b6806f001405682b1006214ac0bb8d0f04a215fc14583c309ba07a41978abd01321e5c51a808f006e169418881fb0a5e2acc0928217083201040dc818d032a2e3c5484041860e010420340378f2e2af429581e903fa08846c880370205026600280ad056200c4295817704a215fc1458abd078613740f4832f01321694188852f024a1064095896304de082451a818d033a023c5c88a9082570044183826f03b6101a04ccabd03d2) (ReplayFast.packedGroup 6 0x1de0308077026217cc0b284af0b4203942a682d316e9059633281670235039633284af0b42325c5d58b7501f615e40cf8175056e0392098c077034e0184257846f08ee11843618165098a05dc38087ef02621f9a0b2c6c300ee069c03084af08de11dc2308165038a1b0c3f380610f9e12bc23781930fde0be45e280770a5e1fe40c386730d2a260c199834b097213a20c9c077095e11bc23b84610d86064c3ff8707019e061c33981ac83271b0c03b84af08ee064c0e2c7e7019e1c020c9c461030e19cc2a487e6830f069c5d8416582ee1c2c406880502630f340678b3080ef01dc3a980610d860c345ba811102361cea072c76900f7071434f4077895e168446e8061095e1684656854d1a2237cc247869d0f9d018625781870312168403b84af08ee064c250817500c200dc2d285a1042622e41d68373022224443a94077908e0832030c4af08de064c0ea817502ca029c11880610b1e0444171837280c305d40c48165014e12bc23b846f0b4a168424b8cb504620cbc2978bad03d20b8c1b980770222041407c8061005201ec072827880f7069c15b81310f0e25e403d41cb803e009c4e6406195da250c57480611471064e0b2823106da0eb40c4817503262eb20b2c4af0b420832080c48318c903d6223848a800f004c0b281cb020201e45c18bc101ea001c63041018b22004c00b8019172a358c6af81008397004c0b285c90026059400c81cb039a17bc2c885630ab6073c6508cbf17061c542f58601172a199c3b4850309c609340ec876e839f004c0b285910b2e005c2a3854d0e421cfc15485eb178235944148c490d4507362cb8cab19a607320e5c0130bd2059602c8081178205920e4c4bb0aee33f45b4808704760c9456241b1935e307416b41af80522d620a0c409081e299a05bc43b0cc901ee41f86f480cb06c40d7801a80ab14a402a8545136e0ea46828b3280ab14a4016cc6f1b3e33e2011c02901d615ec016802301d6036c01684c500f610642c386b10d1a0a64032805508f2101432b856d0392095203dc29908f2236c03d820100ca050405b81cb0fa103ae07580488207046c434810281330ac403c40938126086404c41c787121ab20e2c5ff0c51070e1aa833b13bd06de5ec840283672e6c09684f508bd061603f883a82ff33346b488e682d711cc0b5416f800a2d52072c8c7198e083a037c57310e2164403740b58a4e02d205dc0e5187902d60d584cc806300c405d816e80cb019405a41498106021429d414183c635fa09ac55b1885047600c8c4481d705ec06440df898a06d400e40d9960e139c55340c9805200dc023c1a7130900de01b8046807700ec61f4053800a32a201bc0530192001429185830d6200dc35740ad87d61d22029c0c9000a02b42c980528193007402440bb88c6032205cc4370b1101ee14c813480d7093405d4037896a00dc49f401d8052007201bc2f910fd00760bd80370bb2075c2c186b10c7a01ac00e86db023a1d2a035c5830d6218b43a48bf90db5014e1228ca8808f002c3a740378052002c3a7802d9a661c4200ac01103a1002e656805300d6005422a8c4f1ace14b4005802d0aba15ac2b48299008e03a467a8283199201ea00ac06b006e344405c806b06120be402980291ace313c2b5855d002a326c6a880d8802b15cc00a81c481b3161c21381e4817305f4029407b986a082a030c09100c100ee01d817e80a7014c01b806b801600a42c186bb0c8e1adc349820501b1014e02980e70052014c2c186b90d1201ac3f082570df101ae01480530b061ac43378c7d1a2a2e62029c0530a5a002c014806b0b061abc35d8b4f0c8e02e407587df00f6131c06f407b801601ec2278cfe81d715cc0b8820501bf17ec38e40b9883e01aa03dc52d00523304120820b03ae2eba035c00b04660f3a029cd1105f201ac63e80291aa2014a035c06b001614a40ed81b680d7344417c802903ce014e2c085cd03ba0782005c17b0312014c00584d7060a31f45bb85210976342c359802900d5002e016800b00a601ec16485291ace344462781a10aba12f41848795003501ee016800b00a60aac156852904221532035cc7d1aa1002e656802d050a14a46b38c4f0342002a029c06b049a014a039c1f311b623a4174807280a702e403585730a52014c16888711b9201be458807a80a7014c0c480d500521184654406b8afe01ac016806f00a602e40c4841901aa00a45ef81f303ea32a206ac1b30ee902e62bf805303121072029c17b00a502d623c800f01be1e92029ccad016a093405a8053031200a42b9852909b60b446e48cf700f616042d386b108c202e2029c0b5049a34440298b9717d602d46b5802d0496073c075812d059a09e407e8a73156a0a34567406f850a14b414a820b02d201bc0a48c3481731a643ba84830d0d02d62948189030a2d92037c2950942084a029c285005b01240168cad01721762016c02d00a615fc06a40538a5202d40298c9b0052160c654897b0d621dc40e1866f038e0be41f2806e816b00b423980490b2202d2029c02d00a60a5c02440d5806e01aa05ccd4903820e8c0a040538a5215cc2a98d36805b00b43a4802912f6033c36d402d995a00a42c186b10c5a0354024801d03ee07a4262825b04b200b436d87510e96377c0298cc5076602e2029c5830d6e1a4c29784b918a2)))) (q (q (ReplayFast.packedGroup 6 0x30e40a5815d153a29b428f8a91071a0a9c35f4071801e2a6400f8069152a0e946c780fd14a2000c54989d51bae175c0418a9913aa025403e80711522054c403807f10da19545464071847a104a034c00f01160e2c00780031526007c4ea8dd70bae025403e840f153a128c248819114da08540a68c468097009451f80af0115007e089800e802f003c00180170226041200bc00f01fa29440258a9d002e007c2078a94803f1d6c0074017801e03f4528804b153a05540128a3f00062a4c017807d15320244207838d152a0e943308c39065e0d8c10a8c1301ed000e0078025147e000c5168109152a005c004813914da03f4528840f00962a7200bc00f073a0d94130400385d2003c01f8017000610e418a400380fa21ec36280031a0a00fc03e8069074e04a467b4017807e01f4034887b05d2246418786230911003e007801f1539003e00780131a31003e6c68a93074e009451f800f14da02c400b8a2d153601f403481370fb217d40908381088e048c038814d0bee294402fc0f913a9017617b8068801f056403e8017145a0174034800f0259017600b8027827a28b200bca9b004a28fc02f89d5011a031454a83410b8a005c536813903be017400480e51525005e1bb8027153a115c5b38377004e2a740628a95001204dc05f8016818b0ddc02f8027153a275417780c50275017e02f82ef16c2017c54d8025147e002409c8a6d01f2294420589c11539034e03e855080bf2a6c07c8162802f29442078a9d08ae290c00b8b80804f2a5c00fca9b081231b454a4009953202440128a3f004e007c54d805f15260d141f58c270472178c00480d280bf007c54d8a99004a28fc01380f1152e0e2402f8351153d03c609582e7003e2a6c54c8025147e009c0788a9d09320e342e789d5172a00e41ae8bd281e304ac06282e700fa03c409dc5c5172a065c223805d14d904ae00f8a9b1532009451f8027152a0ce41c5805e821b03e4528401f8226007a084c35b0cc101760128a3f027202c42e985d50242316402e8122820b009451f8a6d0272275404680b11526210c0ef8a9915361d6c54a89a505b2171454f85d30baa194c0908c59046a017455081230a7a15042238c9c80bb009451f813900fa05440a78a9d15220e9c4d8894d00b90396223837c80ef239c3218d66804b0594084802500fa01dc54e84a5153204144ea80e502c101de03b840b1535039603b8a9b06a617142ee866b0baa31640468025092e0ed41c78aa101ca01fc5474077825605dc03b881d152501de012813b02ee04ac08689d502ce0e2403b412b821a275454a8187153204ac1c58167152602540848025092e01f44518a2d10ae17120c3c4ad004905de21f802482cf009424b816681e315444ea405d951a0174547401f93aa2a6454f801f06aa03c209dc4ad153104260be802481e31714046881e804b03c40848a9b14a2009420580f3153903de02889d4804b042407b81b9004903de07b8a9d075604ea07bc10901ed059e6eb85dd0cd61ab20b0c833145900960848025152601f40b080f315321634245844713aa375c2e9864906f62a5c1d3813a82c32a7407bca9b01e2102c528402582122a6c0128167152903ce1d0813a805714a466683af133a2ac2012c0250086205a012c025153603dc0bb8a9501e6294401582e70816208c54e402b82c227540158a99004a2a6c07b8177152a2a4c474809b1bae177433581c700ed058607b807d0b1903ce0128a9b00562a640b0835301e627520b0c025153600ac54c80f702ee2a540c38a9d0932036c3308160830f20944748b8882c32a5c54e85c10fae05846bb4177804a2a6c0b3c40d02c903de012802b0372009401580f7020a0dd207bc0db065e00940158a9900fa0bfc451835d145a275404885c50bba19ac07b85bb0d7a2a8207bc9d5003e2a6c190813b08962a7204dc49916f22a7203bc661152d009621c83fb152600ac54c83e100ee2a54086866113aa2a5c1a480251bae0b6c325407787f62a4c0158a9907c20cc416c810d13aa00943258dd6805701f401582071a9e2a5454e809b081e01da04dca9d152a102454d402b81362a4c07b8a9705b60f8403e832f08722a6c06d8833145a00ac17e86510bba17144ea836101e6058e54a840d14a103de03e839d078e356c04d841911d2357a04dc3fb153e00a45ba875280bf0244424805e811703f4528407f871e0e345508ae7153901f604d808100fa01fc4a48a8f014227540b180f71bcd01f60548a99010201f403f8a9d071a028445589d5145a058c0548a99011624dc2e2416581e2294204dc09b145903de0f481f103da03dc53c416381522a64040832f02c62a6c1a28339152632e454a416381522a640408163153e0d1c4528a9282c702a454c8a9506762a7a098c343153d03de4568a8c81cb379c5cf81e903da29e42428a8c80ef03dc52840619a72169a000c13101ca12bc03b85a1192e1f4c000817501120eb4014816316862cbc0788140800312bc2378d2b00ee00a4257847708de018403b85a1006e17cc24a813101ca325c3e9854d092e000408380f1031205d440580490a6e179c3608278800300045258a4d139a072c3e483790b9d058e0148a4e826312bc030847700ee00dc2f986c3026201140b1413180c212bc23b8077006e17cc08d40e58d8612bc23b8061067d) (q (ReplayFast.packedGroup 6 0x1cea034c027017201ac01682f4804f364c04788f10a5a01ac26a81a700e61b1402a809911c601a43328b750342009c180816d00fa16ec048811106e502462978bc70a82019615881bb00ca106c41f87a680cb0194588407d83463332013c665004d01a6478844300d2009e03582b10a5a00b403e8249004d023e1fb8c7e80e700b43a6403f82be00b4296849309ea00fa007c073001d021e01680b908f501de21083b680d701ac03b402f805e0462013c529012206ec013404d8aba2d5a013c0870a52372c01685eb0e76009c04783b30a82321c17c819d073201340ca80d8809301242a34093905e027443d84da8123190c6f984da807b001401e408d836a00da043c32b1b6e25140cf8087010232c2044c529011101ce6cf8ab080b7268402d81ef14f9007e050801f15ea044c57880f90816297200fc0590026023400f832515c5007e039801f15d902361d583a115c62bb4039cdf115ba01c6198873a808f00a44c2403d801a161a018c44119e10076018801d03d213140da4031806200f44c78cdd07aa03240d580c3192500f601e852702ad00f601880c91a66142401e804711b6008c06e40478062036c064403d88322c82018c06d131d00961948bcd0cc5008634e8bcd023500360068189004202cc00680290b06148c01681810f59003607380c9001a106445b80210052031c65480d507b20f5c0124021806205f40104031806200a42c186b10d1a01c2018c0310042109401e802d019500f637b80d7007900c620c8073004200c401680e08063164c01b81a7096a06ba010c0210062008420c807300d9008603684610832036c203842305f2008401487f1008e002a045c4b3016901c60388b7a80ef00b403b40898b1609f402e40018002338200fc0a9003d018e14c8062810b0ac403fc591000e1fd203cc52900f101f66b6877880f32f1465682d705ce0722035c24d062601aa03bcd4903820e8c140406b82f607046a483a300d608dc0b9808880e3069c01b406f8cca01a62948bc505ae0d6c17381c916ed01965858ac113c62c0c5528391012501861ea88d080bf14a402ec55d1a3501266438544805b01842948573005a12b4254854d192e01745d681ff0b4e34fc024405d8a5200b4256854d095201ba024c05500f100b6294802d094a09b2016c52900ba12ac016805f0092019411e85730b3214a41638d3e80cb14a402e84ab0ae600b402f859900920b1c03087d30a8e07fc49c405f8a5215cc5b7805f053e16d202ec0010a890126024805d031205d40be85a500aa0194030829b03f6220c3a98005037d0126032818900921d4a02ec06902ea1694257805d09762f146d18dcf09f9017603480fb059e0184032852900ba1b040ff81990515017629485a5095e0f040cf82cf077e01942a3853b04760a2c08380fb17aa2e2c02e4069820e03ec0ba82cf00c2169425783c100ca14a42af855d1716134c0388da30a8e373c2be805d8ea604fc002805c80cb0184294857300ca134c03483bf095a12942558da30cca2dd45d5855b0af204d45d480710a8e182c07d8075837601ea038c1ff02fa0a6a034c52900ca134c666854d00e201a4136800080e32fcc03c83a9177d01a629484a90a9a029c66680610ae6340443881ff108d019603085290ac615745d5858b095a12a42a68c971a0207fc4aa40618a52018422088dc80c3002c65681890ff21ec429888ce80bf15cc2948171077e12ac030405d965e05045a14051828e177a026c10f0e89012e38681ab0e51011620d86aa807f02140408b7c805f021404080870829009e0c181c316020d0c4f0402580ca002a010c029127d006e5e38076802f26bc5bb82d7008a205a004c2a102dd000e0018d7501d9000e00480d302262a6c00b8a990012000c54b8025147e2a4c01782db068a0fac17e864d0c9e111c33e8a9f005210bc24b809a802f044c0868a9b00120d8403e840b003e2a72004c04b02b62a5400d8a9b08122a7401f800909ea2a62004ca9500362a6c025800901f227541a08025147e008400b8095152601342ea8c5900a2248453680e3004d014654a801b1536012c00480f913aa0d040128a3f0042025402685d30baa31643248017152603a4013804b02b62a540018a97004a28fc0718a6d1b52167a01fca9500362a6c2048a9d0096000c54b8391092e129454c833900be009451f802110b5009e2508a2c803703f40254009809603f402889d5026e2a5454d834108122a74004817d0096056c02e84f5145a2a6401f80171525002654a8a9b08122a7402889d502fa2a5454d83410096056c004804b0182009451f8021026e056c0018a97152a0b7c02e8a2d027a13d45368a990162025400b804d1526174c17585b3031a006a004c13701e6122c004802702d50176025815b09ea0022028c0f900972a54528804b081a044c54d404b93aa294454a840f081a2a7454d8131004a28fc0108003152e2a541c8804b153202543d1401780062a5c6eb8095002d012e25180f2803f12946a740178bba19ac6c4400f84e2122a001c025147e000c549802f001e01f448b8919002e28b400f839d09f6098454a832f06d62a7c0288aa1009601d2028c39d0a7a051402e404b93aa19742ee8050803f000c549800f00fa2a6400f89d5012a375c2e9804b00d22a541d28a9f01fa294403880890322) (ReplayFast.packedGroup 6 0xc65ec8004804f3004002402191e20012005c00505120014010803100da348c0128039006a1d6400780270eae1c4c005808a806b001401c8021006201b4691817b006e003c01a4037800a00e4691802502f633c420c866d0ce619d43198bf90dc6120c01b8d6080730014010803100da33c420c8039007500d60028cf1083200d201dc9810fc100e60c4817b004204ca01acb99121a1d74370400380060012016c30d03f22b5a013c00519e210640b4829d120900964ce8004804700140e980470ad22b0a010ccf30009006600c8049008a27ba00cc9fd007a2c72006cbcd1b6e2b1c0268acc801300145ba8111000a008c5d5855f004200642d2800f00122dd42bc85770b42372c013847508f2009404f8da3001a150400280f519e203ec01f4023800a2eac2bb847908ea1684678819f00460bd40214025800a2eac2bb85a10059008600285a119e20084012800300ae325c59a4025800a00845d585770b42009c23a8025005b15141b983ad059500960028bab0af233c45ba800f036a012c07a80251b46041c0db402586e200b45448a8b08122a0a010c005175615e4678800f036a009c23a804b0aee168407a819f090e0082011c0050b42000c6fa8022804300145408a87009e014c4e7800315090076332800480330ffc2018a450042001402a85a50b4233c401280050cca007408e8019007500ce5ba8004804300142018b75175615dc010810b06e9008608580208013001400980090cca0c1c20180350ef500260198403006a0022019c0050fba11e423a80330072010e0028bab0aee0082004c0050026010c332800880ab003c0024051958e0144564404b8e1e33b4240804a806733cc17a402d800a02dc002802d00aa00cc1b2874d072633c4397403380aa00b402d800b0ec200cc2418cf30e720e0c1cd86e280b7003c3af803300b633cc39b405b89060e0c1cd86e080ab0a1c391402d878200b412181070865014e19c873a80a30cdc39d404f86821cea026c3490e7501261aa873a808b0d1c39d403d869e1cea01bc31b0e7500ce210873a805311cc3a5402788e21d2a00dc5910e95005620d8014802f11a4022401588d202ea008c41b0201000e00b8751000614bc00783b3002210641b5843b0036110439d850b00da04043af401191e202945ba80ff002e000c63c80150022009c414802909c6294c2068aa480532c442068a64804f009c271814114d610345a14011814a2f1c4788017070a00440018b7501fe042c00a8029056201ea014cbab0abe100c4148b0315f602b4523402794ae103c2048a54802b004447881ba8007005c47887511bca0e14052836b022e016400a8002802f199408b899c8023009c47880a5076633c41b5811708761cec02c811f006611044ce806d00220e140e8801b002e01443b0872b055201da00bc419001e0ecc2978541024a005c014850b0e3100a60808760804f009413e811719e10096012836b1bc900964788bc7014a016408f80330022004c5b080250a82028c6f285010562006c08b8027028e04ba013c73b0036045c0d28ac8804b14ac137854680470db40bc873a8043008439d401d8ef60022006c52b07bd001600287528017142c39d400982061cea002c0050e9e00940054005801a001400480c9053214ac011817b00521ebc2c186af169e007413b87ab0906327a00ec5910e96121c64f400d801a08ca002c0eb000a0074291804c803b002401b8299009100160d38005007a1ac43468b7a8013037c029800900aa03ac002803d0d5e009c29187a7009e1a62004c023001205f400e400981d61dac606800880ab1ac401e80ea80a71314046404d8e96014c2328748809314ac024401f803e1ea2024c01f0315011e00f89c2807f0ac403d8127025e11fc554402f97c6170a016c02d00cd00ae15185ca804f00143cf4025834e011a00fc01f001a00a44b78115137d007e2b88752800f02640038cc31b01006e08b801e802f268402d81eb1465003e478800f1a4601bc00b801b005a14a4012400f802e006c016800f004e15dc6fb817e804f003c00d8017005a14a45d581b1004b05fc27a808302920122007c289003600b4294858b133a00ac2af855d09160e84269808908e2003a00dc01b19e6005c691828900be162a00dc8f1005a005c00d806f0a52009469380ab15610096294806f1b96006c00b8bed055e349c2bf84c5065e110c317809311ba15745e588a909a635a455886a901de0d9c03d812f1552009401384090d49009e26f8140804b16a451d89f90a262cda00dc0170a5223c4037801b051233cc691805d0b15006e00b88f1056214a42a3854d004a110c31788dd0aba22a4475814900350096294854d0a8e0e8c0168024803703bc03a4017809a006c29684d5002e07fc478854d0a8e0e8c0168079004b061429d401b8a5a135400b81ff0a9a151c2978d93178e368c03581a700e61b1405c83650cca2eac0d0857900aa019200bc8f1004a00b400d802700d614b46c980170c5e15dc017822b156100be296806b1b26009c00d8025002e18bc02a855f005a0f0c616803f08bd005e016806111be2e5c00b81b3199a239c017845f029204b2012c01b004e00b423d852d00d6009c4788025010a204a012c62f010e04d200dc52d003604d4367401b9b2602e400d83f907fa199401280690d3a))) (q (q (ReplayFast.packedGroup 4 0x1d2400d80210e45006e25983cb008a14c434d8be4800b006c002402580121d2200fc18f005d006600c8b27167e01345034009806e0022003c0250a5e00ac024801d004e014c0038419006e01b4016801f00da011c3ae83cb173219c425a854e805b00ac013801d006e01b420c804900a6001c012852f003e015c482803e803f0a8c024819b0a42151c2a28241057e191431b8b9d037a14042b0801e805714c43a84029807a1c6c0d5802a802f1e6c0138799003a00dc00b8792804b14c43c7801d004e00dc011c7270e4a005e04b8016801b009c00e80370e4a1c9c29180168013003400480310801000e027800280270444001400f822e000a006c1070005002e1d1839f00461402001c0210005001601480048007009401980390006003c021805b001a002a007c055005a00ca001c033006e00e402a830d0006003c02e805900260ca4021805080bb003c0408bc10656014602d8050801b00344eb4051958e01c4564400b80a2275a003c00b000d016e00581ba800b0c5c00240578016050a029c62f0009013e63a8004809710f400240498aee0012023c00b0f4d0116005872e8087002c158403f80161f0a01ec00b0e7100ee6f680048073110c002402d806e0c32007c0050d0600140078005006610ec01640378876001201ac4410009) (ReplayFast.packedGroup 3 0xe02a800d000600140048021002e01143bb819a800b009c00f4003803e007401a80450046001400f800d003a00bc010800f0006005c07a8487003206145cd800b00c6069c696400b8092002a006c01f003a009400f80450052008400640298a46066a012c0350011007e00d802d00361d94010800700460114010801b0e5630c45b88c57176602f401480d1019a08643688005003e0f3425b86a6804701140108025004600aa004c00900d900be004830c805b00243ac402380421b6c0048045019e009c6188022802f006c00b402b8012006c3a486e30e56033c61840038042000c03f401b803601543a7401b8012)) (q (ReplayFast.packedGroup 1 0xec000801b0ec2015400d8021005a001c234841b00090006001804b000600741e081a9000100160018483002a004461e82f907661b4c1b786790081) (ReplayFast.packedGroup 0 0x130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25313 : (runProg 6 (evenMask 217) (s25313,get4 s25313 0) p25313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u26 := (R (R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5104 u20 20) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102) u117 117)
  have u63 := (R (R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102) u127 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5772,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z6878,Z1114,Z1114⟩,Z2185,Z3425⟩,⟨⟨(R u71 Z322 71),Z6102,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z7549,Z1392,Z1392⟩,(R u63 Z2404 63),Z3737⟩,⟨⟨(R u76 Z581 76),Z6374,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1741,Z7777,Z1741,Z1741⟩,(R Z2662 u116 116),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u80 Z799 80),Z6592,(R u80 Z799 80),(R u80 Z799 80)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z3092 u58 58) u59 59) u64 64),Z5436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5982,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z6896,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2247 43),Z3545⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6166,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7596 u28 28),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2485,Z3823⟩,⟨⟨(R u29 Z618 29),Z6428,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1797,Z7812,Z1797,Z1797⟩,Z2772,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6648 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2012 71),(R u126 Z3207 126),Z5591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6018,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z7115,Z1182,Z1182⟩,(R u76 Z2287 76),Z3614⟩,⟨⟨(R u65 Z428 65),Z6224,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7701,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 Z2547 121),Z3873⟩,⟨⟨Z683,Z6478,Z683,Z683⟩,⟨Z1827,Z7847,Z1827,Z1827⟩,(R u120 Z2914 120),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6700,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u120 Z2073 120),Z3324,Z5627⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6056,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1358,Z7261,Z1358,Z1358⟩,Z2348,Z3663⟩,⟨⟨(R Z491 u90 90),Z6274,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1674 1),(R Z7750 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2620,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6546 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1851,(R u121 Z2957 121),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6851,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2136,Z3373,(R (R Z5710 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1123,Z6882,Z1123,Z1123⟩,(R u43 Z2194 43),Z3441⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6118,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u76 Z1439 76),(R Z7562 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2429,Z3762⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6386,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1754,Z7781,Z1754,Z1754⟩,Z2668,Z5042⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z6610,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,(R u7 Z1981 7),(R (R Z3118 u116 116) u128 128),(R (R Z5454 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5992 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z6900,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3551⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6184,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7615,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u80 Z2493 80),Z3837⟩,⟨⟨Z632,Z6440,Z632,Z632⟩,⟨(R (R Z1815 u67 67) u107 107),Z7816,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),Z6658,(R u26 Z873 26),(R u26 Z873 26)⟩,(R u71 Z2019 71),(R u63 Z3231 63),(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z6026,Z141,Z141⟩,⟨(R u120 Z1212 120),Z7160,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2304,Z3620⟩,⟨⟨Z440,Z6238,Z440,Z440⟩,⟨Z1637,(R Z7734 u28 28),Z1637,Z1637⟩,Z2576,Z3878⟩,⟨⟨Z703,(R Z6496 u28 28),Z703,Z703⟩,Z1831,(R (R u120 Z2928 120) u128 128),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z958,Z6713,Z958,Z958⟩,Z2083,Z3328,(R (R Z5655 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6068,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1372,Z7289,Z1372,Z1372⟩,(R u62 Z2360 62),Z3691⟩,⟨⟨(R u76 Z522 76),Z6284,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1692 65),(R (R Z7757 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2634 u59 59),Z4956⟩,⟨⟨(R u71 Z749 71),(R Z6556 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1859,(R u121 Z2961 121),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1076,Z6856,Z1076,Z1076⟩,Z2149,Z3382,(R (R Z5725 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5956,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z6888,Z1127,Z1127⟩,(R (R u43 Z2210 43) u59 59),Z3488⟩,⟨⟨(R u7 Z338 7),Z6134,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z7588 u28 28),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R Z2451 u127 127),Z3780⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z6400,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1761 u102 102),(R Z7792 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2689 u20 20) u56 56),(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u1 Z817 1),(R Z6622 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1990 7),(R u126 (R u121 Z3156 121) 126),Z5466⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z6979,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2279,Z3568⟩,⟨⟨(R u1 Z392 1),(R Z6196 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7633 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2507,Z3859⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6448,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1819,Z7829,Z1819,Z1819⟩,(R u63 (R u53 Z2836 53) 63),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨Z909,Z6672,Z909,Z909⟩,Z2024,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z6034,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u120 Z1228 120),(R Z7217 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2318 u61 61),Z3641⟩,⟨⟨(R u26 Z460 26),Z6252,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u80 Z1646 80),(R Z7738 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2605,Z3882⟩,⟨⟨(R u7 Z720 7),Z6516,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1835,(R u121 Z2949 121),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6806,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u57 (R u43 Z2097 43) 57),Z3341,Z5665⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6080,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1378,(R Z7353 u28 28),Z1378,Z1378⟩,(R u126 Z2380 126),Z3713⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z6352,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1700 65),(R (R Z7764 u28 28) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2652,Z4984⟩,⟨⟨(R u80 Z788 80),(R Z6566 u28 28),(R u80 Z788 80),(R u80 Z788 80)⟩,(R Z1868 u116 116),(R u126 (R u121 Z2992 121) 126),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z1088,(R Z6861 u116 116),Z1088,Z1088⟩,(R Z2159 u58 58),Z3388,(R (R Z5732 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5968,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2242,Z3501⟩,⟨⟨(R u71 Z361 71),Z6150,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1546 126),(R Z7592 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2459,Z3795⟩,⟨⟨(R u76 Z596 76),(R Z6412 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1765,(R Z7801 u116 116),Z1765,Z1765⟩,(R u53 Z2731 53),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6636,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1996 7),(R u126 Z3199 126),Z5488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R (R Z6999 u28 28) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u76 Z2283 76),Z3579⟩,⟨⟨(R u65 Z418 65),Z6212,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z7650 u28 28) u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 (R u53 Z2518 53) 57),Z3863⟩,⟨⟨Z657,Z6460,Z657,Z657⟩,⟨Z1823,Z7837,Z1823,Z1823⟩,(R u120 Z2858 120),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6682 u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2054 u38 38) u56 56),Z3320,Z5612⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6046,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7248 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2342,Z3647⟩,⟨⟨Z473,Z6262,Z473,Z473⟩,⟨(R u1 Z1663 1),(R Z7744 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2611,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6534 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1845,(R u121 Z2953 121),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z6844 u28 28),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,(R u121 Z2119 121),Z3355,Z5682⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6090,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,(R Z7491 u28 28),Z1388,Z1388⟩,(R u126 Z2393 126),Z3719⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z6364 u28 28),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1712,(R (R Z7768 u28 28) u116 116),Z1712,Z1712⟩,Z2658,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z6576,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,(R u53 Z1885 53),(R u121 Z3048 121),Z5270⟩,⟨⟨Z1105,Z6868,Z1105,Z1105⟩,Z2173,Z3415,(R (R Z5745 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5774,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1116,(R Z6879 u116 116),Z1116,Z1116⟩,Z2186,Z3427⟩,⟨⟨(R u71 Z330 71),Z6104,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,(R Z7550 u116 116),Z1393,Z1393⟩,(R u63 (R u43 Z2407 43) 63),Z3756⟩,⟨⟨(R u76 Z582 76),Z6378,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1746,Z7778,Z1746,Z1746⟩,(R Z2663 u116 116),Z5015⟩,⟨⟨(R u80 Z800 80),(R Z6596 u116 116),(R u80 Z800 80),(R u80 Z800 80)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z6897,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2248 43),Z3546⟩,⟨⟨(R u71 Z366 71),Z6168,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1560 63),Z7598,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u80 Z2487 80),Z3830⟩,⟨⟨(R Z621 u5 5),Z6432,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1803,(R Z7813 u116 116),Z1803,Z1803⟩,(R u62 (R u53 Z2777 53) 62),(R (R (R (R Z5091 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z854 65),Z6650,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2013 71),(R u126 Z3208 126),Z5592⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6020,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1203 u20 20),(R Z7128 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u76 Z2288 76),Z3615⟩,⟨⟨(R u65 Z430 65),(R Z6226 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z7727,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u121 Z2548 121),Z3874⟩,⟨⟨(R u80 Z689 80),Z6484,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1828,(R Z7849 u116 116),Z1828,Z1828⟩,(R u120 Z2920 120),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6704 u116 116),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u120 Z2075 120),Z3325,Z5632⟩⟩,⟨⟨⟨Z287,Z6060,Z287,Z287⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z7262,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u62 Z2351 62),Z3665⟩,⟨⟨Z493,Z6276,Z493,Z493⟩,⟨(R u1 Z1677 1),(R (R Z7752 u28 28) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2623,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z6548 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1853,(R u121 Z2958 121),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6852,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2141,Z3375,(R (R Z5711 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,Z6884,Z1124,Z1124⟩,(R u43 Z2196 43),Z3443⟩,⟨⟨Z334,Z6120,Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7564 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2448 u107 107) u127 127),Z3763⟩,⟨⟨(R u76 Z586 76),Z6390,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1758,Z7783,Z1758,Z1758⟩,Z2669,Z5045⟩,⟨⟨(R u80 Z808 80),Z6614,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u7 Z1984 7),(R (R Z3119 u116 116) u128 128),(R (R Z5456 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5996,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R Z6949 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2256,Z3563⟩,⟨⟨(R u71 Z370 71),Z6188,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,Z7627,Z1584,Z1584⟩,(R u80 Z2495 80),Z3840⟩,⟨⟨Z638,(R Z6442 u116 116),Z638,Z638⟩,⟨(R (R Z1816 u67 67) u107 107),Z7823,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u26 Z882 26),Z6660,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2021 71),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z6028,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u120 Z1217 120),(R Z7161 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2310,Z3633⟩,⟨⟨(R u26 Z446 26),Z6240,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u80 Z1638 80),(R Z7735 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2581 u58 58),Z3879⟩,⟨⟨Z705,Z6500,Z705,Z705⟩,Z1832,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z961,Z6718,Z961,Z961⟩,(R u57 (R u43 Z2086 43) 57),Z3333,(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6070,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1373,(R Z7290 u116 116),Z1373,Z1373⟩,(R u62 Z2364 62),Z3696⟩,⟨⟨(R u76 Z525 76),(R Z6288 u116 116),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1694 65),(R Z7759 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2635 u59 59),Z4959⟩,⟨⟨(R u71 Z751 71),(R Z6558 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1862,(R u121 Z2962 121),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨Z1077,Z6858,Z1077,Z1077⟩,Z2151,Z3384,(R (R Z5726 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5960,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,Z6889,Z1128,Z1128⟩,(R (R u43 Z2212 43) u59 59),Z3489⟩,⟨⟨(R u7 Z340 7),Z6136,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z7589 u28 28),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R (R Z2452 u107 107) u127 127),Z3789⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z6404,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1762,(R Z7796 u116 116),Z1762,Z1762⟩,(R (R Z2692 u20 20) u56 56),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z6626,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1992 7),(R u62 Z3191 62),Z5467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z6982 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2280,Z3570⟩,⟨⟨(R u1 Z396 1),Z6200,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7643 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u57 Z2509 57),Z3860⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6452,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1820,(R Z7830 u116 116),Z1820,Z1820⟩,(R u63 (R u53 Z2839 53) 63),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6674,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2030,Z3317,Z5609⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z6036,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R Z1229 u84 84),Z7218,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2325,Z3642⟩,⟨⟨(R Z462 u12 12),(R Z6254 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u80 Z1649 80),(R (R Z7739 u28 28) u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2607 u116 116),Z3883⟩,⟨⟨(R u7 Z722 7),Z6524,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1836,(R u121 Z2950 121),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6807,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u57 (R u43 Z2099 43) 57),Z3351,Z5666⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6082,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1381,(R Z7358 u28 28),Z1381,Z1381⟩,(R u126 Z2384 126),Z3715⟩,⟨⟨(R u76 Z574 76),Z6354,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1701 65),(R Z7765 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2655,Z4985⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z6568 u28 28),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R Z1869 u116 116),(R u126 (R u121 Z2996 121) 126),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨Z1089,Z6864,Z1089,Z1089⟩,(R Z2161 u58 58),Z3390,(R (R Z5733 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5974,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1137 7),Z6893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2243 43),Z3503⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6152,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7593 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R Z2475 u64 64),Z3799⟩,⟨⟨Z599,Z6416,Z599,Z599⟩,⟨(R u43 Z1773 43),Z7808,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u53 Z2735 53),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z6638,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1997 7),(R u126 Z3204 126),Z5494⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),Z7021,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2284 76),Z3589⟩,⟨⟨(R u65 Z421 65),Z6214,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z7686,Z1606,Z1606⟩,(R u121 Z2535 121),Z3864⟩,⟨⟨(R u80 Z679 80),Z6468,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1824,Z7841,Z1824,Z1824⟩,(R (R Z2877 u117 117) u127 127),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6684 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2055 u56 56),Z3321,Z5615⟩⟩,⟨⟨⟨Z247,Z6048,Z247,Z247⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z7253 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2344,Z3649⟩,⟨⟨(R u76 Z479 76),Z6264,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1666 1),(R Z7745 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2612 u116 116),(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z6536 u28 28),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1846,(R u121 Z2954 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R Z6845 u28 28),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u121 Z2126 121),Z3357,Z5691⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6092,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1389,(R Z7502 u28 28),Z1389,Z1389⟩,(R Z2396 u102 102),Z3722⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z6366,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1726,Z7769,Z1726,Z1726⟩,Z2659,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z6580,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z3059 121),Z5287⟩,⟨⟨Z1107,Z6874,Z1107,Z1107⟩,Z2177,Z3417,Z5761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5777,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,Z6880,Z1119,Z1119⟩,Z2187,Z3428⟩,⟨⟨(R u71 Z331 71),Z6106,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),Z7558,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u63 Z2411 63),Z3759⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6380,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1752,Z7779,Z1752,Z1752⟩,(R Z2664 u116 116),Z5030⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z6600,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,(R (R Z1923 u69 69) u117 117),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5438⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z6898,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2250 43),Z3547⟩,⟨⟨(R u71 Z367 71),Z6172,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1563 63),Z7601,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u80 Z2489 80),Z3833⟩,⟨⟨Z626,Z6434,Z626,Z626⟩,⟨(R (R Z1813 u67 67) u107 107),Z7814,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6652,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2016 71),(R u126 Z3209 126),Z5596⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6022 u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z7135 u28 28) u116 116),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R Z2289 u107 107),Z3616⟩,⟨⟨(R u65 Z431 65),(R Z6228 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z7729,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2560,Z3875⟩,⟨⟨(R u80 Z692 80),(R Z6488 u116 116),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1829,(R Z7852 u116 116),Z1829,Z1829⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6708,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u120 Z2076 120),Z3326,Z5636⟩⟩,⟨⟨⟨Z290,(R Z6062 u28 28),Z290,Z290⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z7263 u116 116),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R u62 Z2354 62),Z3689⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6278,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1678 1),(R Z7753 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2626,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6550 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1855,(R u121 Z2959 121),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z6854 u116 116),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2145,Z3378,(R (R Z5712 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5826,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1125,Z6885,Z1125,Z1125⟩,(R u43 Z2198 43),Z3445⟩,⟨⟨(R u7 Z335 7),Z6122,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1461 29),(R Z7568 u28 28),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2449 u107 107),Z3776⟩,⟨⟨(R u76 Z587 76),Z6392,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1759 u102 102),(R Z7789 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2674,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z811,Z6618,Z811,Z811⟩,(R u7 Z1986 7),(R Z3120 u128 128),(R (R Z5458 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5998,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),(R Z6961 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2259,Z3564⟩,⟨⟨Z387,Z6192,Z387,Z387⟩,⟨Z1585,(R Z7630 u116 116),Z1585,Z1585⟩,(R u80 Z2498 80),Z3854⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6444 u116 116),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7825 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u126 Z2816 126),(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z6664,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2022 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z5602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6030,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u120 Z1223 120),(R Z7165 u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2313,Z3635⟩,⟨⟨(R u26 Z450 26),Z6244,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u80 Z1640 80),(R Z7736 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2582 u58 58),Z3880⟩,⟨⟨(R u7 Z716 7),Z6508,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1833,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6746 u116 116),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u57 Z2089 57),Z3337,(R (R Z5657 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6076,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1375,(R Z7322 u28 28),Z1375,Z1375⟩,(R u62 Z2367 62),Z3707⟩,⟨⟨Z531,Z6292,Z531,Z531⟩,⟨(R u65 Z1695 65),(R (R Z7761 u28 28) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2637 u59 59),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z6560 u28 28),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,(R Z1865 u116 116),(R u121 Z2963 121),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨Z1079,Z6859,Z1079,Z1079⟩,Z2154,Z3385,(R (R Z5727 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5962,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z6890,Z1129,Z1129⟩,(R (R u43 Z2213 43) u59 59),Z3495⟩,⟨⟨(R u7 Z341 7),Z6144,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1541 126),(R Z7590 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2453 u107 107) u127 127),Z3792⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z6408,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1763 u102 102),Z7798,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u53 Z2722 53),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z6632,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1993 7),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5481⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6006,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z6992 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2281 76),Z3572⟩,⟨⟨(R u1 Z398 1),Z6202,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7648 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u57 (R u53 Z2512 53) 57),Z3861⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z6454 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1821,Z7831,Z1821,Z1821⟩,(R u63 Z2842 63),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6678,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2052 u38 38),Z3318,Z5610⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6038,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u121 Z1276 121),Z7223,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2334,Z3644⟩,⟨⟨(R u76 Z467 76),(R Z6256 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1654 u128 128),(R Z7740 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2608 u116 116),Z3885⟩,⟨⟨(R u7 Z723 7),(R Z6528 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1837,(R u121 Z2951 121),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),(R Z6808 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u121 Z2115 121),Z3352,Z5670⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6084,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1384,(R (R Z7360 u28 28) u116 116),Z1384,Z1384⟩,(R u126 Z2386 126),Z3716⟩,⟨⟨(R u76 Z575 76),Z6356,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1704 65),(R (R Z7766 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,Z4989⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z6570,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R Z1870 u116 116),(R u126 (R u121 Z2997 121) 126),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨Z1103,Z6865,Z1103,Z1103⟩,(R Z2162 u58 58),Z3412,(R (R Z5736 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5976,Z35,Z35⟩,⟨(R u7 Z1139 7),Z6894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2244 43),Z3505⟩,⟨⟨(R u71 Z363 71),Z6154,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z7594 u28 28),Z1553,Z1553⟩,(R (R Z2477 u16 16) u64 64),Z3800⟩,⟨⟨(R u29 Z609 29),Z6422,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1788 u3 3),Z7809,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2738 53),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z6644,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2007 71),(R u126 Z3205 126),(R (R Z5587 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),Z7024,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2285,Z3591⟩,⟨⟨(R u65 Z422 65),Z6216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z7688 u28 28),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,(R u121 Z2541 121),Z3866⟩,⟨⟨(R u80 Z680 80),Z6472,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1825,(R Z7844 u116 116),Z1825,Z1825⟩,(R u120 Z2907 120),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨Z917,Z6688,Z917,Z917⟩,(R u120 Z2062 120),Z3322,Z5625⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6052,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z7255 u28 28) u116 116),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2346,Z3651⟩,⟨⟨(R u76 Z481 76),Z6268,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1668 1),(R (R Z7746 u28 28) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2613,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6538 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1848,(R u121 Z2955 121),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u53 (R u29 Z1041 29) 53),Z6848,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,(R u121 Z2128 121),Z3359,Z5696⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6098,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R Z7512 u28 28),Z1390,Z1390⟩,Z2401,Z3729⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6368,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1734 u38 38),Z7772,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2660 u116 116),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z6584,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,(R (R Z1919 u69 69) u102 102),(R (R Z3069 u107 107) u127 127),Z5431⟩,⟨⟨Z1108,Z6875,Z1108,Z1108⟩,Z2180,Z3422,Z5762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5781,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z6881 u116 116),Z1121,Z1121⟩,Z2188,Z3430⟩,⟨⟨(R u71 Z332 71),Z6114,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1430 76),Z7561,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u63 (R u43 Z2413 43) 63),Z3760⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6382,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1753,(R Z7780 u116 116),Z1753,Z1753⟩,Z2665,Z5034⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z6602,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,Z1977,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5441⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5990 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z6899 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,Z3550⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6178,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u29 Z1564 29),(R Z7603 u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2491,Z3835⟩,⟨⟨Z629,Z6436,Z629,Z629⟩,⟨(R Z1814 u67 67),(R Z7815 u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u62 Z2790 62),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z864,Z6656,Z864,Z864⟩,(R u71 Z2018 71),(R (R u126 Z3210 126) u128 128),(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,(R Z6024 u116 116),Z87,Z87⟩,⟨(R (R Z1207 u20 20) u56 56),Z7138,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2295,Z3619⟩,⟨⟨Z436,Z6232,Z436,Z436⟩,⟨(R u80 Z1635 80),(R Z7733 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2572,Z3876⟩,⟨⟨(R u80 Z693 80),Z6492,(R u80 Z693 80),(R u80 Z693 80)⟩,Z1830,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),(R Z6712 u116 116),(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z2078 u102 102),Z3327,(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6064 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1369,(R Z7288 u116 116),Z1369,Z1369⟩,(R u62 Z2358 62),Z3690⟩,⟨⟨(R u76 Z520 76),Z6280,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1689 65),(R Z7756 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z6554 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1857,(R u121 Z2960 121),(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6855,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2147,Z3380,(R (R Z5715 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5954,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,Z6887,Z1126,Z1126⟩,(R u43 Z2207 43),Z3447⟩,⟨⟨(R u7 Z337 7),Z6124,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z7578 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R (R Z2450 u107 107) u127 127),Z3778⟩,⟨⟨(R u76 Z588 76),Z6398,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1760 u102 102),Z7791,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2680,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6620,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1987 7),(R (R Z3123 u116 116) u128 128),(R (R Z5459 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6000,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),(R Z6972 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2268 u12 12),Z3566⟩,⟨⟨(R u1 Z389 1),(R Z6194 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u93 93),Z7631,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2501 u128 128),Z3858⟩,⟨⟨(R Z647 u69 69),Z6446,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1818,(R Z7828 u116 116),Z1818,Z1818⟩,Z2825,(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z897,(R Z6668 u116 116),Z897,Z897⟩,(R u71 Z2023 71),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6032,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u120 Z1224 120),(R Z7168 u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2316 u61 61),Z3637⟩,⟨⟨(R u26 Z459 26),Z6248,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u80 Z1644 80),(R Z7737 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2585 u58 58),Z3881⟩,⟨⟨(R u7 Z719 7),Z6512,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1834,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6803,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u57 (R u43 Z2095 43) 57),Z3339,(R (R Z5661 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6078,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1376,Z7340,Z1376,Z1376⟩,(R u126 Z2377 126),Z3708⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6350,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1698 65),(R Z7763 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2651,Z4981⟩,⟨⟨(R u80 Z787 80),(R (R Z6562 u28 28) u116 116),(R u80 Z787 80),(R u80 Z787 80)⟩,(R Z1867 u116 116),(R u121 Z2964 121),Z5253⟩,⟨⟨Z1082,Z6860,Z1082,Z1082⟩,(R Z2157 u58 58),Z3386,(R (R Z5730 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5964,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),(R Z6891 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R u43 Z2214 43) u59 59),Z3498⟩,⟨⟨(R u7 Z344 7),Z6148,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),(R Z7591 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2454,Z3793⟩,⟨⟨(R u76 Z592 76),(R Z6410 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1764 u102 102),Z7799,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u53 Z2729 53),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z6634,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1995 7),(R u126 Z3197 126),Z5483⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6008,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z6997 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2282,Z3575⟩,⟨⟨(R u65 Z415 65),Z6208,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u127 127),(R Z7649 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2515 57),Z3862⟩,⟨⟨Z652,(R Z6456 u28 28),Z652,Z652⟩,⟨Z1822,(R Z7832 u116 116),Z1822,Z1822⟩,(R u120 Z2857 120),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z6680,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2053 u38 38) u56 56),Z3319,Z5611⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6040,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1277 121),Z7224,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2336,Z3645⟩,⟨⟨(R u76 Z470 76),Z6260,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1659,(R Z7743 u28 28),Z1659,Z1659⟩,(R Z2610 u116 116),Z3886⟩,⟨⟨(R u7 Z725 7),Z6532,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1838,(R u121 Z2952 121),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z6839 u28 28),Z1023,Z1023⟩,(R u121 Z2117 121),Z3353,Z5680⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6086,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1385,Z7385,Z1385,Z1385⟩,(R u126 Z2390 126),Z3718⟩,⟨⟨(R u76 Z576 76),(R Z6362 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1706,(R Z7767 u28 28),Z1706,Z1706⟩,Z2657,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u80 Z794 80),Z6572,(R u80 Z794 80),(R u80 Z794 80)⟩,Z1871,(R u121 Z3046 121),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z1104,(R Z6867 u116 116),Z1104,Z1104⟩,Z2164,Z3413,(R (R Z5741 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z6895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2245 43),Z3506⟩,⟨⟨(R u71 Z364 71),Z6158,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u29 Z1554 29),(R (R Z7595 u28 28) u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2480 u16 16) u64 64),Z3803⟩,⟨⟨(R u29 Z615 29),Z6424,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1794,(R Z7810 u116 116),Z1794,Z1794⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6646 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2010 71),(R u126 Z3206 126),Z5588⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,(R Z7097 u28 28),Z1177,Z1177⟩,(R u76 Z2286 76),Z3613⟩,⟨⟨(R u65 Z424 65),Z6218,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7693 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2542 121),Z3868⟩,⟨⟨(R u80 Z681 80),Z6476,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1826,(R Z7846 u116 116),Z1826,Z1826⟩,(R u120 Z2908 120),(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6694 u116 116),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u120 Z2064 120),Z3323,Z5626⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6054,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1341,Z7258,Z1341,Z1341⟩,Z2347,Z3661⟩,⟨⟨Z484,Z6272,Z484,Z484⟩,⟨(R u1 Z1672 1),(R Z7747 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2619,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z6542 u28 28),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1849,(R u121 Z2956 121),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6849,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R Z2131 u107 107),Z3372,(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6100,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z7522 u28 28),Z1391,Z1391⟩,(R u43 Z2402 43),Z3735⟩,⟨⟨(R u76 Z580 76),Z6370,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1740,(R Z7774 u116 116),Z1740,Z1740⟩,(R Z2661 u116 116),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u80 Z798 80),Z6586,(R u80 Z798 80),(R u80 Z798 80)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3071,Z5435⟩,⟨⟨Z1113,(R Z6876 u116 116),Z1113,Z1113⟩,Z2183,Z3424,Z5766⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25313 ok25313)
