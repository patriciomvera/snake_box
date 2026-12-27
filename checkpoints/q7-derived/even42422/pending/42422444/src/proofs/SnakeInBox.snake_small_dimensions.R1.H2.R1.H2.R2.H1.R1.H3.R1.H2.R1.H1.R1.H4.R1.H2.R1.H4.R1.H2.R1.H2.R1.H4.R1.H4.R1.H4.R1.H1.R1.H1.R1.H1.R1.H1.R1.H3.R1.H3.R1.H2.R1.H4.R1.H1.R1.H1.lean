import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085067) (lf 8781370836397368541204) (lf 90117)) (node (lf 1333122667527831560) (lf 1035922479140896812) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6107603027) (lf 1035953265466703944) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 1103509463866605616) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9195012228) (lf 102263910383674) (lf 7305658333195195957270) (lf 9195012228)) (node (lf 12550856883) (lf 125351037042740) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961290) (lf 9150621013826612281444) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 6124985639985762959368) (lf 3195149) (lf 3195149))) (node (node (lf 100065692762246) (lf 1117018061242564708) (lf 8560172043696106668064) (lf 100065692762246)) (node (lf 9224218816401005428890) (lf 1116992771199664182) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273482311) (lf 1103464382010146836) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277119) (lf 8781397851398063046664) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 1117009263874179096) (lf 882806693846089776) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9371927876426256826426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 110621361574202983892762670) (lf 1103490771094913056) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359091) (lf 7969687071156861091852) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 9060286516) (lf 8560036929110215540756) (lf 1335431)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237843) (lf 981901274113589332) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089211) (lf 1130525565012131902) (lf 2089211) (lf 2089211))) (node (node (lf 253969) (lf 126452897726536) (lf 6051252716781923729434) (lf 253969)) (node (lf 11437260579116744491030) (lf 7114244148) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 1130485978969063432) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 828744803935240200) (lf 3195163) (lf 3195163))) (node (node (lf 3959644179) (lf 11543085080) (lf 7305703376888051138596) (lf 3959644179)) (node (lf 96114251522628260181950494) (lf 125356540198966) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805324288199) (lf 1103490770289606676) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 909828288926007304) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 1035953265466703896) (lf 909834889216999492) (lf 11476967587)) (node (lf 56630687899719) (lf 981890277923422272) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 1103489671851704356) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 6494001588452941152268) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 136348502523956) (lf 7969876226739257507860) (lf 4630618117)) (node (lf 103915728511141) (lf 1144008871808679980) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834326425623) (lf 15301640278) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975096895) (lf 1103512763877933126) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3422773267) (lf 1106006) (lf 7453250302382673575962) (lf 3422773267)) (node (lf 135802505322663) (lf 1117019159478976564) (lf 135802505322663) (lf 135802505322663)) (node (lf 17047478430) (lf 1103489669972656136) (lf 17047478430) (lf 17047478430)) (node (lf 3457321) (lf 7969687068957837836296) (lf 3457321) (lf 3457321))) (node (node (lf 6241345557) (lf 954863182198259736) (lf 8191246171619522560036) (lf 6241345557)) (node (lf 1581121) (lf 864793388808405050) (lf 1581121) (lf 1581121)) (node (lf 7047274569) (lf 1103489670912180246) (lf 7047274569) (lf 7047274569)) (node (lf 3359063) (lf 8560181037701221892104) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 1116987273641361452) (lf 7969885260326791331908) (lf 125905692565667)) (node (lf 48933166948361) (lf 125357211287616) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 138001058676774) (lf 1859763) (lf 1859763)) (node (lf 100064618266648) (lf 5682272796012252938260) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 188423) (lf 100064887128118) (lf 8559982887014198624278) (lf 188423)) (node (lf 4228243495) (lf 1035930175722176564) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 139652607492186) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 5682227753418909384712) (lf 3252619) (lf 3252619))) (node (node (lf 5704687637) (lf 1117012563684425818) (lf 7305658338692754096160) (lf 5704687637)) (node (lf 34638576115739) (lf 864791188845625398) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 1130493675819008012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 7010501413119470108680) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 12885426200) (lf 999900283486847014) (lf 4228112411)) (node (lf 869299194305052832) (lf 1144016568389795898) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 109412288176133265261609034) (lf 1130507970409906202) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539301) (lf 7231790286609372577804) (lf 3539301) (lf 3539301))) (node (node (lf 126455045701766) (lf 8412553061706957799468) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663117) (lf 1117009263874179144) (lf 1663117) (lf 1663117)) (node (lf 8523800679) (lf 1130511270018580522) (lf 8523800679) (lf 8523800679)) (node (lf 126452897726488) (lf 7305604288900155785236) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 548875) (lf 94567060553772) (lf 7231862348601457147924) (lf 548875)) (node (lf 58827831894059) (lf 8043735273822407524396) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 126450951569480) (lf 14698586323) (lf 14698586323)) (node (lf 136905775456441) (lf 138001461477438) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221195) (lf 105562445103168) (lf 7231916392896497319958) (lf 221195)) (node (lf 12550824083) (lf 139646433034292) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825607806998102042) (lf 1144050653250650218) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 7305577260705321746440) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 1144040758250029158) (lf 8191327234213792120864) (lf 13745439023113)) (node (lf 12953559213) (lf 954863183674900534) (lf 12953559213) (lf 12953559213)) (node (lf 56631493189671) (lf 1130491477332590612) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 7305676339897124077576) (lf 3408193) (lf 3408193))) (node (node (lf 12886220958) (lf 125351037157400) (lf 1044936280431722544) (lf 12886220958)) (node (lf 11953940559313576148996) (lf 136351925076026) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927409) (lf 1130525562998865952) (lf 16040927409) (lf 16040927409)) (node (lf 3539315) (lf 6272613637970259607564) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597579) (lf 9328836660) (lf 8560054943508725055508) (lf 1597579)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 136353669906516) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007709) (lf 1103490773510832196) (lf 1007709) (lf 1007709))) (node (node (lf 1302663) (lf 14228185172) (lf 828750302701420570) (lf 1302663)) (node (lf 11437512784544503480342) (lf 1035947767908483124) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 1130493675550572552) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 7453160220494521352200) (lf 3391773) (lf 3391773))) (node (node (lf 102815008776339) (lf 100059182432280) (lf 855785095276511268) (lf 102815008776339)) (node (lf 106115691372703) (lf 139650191573046) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394310) (lf 1130525562193559572) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162443) (lf 1071957875511640072) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 136347495776280) (lf 1071964475802632260) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1116998268757803072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056437) (lf 1103492970386636836) (lf 2056437) (lf 2056437)) (node (lf 3506557) (lf 7969741114352389636108) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9463472261) (lf 837769590141796363) (lf 8560199058696801173524) (lf 9463472261)) (node (lf 846773498580123812) (lf 954863182198259764) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 103367511432038939215151126) (lf 17046683734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902398014) (lf 1103509465611436106) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013707411) (lf 125353654517846) (lf 8560172040397571784730) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1144050653250650164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 1130514566271811592) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 6493974564656153624584) (lf 3260715) (lf 3260715))) (node (node (lf 6241394701) (lf 100062672109592) (lf 8560289139485441769508) (lf 6241394701)) (node (lf 175926222913568) (lf 8486367067296275890234) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032777) (lf 1130522263792844822) (lf 8121032777) (lf 8121032777)) (node (lf 3359067) (lf 8781623031379431981064) (lf 3359067) (lf 3359067))) (node (node (lf 1026915284114751620) (lf 8043600165833586163756) (lf 8781560015069509140550) (lf 1026915284114751620)) (node (lf 12101532535098123517960) (lf 139650862661696) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 991349) (lf 1130512369261789222) (lf 991349) (lf 991349)) (node (lf 9060286488) (lf 6493929535256949604372) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1237127) (lf 102263910105146) (lf 7231844335302459260950) (lf 1237127)) (node (lf 3288719405) (lf 105557948629044) (lf 3288719405) (lf 3288719405)) (node (lf 1777876) (lf 1117012562409242714) (lf 1777876) (lf 1777876)) (node (lf 3416479) (lf 6272523563778688778248) (lf 3416479) (lf 3416479))) (node (node (lf 116558232961156) (lf 15301640203) (lf 7305676353091263610912) (lf 116558232961156)) (node (lf 11585104751532957843482) (lf 8412580088802280210486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678058756990325784612) (lf 134702523580428) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 8191093033839028895752) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 1144019866924613656) (lf 7969876236634862157862) (lf 6375858207)) (node (lf 4765294659) (lf 954865382698156090) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 1130522264061280282) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 8191020978444014092300) (lf 3457383) (lf 3457383))) (node (node (lf 3288653861) (lf 864785691287486508) (lf 3288653861) (lf 3288653861)) (node (lf 1613965) (lf 139646433149000) (lf 1613965) (lf 1613965)) (node (lf 7986798647) (lf 1130525563669954602) (lf 7986798647) (lf 7986798647)) (node (lf 136348502523928) (lf 8781343814799604269076) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 6272640663966070390804) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 9150539918246993887276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 139646433312840) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933496) (lf 138003608961118) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269899) (lf 1035933476740448320) (lf 891813891356016662) (lf 1269899)) (node (lf 11363716796102272647188) (lf 1026937269984591924) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 138001460928574) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 8559955857719852957704) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 139647037456490) (lf 828753601907441700) (lf 48929945346057)) (node (lf 69823350956091) (lf 1035927976699150390) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798886) (lf 1103473178103300116) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 7231916385199915925512) (lf 3178821) (lf 3178821))) (node (node (lf 1573025) (lf 14630469656) (lf 7969885249331675054128) (lf 1573025)) (node (lf 15369674949) (lf 1035930175990972474) (lf 15369674949) (lf 15369674949)) (node (lf 1007735) (lf 1130494776941264932) (lf 1007735) (lf 1007735)) (node (lf 3424633) (lf 7305631306099873546252) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 7969786154746709934100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 8486529189186280128556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 9150621005030519259220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 1130525565414785092) (lf 2056413) (lf 2056413))) (node (node (lf 3288473613) (lf 1026937272601968724) (lf 8560009910810986151962) (lf 3288473613)) (node (lf 105015777091735) (lf 868404) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 1103475376321282056) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8781325793804024987656) (lf 3178785) (lf 3178785))) (node (node (lf 981871590588432522) (lf 426008) (lf 972878685588357156) (lf 981871590588432522)) (node (lf 140200551866551) (lf 9371972910223507357750) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266164902) (lf 1130491477466808342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 8560145008904202862600) (lf 3293515) (lf 3293515))) (node (node (lf 8338730055520019054755) (lf 94562832252972) (lf 1044943977549987910) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 981890277923536960) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056439) (lf 1130531060825522212) (lf 2056439) (lf 2056439)) (node (lf 3408255) (lf 828759097855049740) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000375941) (lf 954863182198259723) (lf 8781695095570539806740) (lf 10000375941)) (node (lf 846773498580074636) (lf 1026920777309929524) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426882133) (lf 126450951569494) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678910) (lf 1103509466550960216) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161207443) (lf 136348770959446) (lf 6493992592248802672672) (lf 14161207443)) (node (lf 136902151184567) (lf 837769592020877366) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 1103509461182251016) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 7305631303900850290696) (lf 3391789) (lf 3391789))) (node (node (lf 1279072873855795212) (lf 981886979388424216) (lf 7305703377987562766374) (lf 1279072873855795212)) (node (lf 106115691389089) (lf 954865381221662778) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016101) (lf 1130491477735243802) (lf 16712016101) (lf 16712016101)) (node (lf 3277151) (lf 5682263784414951669772) (lf 3277151) (lf 3277151))) (node (node (lf 1368103) (lf 819749697295401004) (lf 8560289168072744091736) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9371981922920320254016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040053) (lf 1103509463195516966) (lf 2040053) (lf 2040053)) (node (lf 9328836632) (lf 7969669061156398088212) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 4899020805) (lf 981886982408585274) (lf 6125057705276382412822) (lf 4899020805)) (node (lf 4362477585) (lf 12885426228) (lf 4362477585) (lf 4362477585)) (node (lf 16644776148) (lf 136354743648356) (lf 16644776148) (lf 16644776148)) (node (lf 3547567) (lf 7305541231908302716936) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 1106026) (lf 882806692772347936) (lf 47832447000599)) (node (lf 103916399648939) (lf 9371810780636921724982) (lf 103916399648939) (lf 103916399648939)) (node (lf 128108474425509) (lf 1103490769752735756) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 828753600028393480) (lf 3359035) (lf 3359035))) (node (node (lf 14966595743) (lf 126450682888216) (lf 8560181054193896308774) (lf 14966595743)) (node (lf 13624713411) (lf 1026922976333447226) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 1130493677161185312) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 7231799293808627335180) (lf 3441003) (lf 3441003))) (node (node (lf 7046832167) (lf 8412580083304722071596) (lf 7046832167) (lf 7046832167)) (node (lf 5302214727) (lf 119853881704520) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 138001058758704) (lf 16712130743) (lf 16712130743)) (node (lf 819749699509993516) (lf 6493974571253223391252) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1335429) (lf 102258474123275) (lf 7305658332095684329492) (lf 1335429)) (node (lf 102266125508746) (lf 1035922479141011500) (lf 102266125508746) (lf 102266125508746)) (node (lf 102762974726248130400632852) (lf 116555346788436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 1130511271360757822) (lf 1040507) (lf 1040507))) (node (node (lf 3020038157) (lf 9328836680) (lf 8191210135125922136086) (lf 3020038157)) (node (lf 34638307680279) (lf 1144030862041055284) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 1103463281693196296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 6051207670890045292552) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233353) (lf 819749693805658136) (lf 6494019616045590200356) (lf 48930482233353)) (node (lf 69823216705567) (lf 119858981978166) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108608643271) (lf 138001058529300) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 8560081958509419560968) (lf 3162439) (lf 3162439))) (node (node (lf 3422855203) (lf 15435874328) (lf 891817192172601406) (lf 3422855203)) (node (lf 1026937276495052932) (lf 1144016568390074426) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007715) (lf 1130500274499485732) (lf 1007715) (lf 1007715)) (node (lf 3539321) (lf 6493992581253686394892) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483101701) (lf 125353654517812) (lf 972878684514615316) (lf 2483101701)) (node (lf 97318390292621) (lf 1035922479409578028) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834291348) (lf 9372062998708729348180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1810621) (lf 1103500669249847366) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 116557561544788) (lf 828753601236353050) (lf 1204243)) (node (lf 105015642841255) (lf 125351439925300) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202699612319) (lf 134702523547656) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 6493947543058389352456) (lf 3260711) (lf 3260711))) (node (node (lf 2214813717) (lf 136347495333912) (lf 8560145024297365651492) (lf 2214813717)) (node (lf 1144019871287689398) (lf 1116992771199942710) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 57731273498697) (lf 1130500273559961622) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 8560172030501967134728) (lf 3424597) (lf 3424597))) (node (node (lf 3557138469) (lf 11543150636) (lf 1044953873154637912) (lf 3557138469)) (node (lf 57730333745223) (lf 1144019866924793920) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 1130500274633703462) (lf 2056419) (lf 2056419)) (node (lf 9059893259) (lf 7969903243938975268876) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 7010456384819777716246) (lf 13221666949)) (node (lf 7449485359) (lf 102259413696564) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 125358956118106) (lf 66526426882073) (lf 66526426882073)) (node (lf 3187075) (lf 1103512766159634536) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1035947770123173978) (lf 7969732118148251156512) (lf 1220629)) (node (lf 136352328261814) (lf 8486340043499488362550) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 6125057697579801018376) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 105557948629016) (lf 882806693175001126) (lf 2214846487)) (node (lf 106115557105825) (lf 1026922976333332538) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930564976683) (lf 1130496975293464602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 6272559594774731063308) (lf 3391845) (lf 3391845))) (node (node (lf 6912663591) (lf 837764093523214380) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 14227767368) (lf 14698504387) (lf 14698504387)) (node (lf 8523817079) (lf 1130500274902138922) (lf 8523817079) (lf 8523817079)) (node (lf 1138712) (lf 6272586620770541846548) (lf 1138712) (lf 1138712)))) (node (node (node (lf 79791760533807327459983364) (lf 1026922978950807610) (lf 8560027923010472411158) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 116553870278708) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 139653412798566) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 5534689829625983565832) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 16644137080) (lf 1044936279357980704) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 12214403126) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099005867797004452) (lf 1130525561656688652) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3506491) (lf 7453232278088559411208) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 14227767320) (lf 1044936280029069354) (lf 12819095703)) (node (lf 14161600707) (lf 1144016568389910586) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324271) (lf 134702523744288) (lf 69826438324271) (lf 69826438324271)) (node (lf 3285391) (lf 6272586616372495335436) (lf 3285391) (lf 3285391))) (node (node (lf 7046733833) (lf 954857684640268332) (lf 7046733833) (lf 7046733833)) (node (lf 7449731143) (lf 15435874376) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 1130512369932877872) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 94562832187399) (lf 7453205263087864905748) (lf 94562832187399) (lf 94562832187399)))))) (node (node (node (node (node (lf 155653) (lf 11543863340) (lf 6125057704176870785044) (lf 155653)) (node (lf 1400875) (lf 94565114118188) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 125351439925320) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 1130531061630828592) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1122438) (lf 1116994971498381370) (lf 7969741119849947774998) (lf 1122438)) (node (lf 12282388643) (lf 126450682888244) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961242) (lf 1117018059967381604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 6493920521460625080328) (lf 3293453) (lf 3293453))) (node (node (lf 100066162565254) (lf 1144039659006836836) (lf 7969885240535582031904) (lf 100066162565254)) (node (lf 9224227823600260169882) (lf 1144014369366540342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616135) (lf 1130485979774369812) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 6494019600652427411464) (lf 3309887) (lf 3309887))) (node (node (lf 4362346521) (lf 1144030862041055256) (lf 891813893100847152) (lf 4362346521)) (node (lf 1613893) (lf 125356808634426) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 1130512368859136032) (lf 17114718439) (lf 17114718439)) (node (lf 3391859) (lf 8559982881516640485388) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 9328721972) (lf 8781397857995132813332) (lf 1597575)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 125358553464916) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 1103509464806129726) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 9060565064) (lf 6125039693076896153626) (lf 385041)) (node (lf 11437512784544503578662) (lf 136347495612468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 1130488177992351752) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 7010438362724686807048) (lf 3244315) (lf 3244315))) (node (node (lf 6107127827) (lf 1026915279751708696) (lf 7453277329477995986980) (lf 6107127827)) (node (lf 106115691405495) (lf 126456051843126) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608413863) (lf 1130512368053829652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 972878683709308936) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 125351439925272) (lf 972885284000301124) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 12885491776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 679987) (lf 1130511269615927332) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 828753600296828940) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 136348770959412) (lf 8560172037099036901396) (lf 2483200005)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 15435874390) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 1130534361642156102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570256915) (lf 704523) (lf 882806692369694746) (lf 5570256915)) (node (lf 135802505322647) (lf 1144040757645852724) (lf 135802505322647) (lf 135802505322647)) (node (lf 139652943790238) (lf 1130511267736879112) (lf 139652943790238) (lf 139652943790238)) (node (lf 3522857) (lf 8191047997842755108872) (lf 3522857) (lf 3522857))) (node (node (lf 6241345549) (lf 100061329932312) (lf 8560181053094384680996) (lf 6241345549)) (node (lf 35738356162593) (lf 8043645209526441345082) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738633) (lf 1130511268676403222) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 8781541966586139164680) (lf 3408215) (lf 3408215))) (node (node (lf 125905692565637) (lf 1144008871808237612) (lf 8560181070686570725444) (lf 125905692565637)) (node (lf 57729259970569) (lf 126456722931776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 1130507971215212582) (lf 1728691) (lf 1728691)) (node (lf 100064886702104) (lf 5903633724897170210836) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 319495) (lf 1116992772475125814) (lf 6051252714582900473878) (lf 319495)) (node (lf 7449468967) (lf 102261695397940) (lf 7449468967) (lf 7449468967)) (node (lf 12691760790363645214744) (lf 1026940568922259546) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293443) (lf 5903588682303826657288) (lf 3293443) (lf 3293443))) (node (node (lf 10000416900) (lf 1144034161180262490) (lf 7969741125347505913888) (lf 10000416900)) (node (lf 34638576050203) (lf 864791189785149494) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162274341) (lf 1130494775330652172) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 7231862342004387381256) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 1026926274868150296) (lf 1044936279760633894) (lf 6375596059)) (node (lf 869299194036617376) (lf 954865381355978810) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 109412288176133265261609002) (lf 1130511268944838682) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359079) (lf 7305577262904345001996) (lf 3359079) (lf 3359079))) (node (node (lf 1035927981061849222) (lf 837764095804915756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 1144030862041055304) (lf 13624713357) (lf 13624713357)) (node (lf 8523800663) (lf 1103490771766001706) (lf 8523800663) (lf 8523800663)) (node (lf 126453166161944) (lf 7453178241490100633620) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 286739) (lf 94565113888779) (lf 7969732111551181389844) (lf 286739)) (node (lf 58827831861283) (lf 116559775957036) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 1117019159478976584) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 138001998348358) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 352267) (lf 12886007872) (lf 7969786155846221561878) (lf 352267)) (node (lf 837769598262853778) (lf 116554004594740) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350171) (lf 137999045009434) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 7453151213295266594824) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 1144040757645852683) (lf 8560262115688654241824) (lf 48929945346069)) (node (lf 105565801365676) (lf 9150539923744552026166) (lf 105565801365676) (lf 105565801365676)) (node (lf 65428391780423) (lf 1103472078591655956) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 8560054936911655288840) (lf 3440961) (lf 3440961))) (node (node (lf 1319070) (lf 126450683002904) (lf 1071957878195994672) (lf 1319070)) (node (lf 14295802051) (lf 139650460008506) (lf 14295802051) (lf 14295802051)) (node (lf 1958065) (lf 1130531060557086752) (lf 1958065) (lf 1958065)) (node (lf 3252619) (lf 6493974566855176880140) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 119852807651339) (lf 7231916391796985692180) (lf 1335443)) (node (lf 11068262641749675245580) (lf 11543593004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510599237781) (lf 139652204838996) (lf 121510599237781) (lf 121510599237781)) (node (lf 958557) (lf 1130512371275055172) (lf 958557) (lf 958557))) (node (node (lf 10604331142) (lf 14228217940) (lf 7231844337501482516506) (lf 10604331142)) (node (lf 105015777091763) (lf 119853881704500) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810651) (lf 747672312786239496) (lf 1810651) (lf 1810651)) (node (lf 3440925) (lf 7969669054559328321544) (lf 3440925) (lf 3440925))) (node (node (lf 120409073901723) (lf 105557411659800) (lf 882806693040783396) (lf 120409073901723)) (node (lf 140200686117047) (lf 8486529194683838267446) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076870068535266394278) (lf 1103509461987557396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 7305766411889671651336) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 139646433312792) (lf 909835988728627270) (lf 15235080355)) (node (lf 13356253318) (lf 1144019866924679232) (lf 13356253318) (lf 13356253318)) (node (lf 2007267) (lf 1130514568150859812) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 8560036924712169029644) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000343173) (lf 837769595577647158) (lf 8191327227616722354196) (lf 10000343173)) (node (lf 792728653582860428) (lf 100061329932340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038389123694614) (lf 1035953265466703958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310388959) (lf 1130531063375659082) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161191059) (lf 126452897726550) (lf 8191327230915257237530) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7084387493895012302902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 1103500665089097736) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 828750301493461000) (lf 3309867) (lf 3309867))) (node (node (lf 6241296397) (lf 1144014369366392856) (lf 828755801064947750) (lf 6241296397)) (node (lf 106115691421873) (lf 864793390150582330) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257893) (lf 1130525562327777302) (lf 15638257893) (lf 15638257893)) (node (lf 3391835) (lf 8560289124092278980616) (lf 3391835) (lf 3391835))) (node (node (lf 125355399856260) (lf 100067101294636) (lf 8560262136579375169606) (lf 125355399856260)) (node (lf 1663051) (lf 1026926275271098432) (lf 1663051) (lf 1663051)) (node (lf 958565) (lf 1130514568285077542) (lf 958565) (lf 958565)) (node (lf 9328721944) (lf 828744804740546580) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 1368199) (lf 954865381221548043) (lf 7305631311597431685142) (lf 1368199)) (node (lf 4362477615) (lf 954868679756480564) (lf 4362477615) (lf 4362477615)) (node (lf 16644776148) (lf 1144034160576118874) (lf 16644776148) (lf 16644776148)) (node (lf 3449251) (lf 6493884492663606050824) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 15301959780) (lf 7305703374689027883040) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 8486367065097252634678) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076771388835266596) (lf 138001058463756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 8560027915313891016712) (lf 3408183) (lf 3408183))) (node (node (lf 10805829787) (lf 116553870278680) (lf 7453376409769309945894) (lf 10805829787)) (node (lf 5033730115) (lf 9371900854828492554298) (lf 5033730115) (lf 5033730115)) (node (lf 7315742765) (lf 1130525562596212762) (lf 7315742765) (lf 7315742765)) (node (lf 3539303) (lf 8559955859918876213260) (lf 3539303) (lf 3539303))) (node (node (lf 2617548809) (lf 864785692227010604) (lf 2617548809) (lf 2617548809)) (node (lf 1810573) (lf 14630469704) (lf 1810573) (lf 1810573)) (node (lf 7986667575) (lf 1103509463463952426) (lf 7986667575) (lf 7986667575)) (node (lf 139647037456408) (lf 6051252713483388846100) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 1106053) (lf 1144008872412823596) (lf 6494001592850987663380) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 981879282807259180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981901281160872082) (lf 1144050653250650184) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531563521802424) (lf 134705745166440) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 972878684648833046) (lf 1400971)) (node (lf 1387172460461588500) (lf 1035944469373550644) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 138002266234954) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 8781316786604770230280) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 139647305891946) (lf 7305658340891777351716) (lf 18143619751945)) (node (lf 69823350956087) (lf 100062672371766) (lf 69823350956087) (lf 69823350956087)) (node (lf 108203214755541699262988326) (lf 1130494775867523092) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 7305703361494888349704) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 119853881704472) (lf 8191246178216592326704) (lf 1335331)) (node (lf 14295801989) (lf 9150620990736868098106) (lf 14295801989) (lf 14295801989)) (node (lf 974947) (lf 1103475378200330276) (lf 974947) (lf 974947)) (node (lf 3449251) (lf 7453205258689818394636) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 1138740) (lf 8560081965106489327636) (lf 1089541)) (node (lf 11068532859376786243596) (lf 1026915280154820652) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406036) (lf 9371981933915436531796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056381) (lf 1103509465208782916) (lf 2056381) (lf 2056381))) (node (node (lf 2214731785) (lf 1035944471588290644) (lf 6493992588950267789338) (lf 2214731785)) (node (lf 135802505339063) (lf 16643981364) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 1130496974085505032) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 5903651732698609958920) (lf 3244321) (lf 3244321))) (node (node (lf 981886983952621706) (lf 125351036878872) (lf 999900283352629284) (lf 981886983952621706)) (node (lf 140200551866527) (lf 1035927976967716918) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 1130493676490096662) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 8781505937789120135176) (lf 3342667) (lf 3342667))) (node (node (lf 1351717) (lf 954857684640104492) (lf 1071965575314260038) (lf 1351717)) (node (lf 48933166964805) (lf 12885606464) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 1103512761596231716) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 7305703363693911605260) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074117765) (lf 954863185889493046) (lf 6051225692985136201750) (lf 11074117765)) (node (lf 3288719403) (lf 1035927976698888244) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 136347495776342) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443547838) (lf 1130534362850115672) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013756563) (lf 14630469643) (lf 828752502127362080) (lf 12013756563)) (node (lf 12886417590) (lf 8043618185729653817398) (lf 12886417590) (lf 12886417590)) (node (lf 15504007363) (lf 1130531058946473992) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 7969714090555602108424) (lf 3440941) (lf 3440941))) (node (node (lf 1279072873453092876) (lf 12482723864) (lf 7969786164642314584102) (lf 1279072873453092876)) (node (lf 106115691323553) (lf 102260353335354) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093924) (lf 1130493676758532122) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 5903624713299868942348) (lf 3318163) (lf 3318163))) (node (node (lf 3154436131) (lf 9150404810258172526636) (lf 3154436131) (lf 3154436131)) (node (lf 12175328513094792527882) (lf 1144019866924957760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007269) (lf 1130531060959739942) (lf 2007269) (lf 2007269)) (node (lf 119856096296984) (lf 8559964871516177481748) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1677860873) (lf 981886982677020730) (lf 6493992586751244533782) (lf 1677860873)) (node (lf 11215908654132681342992) (lf 1026926274868150324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 139653278580836) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7969624018563054534664) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 868363) (lf 891813892027105312) (lf 84022336846697872777953286)) (node (lf 103916399648923) (lf 954863182198407222) (lf 103916399648923) (lf 103916399648923)) (node (lf 125909316706469) (lf 1130512367516958732) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 7010510420318724866056) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 136347495497752) (lf 8781559997477323096102) (lf 10671579287)) (node (lf 14161584323) (lf 1035930175722405946) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 1130494776672829472) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 8559964867118130970636) (lf 3457387) (lf 3457387))) (node (node (lf 7046750217) (lf 864785693569187884) (lf 7046750217) (lf 7046750217)) (node (lf 6375989323) (lf 1117012562409111624) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 1130507971886301232) (lf 17114783975) (lf 17114783975)) (node (lf 837764092583575559) (lf 828750302298767380) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 1597573) (lf 102263909990452) (lf 7453232284685629177876) (lf 1597573)) (node (lf 837764100167843978) (lf 94565114232876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974708232082422267924) (lf 1117009263874195540) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007723) (lf 1130512370872401982) (lf 1007723) (lf 1007723))) (node (node (lf 9887652990688889487364) (lf 119856096297032) (lf 8560172038198548529174) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 704564) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1130484879457419272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 6124994647185017716744) (lf 3326231) (lf 3326231))) (node (node (lf 10330573011789929414664) (lf 837764092583575576) (lf 828759099465662500) (lf 10330573011789929414664)) (node (lf 96111964126363120197550110) (lf 8486484158687564480566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 1103486372243030036) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 855785093397463048) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 868376) (lf 972881985465417790) (lf 2886000675)) (node (lf 1630279) (lf 9372062984415078187066) (lf 1630279) (lf 1630279)) (node (lf 1007699) (lf 134702523777060) (lf 1007699) (lf 1007699)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 126452897726516) (lf 999900282278887444) (lf 4630585349)) (node (lf 103915460059301) (lf 9150620983040286703660) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775721031) (lf 14630469718) (lf 52232775721031) (lf 52232775721031)) (node (lf 137455329837244) (lf 1130525565549002822) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 7305658335394219212826) (lf 1543675923)) (node (lf 105015642841239) (lf 1117018059967332404) (lf 105015642841239) (lf 105015642841239)) (node (lf 17047478490) (lf 138001058430984) (lf 17047478490) (lf 17047478490)) (node (lf 3309863) (lf 828747002958528520) (lf 3309863) (lf 3309863))) (node (node (lf 2214813709) (lf 139646432870424) (lf 7969876235535350530084) (lf 2214813709)) (node (lf 1144019871287689374) (lf 1144014369366818870) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047274597) (lf 134702523662358) (lf 7047274597) (lf 7047274597)) (node (lf 3473749) (lf 7453376393276635529224) (lf 3473749) (lf 3473749))) (node (node (lf 6778363941) (lf 1026915279751774252) (lf 1071975470918910040) (lf 6778363941)) (node (lf 48933166964745) (lf 119859653066816) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 101166210785318) (lf 2056403) (lf 2056403)) (node (lf 94567328481304) (lf 8560199054298754662412) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 13221798021) (lf 1035927978913873974) (lf 7231817313704694988822) (lf 13221798021)) (node (lf 3154468903) (lf 954865381221548084) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 126458467762266) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139))) (node (node (lf 3556974613) (lf 1035947770391609434) (lf 8560027928508030550048) (lf 3556974613)) (node (lf 16644571321) (lf 837769593363054646) (lf 16644571321) (lf 16644571321)) (node (lf 55531981545509) (lf 1130485979237498892) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309873) (lf 6272631650169745866760) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 954868679756480536) (lf 891813892429758502) (lf 4228128799)) (node (lf 106115288670369) (lf 1035930175722291258) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801099) (lf 1130500273828397082) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 6493920523659648335884) (lf 3424613) (lf 3424613))) (node (node (lf 88859811120685952352403462) (lf 7822257251347178405932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860392116362) (lf 1026937269984591944) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147495) (lf 138001058709546) (lf 8121147495) (lf 8121147495)) (node (lf 125353386082328) (lf 6493947549655459119124) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 9195012228) (lf 1035930178205564986) (lf 6494001593950499291158) (lf 9195012228)) (node (lf 3691421747) (lf 5771952180) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 16643981418) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 5682263782215928414216) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 17046683659) (lf 7305766425083811184672) (lf 100615985488019)) (node (lf 9224227824150620029098) (lf 1026920777310076982) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099004218327990436) (lf 1103509461450686476) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522875) (lf 7969741112153366380552) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 1026937269984591896) (lf 8560181056392919564330) (lf 14966579351)) (node (lf 15235342531) (lf 119859250413626) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291535) (lf 138001058627616) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309935) (lf 828747003226963980) (lf 3309935) (lf 3309935))) (node (node (lf 7046832137) (lf 94563771940908) (lf 7046832137) (lf 7046832137)) (node (lf 7449862223) (lf 868424) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1130514568956166192) (lf 2039929) (lf 2039929)) (node (lf 954857688331354156) (lf 7969714097152671875092) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 6493992585651732906004) (lf 548869)) (node (lf 58826892337187) (lf 1116987273641525292) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107586627) (lf 1117018059967332424) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988130267224) (lf 1130534360165761072) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1138699) (lf 1144016568994218042) (lf 8191102048734865047574) (lf 1138699)) (node (lf 12282388627) (lf 7114129460) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 1144039658134257764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162383) (lf 828743704423596040) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 126453166194790) (lf 8560181050895361425440) (lf 819742003734659206)) (node (lf 12953559227) (lf 116560447045686) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616103) (lf 1130488178797658132) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 828755799051681800) (lf 3350935) (lf 3350935))) (node (node (lf 35736342700049) (lf 119852807929880) (lf 972878686393663536) (lf 35736342700049)) (node (lf 55531042054213) (lf 126456320278586) (lf 55531042054213) (lf 55531042054213)) (node (lf 17047609574) (lf 1130514567882424352) (lf 17047609574) (lf 17047609574)) (node (lf 3424627) (lf 6051252709085342334988) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 116553870114827) (lf 6494019607249497178132) (lf 1204363)) (node (lf 24741897609229) (lf 981879283881033772) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 126458065109076) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056379) (lf 1130531062570352702) (lf 2056379) (lf 2056379))) (node (node (lf 81605370723245044590002182) (lf 136348770959432) (lf 6272613645666841002010) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 14630469684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761947) (lf 1130491476527284232) (lf 761947) (lf 761947)) (node (lf 3277083) (lf 7231799291609604079624) (lf 3277083) (lf 3277083))) (node (node (lf 6107389979) (lf 1035922479140667416) (lf 7969786163542802956324) (lf 6107389979)) (node (lf 106115691405471) (lf 12214681654) (lf 106115691405471) (lf 106115691405471)) (node (lf 127008828350631) (lf 1130514567077117972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408201) (lf 999900281473581064) (lf 3408201) (lf 3408201))) (node (node (lf 15235063971) (lf 1144039658134208536) (lf 999906881764573252) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1035933474257174592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 111830139851395718072385586) (lf 1103490771363348516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 7305658327697637818380) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630683653) (lf 139646432870411) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 103915728511117) (lf 837769590141796404) (lf 103915728511117) (lf 103915728511117)) (node (lf 65426780905495) (lf 868438) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 1103500669518282826) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10134659219) (lf 1138774) (lf 891813891624452122) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 136347495776308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 891787500862357512) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 6051252706886319079432) (lf 3195179) (lf 3195179))) (node (node (lf 2214764557) (lf 1026920777309929496) (lf 8191327236412815376420) (lf 2214764557)) (node (lf 175926223028272) (lf 105565599039546) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032805) (lf 1130512368188047382) (lf 8121032805) (lf 8121032805)) (node (lf 3178841) (lf 8191327221019652587528) (lf 3178841) (lf 3178841))) (node (node (lf 94569074278532) (lf 6863008545114027376684) (lf 8560262135479863541828) (lf 94569074278532)) (node (lf 57730333745161) (lf 12885770304) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056518695862450) (lf 1130511269750145062) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 102263909990424) (lf 6124994653782087483412) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 581639) (lf 1144014369366392843) (lf 6493974572352735019030) (lf 581639)) (node (lf 7449600047) (lf 1116994970222805044) (lf 7449600047) (lf 7449600047)) (node (lf 12691900403601495457816) (lf 1035947768177016922) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 1144034161448697946) (lf 8191102054232423186464) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 8043645207327418089526) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 1130496974353940492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 7305649318299359805448) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 105560230330392) (lf 1071957877524906022) (lf 4228112407)) (node (lf 869298094524989600) (lf 8043735281518988918842) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 109412288167125515646877738) (lf 1130512368456482842) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408231) (lf 7453151215494289850380) (lf 3408231) (lf 3408231))) (node (node (lf 126456052375686) (lf 9150422824656682041388) (lf 126456052375686) (lf 126456052375686)) (node (lf 14832722061) (lf 704584) (lf 14832722061) (lf 14832722061)) (node (lf 8523800631) (lf 1130512369530224682) (lf 8523800631) (lf 8523800631)) (node (lf 7113736203) (lf 7969687075554907602964) (lf 7113736203) (lf 7113736203))))) (node (node (node (node (lf 548883) (lf 94567328989228) (lf 8191093040436098662420) (lf 548883)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1144040757645852744) (lf 14295916691) (lf 14295916691)) (node (lf 136904835801273) (lf 138002266783818) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 614411) (lf 12885426187) (lf 8191147084731138834454) (lf 614411)) (node (lf 1387172460461703204) (lf 981901273039798324) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 137999850315814) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 7969660047360073564168) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 1144040758518464614) (lf 8560289137286418513952) (lf 18143619768329)) (node (lf 1564735) (lf 12214517814) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 738671711003901972) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 828759097586614280) (lf 3522881) (lf 3522881))) (node (node (lf 12886220958) (lf 7114244120) (lf 7305793455477668479024) (lf 12886220958)) (node (lf 15369543875) (lf 1026922976736215098) (lf 15369543875) (lf 15369543875)) (node (lf 1908913) (lf 1130534359092019232) (lf 1908913) (lf 1908913)) (node (lf 3375481) (lf 828750301761896460) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 119856096297012) (lf 7305703368091958116372) (lf 1597587)) (node (lf 11068532859376786292772) (lf 136350985551916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307415701) (lf 1026937270387376212) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 1130514570298343492) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 1026937272333533268) (lf 7305631313796454940698) (lf 1140957193)) (node (lf 101717107957927) (lf 15301640244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 747672313188892680) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 8191029983444245594120) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 4832264216) (lf 891813892295540772) (lf 120409073868947)) (node (lf 140200686117023) (lf 1026920777712959542) (lf 140200686117023) (lf 140200686117023)) (node (lf 8781695141208057757862) (lf 1130534358286712852) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244363) (lf 7453340364479616499720) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 819749693805723692) (lf 972886383511928902) (lf 12013887651)) (node (lf 126457193447558) (lf 954868679890862144) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007251) (lf 1130525563267301412) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 828755799320117260) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 100064618414134) (lf 8560262109091584475156) (lf 11074084997)) (node (lf 846773498580123788) (lf 981884780365135924) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1777753) (lf 125351439925334) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 1130534361910591562) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 126453166162006) (lf 8560262112390119358490) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 837769591081353270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 1130522262853320712) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 7010483398720960593928) (lf 3326251) (lf 3326251))) (node (node (lf 1279039888104259596) (lf 864793387331960856) (lf 8560054953404329705510) (lf 1279039888104259596)) (node (lf 106115691421857) (lf 9150449853951027707962) (lf 106115691421857) (lf 106115691421857)) (node (lf 136904835916005) (lf 1130531059885998102) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 8781695088973470040072) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 8560289158177139441734) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 9371972915721065496640) (lf 58829979639883) (lf 58829979639883)) (node (lf 958549) (lf 1103500667102363686) (lf 958549) (lf 958549)) (node (lf 116557561364504) (lf 7010438369321756573716) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1630343) (lf 954865384912748602) (lf 7969714098252183502870) (lf 1630343)) (node (lf 4362477613) (lf 105558888153140) (lf 4362477613) (lf 4362477613)) (node (lf 16644776148) (lf 126459138850916) (lf 16644776148) (lf 16644776148)) (node (lf 3482023) (lf 828739306377019400) (lf 3482023) (lf 3482023))) (node (node (lf 14228299908) (lf 15436144742) (lf 8560081971703559094304) (lf 14228299908)) (node (lf 105016045559979) (lf 864791191127326774) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304034852) (lf 1130507969470382092) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424567) (lf 6272640657369000624136) (lf 3424567) (lf 3424567))) (node (node (lf 10805829783) (lf 589848) (lf 7969885243834116915238) (lf 10805829783)) (node (lf 5033746499) (lf 981886979388653626) (lf 5033746499) (lf 5033746499)) (node (lf 7315693613) (lf 1130531060154433562) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 8781316788803793485836) (lf 3359083) (lf 3359083))) (node (node (lf 7046750245) (lf 8043645201829859950636) (lf 7046750245) (lf 7046750245)) (node (lf 14832672909) (lf 1026940568519524424) (lf 14832672909) (lf 14832672909)) (node (lf 17114800375) (lf 1130531061228175402) (lf 17114800375) (lf 17114800375)) (node (lf 94567060111404) (lf 6125039689778361270292) (lf 94567060111404) (lf 94567060111404))))) (node (node (node (node (lf 1138821) (lf 100059182432267) (lf 828753600833699860) (lf 1138821)) (node (lf 102815948431523) (lf 11543429164) (lf 102815948431523) (lf 102815948431523)) (node (lf 1744981) (lf 14227783764) (lf 1744981) (lf 1744981)) (node (lf 1121530463204868280) (lf 138004280049768) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1663115) (lf 116557292929096) (lf 999900282413105174) (lf 1663115)) (node (lf 1499191) (lf 116555346772020) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 138004682154094) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 5682272789415183171592) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233365) (lf 1144050654123114616) (lf 7969741127546529169444) (lf 48930482233365)) (node (lf 69823216705591) (lf 1116992771199778870) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118569510) (lf 1130500273425743892) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227973) (lf 7969786148149640167432) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 1144034160575987736) (lf 8560181059691454447664) (lf 2617548835)) (node (lf 15369543813) (lf 9371981919621785370682) (lf 15369543813) (lf 15369543813)) (node (lf 974931) (lf 1130496975964553252) (lf 974931) (lf 974931)) (node (lf 3473785) (lf 7969714092754625363980) (lf 3473785) (lf 3473785)))) (node (node (node (lf 872488965) (lf 125353386082356) (lf 8781442893991406600212) (lf 872488965)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 1117009263874359380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 1130534361507938372) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 116557293109332) (lf 828752501724708890) (lf 3288473609)) (node (lf 101717107859607) (lf 17046683700) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382577569822) (lf 1103478674856214536) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277089) (lf 6051225685288554807304) (lf 3277089) (lf 3277089))) (node (node (lf 981886983751221386) (lf 126450682724376) (lf 1044936279626416164) (lf 981886983751221386)) (node (lf 140200551833759) (lf 9150620988537844842550) (lf 140200551833759) (lf 140200551833759)) (node (lf 1908841) (lf 1130494776001740822) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 7305793433487435923464) (lf 3375445) (lf 3375445))) (node (node (lf 3557072931) (lf 94563771777068) (lf 1044946176573243466) (lf 3557072931)) (node (lf 57729259987013) (lf 105560230510656) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 1130534359360454692) (lf 2023635) (lf 2023635)) (node (lf 3473791) (lf 8560081960708442816524) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221601413) (lf 100064886964278) (lf 6125012669280108625942) (lf 13221601413)) (node (lf 3288719399) (lf 100062672109620) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 139646433312854) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555359906676926) (lf 1130531064717836382) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161240211) (lf 14630871130) (lf 7231862355198526914592) (lf 14161240211)) (node (lf 136352328261814) (lf 102266795671606) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 1130534357481406472) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 8191075019440519381000) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 102261695397912) (lf 8560081975002093977638) (lf 1302559)) (node (lf 106115557171377) (lf 981886979388538938) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084363) (lf 1130494776270176282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 3691307043) (lf 9371765739143089799212) (lf 3691307043) (lf 3691307043)) (node (lf 12175328519692063694858) (lf 9372062987713613070400) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007253) (lf 1103512761730449446) (lf 2007253) (lf 2007253)) (node (lf 1105944) (lf 6051225691885624573972) (lf 1105944) (lf 1105944)))) (node (node (node (lf 4899086345) (lf 12483387450) (lf 7231862349700968775702) (lf 4899086345)) (node (lf 12953460909) (lf 105560230330420) (lf 12953460909) (lf 12953460909)) (node (lf 52233044189211) (lf 15435907174) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178761) (lf 8190984947447971807240) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 1138794) (lf 972878685319921696) (lf 84023517438318590189256710)) (node (lf 103916399583387) (lf 100061330079798) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474179749) (lf 1130514566540247052) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 7231871349203642138632) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 139646433034264) (lf 8191327237512327004198) (lf 12819095707)) (node (lf 15235326147) (lf 102261695627322) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833839) (lf 1130496975696117792) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539307) (lf 6051225687487578062860) (lf 3539307) (lf 3539307))) (node (node (lf 3288637449) (lf 9150449846254446313516) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 1144034160575987784) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 1103489672657010736) (lf 17114783927) (lf 17114783927)) (node (lf 837764092583575563) (lf 7231844334202947633172) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1138823) (lf 105557411659787) (lf 7969741118750436147220) (lf 1138823)) (node (lf 102266058326154) (lf 1116987273641639980) (lf 102266058326154) (lf 102266058326154)) (node (lf 102762974726246480931749908) (lf 119860995244116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 1130514569895690302) (lf 1007707) (lf 1007707))) (node (node (lf 11610988677) (lf 1105992) (lf 8560262110191096102934) (lf 11610988677)) (node (lf 65425170161703) (lf 125351037157428) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224362949183415074970) (lf 1103464381204840456) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408153) (lf 6272568599774962565128) (lf 3408153) (lf 3408153))) (node (node (lf 10330573015638421438472) (lf 954857684640038936) (lf 7010555471708161441828) (lf 10330573015638421438472)) (node (lf 96114251527134608856825886) (lf 981884781439172662) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407277777095) (lf 1130507970007253012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 882806691161735176) (lf 3227975) (lf 3227975))) (node (node (lf 3422904355) (lf 16643981336) (lf 1044939579503476798) (lf 3422904355)) (node (lf 47833655337027) (lf 954868679756546112) (lf 47833655337027) (lf 47833655337027)) (node (lf 1007667) (lf 138001058660388) (lf 1007667) (lf 1007667)) (node (lf 3219847) (lf 8191093036038052151308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 126453166161972) (lf 7231979442191768993812) (lf 1409392645)) (node (lf 95119232770189) (lf 9371981911925203976236) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 119853881704534) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089087) (lf 1103509465343000646) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 119855827861590) (lf 7969741122048971030554) (lf 1812111379)) (node (lf 100617327796375) (lf 1144039658134208564) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062686) (lf 855758704245981192) (lf 14967062686) (lf 14967062686)) (node (lf 3375401) (lf 7010456377123196321800) (lf 3375401) (lf 3375401))) (node (node (lf 6241394715) (lf 837769590141796376) (lf 8191237164420267802660) (lf 6241394715)) (node (lf 1144019871287656606) (lf 9372062982216054931510) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 66527500755017) (lf 138001058545686) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 7969885227341442498568) (lf 3490133) (lf 3490133))) (node (node (lf 6778429477) (lf 1035922479140732972) (lf 1044957171689521246) (lf 6778429477)) (node (lf 57729259986953) (lf 8486484164185122619456) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 134702523793446) (lf 2056371) (lf 2056371)) (node (lf 9060122648) (lf 8560262104693537964044) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1105927) (lf 1035927979182309430) (lf 7969687076654419230742) (lf 1105927)) (node (lf 4228243499) (lf 981886979388424244) (lf 4228243499) (lf 4228243499)) (node (lf 48933972287513) (lf 14630600794) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847))) (node (node (lf 5704458261) (lf 119853881704459) (lf 6494001599448057430048) (lf 5704458261)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 1130488178260787212) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375413) (lf 6493992579054663139336) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 105558888153112) (lf 909828290939273254) (lf 6375612447)) (node (lf 869299194305118384) (lf 102261695512634) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801067) (lf 134702523695130) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 828743704692031500) (lf 3457381) (lf 3457381))) (node (node (lf 127005875298467) (lf 8043618180232095678508) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663173) (lf 1035944469373550664) (lf 1663173) (lf 1663173)) (node (lf 8121147479) (lf 1130507971483648042) (lf 8121147479) (lf 8121147479)) (node (lf 125351036649483) (lf 828747003763834900) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 9195012228) (lf 102263641948218) (lf 828753600967917590) (lf 9195012228)) (node (lf 3959857203) (lf 119852807815220) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 17046683754) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 5903624711100845686792) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 1035953267949748324) (lf 7969849211738563002400) (lf 819742003734659206)) (node (lf 9224227824150620029082) (lf 1035927976699035702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099005867796758692) (lf 1130531059214909452) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211583) (lf 8191102041038283653128) (lf 3211583) (lf 3211583))) (node (node (lf 14966841503) (lf 1035944469373550616) (lf 8560262121186212380714) (lf 14966841503)) (node (lf 14161633475) (lf 8486484160886587736122) (lf 14161633475) (lf 14161633475)) (node (lf 13503516619794991923246) (lf 1130507970812559392) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342703) (lf 7231817308207136849932) (lf 3342703) (lf 3342703))) (node (node (lf 1333122667527847972) (lf 981879282807144492) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1728595) (lf 16643981384) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 1103500667773452336) (lf 66528440295513) (lf 66528440295513)) (node (lf 94567328825388) (lf 8191075026037589147668) (lf 94567328825388) (lf 94567328825388)))))) (node (node (node (node (node (lf 155659) (lf 1035922481624170540) (lf 828752501322055700) (lf 155659)) (node (lf 58827831877675) (lf 1144008871808401452) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 1144039658134208584) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456473) (lf 134702926594110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 106507) (lf 1144016569262653498) (lf 8560036930209727168534) (lf 106507)) (node (lf 12550824099) (lf 136347495497780) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 1117019159479009382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 7010429355525432049672) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 1117019160754192486) (lf 8560199065293870940192) (lf 18143619768341)) (node (lf 12685107373) (lf 8412670160794827784246) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 720657312494387220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 7010528434717234380808) (lf 3375425) (lf 3375425))) (node (node (lf 10625612834976808763408) (lf 704536) (lf 999900284157935664) (lf 10625612834976808763408)) (node (lf 11953868501719538221060) (lf 12483117114) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958121) (lf 1130522264463933472) (lf 1958121) (lf 1958121)) (node (lf 3473779) (lf 6125039685380314759180) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335435) (lf 116557561364532) (lf 828755799856988180) (lf 1335435)) (node (lf 59926403964941) (lf 125355869110316) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 14227947604) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 1130534361105285182) (lf 1007725) (lf 1007725))) (node (node (lf 1302667) (lf 116557561380948) (lf 6493974574551758274586) (lf 1302667)) (node (lf 11437512780695877238806) (lf 1026940568519524404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761941) (lf 1103472077786349576) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 7305586267904576503816) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 94565113888792) (lf 8560081973902582349860) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 136351656640566) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143297191) (lf 1103503964429336596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 1044936277747367944) (lf 3457353) (lf 3457353))) (node (node (lf 11476983971) (lf 126450951569432) (lf 1044942878038360132) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 105560230395968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023669) (lf 1130512369127571492) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 7453232280287582666764) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630814725) (lf 139647305891892) (lf 8560181044298291658772) (lf 4630814725)) (node (lf 103915460010125) (lf 100060390408244) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 16643981398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529086) (lf 1130525565817438282) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094675) (lf 125353386082390) (lf 8191210137324945391642) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 139646433312820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 1130512367248523272) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 6125039683181291503624) (lf 3244331) (lf 3244331))) (node (node (lf 6241394709) (lf 1035927976698888216) (lf 8560262117887677497380) (lf 6241394709)) (node (lf 175926223028256) (lf 8412580091001303466042) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258185) (lf 1130514567211335702) (lf 7047258185) (lf 7047258185)) (node (lf 3342681) (lf 8560262102494514708488) (lf 3342681) (lf 3342681))) (node (node (lf 125355869642914) (lf 819749695013699628) (lf 8560289157077627813956) (lf 125355869642914)) (node (lf 12101532535098123534344) (lf 136352327729216) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2007157) (lf 1103490771497566246) (lf 2007157) (lf 2007157)) (node (lf 105562444922904) (lf 6272568606372032331796) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1122439) (lf 864793392365174842) (lf 828750302432985110) (lf 1122439)) (node (lf 1450033) (lf 1144016568389681204) (lf 1450033) (lf 1450033)) (node (lf 16644776148) (lf 9371981937213971415130) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 6124949611188743929864) (lf 3350935) (lf 3350935))) (node (node (lf 14228299922) (lf 15301927012) (lf 8560036935707285307424) (lf 14228299922)) (node (lf 11585104751532957909018) (lf 105565330604086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 1130500272888872972) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 7969732104954111623176) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 1116998268757737496) (lf 7305793449980110340134) (lf 6375596055)) (node (lf 1597507) (lf 116560715481146) (lf 1597507) (lf 1597507)) (node (lf 109412288176132714901618730) (lf 1130514567479771162) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424615) (lf 7969660049559096819724) (lf 3424615) (lf 3424615))) (node (node (lf 1035927981061849222) (lf 9371783753541599313964) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810629) (lf 125351037157448) (lf 1810629) (lf 1810629)) (node (lf 7986798679) (lf 1130514568553513002) (lf 7986798679) (lf 7986798679)) (node (lf 9329000472) (lf 8559982885914686996500) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 8560027921910960783380) (lf 548899)) (node (lf 90068884478223274941366282) (lf 954857686116761644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 136347495776328) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521933528) (lf 134704671424600) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1155211) (lf 1026926277485690944) (lf 882806692101259286) (lf 1155211)) (node (lf 1387172460461703188) (lf 14227767348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 138000118751274) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 8191020976244990836744) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 136348770959466) (lf 6494001601647080685604) (lf 48930482233367)) (node (lf 35738356244535) (lf 1026920777310191670) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 1130493676355878932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7010555456314998652936) (lf 3547567) (lf 3547567))) (node (node (lf 12886220958) (lf 136347495612440) (lf 7969876242132420296752) (lf 12886220958)) (node (lf 125908377182403) (lf 9371972912422530613306) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973810352) (lf 1103473179177041956) (lf 15973810352) (lf 15973810352)) (node (lf 3408249) (lf 7231844329804901122060) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 1105972) (lf 7453277320681902964756) (lf 1597603)) (node (lf 90673421184014633310388236) (lf 139649520484396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510330671253) (lf 9150611997831264501844) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711434936395595868) (lf 1103500669115629636) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214731789) (lf 1026937269984591883) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 105015777091751) (lf 15435874356) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8559964864919107715080) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 5771788312) (lf 909828290805055524) (lf 837756402512576650)) (node (lf 105015911309471) (lf 9150611981338590085174) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076843046387410583718) (lf 1130488178931875862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260747) (lf 8191210127429340741640) (lf 3260747) (lf 3260747))) (node (node (lf 15235113123) (lf 837764092583641132) (lf 999907981276201030) (lf 15235113123)) (node (lf 15436669062) (lf 116561118134336) (lf 15436669062) (lf 15436669062)) (node (lf 2007219) (lf 1103509463061299236) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 954863185621057590) (lf 8560289130689348747284) (lf 13221568645)) (node (lf 846771849111306380) (lf 12214255668) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106603593) (lf 1144039658134208598) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443678942) (lf 1103503968992739416) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013723795) (lf 9329000534) (lf 6125057710773940551712) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7822257256844736544822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 7231844327605877866504) (lf 3375405) (lf 3375405))) (node (node (lf 1279072873855795220) (lf 102259413696536) (lf 828759099599880230) (lf 1279072873855795220)) (node (lf 106115691389105) (lf 9371810782835944980538) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016103) (lf 1130534358420930582) (lf 16712016103) (lf 16712016103)) (node (lf 3211615) (lf 5534689831825006821388) (lf 3211615) (lf 3211615))) (node (node (lf 125355869642884) (lf 8486322023603420708908) (lf 8560262138778398425162) (lf 125355869642884)) (node (lf 58829979607107) (lf 1035933474525855808) (lf 58829979607107) (lf 58829979607107)) (node (lf 958517) (lf 1130525563401519142) (lf 958517) (lf 958517)) (node (lf 9060401176) (lf 7231799298206673846292) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1122313) (lf 102263910219834) (lf 8560009908611962896406) (lf 1122313)) (node (lf 3288702993) (lf 981890277923356724) (lf 3288702993) (lf 3288702993)) (node (lf 2031833) (lf 15301689444) (lf 2031833) (lf 2031833)) (node (lf 3514795) (lf 7010393326728413020168) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 15435874315) (lf 855785095008075808) (lf 1237015)) (node (lf 105016045559963) (lf 9150449851752004452406) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474425541) (lf 1130511268005314572) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 6494001586253917896712) (lf 3522871) (lf 3522871))) (node (node (lf 12819112095) (lf 125351037042712) (lf 8191246172719034187814) (lf 12819112095)) (node (lf 13356277955) (lf 12482953274) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 1130534358689366042) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 6051207673089068548108) (lf 3391851) (lf 3391851))) (node (node (lf 3288653833) (lf 105564659515436) (lf 3288653833) (lf 3288653833)) (node (lf 120959836651660) (lf 1035947767908483144) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130791) (lf 1130534359763107882) (lf 16712130791) (lf 16712130791)) (node (lf 94567328546860) (lf 6272613642368306118676) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1204357) (lf 100064886702132) (lf 7231871355800711905300) (lf 1204357)) (node (lf 94569476931722) (lf 1026915279752052780) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632900) (lf 1035944469373567060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 138004682702958) (lf 2056315) (lf 2056315))) (node (node (lf 1155085) (lf 9060401224) (lf 1044936278686892054) (lf 1155085)) (node (lf 34638307680295) (lf 1117009263874179124) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 1130480481410842632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 5903633718300100444168) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 94561490010136) (lf 8560036937906308562980) (lf 48929945329673)) (node (lf 69823216705583) (lf 1144014369366655030) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 134702523645972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 8191147077034557440008) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 15301640216) (lf 8191327243009885143088) (lf 2885984291)) (node (lf 125908377182341) (lf 1116994970223198266) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 1103478676735262756) (lf 974899) (lf 974899)) (node (lf 3506553) (lf 8560009903114404757516) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 125351036878859) (lf 855785094202769428) (lf 1409359877)) (node (lf 103915728511147) (lf 9371972904725949218860) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002017000365523092) (lf 1144030862041235540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 1130514570432561222) (lf 2007229) (lf 2007229))) (node (node (lf 3288604689) (lf 116555346771979) (lf 7305649328194964455450) (lf 3288604689)) (node (lf 135802102669479) (lf 1035953265466703924) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658223678075989245982) (lf 1130500272620437512) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 6125012661583527231496) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 7113965592) (lf 1071957877390688292) (lf 8043618172539877081226)) (node (lf 864796144299327646) (lf 9371981917422762115126) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66527500755045) (lf 1130496975025029142) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 7969876220142187741192) (lf 3391829) (lf 3391829))) (node (node (lf 6778298403) (lf 981879282806980652) (lf 999917876880851032) (lf 6778298403)) (node (lf 40136939708425) (lf 1116998268757917760) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 1130496976098770982) (lf 2023603) (lf 2023603)) (node (lf 3539327) (lf 1044936278015803404) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074183301) (lf 12214255627) (lf 828747003898052630) (lf 11074183301)) (node (lf 4228259887) (lf 1116992771199516724) (lf 4228259887) (lf 4228259887)) (node (lf 48934106505241) (lf 1144050653250650198) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162371) (lf 1130534363252768862) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 7305649331493499338784) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 8412553067204515938358) (lf 16644513974) (lf 16644513974)) (node (lf 1035953273856082082) (lf 1103463281961631756) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506477) (lf 8560009900915381501960) (lf 3506477) (lf 3506477))) (node (node (lf 2214846491) (lf 1144016568389681176) (lf 855785095410728998) (lf 2214846491)) (node (lf 106115557171361) (lf 12482838586) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084331) (lf 765696606900404250) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 6124985642184786214924) (lf 3375461) (lf 3375461))) (node (node (lf 3691372583) (lf 7084387488397454164012) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 981901273039798344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1130534359494672422) (lf 2023543) (lf 2023543)) (node (lf 196619) (lf 6125012668180596998164) (lf 196619) (lf 196619)))) (node (node (node (lf 4899151881) (lf 1026922976333217803) (lf 7969732112650693017622) (lf 4899151881)) (node (lf 12886352044) (lf 1116998268757737524) (lf 12886352044) (lf 12886352044)) (node (lf 51133398212635) (lf 136354877866086) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 8559919828922833928200) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279848181766) (lf 16643981323) (lf 999900283084193824) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 981884780365283382) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099005867797004484) (lf 1103500665357533196) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3473723) (lf 7305658325498614562824) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 116554004594712) (lf 8560262118987189125158) (lf 14966579355)) (node (lf 13624729795) (lf 1116994970223034426) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324303) (lf 1130500274231050272) (lf 69826438324303) (lf 69826438324303)) (node (lf 3211631) (lf 6125012663782550487052) (lf 3211631) (lf 3211631))) (node (node (lf 7046832165) (lf 9371810775139363586092) (lf 7046832165) (lf 7046832165)) (node (lf 6375989319) (lf 15301640264) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 1103490772168654896) (lf 16577781943) (lf 16577781943)) (node (lf 837764098019508268) (lf 7305631310497920057364) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1204359) (lf 105562444922932) (lf 8191102047635353419796) (lf 1204359)) (node (lf 1417261) (lf 1144008871808516140) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 8486484175180238897236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 1130522266477199422) (lf 1007675) (lf 1007675))) (node (node (lf 94567463469188) (lf 1138760) (lf 8560289131788860375062) (lf 94567463469188)) (node (lf 65425170161687) (lf 126450683002932) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956382669815962) (lf 675614719150833672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 6493929528659879837704) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 981879282806915096) (lf 7231916400593078714404) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 9371927874227233570870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407277777063) (lf 1103489670777962516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 891813890416492552) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 17046683672) (lf 891820490707484740) (lf 11208532131)) (node (lf 47834058006599) (lf 105558888218688) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 1130507971080994852) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 8560027917512914272268) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 9060565044) (lf 7305793440084505690132) (lf 2483134469)) (node (lf 103915460059277) (lf 1116987273641803820) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 1144034160575987798) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975227967) (lf 1130531063107223622) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1812127763) (lf 119856096297046) (lf 828755800259641370) (lf 1812127763)) (node (lf 105015642742935) (lf 126450951569460) (lf 105015642742935) (lf 105015642742935)) (node (lf 139652943790238) (lf 1130507969201946632) (lf 139652943790238) (lf 139652943790238)) (node (lf 3408169) (lf 7305604282303086018568) (lf 3408169) (lf 3408169))) (node (node (lf 1812111373) (lf 864791188308672536) (lf 7969885242734605287460) (lf 1812111373)) (node (lf 1144019321196298398) (lf 864793387868880954) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8121032807) (lf 1130507970141470742) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 8191246156226359771144) (lf 3539285) (lf 3539285))) (node (node (lf 55528894341157) (lf 94565113954348) (lf 1071984267011932264) (lf 55528894341157)) (node (lf 57730333745221) (lf 9371927879724791709760) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 101166210834470) (lf 1859795) (lf 1859795)) (node (lf 9328558104) (lf 8560289126291302236172) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 73735) (lf 100064618692662) (lf 8191048005539336503318) (lf 73735)) (node (lf 7449468971) (lf 12482723892) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 136354072559706) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 5534653800828964536328) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 119856096428122) (lf 828753601639006240) (lf 46732801155093)) (node (lf 34638576115755) (lf 9371783759039157452854) (lf 34638576115755) (lf 34638576115755)) (node (lf 59930430971941) (lf 1130491476795719692) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391797) (lf 828752500516749320) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 981890277923356696) (lf 972878685722574886) (lf 2080595991)) (node (lf 869299194305118368) (lf 1116994970222919738) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030076604459) (lf 138001058578458) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 7010429357724455305228) (lf 3506533) (lf 3506533))) (node (node (lf 100066766635142) (lf 102266124582956) (lf 100066766635142) (lf 100066766635142)) (node (lf 1810635) (lf 116555346772040) (lf 1810635) (lf 1810635)) (node (lf 8121147447) (lf 1103489672254357546) (lf 8121147447) (lf 8121147447)) (node (lf 125353654517784) (lf 7231817312605183361044) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 9195012228) (lf 102261695397899) (lf 7231871356900223533078) (lf 9195012228)) (node (lf 3959873587) (lf 589876) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 139654620758136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 6051198663690790535176) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 125353386131556) (lf 7305793446681575456800) (lf 86871553228934)) (node (lf 9224227824150619963546) (lf 100062672257078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 8560036922513145774088) (lf 3244351) (lf 3244351))) (node (node (lf 8191210140627843104918) (lf 116555346771992) (lf 855785096081817648) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 981886980462428218) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538181550126) (lf 1130511269347491872) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 7305604284502109274124) (lf 3482023) (lf 3482023))) (node (node (lf 1333122666856742920) (lf 11543314476) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5839167571) (lf 17046683720) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 1130525564072607792) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 981879286095626284) (lf 8560009907512451268628) (lf 981879286095626284) (lf 981879286095626284)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc33286daa5bb4b746b581671a5d4b760af81631a954b6e044808b1ab14b660cf92d780a6071295ac08f00d64ad405552d58ae226f2969c08f14854b0e3cd8690a56b4ad4319808f24ea0924035817502de4b4c0ef82af251e4b0a969cd531ae24b460478139013e014468752cf80d601ea966cd3d1c2201841fd80a4a59701ac964c2af03bd1a963bc86a4a58f07d411092c500f63322962c25f0116188c1fa855f144a083c362865d0d0e029405b8d5108fa3622961cdf103ea32ea960c02b253200bc311817d02f20f6c69c8d331a5e351c6a582210abe11f45124da39b4632a41db8da6a56b0064319808f24ea4a56124809ea4eb1894961466b8c6618943359295011e49d495a92c104924b0e0d3821ca5834ad495c8e16a57f065c04583e907c238d4726804706d6004295ec4ff07514aee0de8c40a5731894310834f055e0ce295ad2751b6a4a546eb81eb25694ade95080aaa56b3354959c04923d94a161a88188a4eb4a5433582431c0a014c93a8dd703de4a1293ac06b033e49d40ef52af82be03ca94accff0cd64ab49528d8d252a05d495752958cd64ab43128621252a0cea958c79d0d414abe09d8d6ea55b18cc312824d04a24aa604992a8a5570944954c1a104391c663cd8718a54f1e7434352a582de18943108353067519ae3358e169ca7394c09d808f19fd4a8e3128621067d4a862de85b100d201ac1658a1e8cd719ac702834f04ed4a7e312862102de0d4419d466ba52637bc33582211b6a088c67f929d80a64a6e047809ea53305d493e529780a6027a939c6910f3619d2335d2971c2e0d3c70292730cd6189431081c71b6a07a46eb82af067d4a5e93986250c420cea94ac34f1c2d4a4e312929181260862939c0a702ea05bc939528f809201ea3b7c7a30edd4a3615880fca50f18943119286838f071c00c81cea517189431082b106a20ce2944c6250c46204e04881328cd719ac50f8812a50f033409b52739ade3634729c139027634b467f8a4380a2027a51ec62307ee0fcc51dce432442393250fc6250c4202a419f48138cd6189431083391026335470b834f1c0a07bc0fa8dd7140f36d4336c19f03bd19ae3358cd500ce204a335c66b0b6216a43368e5b0c220abc0f98dd6901f10b4074466d8cd6394c3068e168cd749cc3368621148628fc30b830d101e33542a58a3b0996178450387670cd61ecc3234a078a6a4a1c288480f901e204e33980808cdb14d4729844d0c42185c186927f0cda177450f46738b7216a4026804f09f519b618686171ca6113429a927f0c42281c52088130bfe1e343ca86730cda1d8c393854b147a132c288928719aa16e42d483c9070601fc02684faa50f07bc2c68e04a4ff176432391df0bfd49ce2dc85a909f213dc4ff805b250a396c2dc85b1077a390c8f892750a55394e2dc85b10b52394c939927f09f213dc3078e5b00b628141e29285a3da335293fd2730aa249fc51f5283803600bc0e2527f8a6a49cc7298621140a290c2a58a3b0bc2132c93f87b30cd61d9c28783bb0766335471a9281809e47b293fc6211486185c1868646a4ef191c3d686730f3f1e7c3175273a4e649da93ec6250c4649e60488136a4ef49d472985b90b620c346a792771cb614ac311862124f210f472b927b82fa130a93cc53f143149de64a86210c2e14d48f08a070c42394c22a8a1ea3c317648f05275855e385a939c2b11c2d1bbe2c186508ce319c4377466985ce1bc437986730cd21b743c686eb051a18040f682a2a4a3494437841ab835206ac2e252718bb614f42ff526f824a053a936c5d924a948fe91f86f0a4d71e3c934c7a30dbd499e3c8866b0e160d12932c2670689498e2f383a1088d49862f885d105a2184a91ec5d12479497e0d28030a4bb05f4260525b8ce61c1a92cc5e50c91495e38386e98f5e1ba292ac6190c911b8637083470cd61c2a929c7ad24a31ebc36e524f851e4836317920d0dc1180e2e48602a49b12ac31d524b81e20a92924c27b03b20a8a3c2c7850b491ce63c987388e931d243d786a68d3f18842f686508cdf19bc34f524788ae3cf2922c07708ae3aaa921c0771e3d49063d78748a47f1ebc3c6523d8a9e183a91dc7350e831ebc3a052398c4a0bf417f8287042d48de35592358f261b82919c02b005a135a918c1af042d195e0788448880f1004203838700221c443cd8656a45f174c27b522d8bca0c4c151522b8b9a113c1ff8416a453486c913c0930342085a912c32705f9488e31c8191031605bc1ae5221812a0ddc1ed521f818a038a90ec0e30056072a180c625060e0c0290dc625060148660bd84bca42f188490ac3090c75484e38f92118ef21a5a290c3ad0a33146429085c4a41f18bc3ad920d8f261e920d2c1a3034a1712905c06d0755482604a83daa40f1834238520582da0622901c0cb082548060b884bca3ff05b40c551fd88e618848f791f4a3f702a40c646158ba218528fcc5d10bda184a8fbc6210c4a2e628faccc908fa333a8f9c171031547c6036836f075947be0b884bea3db019c03e51eb8c5e0d143d087a30e1147a63d7879ea3cf172430084e723cb1e3c3acc7a30eb1478e2e185b502e605d416451e18c02191c8efc78d23bb1ebc3d651db81aa04c28ecc5c90bbe180a8ebc40b081a00c28eac61f04fe0c3c17251d3834e079a2ffc5c90bfd) (ReplayFast.packedGroup 6 0x188431289e314820c444f9535597a62d2a9a7c6210c4a4d3c4f153539aaa35842de85b10c4a34bc167829b17a62b6a9a8c34f1abd4d3e520831513a12f4e310934f061e0c545e9534f8c422cec1888aeca4b74c741a2925b0de14d361898adaa69709f414653499c3a0fd471353478122189410c534582ea0cfa9a1c16b25114d0629b91e6a50f05cc94353338122188c3129327818e04d298ec27f062a0b9a3d6c7af0f5a49b294cc5c904fa0b9c37887af0f1a1802942cd590abe359a138c26704e220340e7928484e3073c13892859b8207a40f78d9d25de32ea8fad1f5194509c63108271039e4a842c2851f0db602ac4f6c01523d927ae311862123dd09c60e7929304ce18cc310862502aa05d40bc817d02de161496d836525f2149c19c829513d6382c70883f704d609c469e8d5f088602fc99449eb8c4618844fb89ed13d612c470841cf839e4d0494f9299264e4c741578d351ae635549888caf021a4a1298ec1cf04ce03f494c929f26824c5494992db0c4618843128a1f06720cfc1a0817d0b0a4ccc69a8db7263a373c030825304e64cb61fb83f326594cce0ef851f0032067c8f6933319a607d46d85327a53e1884312932700d60abc19f81df014e006404f932aa64f35cc9938d54a6831884312817905620cfa94cc6210c4a05d494c833f0056005c15791ed195e07140fa8d90a66f031c94c533383ee07ec6578ca9033e0712521c0a714854cae995933319b204e466e5333828a04ec682491b816e337a1d6c5cf266d073e0e7929f23da005c025804d26664a641d6891b03d24a3668781071a65246e0f486251236188c48f804d024a354a0e7d29f039e07bc99c8ca500a6015c64b814519350eb603481792519073e1d681ef03e24ce466981cf0a964cc63108584a50b188c312891f024a246a1d6c3ad02aa4cc4033928524fa4cfe00b807aa50b019c0aa91ed002e4a149469314a66f09f49925331875a055494f9331262a49f40158017038a4ce298ad3151a5e055c6985331875a4a7c0aa86230c424a1c998816302ae130c6c4533183de328a1d6c26707594c4e07980bf017634122bdc0630d161ae4052857b03b5199610780a5254e1b12330d337262633921d6c3ad0cbb019c04143ad8cd603f40f783ad07ea0fe432c43ad8cd603f499881ef016e018c12c933f1966022c05286870d1a1974332872b0ef6198411183ad192d1986031866b04b2022c05286890cc21adc343865d0d8a066c3128621041e157c32c850d03b60a54139834106710eb6045825907c233242af857d09fe1434663806d075a0d9c1e9533f8c4a024c10c92ad047a4ce299ec17d01554cd63118de724423792998c0fd266a4cc40f78ca4a677066c28681daa67307a40f78ca8a66f08a41118d94a66b4cc4033807b2667005c024804b25324cae66f8d09027e354233cc78b0cf14a2e03481028cb3188c6649221198d03f6406865900d205e4158928b01fa4a1c6aa8d73018a4c9e09c8d128cb32034979931d0c46188469a865902b2059c9958d72a5e718940428089011635546db817525e54c7605a8caf00ce4c9a32cc80d1a6a0184335932f04b2029434286890cb219843588695263a35cc998c16f25094c76998931d00c2189431080f3052a0ce41a08186a66304340838caf2622344a997c62307ea0fe4996cdcb24423722995d1ef1b9d4ca603080a525ce03e2993c0b5016232bc9478ce2a63b02e405f931ca64b0a3492882e6a6471ebc37853218a0a143471f531f816a02c41f08c96a63b4a646aa531b8c4648841f08cf2a63302dc05a8ca4a62f173c146926b0c014c560ac815f1aa14c4e1108ce0a623012c8f6530f8c4a18842de85b102de4a7c165833ea61b372c2868e368d031e74340530b8c4635546b3850d244235928f4c5a50c5e47a43c053098f3a1b12983c6850f3619fa982c08f0092027a981c3f507f238da333c723014a199c34753018d12029297fc78b0e394bf635d87530e414bee03180651b914be631986250c4216f42d882cb06ca0ce297bc36d08860ea297ac6230c42130a979d27d25cb00ac10e52e38c460fd41fc92cd9bf648846fc52c18abe0db423e83d6a50f024494352b5a44238ea406d2b5255a4a4c33592c1101a376a68cc6230c420fec8f78de8901b19ac95a92c100d618cc312862101164b94406836506720cec14a82bf02aa05f40ba8d3d1af64b34971810700f6012c68c52f19aca48846b3480da5ca19ac95a92c1255a05bc4068ceaa5df01348f6480d80d62032976c07b00960134687480d844602ac04a880d0abe3832972c66b256a4b046f852df809601ea962c09501554b06956929300d618943118621055e4a7c19f81df014e05540be8175003200bc0c9819f07b64b049628d771ab64b1e09d8ce6a58b018496f92c7258a08841118ce0a58f01849638daaa5bf33946ac92c9827635d2960c179014e4a4c9608d36a56b01ac95a819f25924ad433586330c4a188496f815502fa05e40ba816f06ca0ce414a92e4a5d74b9c05252e1a5c20292974c78b0d294b9604792751be24b9402992cea59b096469e8d7b1abe018405f80b701e64b34973c6950f161a22972d2db1a7a4b8e65d806104b202d46bd8d5f259a043405f92e18d16484407946db8db632ea96fc08f1c2b01ac05546db83f63852139c0a50d1a)) (q (ReplayFast.packedGroup 6 0x4cc3108625062e357c0408ca303ea07ac6ad8d5525720ad46b08d2f02120c664d5895506222592040c0d90c6216a42dd80670ce610dc0278080862f06d409986210c4a298c5638a75126e357c18882db1ac20abc1588d551a5e07b40858d6d0c1a35a20dac1b50cba328a0dac1331abe0b4406c8c8b0c42189458989ab12aa1f9449b89a9036a1e8c3c78a1f0a7e07ec0fc81f3134e356c6a98d5503ba09d442f81c4836b09f402f8c8b02660a5430b86df0de60a3417382eb036a06e40f583170632083c6aa86c7056a1e2c697869526252c4e08481131a5e354415a835b161335540f78d5a90bf036431885a90b76016c21b86f18ce624dc06e8a948ce7036c070897e839f0edc6b141338c42073c37892a302663414339831524b6036c5634673839e2c2409992a31a0a1bc492d86730226328a099c6230c4a024442f81770265217e0e786f125462c24689885f162634a408389489627188c58e8621167612c45894d138c42217c59d8623163a4a1c944817726d2352a331c6cb00221d4c3314a419a96190c6a7485fa50e18cc5e99355061a06041b0885f0c420c54689934f1a6a19b45208d32a69f344c048863317a64d54186818106c2217c3118625026a4a1c6818091002e4d3c0a28cdb0486027a9a7cd3303d601fc65053378c024a36317878f0f461e82689d2870536188418a928d1a26041c4d5528d862a18cc5e99355061a06041b0885f0c4219b45639337269e06e494689aaa66f2f4c13a93549a1f1b8c360c77f0d812c260e786f110be2f4c9aa830d0c66188458483151a1e0d846a892871a620a6c6b9866d1ae2290656381b904ea2902687c6210de2073c18a89130c4618949b186f1039e496c5898d0f01e205b46974d0f839e1bc492d885f02062c4c0788d2e96134cdc43086232546189458493631a092c260e786f124b62c2442f81091a1e34bc0b681029a1f2184311936496132c2443086230c4a4d8c6514b09a5461bc40e7867390be18c42d485bb24b601ec026804f0ce610dc5968a55161206f406f8d0ea66f218495181cf0de2217c31186251aa234249438d31266e32949b6c07b26bf005c09a533782122522951c6230c4a4a8c048932696271884589831518a94c963bc868a9a933524698811919413526088810f194924466a48d87021a333242fc62112220c5442f52a38de2073c5e9935510fa34bc92d92a325db4c4465152a3821a04446af8d511ad20d6c6ad81fb1ada183416b525b8c42252418a89aa9c3f02a496f487d80d2031408046f19c3e496c69786f11ad605ec312887d02051bc6311862516fe1bc48fb525b9c3e189444081cf17a64d5418686330c464a1c099813502d6005c06383611a62340c0a28cdb04ea027a70fc62515b625540788b748cd307d46a941cf8c4a19a40e7935f1ac2382492d8d1d12aa0b4c0838e1f06b635f292dc6230c4a2dfc8fb80c724fa05dc3788e209c3f18cc9a18360839f18943348a63110221f40e793730c4a341406d8954839f18cc99b8d5f1922356c70f8d53037207a40e78d5524ea092270fd3371922356c33680571aaa07bc03d8ca299231884312834f06711bc62588b748cd31bc431086250cd24d143118b1d0c422cec312833f02fa4da46b546f19c1219a452a8c9126be19a43108b3b0b5216e430b827d05ce1bc43d786dd0f1a0a3414781b3037a2cb427c8535143e2ce430689490216387a50fc5d90c0119a692d86170c42189413f86690366287c19c8c91264a29d250fca1f1c124a8c0ba8d5e943f1884312936d067e4db450f83510cd206cc0ba817902fa35446978d6b26e2041c08692ed19454db6334935f1ac24dd46f9835b1afa4a240d980a902ee38849b8936d021a4bb465f5375812218cc311862504ce4d8c1b04c6381fa36e261bc7b10e971e8c3a54669986e179413f86170cd24de42e782e70de21bd437d87af0f261c3c36e86ed0f6e0a3415181bd03b2318c9ba864898c7185c92c85a90b72318c9bd862318ca12c46284c638c46318c2588c4ca6f7153427c5379986e185c9bd925926f21ec29bdc62315564dde2588aa08cd3179430b85c90cd24ddc300878f26f31e8c379931ca6ef16a42dc85350a8a13e455c46698b9209fc3344c3784fe185c3108c37191217242ef8669158d4db69b68109009a32fa9b9c6230c4a05d4099536ba5de328a61bc27f0c422b1c2e786210c2e189417386f10f5e1b7461b8e09268a357a61bc6310b5216e431085bb158e26ac146828f036606f406c80df190a30dc27c860d0865496e2d485b90c2e18843128341067232449b5827f05ce1bc437a86fb0f5e1e4c38786dd0e0e1e3437687b726e64ddc92d8ac7051a06cc0de8c850aa213e292dc61704fe0b9c37a87930dda1bc43d786dd1922496c91681e903e207641468e250a9e2afa9bbc6170c42322492c93758c4232243118c690962314a9b9c5df0c020a8c0f88344a6e3188c31089ab13264dbe258898ca6d71894310834106723584048935f0c4625249b58e2102ee04dc00b80c71a3a4db608491ed197d4dae3118b1d0c422cec9b4c4b116254d9e2b7858ea6cb18949b1c16b02651e463c98790a6c31a34052535f9ac24a1c69f535da50e357a39bc7a30e6d4d6e2e7827d051d4d661ed8e1ca69b08746ee4bd3868218945e9934d23ed4d563129354a6af) (q (ReplayFast.packedGroup 6 0x162c6dc53b980be00ec1e180789b8b340c996938d014e017c311922107b637241b3837108860e8c1db8dc4a65b188c99653b784ca37ba9d3c55f274d368e053805f00de188c6d5922107b6369c1b383710886368c1d152bda6a619b46ca41e78152029c3118e1d24420f6c70d802f06ce110c95e81e6a64f0a5405480a70c46189499381dea76b110c5bc466d815219b2503c2950152281a9c8c1f503f636c29c6d391052a4e329d9c0a9014e017c311922107b63514017836706e2079c6a184ff27530edc1d2539989fe07829c8d28702ee352c9c881751a7e340c69a93531a6e09740b58d310166055402f808b014a1a2c3bc8701273234e41a181fb063e353432193931a9d4e6694381771a964e440ba8d3f1a0634d49a98d3704ba05ac69880b302aa017c04580a50d1a1d4c3bd80a9275234cc0cf81e109fe4e64321857ea7534a1c6818d3526a634dc08f8319014e188c31281f91a9a4e4c6a7855f1a8e4e5e1ed802d02694e4e310851f0b094e369438d031a6a4d4c69b811f063202a405386230cda077c0f28d33005e07e41ed8d4d1a8e147c2af8d4e9a074a1c05386230c4a4e349cb93931a06336a9cbd287271a07bc69c538d82d601bc9cb938d01664c646bb538da72e4e3408f831902d605dc0aa805f03de07ac6bb938527161de49d453ad87f628f29d3c58b1b194e5e0ba81f3272e05ac0f581f327424e3408f831902ee055402f93a727161de49d6816b27524e7e9cf8d8aa763188c3108625163e0c4456953ad80be05ac0f581f32742047c18c815502ee4e349d3938b0ef2066c045855f275a4ebe2c68e54a75b09849c6816b02aa017c31183fb014a1a243c586b703b614349d493ab9b0a48846c153a98d2e2ed29d3d3a70b1a36c29d3d34f0b1a37b29d2c7790e014e8e6ba934f1ae14e86059858d1b154e7e2c48d8c976b0554053805f0c4618940868bb501e54e360ba938d05364e760f781f3273737cc9cbc58d1c494e360ba9287272e07bc9c653998b16353a9cbd2872726336c05386230c4a340e6818134a72b087c13b4d03a50e05ac69880c7028a340a9c9d28703d60c5c69953918c460fcc1fb8d47244235129c7d32704394e366f9829b1a714e2e12d819b0116188434586b9014a076c27f85730b0a28f472b53458c4218949a2538997a62d2a953c011014a4a9c32d53878d1a0834365c7530d954e163128d99255237629c1cd7d069e0b6a9bfd37f1add4d3e0d0934e820301a4080538180d205ec07f537f85c637ba9bec3db1bf54de603480c526f11c563c58714a6f7071c0e581a104994de60b680fea6eb1a3c1d387238e0a1c8a9b7d3731b6e097c9b75373811e189411c8218a6e34cbc9b7c5891bad4c1e98380a4a6d7014c11e9369834207129b2c68701494d8e05993431ae54d7e6ec82e31be54d4e0499274a6a304ec18b8ceaa69f18940498235043519260848648a64f00ac09a531384ea09326a4c19f259524466a48910a5db04ec67152a3817e03ca689c2e30419341631086251a093426035866c9a0b05d419d4c8b8116083250fc5c9143d26a61368348926f0244311862526bd1bce1888344863302049a183188d2318cc312821d049d0c6604092870122188c31283191352044c08693271a050c6604086f302ee055418c8341250e188c31089ab132624dc348936f1a951a4631280810122188c3488bb5817204d2348c0b300be04cc14a80f30d221ac63cd86b1030d24de31189930c4226ac9b78d888de74a2404046df8f461bca324c1131a610c660408bb506322594324834503ea1b7c49b46498c4a255431089ab0c2e1c2438687a30e1e1bcc3db82e70b2e4dc43244bb5a50e26a4089810d2666340a4d4d2871a62042442fd3331a1102060408d0525da217c6ad81fb1ada357c4d48b138c1a11ba4d4c85f1ab607d46a981fb1ada0204682805703de35540cf81cb09ea18c42d485bb086203b242fc0811a0a4c44651885f26a2217c0408d05191604cc2de85b10c4218945898d2f05920b3c168835b1aa204344d58955135224dc13e828f0dce1c3c3cc8a1f03f2354c02b819f04ea0712589c0811a0a03149518d5503d6344a42fc13310be2c4c5da92a30b7a16c41638d5503e635b430682daa54704cc15a8d5e976b2c4c95180731ac2017c6979353021a354413b821f031234bc0b286210c4a029c0b892751ad6356496d825d262635942218bb516ea0c4462a531380d604cc14a86232442359c1f980a50d0e1a24346879d0f161d4c362872b0d2a1dec1078193001e002c0f083d701f213fc29384b10b0235ba589d31300be04cc14a86230c4218949528d5106762c4c059815502f205f46978d6b021a01e433a879b0d221ca407b80f30886001c0068d652442359c1f983d7096226aa989c6210c4a01dc951833b02fa4dc46b552a39ac20c6631086250631496e036836f0755217e42f8d698b1a35b2689cd531677015c0714b1d82e20632589c0350072337453acd53134f090c13b485f8b5216c429a860f05b6357a18bc08f04864a5a040cd5f062e354c040936a836b1e443854081810206d409986210c4a298c5638a75126e0c440848d61056234ba040cd5f10be0204651485f862e06d409982db0dbe042408b8d2f1ad20ad43068d5503e635b236fc6170c4218944d5895512ca0c441d64317836a) (ReplayFast.packedGroup 6 0x188c30b86210c4a190c1718b8106422e6423e847b08ea15742ab8dcb19260a5e14e829723d127a6311862513d235f26c3c55f16fd35a6001816d02f209ac32486230c4a02cc05a80ad1aa235f46c48d8d1aee337c9b983e11aea27a66c282e30abe11f45bf457b816a162c69c426b82f6000e0018d3503de34e40f9858d1a99000e2de85b101de000c13589e91b0e0c34167857a95cb188c1fa83f927551bfe10f82188af719240f781f31ad207cc0f581ef053609840aa805f0c4218940448ae51aee4e849d1819b05c62b7c18d86ff0e021e2c3bc86b70af6076c9938d8c95cb07ac0f7829b02e2364457282e3270a36741ad81250d6936766ed934f1b392b96311862515ca2b4a6c3c26b1b0e4e7294bc55f1bb9361e077800325f24a5c135930f0c92354405f808902aa07bc0f581f31af635dc9d18d8b1b0e32424f4c00301de19244f492f925e635849878d50a5f305c40be8d7ca5e702fc04489e9068209ac00180ef02aa1884312929703de07ac0f9939b261e0ce46bd8d772746362c6c3c2952742096c9cf83fb265210f46c3860d27051e0e3d187830b494a5e710930f1b1127a613580ef0b7a16c418682cf13d2340c6c8c1ef03e64ebc6ff4ceb843e08325dacd6b02e235424f4c29b276218945da831113d12ed63108b2895cb18843128adf13d312c4568426b800603bc32480a70c4616f42d886210c4a35546b9930f02e20b3c6e18dcf04d61ae423e8dcb24420f6c6e4802f088608746db82e315a20c4c5bc46b98c46188431293b1061e0c4c5c0426b800635cc0b88dcf265a03bc9878dc30b7a16c416786491aaa02240aa80a700be188c312826b1b6e087410c802f043e0f6c6e5847d0d6a09d46dc80b504ae09ca35ac6230c4218945728bbf062a2d0a135c0031ae605c46e780ef261e370c3248d550c46188431282e304d62d3c5a186b389622d02135c0ef000635cc9878dc304ba05c46e7932d04d636e41ad8dc084d719246aa808902aa029c02f80b504e603f610f82230442338c94b8d90800709ac6d8800301fa1acc14a8c911b811ace07e826b1b62000c0be8dcf265a4bcc3248d55021a02cc0aa805f25461a5c09d877919c61a2c9b980a51b6e097c2c58dd681fb36c41358003030203bc6dc92f901fa061e2c381fb1ba5000e0be80b30c920554053805f0c461ae44f481870d661ad43c587790cbe1a54345800303de075c0ea8d5b1bfe022405f80a500220fcc1b3937c80070434059815500be0004001803501ea07bc0eb8dff014a110c1f9931b1bf5061e0aa80b3021a061a4f4c6b9052a32444f481eb1b3927a632493511abd1ae632481ef0d72356c6af834f13d11ae60aa81ef021a02cc02f808925461a5c09d877913d21a2c35c81eb176a0d3c67583171b3935a66b48d5aa71b09d41b0537185c60c6a9b7c6210a9e1612135c6210c4a0d041358295067236c29a6c0a70c4a064c0cd934c9b630604077864902fe340e3118621097509ae1a0810d016603bc324815500be27a46aa808925461a5c3bc868b1a0602941358d9103f207d46e98db926de4bb2135c6491aaa09ac6dc831725d9340e31185bd0b7216c4310932f265a375c6e7858502fa0b3c6e193b106862f4c1e68db91b964dc4910852e93d319240f789e91ab607cc6b449e982aa07bc08680b300be022495186970ef21a2c35c89e903d62ed24f4c05f021a055495186970ef227a46818db0a64f13fc2c24db18166017c0f581f3271a4c9c1318dc50b1237b49a78db0a71b029c3128193043a4e2e09d8ce4a64f1a2c0448155014a1ae431186210c4a076c27f85851b8a15cc2bd8c6b024a2e626e2cdef269e36d2681c05f021a055495186970ef21b2435c868b011202cc310819b04b602940ed84ff04ee161410f820f041a4e2c2b982e302fa389a4f4c10d0166055402f89e901124a8c34b87790d161ae436481ef03d607cc5da937304ee269c10f8d951b62066c12d8589041e02940ed85731b692ed60aa8621270a066c12d80a503b64b8c27f8a758b0a38124f4c64903de07ac53a8d5a8c93029c311862502ee340c3248dc51b9d19260b581750c6618849a99397176a19241f983fb07ee28f499a85852726149c71f8d831c3638dc2c5931b07c20f741b0824d1bf238ac1a18223078627a25dac08b010e0234672885f87c2379a324d35302d605d40aa805f0c9237746ba80b3176a217c0524bb5a6a6099412b8def0b16376242fd38d02d64d4c6ba9327176919269c6816b250e4e9c324810d10bd4e9e9d39397264e4e340ba81550152029c02f86230c4a04d4015802d01720f6c07986970ef21a2c38f80a504ba097c0f08e1d1c4e13fc29392f71c354e9e0b5806f01664c6405693a71aed4ef612e82531be54e9e08f831902d602cc66f83e1274e36129cbd353264e4e340b5817702ea055402f8e211b1237a4059808b04ba4e5c0528bb58d121e2c34a8bb4a72f05dc05386230c4a4eec9cb8e46a77718841f883f51c76395c9c7c5270b094c9e9938177052a340c6e7866d1b5a4d4c6f4811f063202a4053862303f2077c72a802f27260f6c72b93638abe391a993cd03014e188c31293271b8b37149c78db69b8b340c996938d02ea370c9b1811f0632055402f86210116097405286890f161c746e28dcb0abe375c2c284ff25ee372428e8dd303f6)))) (q (q (ReplayFast.packedGroup 6 0x4d5a334c3f515c90c7e0b889f7000620349a99327039e28f432492db02aa017c052868b0ef21c0418f8643176a37a4171831b052a19b40fa8dac863f1924001935325b62034993815500be029434587790e02073c18f8295063a19a40fa92bc8cd3192400182e30cda19a251ec64900064d4c96d815500be36349bf81711cae28f4052868b0ef21c0418d81f5140d073e0019353101a4c9c4fb864925b60554053805f0c4636440e78d6f1b1a4dfc0b681711a9e395c05f8a3d014a1a1c344879d0f161a8438e812708fa393491083db1c860d9c1b8844307460edc71a41cf80be192400189f7101a4d4c9938d9125b60554053862317a634642ab855f0aba2b9405286890f161c749ab93031aa22ed46b3816d24420f6c6978d6506ce0dc422181cf07454d5e57280a700be188c3218571261e05c46c2922107b6360c1b38371074a0edc6bf530f814e017c3118e4724420f6c71d836706e24c3a572c62315ca0fec9c853038c420b8c3128623170227dc324800326a64b6c0aa805f0c2e0294344868b0f161de438e870106420a54981939f02da4d5c252829f08062de29cfd3530c661884312866d1ae2092411089e6a6af000c9d98d46853f0a7c14c91e8a607029c2d486230b72188431285cb19262e3c33683db071a13ea68cd2db02aa18843128d751ab234640b68171014a34dc6f486890d1602fc321878b0ef21a543a89351266a110c07c830f16f12f4e96d81550c4618840408bd3052a4c0c6ba8d1902da05c469b8de9017e4ca4321844318d611f499a530382aa188c17191f70c864c0c9ab86c50f3a1a1c0528ae527230fe40b892b4a6b34884723535784da0842981c3f5014a1a1c3ce86c50e56084c00783d29b234d4c96d815504d74be46be8d611c4e3774710816d04d634fc05280bf0d0e1e743958d9103cf055413580a50d121e2c38e86231c3a079c91082951c36110c99452f180064d4c6ee864925b6029c02f86230072065c008820f06ce33f62af935893ef0604324800326a64b6c0aa80a900be18cc9788cfd101a163c1b0932713ee087c124824d033e0f840f081df0a460a5496880a504e61a241a1878b1ac2338434a92d9821a4a8a968d3031c860fc47264ce19c4205ec69f49f78c92000c9a992db02aa017c0fa8ce125a2088c4fb813b1ac127de31086250686275c9ab827313ee15dc6b752d18c92000c9a9813b1ab1338632492d91aa64b4467052d9800602a49cf4d698d0a029267ecd69274e088c10f8003272607ec9c892d919f94eae1f08e1ca74f000c9d1d39326a64e8a6b4c00327264d4c6b493a383f637b26b4c0030c664d4c9d3824d07c218842c285270302192496d815500be094c6b4817d27464eac1a18d651ace0fc413953ab84a6000c9c9863326a64e9c12683e10302192496d815500be188c312836127460d0c171827316862d2c1e693a983f6392a9d3c003272606049a986490c6618941388361274607ec6b689d71bd94e8e0019393273707ec71249d786860b8c4eb52f180061924310939b07f60fcc1fb92f1147a161429393a19c6e4e7609d931aa73712bc0c0864900064d4c96d81550152017c9ce880d0b1e05fc99380a50d161de438081f527360d0c139821f273e36d46a98d950c860b8c18e539f833e07842a581c6a7374e6c6cf539d895e06046b4c003272635a29cdce09056a19b2993d3bd04ae37726b4c0030c9201bc9c886db0cda0ad4157817e8007000c6b49327030e36e2993c58b00054bc631183f307ee4bc26cec0b50b1635da6b4c00303de07cc2c585871c0509ae31183f307ee38749108e1a8007000c0bc826b053b0a7413182651b850a766eb82611c4d09ae6b4800302da05e413580a70c4a0a746eb8d8d1c4e395c6ce8def043a06840f58db49b3b19246b7808902aa017c51e80a50d0e1e7436282e30336083410f8e52853b35a4001817904d61924311829d1b9e38846b58d9d1bd20b8c99383f507f24ad695a8e46a64f36746f4819b0c9235ac0448155014e017c31180a50d0e1a243ce878b0d8a1c74109855f1c8e48841ed8e3b06ce0dc4286930fa75238c26cec0a70c4a08740d081eb1b590a766b4800302da05e40aa805f0c66188c31083fb261e0d8414e932701120294344878b0e3a36749ce8d731b86372c6dc864327354e760f781eb27094e6e1a1847d177d4e5e23e8dfaa64f1924584429da61e192414e8b08a61f0fec6b4864902aa029c02f8623261e0c646aa932725b6356494280a50abe48841ed8689261635941b383710f16358c38e93a8a64f19249a781eb1aa54c3e001816d053a4c3c6b981eb27454c3e14e932725da02a42dc85b1261e37949c1c3af0b1a14aa976cdb726e64bb2993c3fb1ad2055402f8089014a1a243c5871d053a367434587790ea2000c0bc85b90b620e6c29993271b86372c9a8c64308fa12d2993c50d25e64c3e9b9934f03d604ec67052f38c4618846ee8de70c8611f46334d9d814e017c311862507960f6c017836706e208746f08db71b3a4cd214ec3fb1ad2055402f8089014a1a2c3bc87010d121e2c38e86870f3a1cac001816d02f2029c311829d24420f6c1b3837107c24bcc976930f027633ca987c05f0a1a0e941db813b19dd4bce02f8d731b0635fc6cec50d27510a7604483fb02aa0a7470e8d9188fa0f562af83d4853b) (q (ReplayFast.packedGroup 6 0x190c18e86971b0648844f446978c4218940c1895683cf188c51d41b78c46386c710922108fa3872091d33508fa37a2090c64900064d4c96d815500be28f457281211ade3564697825f014904860db8a3d00064d4c31186250242048c5bf869702fa377471381e71a33157c70e46978c4638fc090862502462dfc3108b811a3228f41cd81cf0c9216e42d8817f0cd615c49098b7c824738fc68c8ae5147a048c68e817d0d2e34f271fcd19036e28f400193530c4606040b789f71bba389c0f38d3f088638742af847d18791c466ee825f1c4d1a5e00193530c920554053805f0c4605fc335825f1aea34dc6f4844308fa1c446f3869707b61de41b383710e3e0e8c1db8de09a3306dc5728a3d0c92000c9a992db02aa017c077817919c23774713825f014a1a1c3ce872b03ce4b0470e41e78c92000c9a992db15ca055402f81b7147a389c6ee825f014a02a4053862307b634641b88e18824306dc51e864900064d4c96d805f0c4604940908e3f030205b40b789f71a7e3774713844304be30f42af81e69c7f34740be8a3d1a3a19ac0bc800326a6188c3108d3d04be34dc6f48443187a15e461f4d3d9a3a05e40e7800325722b94324935325b6055402f80a50d121e2c34a8d7b1a7a1c442218e109a3b06dc5728a3d039e1924001935325b6055402f8ddd1c4e35f412f81390276029468e8ced0d0e0c5c521879d1b3e087c32d86c525e1290696d86230c42189471f8b81024e02fc5204e3fa6fe0b8c69b8de90c86110c25b4da38c92000c9a992db041a08440cb8db51b5a157c6d14d2f95ca28f400186490152029c3118e2b07b634641b88d6299d7155c2ae829e97a7065c675471180be043407a41b78c92000c9a992db15ca055402f8a3d19de029434587790ea22f4c7158e3f1bde379c6978d4306da1a1c3ce872b0cb61a143cd871115ca073c324800326a64b6c02f83171b2a00e41f48de1076e0f441c48123036e004271fca3d17a638ac324800326a64b6c572815500be33bc05286870f3a1b1417192bd041a087c71f52bd947a000c1cd81cf0152064c2dc85b12426078271fca3d17a638ac171864900064d4c96d8ae502aa017c67780a50d161de4380839b039e02a42dc85b11c7e484e2c685289c7f079413b829506820c6a71ac6230c4218945c08b7908fa110c6a34e2b80064d4c3248d918632362e9428d6e87af157c1eb4d5185c247a26a1c00326a635d4324938b1ab134be0aa816d02e234dc6f484430c8611f425b4cef84ba4eda5e9cae5147a1924001935325b6055405480a700be188c1e583db07ba0f845e98def1bc2099468c80a497a70d9c00d802d005e2b9451e864900064d4c96d81550152017c12e80a517a6346471a8d6319de190c1718d2f027605b46bf4d2f8c4218949da8d429a331a243c5871d06ce00bc02f83b727320e925e9c64900064d4c96d8ae502aa017c12e80a50d121e2c38e80a917a605c49cc930e97a71924001935325b62b940aa805f04ba0294342879b0e222f4c6bf803b076e0e1c20a80e526552f4e3248bd302f635ac68ac13b19f12f4e3248bd319b604ec6974bd38c92000c9a992db15ca055402f825d014a1a243c586950d0a1e6c33a80a9021a2f4c6b1803b076e01e25e9d2a3176b0a540ef4ae5947a0e6c32483f907ee4b446b78e5707c205c453accff0276363251ec58b039d27de97c8e2102de362218fd2b91c21073e001864902aa017c31081cf1ab60c7c6f9816f02f205f44068d771a7237fc2c29393079e043405f84ff1c0637e41de83f7088603d490983a6863f000c0e786491ab60c7c9718e05079e37e41fb83f11bfe37ec0b883e113b34b1c6bb431f80064d4c0e78dd904ba19246ad92db02aa017c31180a50d0e1e7435086c50e560c7c6fc92211bf6003c1e78e050cdb157c1e943cf8c424e3a007c25d05c600340078127079e084a18fc64900064d4c96d81cf1bb209740aa805f014a1a243c5871d014e188c18f8e03077a19b41d2836706da4df2336c62109fe140c53a431f8d161de438086890f161a5432481cf1ab6000c9a98dd905c6055405480a700be18cc9c98e05063e35dc4ec8dff02f634e408680bf01e60a5409c813b1a2a339c3368249148527669a98dd904ba0b8c31186210c4a190c5c0832108fa0a546fd83db0cd300bc0ef431f8c4218940b681711a7237fc135c4430c862de20e7c64900064d4c96d8155014e017c311862113ee073c2c2939309fe149c13582570cd205b40b8831f014a1a243c5871d13b207ec72a8d4d25ee110c72583a906ce0f6a4ecc1fb1c7d0c7e00193530c9218cc312831f1aca38ec6f28e3f07e60b8c71b931b07c20f74111824d1c560f0c4ec431f80064d4c32486330c4a0fdc1f88bb51bd2395472382e3077a0f8467c824d063d19a60e78003272627dc0fd8d8a863f088c4ec426b839e000c31085850a4e13fc9c989f70c924d4c96d815500be4be41358d751afa362c6c18d8904a605e41de83f71a620294221937484d727dc97c81cf000618842c2852709fe4e4c324935325b6055402f816d02de34fc9938e251c3638841de844307ee199c1d341cf93ee1924001935325b6055402f880d264e09ac0e7800326a6203499389f70c924b6c0aa805f0c6618843128a3d0cd2029418f86891aa235d41b0878b05c62d3c5a5871d0abe) (ReplayFast.packedGroup 6 0x39342dc85b10c4218945b64c9388fa336a5b6c533261a2e522aec2bf254a340c96c8d84852f000c31086251b960a5c70e8b6d06750a5e6e5819b04be324c0b180890c2e0b8c321820d04260c842b5855d052d336e312809324ea08746e581a103d636aa5b6c1ef1c1a0d3c6fd4ae583de373a42fc85f0b16161c6ff81fb1ca9290e1a78e10947b02d40568ce6947707bc6db4a078c460eaa4f4d2a51bf5275e67a813b1b09217e23e80030c460eac2c58587275237ea351c6250d2f024c10e80210c911a3e67a824d0cc7088c4eb4649812602aa1d5c09504d70f6c01180aa8487088413841cf8c4a024c10e802f0c460f6a0dbc5b90b62188404992750243161401cc5870a5d000e3248121016a02b40018d5b19ba0f842c58e2a800706dc312862316f6073c0b78003024202d401c821104860b8c71380ad263638742af8ced26a64d7c0db862317e20fa42c68e1907863892121c003024202d401c8211036e073c0b8816f26a602a431186211bba37946f48def0c862fd41d583af06de148c6f083c31bd908461e7858b1bf106de01c81cf02e2000c09080b5015a08440f3816f036e4c6c1218e470c8633d46fd935302460b8c310862516c20fa42c68e2d0786392a121c039039e05c40018121016a02b410881e726a6048c0b781b705c611f42af812102e202b467c80b51bfe18945ae83e90b1a38c41e18e548073073c0b8816f02da0484056800326a6188c3108625048600e42bd866305c62dfc5b68b810d1e157c321869704d6352a347ce570886353a331c6231c4234fc7138ced08860f8468c8c3c8af7188c3108ddd1a6e37a46f784430c8630fa01cc243039e05c40b6816f024202b405a800326a615ec331868f05c609ac34b847d007237fa135c6a304d60f8467c426b8c42189413546a387c233fa34bce4d1c8e190c71a403980064d4c09080ad039e05c42bd816f0d1e0b8c0b68663017e090c051864925b60db423e8e5719f2157c01c83171b591a3e7108ced08fa4eaa331cd0307c2336a2bdcde919ca11f442f4243839e05c40b6816f024202d400193530c4618942bd82430b164d7c6ff83d588862db2121c121016a073c0b880ad0423162c6738dff07c24e5a0e7c121016a02cc0018d77039e4ae46bd41cf824202cc0568cdf07c236140e7836b07d235fa0e7c121016602b466f83e11b0a000c9a98d75039e36342af80b51aee028c32492db1afa27a41718d8902f634c405f80391ae2067c12192d68073017c01c81970cc6084a0e7c12101663672090c0030c92188c09081cf1aca48841e78e2a839f04840e7864900064d4c96d815500be0844347816d02de05c46778a3b014a1a1c345879d0ef21a84362872b0ea21a8c1e786230d464884503869715ca02fc09382e307a91a5e6a786971c4d281e6ee93351bd24d446f746a39a8a379470d8697817e0b8c093468f947a1a3c0bd817d04220484324800326a64b6c0aa805f0c461884312869714862f4c9108cf3269202fc1718b8116fe049c2bb86a31b1a1e2c09d810d0cbe1a5467f92a3257e281a5e9cd83273a4b42521c697147a000c090868f02fa33bc0bd8211039e19249a992db02aa017c31180a50d0e1e7435086c50e5633ac521922115ca02fc09382e31b6235f2572cd3f1a8e003c1eb4a439c360b8c5214697947a000c090868f02fa33bc0bd935315ca1a5a347c00326a61a3c51e812119de19ac12f81cf2572376a347ca3d0006073c0908a3b042219249a992db02aa017c052868f257219ac6928d1d0c464884324800326a64b6c0aa805f014a1a1c3ce872b04222f4c1eb8e0c97a702a45e94d258242382a68ec00326a6376a347c68b0ef21d44343879d0e561b1435092db02aa188c3478ceb1a3a386c691d22107ab0f5470e4d1d8c46188431282e314862e045bf92210c864d8a675cd8d1c4e394c171821f024e002c106468f9bba37a46f78643096919a634780a4842304840e7864900064d4c96d81550152029c02f8623042205b40b78171036e33bc0918a3b014a1a1c345879d0ef21a84362872b0e0228f4334922103ce340c1718617094a19b47238c9308f6190c8fb8ceb0641340e6a5847d1a8d079e72b847d03cd19a69a9812305c6188c7218e3b08fa190c71b832107b60a543344cf39a9e0fd46a34cef99de097412f8e1b079e389a677d3531bba37941e78cee97a70d9c1d54ae5a66a0fd46f7471199de1c42108cd03042119b6007866c9487360c09c813b1a4633cc18b8a4317a6369a34bc64900064d4c96d815500be0294344878b0d2a04840e780a91bca35d469b8d43021a0c5c9518d95052a07e40f285231bd90846324800326a64b6c0e781211476055402f81230d2e05fc572866b04be0294343879d0d8a188c0928d1d042238ea68ec1250c92000c9a992db039e048451d815500be048c34b817f15ca19ac12f80a50d121e2c38e86870f3a1b14311847d1a3a48846c28d47027204ec6928cf5062e290c10f8da29a3b11f49d08d8295cb073c001864902fe4ae409083cf1c151a5e00181cf02421a5c51dc6230b164eb471d93bb26b11a5e00193530242048c0bc81b704ba0b8c32492db02aa017c31180a50d0e1a2c3ce87790d8a1c0451e86971c76395c108cd89244204e409d8e471a5233e42af8a43043e084234bc1b704ba0b8c311847d03ce))) (q (ReplayFast.packedGroup 6 0xa5c0018578836f07bc00740b981fa003c06081b7277a02e20dbc00f10e228ea07ec16102ae368c46d40b9852e022402f86230c4a0294343879d0d421b140f78dc305c621cc093800b01fa0832007c0c1052e000c311800f017238140db89e90d4637642af8bf100ee264a0dbc80d1b72381431986230b7216c4312839b0a1a14cc6328b7d03d64e14101855f040e37ec51183e1049902e600780c10b0e380c05c821103e636e205cc0030c421614312833f0b0e16e42d8839b0a5e0abc6f8400f8182022402f8df302c2003c7028265014a1a343a9877b017237e40368df31c0a09945218dff0c8615fc27f83ae817303046f98161001e0a5c05c8a430a11003e0608df302c2003c05cd3530171003e0608df302c20a5c044800300be2d7405286870f3a1a84362872b036e27a4351800f1bb106de0608df302c20e6c0db80b98172376261fc2e305362b4a4f4c6232599275e0f789e891cb4bd46ff487180061a8a284c39b0b6216e429986230c4237cc6dc8e051bfe0afe321850d18cd02e6044805f01824ef405286870f3a1a8410182970006188c312935f10e2049c05c80bf01fe34e2060c2970006188c3108267018201ac9a982bf0a1208444eb8885015623942bb88de93af4eb470545098736281c2c592d0857f030400182bf02c2367495289eb11b50afe060935300d6099c14b80030c460afc28492a5042219ac61f8a070156023c46f855f13ad30fe0018d750156023c9c54509857e03049a9806b04ce0a5c0018211187e38342bc8508987f22145038c948af3188c3128e2a8a13188c3108def1bba190c284431f8c46188431282e30c862e0215fc2970006188c31086251a320cfc14a858b0cd60afc2bc84c3063d30f661e80a4857f346406080030c42189419f82bf26a60a5c044805f1a6e281c12f8d47014a0f5c61ece190d0d15e604486230c4202fc2218c3d187e15e49944d1981824d4c14b80890006017c2c58711014a1a1c3ce872b1c4e022402f80c126a6162c38880a500d60a5c00186230c4a3464715c2e310e602aa713cddd110a281c1eb8e1c9a331a1c3ce872b01824d4c14b80890006281c68c8de69c1b4d4c705c2970006361e3118621098635ee31186251c7637a472b922105c6361c723426b89860a5c0448e571bd209ac72383d786da0f5a691ce1b1a46221268cc36d07a1236e0b081631c41030606086250006188419d834f25420a5c31188db140e162c0558dcb0cd6024c46f855f1b6d236e06082970b1619ac31280030c420cec1a792a10c46236c70592211c1a02ac04988df0abe376a46dc0c10c4a000c310833b069e4a8414b86230b7216c41cd8d250cd614cc28688da91c7000c310862506760d3c9528d7a8183030414b80030c46162c44288e31c3601b49108c959c3a02ac3118093252e237a471c8851b86188c2dc85b10736143429988d911b7236c05540c1852e000c31186210182130c4714bd38c4618848f78bd291c7188c2c593ad1cae0fe41fa93591c21030652180c08c8309d410c40c1852e000c31186210b1603046e78dd70c86238c284c8e5015503060b0808900be162c14e80a5018201b42c585b90b624e0a060c29d052e000c31185b90b62188431285331c22030428688d916fa319c17181438c86030e3248de881831a1c3ce86c50d42058414b80890c46185c31086251cae325468c82e303362dfc5c08127041a2df432080bd0186030410f856b0a1247a4696814325a633fa007c00f07a1389638d8e198f3a1caa708c6230c42189471d8e430c862e0447182e30c9237926f0c35b031137166db937319c536c667693731bb936b605292e701e9369e05286850d121e6c3c586750e3a01e400283a29b47188c31091ef1af9367608f86210c4a055c98a8d7d057e0cfa6cac6232411360e14d8d7f8abe2b6a6a1c6230c4247bc6bb4d3d8c4618848f78d7526e6337a697cdef26e633fa692c5b90b621884692466d8d421b14395866c9a530d0c5a5485f82c2022442f466d82c202243364d258b0a16242974d1d8c4618841f091ef19cb4b24672429794860a5a68ccdef012649d46eb81eb1b89336e1cd83f1036e379a5aec25704c236e2521c6230c42000c261485f817e0a6c994431f94860c7a14bc26b10be0a5c72b8e4719b602cc05a80ad1b1237fc67c92a51c424dcc6f4855f05c62d72679c50317212d76312807516b933be6e78e570b7216c43128e3b0a6633ae2868b9099b7217c14b8e4719b63884675831f9b9e0c7c4064ceb852e290e67580030c421894521833a99b7217c14b8e5707ea022402f816104ca0294343879d0d421b143958cdb26a619b46f44cdb90be0a5c72b83f50112058402f8265014a1a1c3ce86c51b9e336c6f4855f05c6066c1094cdb852e373c42f8e5707ea02240b0805f04ca029466d8ceb83de37fa66dc0930d0a1e6c33f8297011218949b9821919f2087c2ae4c9384461572631cdc90a0616346e949e998c6370214bc29704d7188c04a800304d522163358e268abb00d404d447b814a1a3423ac7530ef615fa14bc85f08fa393423a847b275a058c044800300be18843128c931bce097c4428e1d067e0a544f480a50d0e1a24345879d0f161de436286950e02157414b49e9816602d44f48d84910b379c310862505c6190c4438885015515762ae880c96db) (q (ReplayFast.packedGroup 6 0xb8c6bf46b5800632cc17186b88d2f027c69280a70c4a05ec15f85090c7e003e0078de88c7f1a8410e409f8c4a1a5c04f42e185c218fc8f442bf8b6216e429980030c4618846578cd5198e47d415f8cce8d43008403dc01900f51a26983809a813f027c2c586950d6a1a243508e091bc221c60018cbf00da1a8e03f804b00924caa350c5bd0b620b3c31186210c4a0b8c3508dcb1a8e393414d86a315bd1c763a9869901f11a8617185bd0b620b3c31186250d421c745bf81430abe0a6c6eb471d8d42188c31084c30e391cae38e8d7b030e0c7c1ad8e168e3b11f4681829b1b9d1a8617186230c4218945698adb08fa157c2618e568d131ad42c586950b6216e431285330d421a2470e46a18b62162c2dc85330d6a1a542de809f059e189417186a11b96351c726930d05362b62350c6b50b161a8434a46db8c4a0a6c6a28d4f028633aa35cc0030c4a32bc6508d8319a91ad62c586950b7a16c404f82cf0c4618846ee8de71b6e34dc6f7829b02060e6c26181238c4618846f4812307b7190c58f41039bde323c31185b90b62185c31086251bca14cc0818ad916362cdc59982e108fe11dc31f855b0aaa47a2108c5bd0b620b3c00186230c4a32bc6508cbf23ea30fa04fc09f0b161a5410883da8d47190c14b46a18c461884261850985c6188431285090abe2e643218cee8a1316c42dc85331c86395c23e858d0a111a566c580808d13370c70d88850a1a157c2bdc0c3024a2e42284c6230c4a0b8c18f8b7d1bae141c72d43db8006188c3128cbf19923354171855f16fe4bd48fa421180d24cfc07f409f800632cc0348082801f37bc2dc85b11bca14cc08192f28007000c944809f0422000c3108625067e0abc0078d5e87af34149a2834f059508462848211013e003c00185bd0b621884312833b067e0d3c9ae82ca826f017c052805f0d121e2c34a8bb501e5027e0018137013e01ac96242978986391a09bc137013e4d4c28482968287050c6a743199bf637642af8e04813f027c2848211801e2c2209bc0032512027c0078d5b001e07ec2c38d6c81734ef49938dd8813f003c18c80030c4618942c5809f1ac222140488137005a33f405c809f8b16000c04f93532512084204fc00f0006188c312809f07ae025491083db1aca00b409b43d7813e162c0019289001e000c6b2829700da192204fc0030c46188426185b10b1616e41cd8533053a003c001805f0c46188404f83d7079602541ed802d06ce0dc493e8d631ade35ac98583b707f2190c1d2890b0e3a1e2c34480a5015a0f8466e43d78b16000c94483d68a13000c94443d78b6216e41cd8533001e000c3108d6f1aaa35ac14b86430a1a024c48480aa852f003c6c84211801e0c640018d6f140e4a120a1c55f1a6d040e6f7850d1b6d030638c86748173003c00186230c4a35846ee809125ca04da04fc16502d2352c9438d6a801f000c00780b3016a027c05c8a3d1aee023c94f92b68173027c00780b311c5027e05c80c1013e221414b800f015a33b41f08e1d0abe188c03a8bf08187370c44286230b7216c42998e1b0a1a319205cc0b90183003c05a809f016603046a18df31c0a050c6ff40c1852e003c056809f0166188c3108d2f1a7a36c406093531bd2190c08140c1801e02b46e280b31a7a027c6978003052e0304708806d0186050e321800f052e188c310810380ea2fd2060c6230b7216c4310839b0a1a14cc46c814318cd027e2c5800f016a000c04f8df301730b8c00782970c4618940398950801f030400780b9020619ac40680fd03de4cba081c0b9001e0304001806f0c66188c310862506760cfc2c38a0704220abc1b291ef0db6040a108ca43020607bc9968dce820737ec1f98dfe8173003c06082970c66188c31086250172040c9d680fd04220b8c5bf8b810aee395c8f783611b1a09ae1a18b428423003c08193ad0c464d244428e2124420fe45e941038172003c001810300d60f3c50382111c360fc470e410380064bd41358ae5020509ae007810303de4cb20dbc22313b9040e060800f0006040c4f483f311c9061e35c86b48207003c06083f7148637fa05cc00f0182000c05c93ad01fa040c1fc83f525ea188c95a41039bde024c93a81ef1bad03f69718e048173003c00186a301724cd41f98a431bd102e61fb8cdb1a3a37a204fc6a31bb1003e060800f013e02e440689d68173027c007800300de1884312833f0b0e02e415786da8173003c0db8186813f003c06082970112000c02f862301fa02e49a99327014a1a1c3ce86a10d8a1cac284810304d6348c99380fd0112188c31282e310e6049c00580bd041a087c1118221013e0c7c6c3426b8206142407e808900be003c06080b926a64c9c05286870f3a1cac342879b0cfe0a5c135888507ae38741f08c9319d909ae081850901fa022402f800f018202e49a99327014a1a1c3ce872b0d8a1a8414b80030c46188431282e310e6049c00580bd041a087c1118221013e0c7c135409f9a5a33fc6da8057013d040e28480c101724d4c6ed81031bca163c2bcc06b0a460eba081c0b926a6377428480fd0112017c00780c1264e029434587790ea21a1c3ce86a100d60a5c08f80030c66188c31085790d721ad41b091ef020629022bcd3530c46188415a84c30af5142600780b90c424e8c28485850a3e4e6a284c06b0423) (ReplayFast.packedGroup 6 0x79c97782492609048e03e85bd0b62048c0c282cf2566079a0c2c123011e050e03480aa824703f48ff809e81fb01f40078b5d02c2022431985bd0b6218843128361052e029c07e8dcb1bf639346c28063068602dc1ed8e4702f60b3c6a3935505362b2c57882e30aee379c37f827281fb0a5c0538633001e0d8403e862501fa05ec0918219043a084c11e81431ae635dc0f48d708287087c2de85b1059e061c23b847f16ba0584044861703b60d0c05b9355079a06142ad8555057e323469a829f02850afe0318272830b375c0f48db48287061c23b847f0c2e188431282e126a9048e2de85b1059e18cc1b08b5d0c4a048c0a18d731aea3634698829b0d71050e0c3847708fe058404486170c4218941a180b726aa0f340a18061014a1a2c3bc8701030a157c2ad8555191e36dc14d885f15962bc42f18d50830b05846eb8def05364dc2091c62506324d7c9c440fd8c66003c1b0807d024612d46dc8d7701fa38146ff806303090a5e319800f06c201f43118621057e37ec6c28343052e0f6e72686230c4218943218bbf024a2d3a15fc00f00fa0f6c15f92f509690b862ad855515960b8457844b58c66003c1b0807d04264acc00186230c42335465291f5199e0d0c3218bbe89674b7c99542bf8c660d846dc8d7701fa3814031818511c9084e04986330c4a4aac10c418596ba058404486230c4211f43218bbf132a061425a80a5264a1d42108c08f0155030e001862519aa32cc652855f05c634a203ec00f0186024c312821d0342008400c81db00fa08360019339195d076e0108019000601fc65b40c382c2003c2de85b10c4212cc2c284ff0186372c6f381db02da05c41678d47057e391a0edc003199202a43198361020736149478640818712cc05481db02da05c404f8103251e084204fc00f013e030c2bd409f8c6609342de85b1059e000c3118cb31bb236dc6f48d3708fa0a6c04f89c883b712cc054800f0c6616f42d88361024605ec16781db02060b8c94780030c4a32bc65b8ca519420d0c14d8aca83b718cc00783610b7a16c425986210b0a048c0bd82cf030e13fc5ae81610112189412685870c7e0b8c4ec81db1ae6198c67141db80c6066c10681db03e20a6c6a6420d8336018c35d86b70ea61e2c34686c7042608341e682231236029231fcdd91b6e07c46f6429d8c6609340018cb3053a32da259c00f16ba058404480030c7e33246e58de700c6066c17186612566379c6fd86330c461884312824d19ea088c05889dd041a279c362879d0d0e029425991ef1c8d19866f382e31bf618cc311862106c236141a184c30c4618945a18621169e1acc72346419bce37ec31986250d1d18fe0c583da81870b8c0078b5d02c2022431986230c4a09340db80c3044602c44ee87f313c611f41e68dcf014a066c9c341b78006188c31291f5036e325a2bdc2e30c4618848f780030c66189465b8dff00ce11f497782491b322774112928f19cd0f6e31186210986048a14ec0030c4a32943318c9684d71a2c05241238c66003c1b08123256618cc312824d19ca0b8c4ec826b08fa36243318cf884d7188c3128b4313ba0d0c1118cde8247000c3118625196632dc65291f505c609aa061c633049a188c3128ce719f211f44ee809fa5de1982007c0030c4a027c053800f1946162c31f8694801f027c05380030c4a030c65f800f0c7e3772007c0c30b164d24442829d013e370c9a68e1d000632fc0078155015216f42d8855f02460b3c1ed92f9251e018c0018cbf011233b405780a50d0e1e74362807f041e01341128d9e87b705fc704835b05a5048e0b688708187030c001865d1991030e04f80a70c4a048c0b883db26e6087435080c287b7027c09181710b7a16c42bd82cf0b1602a435a928f0b7a16c416786b51c3e4caa091c5bd0b6215ec167858b001e0e6c04f80a70c4a05fc091821d0d42079e00186230c4232bc6508cd523ea333c14d83da8247048c171872b03cd048e6f78db71a6e0a6c091457b8b16003c1cd809f014e18940b6817b0af61a5c00c8049043a190234bc0a900fd190667286411af60c7c53a464188fa34546c441e78c46189456d8ad30abe079a2bdc00319aa47d46678ca5063e32cc9b985098276325a15fc29b017e098403186230c421894171819b15a62b7c0ed84b10e3a1aea081c0a900064a3c65940c3800601ee64b813b1949003e044809f02aa4bec69292d1053a003c70e8dc3110a386c9a6836d0a1a01ec69f80bf0186157c6ee8db1269e367c01f80110cb61e74343871b014a4bdc05789f6818716c46e18d25110a386c28685b90a6618942bd407b9a4a2214077816d19c235f423e80c30abe04ec6d8400f8b62027c69285b90a66029c2de86210c4a003c6e58e4d261a19046928e4d261a16c42dc85330c4618840bd8e470c862db40928c66801f027c69285b10b7214cc2de8697059e003c0b882bf0206080c9a7807b0a124bb46b94509853634cc2c681ed1a9901ee03d8c6300f61634990407b8c46189403d41038b6216e429986250206163436d8dc91b6e374c171855f19e50afe2d885b90a66188c3128dd71a9e390c2c6829b1cb6141c03dcad9024a2c6a007c09f1a4a02a405386250a120afc007807b043919061678d4705362b6459b82e30622379c3208aea8db70a6c36d82e31a6d040e31281030d73))))) (q (q (q (ReplayFast.packedGroup 6 0x83e045820e824f022409343a580ca0e921e9c08d07a50e8e03283a2875301941d443a780ca0e9a07cc06101f103d603080f481ef018407b40f380c203ca1e8c08d07a10a462e78290851f173c14742938b9e0a4a20dc5cd0835107e2e6841e883b173420e44198b9a1062146c5cf051918062e486008c8b186432242e58c3e0b92243c61d090d120e30e848285d7187c17542e98c3e0ba2173c61f05cd18162e48604882f173420b46478c32191a276c5cb09d913962e584e489cf172c27346ed80d24b7a373c7930f091b6e3c987668db31e4c37646d58f261d6a32fc7a30cbd1b463d186d08d531e8c35440118f160042363c79b1ad11b163cd87288d871c3c38646bb8e1e1bea35cc70f0dcd1ade38786d88d6b1c3c36146af8e1e1aba359c7550e991ac63aa873c8d5b1d5435646a38efe1dca34bc77f0ed11a563bf87268d231dfc3ae46538f5e194a347c7af0ed91a363d787628d171c143be46878e0a1d1a342c7050e2d19b63a9877a8ca31e7432846638f3a1c4a317c7ab0c5d19863d4862e8cbf1e84317465b8f4e18ba32cc7a50c5d16963c485a48cab1e1c2d246538f021692008c65f0021194632d80108c9f0b8c0b0825d0635190605f8061255d18fe2e7934a8c2f18843774613812648c227cc5d309f1077e03581de83c701ac0f141e180d607820f2c06b03c90876049821c842f024c10b421b8126086a308c6210ca9183e310865085fb189417e45a98c42193a2bdc6210ca515de2e8860e8867175421944998c46126224dc62309351276311849c892f188c24b410580d2041207fc06901fd13f62e984fc89f7174c27d44398baa10e221ac5d5086910c62ea8430886f175421b455b8ba21842284c5d10c250c0e312830285ff189417f42fb8c4a0bea27bc09123b504c60488130825f02440974135812204d224fc623093d0ebe03683ae809f0f2c02741038126040a25ac0030cb112ce2f7923c88ef0ddc90543db80d6474a1ebc00319a90f560018cce879f000c66643cd800633221d8c003198d0c7e0018cc28633000c65b42e1800632ca15fc003195d0a7e0018ca8853b000c65242978006328211ec003193508660018c9683cf000c65141db800632fa0dbc00319a5061e37181858efe1b5205cc309049102960b6928a813f027c09d81391ec9027e7c9813f1ff1020603683b080f71d4c381404f801e16f42d8804f250e0f5a027c07b001e013c04092a5254212ca040c00f25424a3a03fc7050e6501ee07e804f801e4a943108625069e0cec053807b0c4a003c310834f067602a4027928f001e0d3c03f8276809f013c007834f254a000c65780810006269c65481ed0b1a334a040c003194a1424040404f801e1894310834f0676029c952804f00f74dcc081801923da000c03d8ca2809f18940078621069e0cec027827701524a3c03fc63325de093a027c0030309003e02780fd00fe003a027c00f2686003c001809f001e000c0db804f030e4d4c05c800f00fe02349438003196e4c646508ca500c205941a193331936041c9448177199e0fcc05286b10d0906de03f8cc8830f003c94385bd0b620b3c319804f06c20b4a03ec0bb020e03ca027c00f2686013c007807d000632fc49b92ce830b32cc2c5855f19a901f6027806b001e01f4027935300d6003c0018cc91966162c66a8185199e190c2af8003250e328465286211356041c9998c9a830b02440bb80aa8207189410e404f801e4d0c02740fd800632ea027c00f009e000c04fc07f197d013e00792870b7a16c4167807f009d020e0de91e680ff019c03ec0910c4618949b6404f823e04cc0018caf199232940318261011a056c2c58cd507ea157c6599347269e4dcc10f8ca9192e02bc01f8688801f003c9a9804f0d2a01f40018ca325de356c6a9933103ee147c6b6407d809e003c9a9858b0d29013e027800f000601fc65f404f809e03f4007404f809e0b8c03e8083001e4d4c00186330c46189465b809f0206061c5a1826d13ba32ec124819f0309061e00191fc8207003c319835d030a00649a98103011e18cc0c2819f2529061600183cf198e01ac311862503be0ad44f58ca123ea0f546674103800632dc31986230c4209348f781b6809f003c9a9806b0006013c659409f800633544f5809e818705b40554083801e01ac00180830d4632fa041c63301060d84007935300d6000c06181031991030e00780830c660d84061807f80d6013e03f86310092013c1f740c3a6a6000c3128cb3196e329414e82e301860d0c1e78cc70b0e334c1f48b3f076a330a041c00f00d6000c03e8083197d01f6007806b000601f40418cc880fb003c2c5807d01fb01ac041407da6a61c4403580030b5216e43128cd519660fd42af82e30cda1e743bb807d198e16342be8cd309fe07848f8819f198613dc65484e1171901f61fa80030b1a15f42818cd2801f003c03e8d551ab6000c65181e925de354a03ec00f00fa370c6f98003197e019c0f4807f009a367a03ec6230c4203f48f7807c824711fc23b91e8813f000c65991f5063e333a03ec00f000601f46648dcb1bf64bbc0f48daa80fb003c001807d013e32bc033928f0425027e04f821325664dac99c409f8126000c3128cb725de027c00c80490d22086a04fc00323da32da03ec123001e18cc07e807d0b7a16c40b682cf013e) (ReplayFast.packedGroup 6 0x139c69fc6910dc534161848d049a7309ec06d828e9a6309ec1474d198cda4d82578cfeb02763d52425caf10c5d20e6906863e905b174c31d444988920b5a414c78f24d218fa411c1b9037620e240bc4c909cd1f4e0498d190fa604ec09f8fee8fa7346404780931eb204e47c447c388021062224c02703be34a4224884b0fa61f0c06d88168fa72154012801501c647b405388230f7e1f143e981251a6220a4416818b1a4934c600a91ed004e024482a8e9503b207ac0f987e320a641842a681ca905b0a6c0f583ac9053023c0488eb71cc20a6c0a28ebd06a23aca411c85501b6206c4168125104603c4414482381223a5403b882290df09fc69f484b88922154012801501c6009c0ef8d2910b2212c69c87c490ab025404884a91a61212e42c8025002a038c01381df23da34a40478091109621bc0788fc51cf2350c0f7835b1f91212e42c8025002a038c694808f012602446a280f111891126453844910961f0c40b885304fa0a3c37286b1094e34dc42a4d459a8a350c1a88fcc914f229c3df80e10f99229e06e80db104d11262248025002a038c694809301221f34436882704fe0a3c36e86e9114e34fe2f580f11a8a0a92224c875004a0054071802703be34a42248d3e9a873f047a7813b1f8534fe69c827f012602446a1828f0dba34fc6a280f1053622fc0928fd69a8b3f1c1718fc09a8702444168829024a03c47e04d3f84fe1ba499182e7024a22fc69ec5eb249534e613f80910f7e1f4c14781250dba3f047eb932305360b9a224c095012212ac24d849d095e0ff43ec8449118934de1ff84530831112625385eb01e2114c06e84492476106269ac419051e34ce35c873e9a63102424e4d2f802a009c0e24d2d811e024c1274d29814e00940824d25811e02448518fd7028a3dda3bbc61f012602441758d570eed2396472824e9a4715ac10382eb0ac6347635186f69a33023c04980911ef242940a28fd89a2b1a8c2b14d13802a009c0e549e993d2158a682c08f01264c4a681c61f0cbd33ce35c8cf299ff19c43cc4cfd81c2206a53aca750cb133e65c0841699eb18e41b24cf38f321802677c13f1f2933b60d381e081e74ee493980f299d74c8c1724ce7835a06bc2e24ce5833e0782671c35b04ed33861fa836d0a1a0ea266fc0bf195d33760ba82f7025d336e2f0864699ab05bc0554cd3846a333e0d0821a8f5b1eb43c64ccda3ca1802664c4c909d5236e46d83a2998f3d9c0888f4e986f30dc24142a985a61422150c2a10b2e0aa2661c25504b2408a65fc47d07a132ee02b80e8996f0f747b24cb3817602fc7a84caf80c236b2654c05b09ea072a652c05b0061328e2698ca18bee171264dc3f90a060e9264bc173019a041264ac15925d603da649c563061a080c17d4c8fa46a1c2a646c32305020bea633c31523b2477c92a4c63898e139a076c0c7025d039e076801701cd30fe2df922e97e31024218437786ee02025e9c5510aed2efe14885a109d52ed62bb85b309f12e4613d86b905192e06358866096ff15449174b7d8952102421949dd8ad22772244c4b109112db6204843696bb0c441744b4f88122d0e1c884369667196c35185648d9f1a3c3674b1f872213ea58dc6f5246a4d6a584c45115961062578c6af02a52b9618682fc95bf13440184acb8d621e5c3014a758e721062521c5d90c0529063c78602947b134426780309477102424b4a07860e18ea4cac4a3132906d60da834693ef03840a949eb85de18ea4f4c6a30cb5279e13e82ea93bb023404589aa93b306ec11849d7a51a180a4e4c6f50f22180a4d5c4c90ac9265620084869327005c0e249378956127232ac5110d2e1952190c2e30641246e02b81ca9217246c0af890a9237246c82c8167218d246e0b2816102d2417a485c16302c24262484c171015523962e981ca91c700ec1db83a511b7030403c48d991b246441e0918c91b30edc1dd918e910b007c098487182e60334097485f892213da3f9c165053603ca3d2c7a503211ebe122929a8f5705e407f47a9885611a23d3c47309791e9602880ed095a17541ac437b86f60de42e247a38eda0b921acc3590c751e86028921e8f3b0d4c0c6479b8056038a3c9c3550c751e2e2a882da8f13495c1a24787802e47b2061c06901851a0e36586830ab91e160be8336848b091431d4781864a02aa161c3690745050e0bc814285770b0c15d85c48eff09f4172477d895a10ca3bdc28d24d21de638483448eef4c8c3cf47738ba218ea07cc44301f11db635d85a48ed30a24071476782fa12f23b1c02103891d76256863a8eb706940e647558ca61b723a9c64d06791d460bc928a8e9b0fac31d474789ea071a39ec36f07311cce31786c3068d0dd61ba83730b891cae37486dc8e53031407f46fd821a1902166d3090df90b1616285b705991c9e97e83a48d931b249d2831a826f01ac09b4689810e1a22203c5df2531101620284068a4301b4290471d8116344a38bc06526751c4e1f992f68e2318648f0470f80ae487203ec15900f91c3603680aa8abb021c2ae43ad8c3e0eb2382c61f26391c0e00191f48e03015c0e246ff8c3249fa37dc61924b11bbe312922480f3017c03c45678c36159a2b2c61b0ac9158e30d85628ac3186c2b044898c3a1222242c61d0909120630e848089d3172c27444eb8b9613aa04dc0870135)) (q (ReplayFast.packedGroup 6 0xd926f8c06900ce37c270dc5f105a2156a708c3ff082d1dee13d877a9c1710fc83848e386d2238a6e1d11303ea45426dcc75505192f4e0f481eb1e29225e69f828c8f8301b40338f490a1a3cf23dece110f82225c4608e0b0f7a15dc03580671df6004c010858d1b851ef63de81eb03de15dc00980210b1a15440e591248f7b2f4c3de48979c22382c3e08bd3112e02a40c787c100ce004c01081cb1b72230470d81eb03da07a47a3858d1e29386e034806720ee3b9c08690d89b73004c01081cb1b72386c41781bd11cd36e6035806900ce3bec841810d21c5225e7088e0b112e1f04035806900ce004c01085771b72230477d90830aa2072c3de9115021a438c1ad81f522a51ef63de806b002600840e587db037a445270dc06b00d2019c76c811120e136e66dc88c18faa230422b889c9c1702a47054db99c221f0405480670026008470d84c10bda36e42bb8dc39e2a07a46e18ee69c3738443e085d10152004c01084bd1c36355418481c49c3702a42608db903de07ac8924e118f8238444608e0d00d645d40f981ef23a2385e2c691969c231f044608e111c1a01a4035908503e607bc84f858d21193846460843f0f823834035806d22de07cc0f791cd0b1a464a706c06d00d2019c7a28ead087e3cfa44bc7c100ce383479287c11c1a01a403691b7235e42541dd843f112d383605485091c1717b426048a39e46043c75047c181521f0426088a29be3376c6f88e8500d2019c6ffc1071d4137c60348ddb00ce3b2a6edcddb021a044c7e54ddb9fe604248334dcf803e004c0744d558c464932451c7d51bb6183400f80131142355407188a29aab01ac0348dcf1aaa42126edc7d500d222846ed9095021a43da6edc0671e49373e0868df0914701a40338ead11463b526aac06903e6427a451c1071d1d2286054818a911717c42ad485b8c4a0c1c250863a909b0c4c37d834510431b0c3db47e183d23c623e4c5071d011f066e7860d11160b4403580690f8236e42c7856f0b061f2403b884d10422284451827b03b217a426587e1210e4554288810903ea35543b247e1815201ac03481fb20f604340c58df28f9336e42c785830ba201ac034806710b61f8442687c91d3603c444b485b815201ac033801300423c647a58eff0c9a07a477581c50612062c1b047e180da01ac03380130042150442d87c91dde3bdc0fb83b51db23bd40e283e7242d1f26034806703e23c5c74f864d05363c3a3e0c7c10f9236e42c785830fc207646ed87ce911737fc44581830fa938160f88edc9bff02a40c785ed0faa01b40358067113a01dc7688ec71dae141c2a388ed1bae239a6fdc30d0d3d37e676381f11d9137ce0f981fb21b937c6035806721ca3b540f9910c9bdf0c9c6f4c30506c1379e8198e8303e6404a6e7c4690bda156c2e880a9003e004c2a785510b0e163425685a9097a37142048dcf1ae2038c097843707ba12726e7cdcf0152063c6f38def1bd223026f7c067114237842868ddd1e5137a66f383a111d9379e036806900ce424478f810d21e5373e3f087c90f9e37841d08dce9bcb1f843e483a10f9d378603580671de2453c0fa91109bbb07bc0f5911a9bb701b40358541074245c26ecc06d00d6160c2984dd780da01ac6e9c4cd0a5d373e03680671e3e07ac8964dcb80da019c78f8dc983de460a6e2c0130042072a6e1c551039536e62c5858d0d3e17b41a7855a91cb18dc4724db7a3da00640ef4db58b7e170c0d84db1843a085c1408dad860e0bf26d5c17301fd368e00d8023005200bc8eb84349b3f148c6724d9da1da07bc8734d998bea183a6c8c25901624c026c6c49124f1362e0d581de9b130f4c2be866d0e61361e23e81269b0b01840b393609b070dfc2e24d7f8032038a68cc0650a1a02342af819b1a321b3610786cd0d1615f268cc26f1a3215f26bec39700ae13ea6bdc65b0d4615826bbc68f0db935d607f82ce991b0c14646497b9aea036c070897a9aeb24cc06e8a909ae701ac0f0802701551d263c7875909c905463a481509ae31894182863a977f160c2f985a88e7f176c2ff441b870a1cfc20d859f0b4613ac69f828e8e7f1cec39f86910d722efa6b7c3851a6b132427245958b2a165c69a4d6b8bea0cac2bd4d6982de19226b2c5d90bfd358e18983469ac346a479483b7236520e62e788389abf3bc48ac83b722b5356e8a5915d0abe45926abc1d922c5355693482909aa73414072477781b20a42072c87501ca1ddc47c4d51861a185e2f9861690b306ec27647778eee23123ecc5ef0ab51dde3bb8859089234a404887d901e2415c09288d490df0db495347ff8b0e16a23ddc02703bd1dde2248855044e156c2558095011e00a400a855107320fba113c0a7012a02442da85ed0982127a072c8591a5211243dd80e510aa23542e4808f0126009c04884a5024a09fc30f90bf1ef6415c113862f0d760b9c14d81df217103963dd844911ea22ac103856b04fe023c01280150126129c3bb8fad027e039481347f18d62105a3f7c56f061a183a3ddcd290fe21eec3f747fd9fe63f7409d8f5c8f771fc42248d2910aa1ffc04887bb024a415c07887fc8fdf1fbc3dd827f004a005404980910ff603a406f828f0dba1ba443787fc9a9f0a3c35c87990c0535362b7860e9a97023c00a8093004e351e0e5824e9a8b023c049824c9a87) (q (ReplayFast.packedGroup 6 0x373c0ea81d322f24b8411a815902ca09dc87c835323391a0e0b3844301e90c6e8ac858d03de4602122c8a10e3614c4036876321e63a4c875831b00da360403383b107d6091218dc06d1f2201a483580bb00d6438406c8eb30152007c78c812f05ba3c4487d816504c20a6c3f9869903d601ec86b831b068209dc10f82350d0643a2788c01f015204bc16e806d069e337487493950d0701ac03690e10336096c056868319153a4e38d876300da01ac0f790e09d1705142984e638152007c009901b253533c6731863a8ec71c6c29880a900da007c3b18e8b19e240ac25581311e31004697480bb00fa07540084cf180da05146784e8b80da0fa41f5902b0baa174471483c11b97119c71c47638e3614c4036806b1d161d8c6e5858d00da07bc0a28fb28ec73a2c298806d00d61d8c6e5c1451f491d8e38d806d1b9607bc0f581f30ec6465412091428ec718e431b806d00ce0ec43b18e9322413a2e38d8e8b0a613a9e0f591208ec7004c3b14e938f2609da745c013253604e4054806d00d6007c1238307025e42dc0f590ba9c9b07a47894dcf8116066c3284d198152007c177812e8e371c6c29848cba45e23062df8436901f0e446c8471b80da019c0348ea711423b4408387d48a6301b4033853111821c6c4078d191b9e01b4035806900ce2c4c7268ef51d4a3ce4221850703e23c442c5852d119539365898067003e004c1da80e31d213466407871b0a6201b4035806900ce017407e8cb91e3e3bc47508f1d07ee3f6c0b3844306d2161c2c68e271ac23c3428683a90e46393473683eb07c218ec79090111a3208fc7824e4d810e095405886689b9f39347444d9584aa373a45ec4af015201a40338023003e188c14b8d9524fa110c38188bc9b9f096c781480f80da01ac40790331b9e0f0c407806d1c9a3e248234e7b8452026a6e7c80f0e3601b4726903e9b2313349174ce18f2a1812407c80f077a0edc38d88c100d233846c8810d1626426a6c8cb1311424402670c069211e22847bf480f8a621c6c1db880f1987110c3e7480f80d239347e748099d021434749471b9182007c009880f00ce08f46618fe1070614c4034871b088639e41de88091fa51c6e033823d0a62330c7f083831b220ef4404871a848b1e4c12282768e3736441fb806b00d240847e983dd07d2059c8248f6b0e3633847ca471b815a0234035902100ba008438d92ff0d024c042ae825b043e085c8144d9180ce0fdc054806b00d2017400f8e791d023f641ee83e902ce3a2c72e836d1b223a4428387130e3638641e8847308fa04c473d4d9180ce01ac740805d0b0e16347498e8319c24bfc6c84cc3918214c42578dcf07ba11a41f38423092e0fa444288a11985414635c8292a06b40b478f83c1233d40b61dd83b31e39409e1d0916c918340b481388c1077640d472681ef206140d60358e4d203940b6036806b205a40ce7269018a05b409c03690331c9a40b2819c1ef118140be300926b051d230672688c0a05701b403383b10c753cd61dc83bf1e69230603388c11d19409e03680671c9a409c7448e8d0772163474850279c9a409c1de83bb0b1a4132813c06d208a0f142c69046a04b40948e083c5238540961e083c32395408e1db83bd07764712276c56d037e0a4c69f84eca0370c1c09750179e820ecc79c501180264a6a7fcc5ed0aed3fbe6798d309fc3008c00985d50ba60e62121c24305c13f7602783cc8f87128c3e145319c9a14c26e7c42d1b9d3f6e79383b51e393f1e3c792691a6114c6298806d00ce3f6c7444cc380da23b67f08ff702763d8a298c06b1f8e0ef46619021209e14c4476850d1f2b3e548284cc39f8e0edc6618067047a20227edc0770fa93f1e03387bd11823f1a7ecc087011a39741f18e8a9f9b10fc3e74fc788de3a327e2c71f25fe4844980800701e91b0637186c103fd3f06264856909cd3eb626684f88fc31f8477f44e5898e139248dc4f512353e562c581ef20653e4e93482928a6302a46ec84c08a5b14c42d9852c9f1316340f7902c9987008c00985d50ba60e6468f48098b1a161c0358809202e07bc81548098b1a0f741f483e70c763e4c4048f890152007c184812f031a07bc7f88f5b02763f6a404c0a900d601a402e801f20263f1480d8f57016a330c1f880351012087c1848689025e06340af81592145202603590232036008410d90110446157c4044f93815201ac034805d060e0c140c68f891fda404c7e2901b1eae02cc0ac8cc307e200d4344813b04463f5c17a90109f133e240f790349f133e240f7902e9f13143413183f900420db46c4855f042e07bc8124f7f821a43c279fcf3f07860edc8d84f3fa33e0ef48d34de19bba37826e5c06d00d6456c0f98dcb0b1a46c26e2c4f51b893c6678c90ad027e3e4278cc14502723dfa759c06d00d241ac0848ff69cc712ac4424b43895a2d0a730c5d90c8937662f98dd89cb738941e84e578846119a729c36d07a1337e0af8cde910b02a444247c180d6019c77d805d1e921f04131847a9c9b007c00980e29c8f12fc1ea4e438f1e38fe934828c9c7706f431f4e379c6238d673e8e5d027639ea718ce311cc604fc7594e31828a04e47304e2d837e15b42764e2b8f7a11ba713c26304aa3ca42c48f0c9c431b849ad4e1f80ee15041d08f409c3b17b42ad48598ada21621b2c30904ea) (ReplayFast.packedGroup 6 0x176255862304060f2c183863b0b8e174c02e806d98463714613405d85ee025410f83dd11ce174c08f801300ba019c035806d105e212c68f8260992b018464a4b338c362cca723c311075938ae30c865f0f1e3592713d237052538360708df09be725ec6e286729be3107c6f2cd330525225600888949bc3173c6e24dd78ba2369a688c2751a21369e673821c9a03069c10e404199ae340403080409a230c246884d2780320872690c5ed0af5347e06380ea880f0c3c2034d1b82d60632688c2510342072a130c0e10083349c68d8d1f1a22348464c8169008209841fb80ad0d11347668e856691e32ab45318da71561239e09580aa9097239c478882f115215a430d884a99bb33740ba801f0155373e5488a9514c6369e2e58da69b8b186c6d3c5691b4d370e20c8dab8b460a3a6d3c4c91665212e2e680e110953676946860494c7187c30d8a629b1b0b547074d898c32186c5634d8787ea3622633c5e518cd101e30f8406848b14dc1224d819be636726abc53f1aad0c8612e83208fd317043f4403f807e39ea6b7d0232049359e0b18d868fb715a46b744898806122238ec25d0e391c5e12f87168e27019438947118b921c420d4c1a90fb533262b48cc89ac303346d54d5986261bea3a9c17d0ea51576056855c8ddf0c1437741cf811202346b3808b039e35626a0c6230c4a04d40168813241205d400748bd8152019c03683b10c46188445e8e468f7305dc3dc485f82ee217a69bc371086d346624c85c3243533c6044808b13cd33be91b828e998716dc17d4231837e08c264ec7910c01236e14082c6918f037c69b48a186563662442c30d1b3120ee29d81bb0ada318a3f9c1ff18c61d6435f47eb8056005c0e540019b4e000400488da8fd30bf418183070c251f6e15681e28fab17042974195832a33bc85747cf9bb63c8a3e0cddb1d42376c0878eca8f7b17dc26685288f7303546c6479d88121262076c17701d91d8e252926e8e9317141ba84d500610cfe19f833d060a486a38dc1a7042d14c66e181ef1d4d11160cf81e2873f015494d4297a42a0622122c5db098e1d24300406984f647a2008c06900ce0044122839f052e11144508e96888b0edc38d806911420f9c8344297873e01a40338011052e091429883b7088a1d8c31d8069095622141f38f710276416a3b1c3eb0e370edc222871a8a6314c4008806900ce1ee4008839f00ce01a464e82970e990e7e00882450a6201a403388a10ec60edc74b839f00ce01a43dc8e968ec7228403480670022091429887630f3a3a5a3dcc1451cbd1e76033801100d214c4745839f1cbd1d8e1de806911421d8c3ce906f0b1a371483281f520c51e7603483e9077a1e740a28f728f3b01a41f4806b0b1a37143ce81eb03ea41ea3cec069028a3dba3b1c06900d641fc84d858d03de422238dc06900ce0a5c31d444580d23f846a0439f9cc604e474a40118a6200440848444813712b421b4011873e026c2988011048a1114083846f00ce1834450871b076a3b3a222c09b048a1114237439f81360044589839e8d03128c2008416873f026c00882450a621a041cf81090f3a1d8c237479d8046004c1cc879d1bae182c236479d80d6019c38d879d0a0e2284763479d9166037c41d47638f7a110c1c888c70a8e1c6e03388a11dad0e7e1228445073d1a0604d846f0a62041c122844599861ef21cfc09b0fd211b404d844d048a01b403587cf0722379422184450fb614b42a1856f0bfe1e348ee86451bb21faa1a9c159016e32ba18dc1c509f509562ea81d78ba2119a0eac3df0c75074e2558130832b051409c8f808137026c29881090fa9026e298809b048a042c7e6409b848a026c0ca839f0f9d065604d80670a6222843dc8ed3048a06547a383b51e6e0fa40a28e72832b056403580671df602ec054858d1e2a095405b8caf088638342c384c10c7a1f0204dc0670a62041c4508ed280fb16d42e182ce802314c406c8011114237c2008c01100fa026c34c869b0cda1c8c12280671e3a0da47ed80691d4201ac77880a900da161c7138d6107f214342bf83a90c7a110c2608f248137019c00881d300d63bc40348ea10a6202ec3f98f1b197203f405481951cda026c1ef863b069a06320cac3eb0329074e0338011048a01f48168f230a6201a475080bb1d96056407a84431c55065631d834d23f5026e122806700223c841f8808d0a6201f478e804506d23f6c0348ea1017601ac7788cb901fa017404b809b07de18e4713858d19e23c3475d80b102be4d9203ec53100ce01a40088ea1017601ac7788cb901fa09141f48e6d007a0f741f38f2106da026c34987f300fa3c6c0af8ebb1a3218ea04dc08700d6019c778805d00421a043288dcf032a3c1476f8217043e08d404d80b11e1901f600880670a6201ac77880691d4232e41f48e6d048a0f740a28ecb01761fcc07a8f1b087e110c7918f250f7a48042338409126e34646aa4011848a01b41de8011015a01f479f83e91f6d01f600880b5015a09141db858d23020fa47d84011848a0edc036806b00220c6c79f4011802216346e28de0802309141de801107ba46d2008c245077a14c4035916303de46240f5913500d2425c05d803700ba02341f8836d03a61a4c3f9919d03aa43e403e81590022075c98041d581521e720e9c069212e01ac8b1805d0ca2)))) (q (q (ReplayFast.packedGroup 6 0xc1c01c889d02ea351a44ec307113a0bea009c3070072004c6a3d21b113b16bc5034013802604c40169208802712ac00985d3140d0046008889c802700e41838fa507c2004c0108d469f67186c26485691f63483c2734e4384f6390a7d2c039060e025425588e71a3135ee30d84c90ad235ea7cac4ad07ba10c4205840924113e460c189969f1312b42ea8a078c4a281a7c0d26b0c0934de04a803101c634da7bfcbf71ee711844cb4f7183063aca7b7c3090ee53cfe06380e29e730f742184f11895a17545034eb38626298a753c0d9051d3a4e13d82908047008c9044e8b88a231024d5c5691355366e16d8d9a9cf7179418986469be700b400d80e8989f186c26585db0f06313a020c311143e48fc3bf4039808200e46f94e73a4120dfc1b8922e835f06bc0d084f89be7087401792089bc303846884dcf88a231126c8c27b0eaa34c26abc3131a5734c4693d2530c8d347e1648d1d82e603340984d118c06342e3c792690e6e370a675c5a30831327669984189933390c3024c558dc234c211bc619046d313e3c78600972732743b84b738a9a13343d64b718a9a364254acb81083929863068eca8f5b17bc29445c78dba0a32130c0f1248908ee7c9878e83ab12c46214041807201040ea83df24120dc41bf823509f6008c04a80ab005a006c075823b060e1894910820307961dcc31d858d0b16171c2d785a723da14a46d68ced065e1eb41308dc512f6342c64c81f91a5509861308c268f5b0b543d68a6091e3189419986fe808300e4904802d003603ac1b8837f060e189491082030796087c17b813102e6075411c823509f623c454a85cf07be16342c5863b23da169c2948ced1be6010254ac3cb0f5a2ac2530cabf14aa355c56248f187be1dca0eac039042a0c1c31283e104a223c42e981d494b715a45e048f18f464822130c46704c11eb62038dc515591e8e00d81ca8dff15ec2d3863a84770c1c04a82752412008c016823b07be18940559215064a16bc6d6423b85ee04c40b5836080bb279c928863e807312ac02e84990b5a16d42df8d11007212ac31183cb242a1e8c11d86fe89c71eb4301423b984e173c31184ab04060f2c31d823b09c6371461146ff84060f2c52d8a9515322a2c53583111b9e08740d084f90a6a152c2a88a7915262a5c2b884550dfd1e8e1018bbf0c7615ec2d4823b061a15bc61387a316ce1dfc37b86a30ace132c61247a395162a4c26585e71b9e159c27c87710a6a1b6c53c873b8742143a090c55109f100e602e8d11095612642df85b50b5a0ff401c873b02421e8a3b6c4cb0ae2159a090c121043a068427141218c4612ac90a8d0107b2080c1e5920b024214cc2e68dc5178223c45c1876d062231ca478cb71189e312c188857114c11e8e255862304060f2c31d823b09c623c239dcd11095612642df85b50b5a0ff431183cb0f46080c5df863b0af616a411d830d0ade315427d84f9070614d42a88b730e7611442278bfc8e77105c39d87350d621a8c99187970ace1dfc2c984cb0bfe2e4a5b9cb7301c210725b9c73b0e6a1a8c99185670efe132c5b94c558b9a3714530876d8c362e0c3b68c6c94c32dc4625877f099634723b6c27d0efe132c2f3876c8f470f2c31184ab093216b42da85bf1a22080c5df863b0af616a411d830d0ade1e8c27d838314c22a6c9158a7e94c31cec39a86a32646159c2d084cb05ca29823d1c20311e100e602e8d11095612646758ab10b7e16d42d683fd0956188c31d830904762f141ec803909c70f7427d40399a02138c90580390a65138e10185cd09c61e8c5c3831118f9138e5ba8c550622138a675cab10b7e16d42d683fd0956188c101863b0af616a411d830d0b06347c27d84f90aa20e0c62280e1161210745cb873504fa33aa68fc5cd09c61e8e5c38c750f4631ba271c5cd189a2dd4070861f04fa0b9437a86bb246a1ce4317829109c610723d1c61f04fa179c26387a29a2312ac24c85ad0c46281a584c5dd161133767e391d894c706d48ec49c9872a212e0e184fa8f9f168414747c1a46a0a3a24ac6e70ee1101e2e485cd152d0ba60b580aa846f197c3c78a1e80db186c2e78dc50cb22ccc61192350b42272202ec3e1023e12ac3118203012a01744388d271a02337468f806d0ba618ec18482370476346c174840707ba13ec2e085b3099a0b3c8f682d508ce12544f386f50f221f3c3e0884b12f11f3e3e7896d133a49c44cc49c981c20a3a24acb6712a6212c3e742e98406297c5318a8f156229c42038ab3092a2ad42ec831105d21aec3db86470ade15c42c7854b155d12562e6857b0bae17d42f98a4f155e2a6c13f91d509960ffc3b644078aa20f7427e406d9a4e347c04a8cdd04060f2c478849500da0f74101811f11e2349c68f8d11080e37845c18c2318e631c45fb89e70bb2116c4e44407984e31f46378b8717f62f140708385062240f2036cd271a3e0f2c101811f012a337447884950b9e15ec2fa85f31a220f74233806d04c2173c6e2840718e2398e5fb8dd78a7a31b2203c5cf1b8a2e0c6388b21080e2f0224ac5cf012a337469388710956188c10183cb0ba2348431d83091a3601b431184ab092a0f742e8863b047608dc6eb85ef08d216142c7860923da212c3e7896d132e0e140de913a90971f044b6844f130d09866378bfb188a03841c2844f2081) (q (ReplayFast.packedGroup 6 0x1dd250ac3bf0d5e30ac61484951416309c1e5856b18060f7491784cd1992285253ac26d14e928562ec8a150c0533e62a48bd894eb1b0c35b86b9069229d41194adf89fa13e41ca8ade99932f64617c4551829300e2ec85350a96180450ac78f0ede22cc61243bf8d5e12ac24a83cb18560efc2e88d71142a2eba53ac14505252856547882f0c5a309c6118a0b037e132450a8bd914ea151c2734a758c5a1d5c3b0868f0d861adc2b0856f0b1e099c11981490691285626485350a9e139c6018c24905f309c2e78a0b184606fc7d9854717b10efe24a86af18562a3c50a882f077e306461a43bf8b9e20bc50586190ad6196c3488a75185e06fc7d98cc9077e2f8253ac5cf0c3215ac32c87910bb2180441ac835184520be4178a158c5a309c6118c29141606fc26485d923ce20d62a18bd8905f186441a8a15185a30d42b6882e942b20d42b58c290c3220ba41ac619141a283c5088569105f17647db46af892a12ac41a84a70ba635c42e683cb1b8620bc07086af179218644f78bc5178e15ac330865b0d621a8c4598bc309662dc42268383083d1abe41780e1092a370c41a84a70b9a0f2c3578619142a33e42a88d57207e29d457c844f161929d681f8a749aaf17941898d311aae49a42b7870924ca163a53ac5cd161a2c941ff856b14e933e630c83cb18f615ac32d86a3116633e463b4a15945a27fc820844f1429410607084a7207e28544e58c9d87fe327469846af81c2129c2e68c7d145e186c2b5862f0d7234c459482810d5d20be6c48625092a12ac6e180951fc220d425385d30b9a0f641e58ab513722acc558882f0ad6198432d86b10d4622cc5579011096617bc5b8844d07060e5420b803107fa069281fc551205717c4811c4690aed370e6e18e8b81c2129c6888e4388a2116c5f24dc3892a129c2e68ab513722ac453f856b08b615247154cf9899a152c1ee922e99d7173467c4c038eae1a3c4594b33837e210672191d8906b125441a8841166522ee3128a3f117627ca599c0e1094e17346378a2b037e15b40e382930d7218bc0738d0c965f1c6c46d49d5a46a1ce46758290939f03842538d1108b6300a420c61b092a20d407084a70b9a0f2c4208b33165e15a432c865b246a1ce435188b501c2129c5168d310ad227544e388b3070a273c815841e965f2ccc30d80e1094e17341e58a270ad6196432d92350e721a8c6988b2f166222cc6e18b2a96672ccc5c8c61b0b9a129c2b48659246a03840de82929667186c07084a70b9a12ac5998b910ad6196491a81b905252cce14083cb144e1abe30d85cd094e15ac31786af0cb248d40708293051e16845998203044a08844fb91eb023e0c341814841892a20d430d80e1094e17344208dc58ad2196491a87910e721386149828f0b46165c20e84e10c01210624a88411069346630d80e1094e17345908a271a6215ac906484181c2129c7458d10906b129c2e68d89106a26fc55c856d0cb21ce4542838524562a8241acd89079640fc82088350ad2129c2e684ab0c4a02541e590231b8a1964101873920b60c143b98d191082239a82dc4a714d20e149158a6ca0b317446b85023894e408a41ac3cb208212ac04a883514e635c42d688e7093141065568569094e17346bd86590f22415c82050498b860c0a820c5cd094e15a42b790411566153c2c78267209247aa82bca7f149e414e22d91d8a093293c1898ab4a07f362425384ab079640fc82985690b9a371432c82030daa3234824854714d141562a187daa0a7362425385cd0c4a2af44dd8a730ad60c143b98abb0bb2275c22f8932a07f0f2c81f8569094e17346bd86590c5e15bc36a86c3209214d42c78267069241460c18930a09317347d987db037626c2823d047209215c454185470fb5412641d8ac2a08f4b544e15023956a408c2a18a7ea04715a42e690231c55410655a8571155d40fe25385cd137615ac31786c31266060c4d4503d8bda16a2819c5e90b9614dc99b502581c2129c812502d9a622732246c30509192ade30d8ab71576132c32d85ed0d4616a42b785609fb3176c7ec502b889a12ca814c27b0519360e1be8d829a8f41443174b93836640425c8c62513e228d445dc3050ee522d60df8292863700bc00d831a9167132c2b88560915b16b431d48a9972218ba427c30505020c8c17e431b86fe0dc418d462b81c2344224ac62507960c1c009862d09421dcc24a8bbf1f9e23c450385a70ba616a42b792c5094e22b445a88bb109e22cc26485df0a6e2e4c2b044958026128418384951a3204ac2538629812a22a40554495a002004c25086290c56125431283070ee630a224ac21504060f647f08095079630ac4548a8f184e1764055803111ce351c24c832f07fa16fc58289c904f6308c26484951355400625380129f8f09ec8004c199f8e3062812cdcf1a231654688502388a22a6a62ac31318a9406e2b88d7a9b8712cc2268dc2a00306cc1464fe99fd2400409d8f6ca02313342a584f89fc3104409684988dff06f4631448d8c4a0c9c37f857b091a3f6e2db86ee9fb314dc300459b8dca1ae4358862f0b3610727e7c3311f9b17d42bd4fc788aa2f7a3d6c54f0f593ede2e789d697032e0420f4fa587fe29d2651c6250502328a6a3c4990b8636b2009c3df0025330e661857a913b15bc6bd403985020cbc17d40138026) (ReplayFast.packedGroup 6 0x1712550c4b1188d2a762528c5e950b085c90d4a75894a2a923e0c5c90f8129562ea84ad1ae1275e2e489d6942b1134302415384f6036c677815293d747942ff48e781b234c245dc013081212a424c8095113b004447347c19f6e19642cb87c0905f13342a5922e891b132c24647ad8ade176c2468a9a8eeb15a445d45158f1e036c354814e877f016c02b8436807349b408f8ae48027004c01c8c2686ff173c4544039877e00e4314837f0072004c1df89bf105d00e64f5803886ff004c01c83bf151a129454885cb24420f2c904837f0a2a22743d64515802600e41df8a8d094a2a442b485cb0bf60f2c5498a150a2a1dd250ac5cb0796406c54c49b5984620ec50545618ba2189414085f10b8901a62db852e807301a41df8561007201a400983bf07961dd42b789b5137f129460e49b58b9e35ec6114083a4ce1802034c3bf00d2174c1ef9209140e0c6a034c013007201a40418c28906b0a041814083899215a461588350bb2020a3f8c3130ef514f62b48ccd1a6901a60098c2280732a3c009c3bf0072158401c83bf004602546e183bf00722efc7e780130a7a28543f885cd18de26d46438b3918d228fc26385e90c3a10042b68068936b0efc01c8013177e3f3c29e8a150fe22efc4da85db0bba31424daca151b9e3782478c56d0cbd1fc65558ab9137e2b1455f8a550c3a15b4819475f870a1f6c3f8875e802700e41df80130ac314f4314401380723f3c5df83cb0a7a004c2f685a90ade23c425385cd1af6129c30d85cd01c226d42b5879f0c5e1a3c35c85611a62132c59549b581c2173450b83ff205923c62f685a90ade129c2fd8bbf0b9a0f2c53a401380260efc01c853d1f9e17341e587750ade129c6644775804602546ab86108a7b0efc0118095060e26d447880aa80270efc01c853d00261dd2520d20f1a691c8633687209473037c20c4a15894631724fdc1df0a5d27ae2e88a07136b1284009470b8daa1c2a49dc05b073123fe2b885e10c8922d613d878314811f3e2588c408a7b128c5524039877e40043148039077e400429e80e1241200bc016801b06e207340758c6f145606fc804838517f514f625385cd07962aac6c48ac7157226fc200856d0f3e49049bb84808073129c00983bf0c5200e425380130a7a0efc47f80e10c36129c2e683cb0f9e15a46bd86590ade15c491a88b5244228b4904837f0f5a28a23e7c61b0b9a48841e58c7124120dfc513856b0cb21e7c91a868f116624ec2b787cf0ac124ee3d68c6c91ff14f45c88c7280db06fc7d94039877e129c29e80e1002601b4314803880db186c2e68dc48073186c25385cd079634649048c73144e00b41be856b0f3e01b43478203116600e431b8ca318d900e6140921b007204c245dc56b13e101b6253806c907f037449d453d894e0efc41f80130a791fb62d385ab0a5114f630d84a70b9a48841e587ed0cb21e7c36a92410c5214f46bd856f24120dfc82387ad156520fe30d84a70b9a20fc2b486590daa415453f483f8c36129c2e683bf0796004c3f6879f248218a429ec4a7154e2af4200853d09011fb644a86298636482229ec4b1153914562b78a14891b0e8429e845511750efe1df848d095618a424ac12b066612642da857a891b0efc25589eb0ade125404a848d0fda14547e789b501c2129c8128b39181e27ec62945159f9e2efc5428aa1107e295455f844f0bd60e846e18ac524e214f43ca869703b214523f6c8ff0fd927ee2278c9c917722ec30148ff895627ac2b78fcf177e0f2c4da88ff0ad60384253861b0b9a18bc32c865b0d721ce43518d310ac2167c26584191622114459a49b581c2129c31285d30c7615446908ff905de113424c85bf09f248bc0d983831be123fe07084a711fe34c437286b90d621e644da83ff161210644e7c44f140926d650e905313f523fe07084a713a6271c22d8d108fdb129c2558bbf13d615bc7e7809507961fb42b5861b0b9a196432d87910e721a8c2b084c509962a7c5418a532456414c1c18b7f15811fb67e78bbf0fda26f44d689b1136a132c1d088ff1b86270247fc5e920a614f445dc7950d2e143a246c3bf092a2adc1e5848d2082038425385cd09563f3c312809511fe273c2fd8d210ee60bbc24c83fd147222ec2b681bf0526166c1c28ba69473348418680e1094e17345df8a391b2206fc82f826d0ef5417e2e682930b360e1457f4d9181c2129c2e689d11a62166c1c28a029473189c2b68a3913a2131c2f48d90a0b7131c2ed9340939f038425385cd145615b48128b391a62166c1c28c0e91ff273c47f8dc31905410625589eb0ade3f3c820502d8c3640b451889cd0dba132c82bc27b0bd2194a820c4a70b9a33266bd8d1893d7189430885a90b6a169c4f58498956f3f3c5df8095156e2ae441f8a55157e33246e1cd211aaf0ccc0554cc9898e17a44df856d158a14dc601c1bb23cd2ade25385cd177e0f2c3ba85fb0bda16a42b78a75912a28566bd8ab6912b15a42b589ba8eeb3f3c5df84a70eea173430d84a70ad6197c3c78895142a2a1c55d8539158128562e6865f0f1e415a44acab30c02176c55747758c3627044dd89bd135a15a4819473b88d212ca357c4cb0ae21cea1dfc6af09560efc2e98d71092a3f8450a8baf184e0f2c5478a0b185602541ec8551112a2b7c0d9856b07ba2dc461288b314ea))) (q (ReplayFast.packedGroup 6 0xc8629381e082c305841904159820e0562856c56921594b06310882c937f129c4df4d358ad234d201fc0b1007d2e6630c8b9897e312a45f852bf80c24b827e2c0611f8905660ac923e99bf022466f52bd809a497a478c5cb11e12e062e68b8089a7134c90552b981c24d6a0dac1b50c014ade310863aa56b09f46a7c0db1a9d4abe19680aaa12f425c91552aba0723c8c0849092a5473234191823506c14a86047809507dd4876048809509393cde6b78f37243a3d1a94fc2b30b894a66267838f245d2e9e1888a58974b2e942b88ba6913311642308898a52f0c4449e52958bee14ba812d025164d49e6204840d24f14a4e26881c109f14a3e0d7821ca51b05ac93c4b3d967a2f52944d1471e8e07ac8bb5287951e1a045525285843a093a832c16f20c9349e1888d270c7d37fe103822c9bb7376c7658dff1d0935de10391f71aee158a929c31924a60862938c27d24e12e6630f861b173149fe1c7840b086d49f61c8882ea4eb0244049921aa4970254925527382fa0bf2938c31105cd090e18c800f04860a7a937c467237149ae260849aa4cf081c172526580b648ba92ccbdd08b6495e29f8bf8a4a74a4c138822305c1423e2e081a3211d49467e891dea49f05d493c524d840e01724c9c02b1325492e1b88030a0db2d5c22d8b669c5717247154fd1a0da3fec746810d1fa149160ec8c24800f001c363523f817603d291ec27504a141b691d8eab022641b291dc10702123b4a562cac51381090e94882428f570b2c3d582c6a46f2a8462f46e18dc20a32918cf23230a07bc8af44078b9e101a59ecb9b061e2cf2915c311068d48967a2919703de45d290ec3b51e7948568cd91b70c8646ea8eac5f723ca17125a6d1d51699484e54488411605483e1888acca41b00dc03c51fd8abe361a606c53f181943ee0dc90fa9bbb37748c151fb837207f28fbc1b90c7d47d616591eb81a21712562ca65040e2b128f2c28323d5313e2e48c4e9bbb47946ee51eb850a00c28f4ceaf08863d02301c5d90c05461e8b08f2503de461a5a6cb4d062a2bba8f2c1f503d23bc28c4cf27231207bc8b14ad186220c4c56851e1a33646141a190f492af0c3c4ab51df93223c3625889869bbb453c6ee8f0c8003019400051db80b203a28eac31306222b725b1cb6309622d928e9c6d90f65471606480cb0b89470e06882cea3830a141635191a322453c0f98f0ca36b09f413d8ad4a35320a450f50afa15e39ea8c9c1d924593ede16d8fb69587180450f8ac28ef70c3c3bd519183e207ec7784dcf9a1e0a325d6ca1313fa115c48f4959975a256422e844f12b92eb65d68b9d08ae256a5cfcbaf08a22ebc22f895c92b325642298b9e9833373c60c518f870a29024e7ca11139e28728c6cb9f15c203c44ac4ac7837e2b1a8c1cedf222207bc88d46578962195a8c0d0eb0c2d195e2018656a2f30b4c2ad5085a10a1e7a852d0a50465165e2cb84e6807312c401c516f871610da241c5a3090544ee29b8c6280731e3c3c6874b23ba00e42414c03899215a460144e38bb2138a670cce109cd13ae36a923505260a3406c85a109d610da889c0f120cd43ee03b8ede902f15a440b4c038a8a300a87cc6d10e1143de2b68569147d43ae99e8bbe99c31a4467048b58bbe22d2874c56d0ad2283a40bc5ff23ca205a872c76f079626aa870c5ef0a9e156a6dcc27b1b7130de2f18403096230dc92a50c7897a348285fc4691ff142ee1698e1c938706f44e1508b8212422a275c38309d542de6ac90afa4a640a2856c4c90ac5427e0de909e9483186c52050a58d6e1d8284fd0291a7e205a84dc1bf2133225c40b4d158cb6132468a5097991e0a3a288c1d90a21360e6c1920880db172c036509586f602027d9c5cb1f65424602880e8a11f48bc02d81c48c271894309507fa0fe2f94229896c8c07180c8ef8646a11b117453f508981a204026fdc56f1bf5421e38489a8a10b4904241507f889e11744c3507188d21852835c71b20d30abc17d5065867a0bf2830c02b005e104a82fc65f0f6219126abc3271aad322630c861b191132862e984cd1941314630d8c5097bb14fc2a48bdca0a709ec2ef82a29587176c561504784da0d12820cab3205b29fc22d8a8ea04b2c1422d8af8a0130a2417d4021804202aa22ac4551c86402222acc15185211545ec501ba41614b2804cbfd089e311a800c0df20713f6e2ec85df0bb62cda7dbc0ff05893a9e2ef85dd149539864988459153536762e48d9c9bc30bf417f809305113716048809305fd370e6e1845908c22f926e1c96d08aa261a144c287051200c26d5c4d10361355e17f80931aad36462e7924e9b133f6c69b4d75a4120fba6abc3272471184e17d86130b8934de193857a9a3336ac2414c93899615c46498cda98d30ff42d18c6899df09e41464ccd8b6a108c2bb4cc986460a046ba4ca383720a3264ec4b11cc131ae905852e98d33a9c21b4c55834a0712628c6190c3a31aa5c8c28106620bf25bfc28106620bea59ac1b920512cbe3128031050e1d22584cc8d06462cba572c0db05251f063e085910b3a353a563ca1f1583479c3c785a11c7d165e2cb8896957f0364226823b0c092ade69f8c62917715b455b4013802622ec011448188061202011c023095a4824017802d00360df469b4ab981b6060c62a4ab7837e0dfa555c5f709aa) (q (ReplayFast.packedGroup 6 0x39a404a80910a6a1cbc24f85b50b7e170c29788479e76156c47c472f9cd2221a03fce69014e130403f40999cd24dda03fc07f014e009407f407f89fe39c404a808f005200540488e951cbe3ab4754847d07ee0db41e8872d25fe0ea41d2813f08760ed473c8eab1d4a10b41cc400b9cd239c40328095011e021404980912706211c6948e5b110e242c4628e951cbe3a747568ea908fa0fdc1b683d104ba0b8c398872f00fe1b2c35286691ace0264005871c918b211c46280911d86023c73a80a72712063c09d8ed4918b110c4624e5b89fe02540488f2d1d7a221c75187131e5d221e05384c08e270db41f8847d1cb61c4a423c091012620d429a8e1b1d0e211c44388790a8e21a2443c015004e072c04980910622223c9c2881e908f005401381cb012602444818887108e4e160de93849d0f023c73780a7004a00540c48ecd028a038c7435383a706024404988351106240400a8027270e210a9c1d38305aa4e269658d52a70739a448a884312020054049802701224e0c41a8883270f072c0de8ee1270b3ad41718edaa707240400a802710c64df444992cb1106072c18a937f837a3b829bec3131e354b2e04980911e0539a673486169e0b024c048830705fd3c0e18282fe9cd314d47348e1d121e02540498f051e42160c2af8f289cd314d42c18027259614b2114ce691db608a47814e719ce223e29bbc0a709853cae1718f2a9e77029c0498091055e0cfa738c0911d7e023c73880a70a6a3cec70d818902763b4279dc02703be3bdc00a8f3aa6eb14ec48053739e86141477b4f3b83da072c7724b7381263c2404a8f3b1e86157c4878b7312091b063608290847715140de823b143d4dc6017802d05154db62378bf0918312b41c888c0a13f15a484f536b894e2d9a9b2c02d081e4c2e49b930b092d27ae4f58d34a0ab150c82a53638c5a4c9e2a2932696cb12942538b6496f712945bd484b872e212a9b0c4d103822c7a9afc23926094d762ea935992524d5e07089409c7f38fc2d084e89b2f16346cb53558ba2175422a4cf38bbe33cc8145351955a06ec4dc534f837a06e4513534d8b420a329a0c59714151d1638c8744a67f174c2ea8c23037a2a3a060c0c10699165e2b685969517175499f934108be036c545534b81c22f629a4ca59024a29f29a3c165247d4d062e89340948315a45205341954617442ea9341183506d62ef81b4939f17442ea90410ba6273c0df8c70a68b116c61153438ba6175439e534181be263a99fc5d5125f24bc0708976a67738641e85339a43a12f28efd1df133d4cd62fb82cea66709f410382eaa3f706f48d445118bd214426c4cd0f23f5184e0b8816b1b110be617c885f0c25123e0dd8fc086fb0df42479208a663471401851f5858e0b2c0bc91f501fd4cbe49b80ed092d165e0df8596a65b0ae40ef532b824a0eb2994c2af1b154c9e0de8596a64b0b5c1b252d9895a0e442184cff862a177c29f915519fe287a939c17724e545560ec92d88fc345543f08eeaa2ab45540f781eb224d455688b81f522a9090e319824904854b3688b81ef1dd52b1e2ec856d158d47262ea8623095218ea8ccd03d267a1a7a854c639049926be4f081bd135d415682a845b13d53dee02c843085cb0c5413f82e49eef3ddc8548f7a8933031c06584989eef05147bd4bd1828a04e47bb4b49a332141c8ab4aeb97a22d2418a8aeaa2e717a40ec92cca2d74abc2bd50ab895a10e26b1c8211ac53fee2e684a70cbd3e3e7c7916b0a0645ca7c7c5070a0a47227becf7d027e04e47c74f7d9efa05148554f8d9f1a3d5a67eccfd10d93fb6905801b23d93f967b38fe502763fea7ebcfdf02763fd27c6cfd702763fb27bdcf8d02723dea854c13f21513f9e7ff8f6b02763f9a55dc145027e42c2528c1b903762aea413c82714a206e44e64827837a06ec4d6404d809a31523fdc8270ff606fc45847bb8f7602aa7d5c1ef1f55228e4518119021a424a83bd325023241da992cee7021e3a62990c3bb22414c760f281e1056e06aa98dceeb0776450a07ac0bf01e94c4e8e280e2a0bb11cc0984ec1a6263b04086905c83cf35040f35315806a01e2989c119021e3a52987c3cb092d4c3613f82e6a61705dc097530982f64a2a97bc05b00620e3c97b4f79811602247bc5307899a153427c41a7834e077a981c78702012b065e48183133d165e56085930b2d2b065608600a5fb038497dc4a71a2122d62e788b4a5f3160c29452f780b6073297ac72b2051322e0ee81c48c8b176c2b886448f6b0ca41b146c98d2e1ed2174c6b90c7d0b7e18282ff05d20d820cec2df033a1b2464552f386124e3268ac5cb1a294b1e22892c714854bc6286850523614bb60b5809101554bae1b683f100ca02340af866926ca01fc98483d1024a322a974c1ab03c54b960d48081212a00bc15b81e2869b0fc41b683a282cf0d3431d40f982ce03e27e4c113021a3f2228bc51725ca0a9a3cec4a90f3941de0869076a337457c14d919aa5cf17ec23752e58882194a971d1b9235a141c8af52e18956126296fc0e11a614b6e13e82e6a5b309fc151441f894e107a96bc109020e3b5a96ac61f04fa194a968d2690c3e09f4329865f094231a2967cef10a1a3c7a966c27f061e0a8a631c5690eb21dbc63190ad0366080c12452c984ea163a963c78f0e6e3842460c8c109f5) (ReplayFast.packedGroup 6 0x9c0488277038a041485991211f32446489182b5055e0fc41b680ad006a41cc41a911d1102057c05f87f704ba0814953433f814e089e42a84bc803b007417f82d2820b005401382770b01007600e80a70f76025401280910a6a38743ec855b044e0414261858503e6458483e915d2172456c8b285030e250bfe29a8e1b1aa6007405385351c361eec00a8093004e02449658327067e16dc2ad834f05fe16060e2849f83e607ec0fc910e852f0fc4437422990e6081c46f4221850249d2034c5071e85002e0058069014e009400a8535052e386c4f6818901c6088441e88910fc6036c1144221802a0094071802703c208821a5c87b0a8221a219bc09301220a0418042978016241c2a088a48443023c0488e310f9201fa104c13f1f0d0266687863e8017002c03485350f7a133494a80990a6a02c62c587bc813327b42fb85d3014e023c0128093012214d441790110b0606cc69790a905fe341412686330162156c59d82ad052e328466680988163029c19d808f11062454421889304fa0c447238e6f02761b8204cc8a71c6901a6005853500d202644f680a7003a08841048f050f7602c2104c22104ee009c10492ca8443354c053801d066e1eec6e986170bde218c16a889326fa245204cc069001614d404c82208453060c73e4221802a024c013809104ee4e246a9834b243607142e084f8813301a44f68093012214d404c8d531e0a0c9c180834f0e3a16dc2ad89068133002c4f68221045217b404c85850e3a2dca114c53522f10886047809310c6241c16a88430bd20764110827b1e0a0c1c186824f054606cc97a4221814e0cdc01381e310c6224c4418907061e2d22034c9ed00d101fe78c88ec80d301a411482ff04420c9c03f42ff811e024c2c0407f802a009c29a81c500fe42ec4084229814e354c19b4221844201a400580a7011e024c0488535067a0cfc2c2871d0b6e2dcc483849f0ab60d440f88e6b1d7204ec764422180d2002c01385350413077c058c0a7012602446e982cd0be60cfa03fc08f012608a403f8e65044239aa03fc223044a3b72034c00b012a023c04980910a6a1a944f6807f10c6243c44982ff00d234a44418779061e3af47838e6f1e5a3c3c7518209040e082c05892ea80d31c8403442ff8016243c30d889310c6024c01380910a6a241c0f188050fa2220c18182ff1e0a210c2e185c10c72204490e84f90ad623840d984a511511f463bc830f0a0e3bca03fc00b13da009c29a807f0fa217b440184cd13f5200e6908d290d4a009c0f18802900b33142838caa9007201c58e880511ea15ac43a8f051005201e30d8c9f195a32f414d8860900b023c0488e310126024443a830305fe20cc2e182790c72364490e87d5894a23523e8c00b0a6a1cbc3a7c5850b1d1c762c2802703c61d3c9b9407f801627b429a82dd0e3a1de4397807f0e9e24123bcc09301223c247958ebe8e9f141c24f472f899a17bc29787219a123eb238ec5351ff21c742df922f084611a238ec0a7012a024449b90c68d4b023c04992cb01ca0c241264581860e093225bc0a701ca0cda166c5b70fa901a6049809106061fa4034400b93da002a0cbc0930122065a005c09301221604352800b032f0cc441a400b8d4a16040058e710e424dd428185070c7a0a5404780150126009c04885351c3a07840e58ed91dda3adc7338f01032e089425b8ef302c20b3438e44b78c7a0ac43268e9b096e3bf2390c0150126009c048853511fa241c43d8e1b112207840e5883d037a18fc75a8edb1db249a417181f10ef11a962c0800b014e14d43528721120e243443d8e1b067622441888015004e07840e58ef303da3b82390c6a50b02002c73885350a0e14ec05380271202240c43c8e1b0676223c18881e11de51a962c0800b1ce20054049802701220a0418081cd0d4a141c29d88051046078476c46a5802a009c049809105020c040e68c8d11fa20f440381bf03c209dc7028ed88b03002c73880a7004a00540138581093e141c42e87e3020a072c39780f103da3a6224fc585004e078c04a8ef90126127a2c0c02703c6025404986a50b023be424fc49f1e02140c48245818c7a029c04a80250126141c47e885d0e5e04142a387e301e23a747548eb104b60fc41b6855f0b021c8464d472f8a0e2332352c6a50a0e2334283885d014e009408287e301e207c42c58e9e8d4b0094053802703c61a940828e9a8d4b009c0f180951df20fc40478e6701223adc0498eed0c7a01940538085017e057c25b8efd0c9a3bcc12e82e3097a11cc09386a504d602c42c58eee896f024475b815f012a3be41b683f1088611f425b933b0e9d026601381e3014e009404c85ed120e041446885070a063a6c78084430c963bf204cc5b7004e078c053809301220cfc181807f10c2241448988810a0e0c54779407f9a52009c0f180930b0a01fc04c849f0a0e2174486831510f5127e776855f1e010266783855f1e6501fe01381e3012a3cb47548ef91f1e0a6c42e400b814e024c0488e69001601fc2db85f7067d01fe24f809900fe002c1868e691ce2029c00a8093004e024429a872f0b820cfc62888f91c36156c0e5833b1e760c0413b88470886233c46487d1111222fc2e585690306129439948479dd23bf40f48f168e5f002c01385350a5e4cb429a852f001639a4423449f8016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214e0d382af1eb920f60f481ef107a3d52423c5871ed520fe23b8f64907b4bbc72e482396364b6a40dd047191e328a402ce43185d1ff67bb87fc90072bac5ca830f166d1fee5988bcd061e2e3a3fbc7f715d20c545a347f786260c4456b47e795d60c4c1888ad88fc71f244ab89688f931f244a547e1a1ea3b2c08890668fa72d3459e4727a3b22cc238bc111022e04647e1470d860e1f4a14dc7c5130508e611c80db01ba26ca11cc91d01c2245a00fc65d003d035e1908527005e020200fc01f04ea1fea00fc5d104ea0b6c00f40338b1a37aa00fc0d70066007c2ea82752122206c3f082551c1d035e2e885d504ea0b6c06b80e71035035e6748145027e35e468d8d5c8067035c2c6858b0b56169c01984ff0a5218d42e9920b08ee00bc00d81cb1b420a6c11c83ee853736cc31b824f1b26097c1f08da906d647f2019c58d0066162c2e985d1053633940f08daf1b6600bc0408da50a061c3214dc0d70b1a00cc2c582750536269c11a87e701021f8c71987f71cb237446f58e3d052a0da41fc87170a1a1c9a3f1c5d30ba22014386cc0b0a8a300214dcdaf03e6363a06bc58d04ea0fa43f182350e1a36ba00fc01f0baa039a00fc01f004a00ac2d385af0ba216b413a82db1036200c41180d71a7602ac0ba82c91c0e077c9ae829b1b79208e2e8827505b6206c066883d02da208a41ecd5d027235e2411c2750311200e40182750ba20b6c40d8109022634ec9028d78903f17446c6481b8ba20b6c68b47e18fc22a2a401c01704ea200a3f0c81b0ba21f8499f481b8ba6174499f8451037a31c2403c17501ad201640285050a0e3902402cdd50a06371a401d1ed0ff51f862288ab28e1b17440fc8d9a8067200c019870d1c6638a41de865d19811c3601992810ba2175423387e10e191f8e2e986370baa093c3f3893a8fc317442ea84551c720ef4665470d99a238f41dd8e5080671974401803324b63302019c033078a09d43f140338cba200c31b8275043e38cc66887f726861f842c5805f07ba006400a803300b633ec72c8e490e1a093c05683f5043a0554344832f04ca388a401c5d104ea0b6c40183c31c25200e13a865d0ff7174416d8cb88fef174416a8e128fcf00bc00d88e48fc717442ea82db08e2383a3f0c05526851f7e00683a28fab1f5489a916303d63c9a3eac7d503e607b476f47d5a22207e477847d3860205d417d47d18fa21f4c73581f11ccd1f4e0f981fb1f411f467da8fab1ced1f368c891888f9705dc24588128f934a5c49f47c79b0237e476b47c581c220fa3e0d08f038d1efe32e849e8ef312fc11080aa8e430d5c58e41059bce041474881ef2041041608281f11d01127e3f08779093e1c843f08779093e3b723dec313241d1eee5bc8b17061e2ee23bcc7e103ee07e40f68eee8e4307c476c471d8806111a333c1830691198653f935b16ad130e00a802709850bfe26685830be60bfc29445598bbe36e2270c5bf0b6a4be2236c3ff08a2106222fc40101ba1062005c00b10650656389847081d306547f2409f894e22aa005c89f013e199c0058025002a150c22f80e90e2623aa22fc08f012217ec25387d510aa229c3e6889908da3f9204fc00b013e117c38987df0a861f2a22fc015004a038c333845f11ea036c390800a88bf370c005409f802a009407487790cce229c00585c90fa6027c3dd871d08be186c2ac865f0cc2364432c878f0d6209f413d923509c221b44298293066e1fea3ddc0910cce023c00a802501d2229c7f2800b0bf611aa3bcc7790016199c00a802501d2229c2e485350f76117e45c845f0fcd1eee04f87d3011e024430d855f0ab219847f48d910cb21ac42d1827d04f648d414981b3202213f42c28383083a21b40cb88528ef3002c33388a70ef2344445c4779802a009407488a70e43027c3e985590f81027e04a808f0122027c7f1471d8fbe117c4584713895a0e449504667814e062a261c1c520210d2e6b18d5885ff496c4174221814e0254048926a820b07cc0fd9012801700a4905800a81630c1493a40358b9635ea00ec27d212d002e00580a7011e009400a8093004e024447c82ff003a07cc01a81051a8a093c0e5818901c602c411088a71f1908860f9801d0be214d417f8035020a35140538189002a009407180270126023c12781cb016234941108dd30696024442a807f024a0ef444d40b1804e14d405881e0820b007417f827703f207ec02f8095011e021400a8093004e02440e281052236448c85991211f3244640f082b5055e0fc41b683bd015a13fc839911d074a057c12e8666806b07e40fd801d0be20bfc00a8093004e024429a855b006a130c13b81c5020a42cc88c82af05c64472261c5f10a6a156c0fd81f3014e023c01280150122038c0c484c304821c4c38e87bf03063fc47c5813f214d1c760fd8015004a038c047809100fe0ef43e5818301b63fc2389c0a70312005401280e3011e024440f87c701b63e347f882b51f91130e0538189002a009407181f9011e0244261881f0f8e036c352caf11fa9130e00a802501c607e4047809109861efc0c185819f0a428409f8fea898707e400a802501c6023c048807f077a1f2c102c18301b63faa01ac1f903f6029c0128015006a0cdc433881b0f8a038c0c4818301b63fc41208fea806b07e40fd805f012a023c04280150126) (ReplayFast.packedGroup 6 0x4a947018633011e19241268271045237b24b4c0672579255e2b490988b3717342cd494d86124a8a32bc5e30cad252e2b5909a846315b411849359bb243aa48ec10b24752456184923c92270c146ab449589721252487c283155524361b78379086d057e02b925e81eb057c07a447b82d2190c23d49078b6617042dc9094920b4dec12849038bd24552480c5511c3523f60f08ce509a213e247acd0924b614b2476c5831141239641d870b135106c60ee81b091c309fc69e48218bc60c44379882124a9237e1d08f3c919f12940929084846f172411b48cd898e1442464c54103b245c215ec309057923162a68e1a883f038420f4245848a0e0c7ec878f25a21e3245fc4ab07b20e341f748b98ad215b44f948b18b9617345ed40cf819e0a2a454c25104960c1c10e48a5a0fe2f644bc84571829228e256843091370d5c0c84847885a211a332c08b0cc922669b8837a912317c42a786170b063874157852a911f02a41654889a1be41f40868ef086bf0d7c2bd48818bbe21ee2e4933690f306f443648758c3e09fc3c1486d8b9e196c31786910d7221b2437c56d037e1d64934886da69a139a430c829148521761ae84d7246635fa2d2c4c70bce1692429c569231d147e28f81e4890714dc2ed931686bf24241af42e7a4da1ec436f874b09060b9a097c12f026a05dc24b484780b237cc1cc47458e8a037407089348e8b25f406d8a9288c7129c70641af8aa206ba1d1c3f708760e8c3a28462907f0c3c18a8baa907b0fcc65f4297811a0a5a3f1c0a703191f8618491c88f932b4457146fda46e31fa1d3c1bd074e0a4a320d0a509cd166630f89d68aff05f430b4527895a1dca292c5691a29148e55389b710762aa228dc393013510f62cc91e687f3177461d43a79a7e13a21d2c71b26690d76016801b01c50c8695583211f96045c75043218222042c74242c78b6a170c16442bd84ea0d7215bc5f100d73584164400980d60022135c8a30fc105e620485d916fa10dc226838313d5058613e8569037e4ccc1038231027e0a4201cc403007104de59a8a8e824f0a9421e86fa81f3081c17240f7894e30a2079c5c10b660b1a039c0c7026100363e487e306260c544a64009833e219a000c00d00e601ac00680090cba397402f800119b2335c9628f65011a03cc7b183f106da07ec0fa8f6b108e3d547ae8f6d19ca352468482b5055a0adc12c84ff0a363d7c7a785c502ca4c0497f83a507760edc7b38f610c1a395a079c06b000202ac014800b1ed6148c040400d9eb621bc005865d1cba00040f9800c815306ac0f04073907a3d5a030c4932411003670a8f56800f08746d68216800b36b438d8302800300140008f57001a3dac0f78006801b00040f98f56801302d4002c65d1cb9000600480011b6e00144304009800a3d3c0048e5d23da006442e81de801300147a780611eda3d7403982b51a11001600282950cba39740008061021a01dc7b68f5300e605ac0b8819f19ca32cc7b4832109fe3d8c07c844307ee1a6c39183a6800b077c00c819f000a47b472e806100e63db2002c1df003247b4000ce5d00023dac0028ce5015100160008f6b1cba017c0aa84ff0a3e148c7b68f6307f200147a7817902e605ec0b68f5f1ea23da47a982650c860224059847a800b00047b5851f1eda148c7b183f91cba00340048f6902fa05c4002400d80023dac0ef819f1eaa3d74006854f05a9003672e8f5d03ea3d6c1ad834f000b00147a940099ec6110c7b684ff02aa0a5407b869b0e4604dc1d480750012003495f826504be214c7af40019cba055466c8cd701e607e40fd8f691eaa3d747ad8d09056a0abc1568295056e3d3c7af80011ea605ac6718f51196608d43208f590d260b8c9588d67024e3d942398d8281e705ec0be81711e9e00047a940739eaa07e40fa886c80c301847b38cc7023205b47a9406180c23dac5898f5c80c33d740f98f5700c23d3c15a82bc80c304347a9806100e603ca09bc443074d03ce0b78f5f04ca05c47b4864307f605ac7a8808902aa09ac33493a50d1615fc27f81e519da0a540b08f58800b00047b58e5d000a0a5468480a99eaa07d4003c58d1eb500160008f6b1cba02cc7af8cd919ae00147aa81f51eb63d742c48f6d000e3d8c29192e4800f055413283f9000e110c7b481771ea232cc04492be800f3f1464a808b00123d641d484ff19d900160008f6b1cba02cc0cf8d9f19ca3d8c27f851f1eda0fe44718ca91ec1000672e80b31ebe05540038f6d03f23d546848ce50a4e0a5427f8f63077a00047b481771ea232cc37e80f30d3648447b087230cf601e400283a507e232da003ce5d016604dc7a881771ed20fec43a8f5f02aa02a4053805f19b2335c0fc8f551eba067c684800119ca0a5415b82ad1ec614942e280d510ce3d849dc80f3000e19d2293c52719c900060598155077a110c1fb800104ca095c7b6858b1eb504de43a8e5d107e3d8c1fc8879026d20fe72e883f10f3067c43c483f90ea397409b83f5107d04de05f808902aa04da43ace5d04be099412c8f591ebe3d6c43a887983f23d5243acd09065e334a429c8531eb10af60ef802b0201034603582bd0b8a0dd406891d7082521b64368f5a90e7033c8f5486f8b1a3daa436c5891ed521a61bd920a90cf0dd465248619eba0ad47a7485d856a3d72366c25f0d99)) (q (ReplayFast.packedGroup 6 0x5842734047808e25bc59b85a504162d5c4ff8beb15f229fc24181bf081212a408f84eb093a1dc41e58dff17f5082e6a985a50baa35643f0921716aa2bdc2508a7d110209146b6404792de172459b8d591a9e20e41958d6b1142185c257856f11620494252879f0cb6233c92093230d22167c2d1848505d602340238d23156230240df913a808f167c3fc8a031402082c29b84e5080a011c27348b1865635ac68288b09073353c4b785c91ab2301409284a510721e7c991930d061a185c8198d59150622ec500448384fe27fc53f81bf090635441d648399ab2291c41c89c6890727fc5fc848314fd353e6bd896e980b18842d28b59166d2f9e3108b598612326a4b7ca8116b22f9c2ee827d12de30146a74e0d9c1a1692707c30b0c75091626385db0b92091259bcb3712d938363108c9a966f2e8c0c1819117b611bc59b415182a2121a703c2072159381623790f48d1f1d5c34790ac9c0725b45f28af90306444a6ffc207135537e683b8ded21b204448314deda0ee3b1225bc32b096e37426c8d2010af53016602896f08b22f9a607c383116b31a445a490995562fea458c90925e51ce625e8d368b4b16945ec462b9a7e2e522d2c8a50c5617442d288b117ee1ce42558a07181e364239cc739196715a45fd4739894e356432c873914fe2fac9a587c280230044659477980221de2656c011195932ae0088caa82bf00440af4c2f802230ba1afc01106bd219e008886699ab004466a4deb8022475251ec0111479379e008916a9bcb00448c04de1802246626ecc01125ed375600890089ba300449574dc780224bb216fc01105bd36e6008924a8f0300443c04db780224792144c011051136ce0088de0965f00445974adf80222b7a3a4c0110e9135a60088d688c930044324421180220842484c011121136a6008933c815700440554031802200c26cfc01123ad363e6c78bfc9b371d9428848c79bca231a496c0e101ba24b2174c4c7037a139c17487609af32fec5fc89ff14fe058441d45a597b22fdc5ab88b10022227c8c08be514fe0ffc2d2462b916211546bc84a70c5615a46c84d938306036c7104d91894e356453f8be501c23e92470c6e911c1363e9b18a7e9b1b386c2c388a09b0711a493045c7837a131c13d90570b8d169613e8d5917f22f9471d86b90b49360671d8d3f107535fe5fc88ed15f135ee9938a589af3115460292fd150135b629a893517dd303e2b68569140518ae558862b181d32f665e8fc09acf20ec0dd826d197b32f43b04d638a6a24d26aec4ab140d2d3e2548b4e9ab3186c5fd4d578716228a439c87301fd0da61b483869a8b46b48af850d237534f68a28f4503d645d269dd0131d0607ac8024d3386560b3a5b6c4a916d934ae84590309a5307ac83d47d18f8e05143e84a638306298a5b5c27b16d5349626383a68143028403c4d1788d643d268ad19b212533a6674912c9a2317bc2844d0fa25a4444674c50d226d33262528d02990307d477d41618eae1d8499186b70d720582438c40909ed05ce43880cd192e05cc6644c0b99d232042a38c0a99d3150429d8c0499c717042db85bd0b86362c2974cd984fe09f45274a95a236183489248cba6121d44690459d872212b4465459b8b360a3c2ce85a31529335e2b790ae99a718b46f84cc7894e0374236472b8e560a9a662c4d1033e13e2352d34f26a116062c086a4998344048648139208516062c0814502723dd264fcc9f154932fe2ea84551ca132f635b89d699733eb41cc441f883e03841484c37824a30da65bc30705f532ce8eb8436995b188c2e28cab8822103c0184427884e480a107c19b04b6083a654d1e91e9532962e784a701c2351a5cac4c7037a2e5264fcab509622a6a3e7c7cf18e520a641485fe993717543ae4c95860a0bea628d381059d019e00983aa8097019c0259330907306fc41c49c38376270a617d1e5253d2f6e6e18bfc890706fc2414bcd920e38941a647b98ada09b40dd864081db1ee407687cb08652f162db85c10a552ee687b8a350ad6320a55bc1bd1c7614ec55b4b958a7613a25c7d2d90b7e2c7a5bccd330f852dce498908d151d1e26187878922e529062e58a40902705dc4094b6b8bbe40ba5b0c7bd16c12d3629f854915052aee55d8f9702723e0a5a3c5db0a7e180259ed131230a07a48af4b3785b643d2598c0db12a52c5e06d894e95e30fa44544a99821e39e23e2c08f04950a6e3e2829b01b62a62567c01b1ae9299e1fc902e85cf049425282e6948b29140708ace9303299c0708b6a8e7b016c27a873c8d4f12940a786ab0d4e48d49208d18927324e406e80db152d24e64c080e112712a4e06d8a9295d70c3c9864ae99ffe39f40fd8ff095c73ffc96b906e95b309f4555c1bd12ad2a9e2538bae9527060c00e4a8b984615a46134a5b94b62f12447c2db111d28ee5e2818313351fee09c922a852334cc14847f78fee1fea4fbc0e113ed27ee2db85af0b7a170c6d349f7862a34aa223c4030962111a251cdc52471117e251845e85ff152c17f49eb87b24d924ebc56b1bfd26ce2a291fa848718941214935926a185a4d3c4a713ed241e1f88e528b5716ac4834983895a45ba4bed2ad24a522f60569314817309d405c43ab895228ea138c0871ef108a60b786230756161c45e8cd50016392c0488d6d0c4247bc72a847d0c4a) (q (ReplayFast.packedGroup 6 0x784279888f018a2db429f41dd899a002c29a9299245e31ac0ee838e8b332bc40688603072e17d429a8993211e166429fc00b01a2180c6f2853f072e14d494c92ef0bea17ec2378dc311fa0b6c0c889b3122523f60058de50bea0cac6b5921911f928f61c884fc8ff3174c2798a3c8b3312a43fc84f30b312bc61cb860307222bc25a6c38d245d280e2fa8c511ad5104e2668dd306de31aa1cbca03001603443018de50bea18842e9839709e6016c1c68db70b8a2b842fa857b169a104c01581e123852d360058b3f897202aa1cbc00b072e2b8619a80aa872f002c6f285f50af614d4570817b072d2cde0bd82ce9407002c0688de5169a17ec233860301a22cdc0058de50a6a49645ee84f914062cfc062853f05b6400259fc5fb001603443018de509a207842e085bf0ba6223a59bc5350016379427c84d103c217042fa832b1ad60b3c62880fb01552cce2538a8e911f17d43108d33111d0e5e00580aa871f0e3c1cb4afb872248ba578c53509f91bce45984af261d0e5e26683970de5166629a92990ba6002c91785bf0b7216cc2cc42cb81f60b2a56fd29315e213f2565ca5f062229c2531cacb082d26660c18998947b108c2e249b394b203140718057136523f60058535147a48bc02d8db711fa0b3a51ec5c115bd26ce005853509fa13e41cb8a3c85cb17044d940d19b864b9c06885fb05ca0b6c29a86030db2298a52ccf232072044c87a4971a5de4a0427e453f8a7e15244b842e58a6a180c97386d91b860b946b08a5901ce2bec1f491ff01d12bee36c8dc309fa48bc2688afb038a47fc9794afb81ce358400b805301fe05b407446d9872230fc96c42e581a21b646e192e70c06174c005853505ca29640738ae1071a0e549408db7079e2bec47e82cf0b6a24244c99369191a0f3c1ee83e7261618ec3c984bb06ae49449124afb8ba614d427c85bf0b664c741674ae189fa48bc2e085b315bf339416742e592de002c29a8adf071a0e546db89130b6613e40e28cc505ca0b1256fc4fd245e423c2d9891294c7039c81c853f0e89296600582e49407002c29a89fd89fa0e3456f49b3a11e13e24b7c3650016253e66a82bc922723f416546d98a923032068c5fb0c06244c417901100b613342fb85d3001614d41c8838d08ce11546358db703ba4bbc6568031079e12ec8e28ca101a203540c886d92212412c09c90ca922720bc808805b099a17dc29a8391071a119c22a8c6b03ba4bbc1e781c512130c241f3882c91b7150c6eb41c9805e006c0e448cb858e02a245dc7cf18b122c642e9312912b15147314861881212a4997483f88de42aa1d2c2810646213c6468d1d07491fe62ea8623081217123decfdd12f91ede33080308de717546cf8dea8db3480c7e891de8a5b0cbc055452b898205dc24e406b8502236c035800489a714b4269852a8d9b225455846619ef610ca301c5490a8a2fda2ccc15f086d138e14083231a3e213a241c4a5186d11b631f8c8f0de510166b082ce8653186493b42e78c32186c64242e5865202aa148c3ff01c20a4420c42c9829208ca152c4a513f904f60d990ae824f2ff405fc0bf0906049c09e82a5089a2d5c5fb82c9090a2df436e846c85931ef42e48d59024a10142b4856d02662d644ff42a594861e3c3c686df16ae0c549868485024a1fe4164413d88aa049c24185df14861e3c3c686df0dd204f418a827f18ce180c151870505ca047c5fb82a505ce0d4e2538bd885cf066c1fd84af0bbe17246ac859911e215a436684c710ea0ff497042a594861e3c36f82a50e0904f6241812714861e3c9348b5125be2962093c483024e011c5f4804708b225d2093c047180e177c4ba812724d234e454441278f1e15142ff40bf808e082c05f8af9027a0d4c5ab844d0bbe049c25782e724aa2fac3d88b7d24d211b606c8660824f09fc2ef846d0e0a1bd435d86d90f6e049c5f2446d823e04943ce8bea86a7290c430878f0f1a1b7c242930d054b04945f5413d808e2ffa05fc45515f2011c2ef820b107e290c27186030f1e1e343cc83fb0dbe1cdc37486c310c209fc38282e5054a0a8c04480bf04b6463475986f31ee225ac1a9813d027211b2430cb3f1ee2253a41fcbab14c625d241cc5bb19351fe618a8a430f1e1b7c53e886116661dfc0d9873913f91ef64d98a7c8e73080c05c4483808e2c0c57d8483159916965f584b117c9121618a91dd26461bec257930d023e1e72202c125094a1012241c9b3148d10163cf93230e090b260928bec8417082c570820b107e2cfa105cb61061e1ef45814047808e0b246c685a5008e0b241058305239217b417cc3271a6e1ce4900817725e6244a105c5a5008e0b241058d5305f202aa105c4830b4a2fdc1228d7904150b2602385ed0b4a101424283311f9e185c2758281066217b42ea8621218e10242b0923301fe0b3c98e82c889d70a040bd8177000a0b3a273c281060e32dc6d691c919da139668e82ce890b011c4658ba303220b4c7014483880a3e242d244058b4a2fdc1228b5714fe09f45fc853b12110be625c8d2102ea1e72122cbbf067e3792105cacd0b9635645a98b5514b22d6c20185c682c30c9c18285f502c235aa023c04717f9058617c8c8c808f2cdc02383051c19011e4b780470ada30144ff404792de2cdc023829511622d5c4ff8d7f14fe2fec2638537037e) (ReplayFast.packedGroup 6 0x8261048e3695c72b8c089810d1fa5201e0a1880701552d4679b8d6f1e6a2d423e8c7d102092fb603f8e37076e3df40008bed02763f7a5f6cff5076e3fda5f4ce7f03d23a025f1c21d04992f7e2a38a3497bb4b5c7574bdb89a213ea104c58103d608224a7c94f06c92f465e88bda97a7228c3898d9e97a3370c5a64bc5895a0fba5cec4bb17392eae8af811120f92bae81a8aea973f3bdc1d98ef48a0b2e7c282850723652e7e8ad850322c901a60348ef70a063c025cec5a5236d2e068858f47021a42725b0cb6117a63b9c0f7912496c3454c640911480b301641cc4b5996b207bc6954b59a03a0424841494f9a0a253a5aac4771fb901a6282806896a72d4c77d48d991b207bc5a9d169076e45b22d2c5a517fd2d466b79016969b267422b8c46870317041c04aeb95d6468a596c1bb19792bce2f186ae90a7172c4294aeda366459428391be95d73c8c1db91ac95cf1afc1004a619dae2984769405391821c4c1c884ad24fe35d4029801126c24a6a164c62d135209b40dc82c895a7129462d448d8bba12323fdd2710ff64d6a520c63f15a5283e0708a0e92bb129c613441d8b3e10724aac8c107224d840e1801092934acc7784947899615c42884941894a3162187c5df0c021e3c9348d3101b22bcc67941b5861e2bac09c81b490831a5c28944db8706290216cc4a712f1020e6e18082834f070427d4083833e136c041894915da18143cc86c30f2e19bc3c792690306199c57a8ab08107136c0cf85df0bfe1e3c9348841010624f4493408389b621044b2819f0bbe17fc3c686e90f1e49a40d38955061e020c55841a7860e067c2ef85ff0f1e49a42fd82d909b621044b28ab1205206cc3cc86c3147606440d3484189b6067c2ef85ff0f1e49a4420493d966a2ac2494c1bd2051136e0cf861b09b62b9c49f86050f1e1e6436886c3127a24642b5826d135236740a48233037224a249ec19f09b62b9c302878f24d225744a285d312524bf44a084ad072220bc6348947189e09f4503893c92bb25744944b2b8306199c57ac0db15ea0a4a573cae70bf60b640c881831c092bd60fa811c95cf136c573495d899215a40de8ce08107177c814808303d2414a26dc4db033e2572579c1b31181256e07080db12b52bc60ec83a10a251a8635081e292bb06442fd82d915e206cc5798cf312b92bce57881b30bbe17fc3c79269205229c2578c5fb05b2404453580e708e240e43a281d903ca457a536c3e909f5069e1a4826703d209240d390de94d717ec506c46f171d24ae0f7917e89b717ec16c84db0bf6064456d8e0489b7067c49584db0bf60b640cf85df0bfe1e3c3ac8fc1037a06448288d1689b7177c2ff878f0eb234d42b492690c36136c2fd82d9032225768288e049257067c2ef85ff0f1e49a44958a6d12c524ae0cf85df0bfe1e3c934895d0e6e1d647e08a0d037a24ac6638a6a941b067c57884a1141a29c2578c19f0ad2186c6ce4acb95962ad2539c3b71e4d29b669c8a7292bb257469c8a6c89b7220425084da916b06cc06c88c0908334e455844db90820e0c26d88b495b73e445e04a7b86f210c2401c025100513ae19784ea912b173c96a40bf8bf602fa25bc327096d164644a8c0a888f178c223425d8b220972213c373084d27ae25589ea94c7133c5a649838816260a4f4c5cf25a1233e30f88ce8e5f186c4f442b785a20ada16fd2cb05bd0a5e03282968c8315b432045598b921562010c027004114962a6872e887b186c292425d8c4e10f20cec25d0339296e6e28dd4948b28ec2b48f9114b52836302878f24d21d6430d84c9181e34d24fbc0db128927468e391cd076e3d2a4e6c1092139271608582a69367129c61249ad8bba177c58749138b8616dc6c58bc491fb177c2ed8b2a91eb04ac447849b0b8649ca447c12b09391c3605582350e19200e183802d002e36cc09480aa8fcf004c24d47758fce200a301c5af19c508267c68bd10412428a0eac1d518b517f62538b0488f70fec23d45998b3227342b489d08b3315ac2b68b2c8a7f22e43ba8bca88b315ac642445196de11644a9441fa1d228342b58c2c872f129c611419f8a92495c29a819f101e180a0cfc603018a002c6f290110366067c1cb8549173a2f8c5798a790a7e09ec20f87f0872f180c29a819f202206cc417800b1bca03141cb845b08a223d45cf8af517d2335c53d441f83e21b74374922c872f180c80881b3105e0e0c0058de5018a15241a992130bb2290c531878f0b4649a41468a7e833f180c80881b3001637942e980c50b9215241cb819f17c62bcc5ef89f9083e14fe579902914f1107e2b58d590dba1ae4991862f01f212846b88b50872f180c109c82f03a70c2413a83e9049a084c484419f8c064044417805b0a6a074c2a48603202220bc02d800b1bca031429a9283038a067c80d856f072e17f45ff8a7f15f227dc5ab43978a6a180c8089283105e016c0e2819f203615bc2a481b30706002c6f280c506a60e5c4208a7b258e2a22192c26726cd074e2e98d71060a264c9b4908f2452325419281d2872f2e642e4839715b6107c55843978a7e15ac1cb453f8b3227121cbc3970a7e16664d6841f84fa107a29fc20719d6167c4f44397948a2e02068c00b1ac503161cb80d10bea188430185d30bf6002c29a8af10b324a4c0e1929903ba36dc0188d9f0b8a)))) (q (q (ReplayFast.packedGroup 6 0x304c5d4831116bd29a65d38a689c270e846eb4e0d838607040184e0b85a617c416d4e059e36455c0f9919c9bff0a2418141a386161f0418140cf8346033a6ebcdd71bfe3d040f88ef69bff07ec0f791709baf465478981f322a1351e977928109f52f0e032808d07e24c024ccc999178534a62f791789907016c02a928484bb3c84792847d1d750446062825c821f043c0888ed696a302045a84a999bfe0ed41e18ed08c5718ac71d48738b9e351a3efc17b10e51c66961871908860fdc3ef86828a6334a42988a9903d2320c21f8e9a95333b9421f8e988a6314c40fa81ef1c1524760b781711a411c5e7e887171532247408a8e9695331c5c54c8e7c9a53375c21f90731a523a7a116c26d0459380e0fb81fb1dc137fe87f83bd1d9d1eee31286210672003c1e581db0f7612d26f5c58b1bc1273608289cd1bd6042c08b8e9f03e23a6a6f5cb591df607c478a49cd939a042c08b8eae950b41946d642fb85f604c45424dd799064482163c1831745030e05580c302de0b1a60dc90d0101259e02f80651e3d24fe5e8846f032243d44b38c470306306c4cc405180a224fa5a0c5b51681217642e85c48e230314388466580c619920d8c215036119960cd825b0cc9375631c824707dd374e9498031038627f20d3c4d1034d212e2df884b1b3d37161ae8da29b67188c2558f6e9b3706e41484d7f8ae215ac6064d7b8ae22ad26bcca170ad631326b9c5f7105e152c808841300b6322a6b7c5ab23e248ba442c1e120c202a23bfc38d072a36da247c48f040e1d5c34793230ade22143bf4d2ba3c649e2271c3231a5617dc2714d69837a3eca6b1c30906bd26f60de89bc9aaf129c5054d51837a2ac2465c1bd037626da162c5f10ba2232c1624917837606f448b490d86ba243264ac873246603fa15bc28106460adc4274c6986ba260a60cc4bd1ad52d062df85c323e92ca6108824c939711dc92d83ee935704945af493fa5362f12035c5f5066201aa440c7eb19751f1604987c48fb735bc71c47a3805e1e8a365c56d127d12162428082841f1b2c107478182ee13022a2c5fb0aa512162a284851102175425689ab242e1e042ef8b288f0326ac44084ad0baa485c24287810fb6132430d853d070618043c79269095a172c634878304f62ca23edc9ab110212b42ea92170fb526ae4408a551356165c5a085df13952d063c089ab0b2e22045a089de9357220452a8ea70f02220460c84ad0ad2186c43d86010a7a29d43c7838308121dbc04d89ab07964cba60ccd5113712d06264856916821802592cd63122922064408781119b15a499348818f0215a430d8b331102293a3c0c4850f02233425685d5242e31f2466cb25119a1e3a592cc190c0923365928ab08fb7121455a47819562165c5154485943e1e3c3ac8c951f8206cc2428781143e1e3c3ac8c951f8206cc2b4848506121dbc2fd85cb09b202e448a820313560f2c1f580bf0fb6233464d800f1ad24c92466ca1f0f1a47743c786191aae233418485d90c4618ec2d68497095e495418a8b669aaf17f411b47818c4a0c24682891507d618ec3c085af25e6371c17e4c959562287c3c78b25a4d224a45924bd385ae0af2242ca1f0f1e49a42428d7909b2355c6b98bd3192a08da242ca1f0f1e49a42428d7994aa35e450f878f0c32172c7fd865f26822cca6bcc4d90d9a166496f90e8890b287c3c792690f1a18646ab8d731af23fec4e58485141535e626c86cd0b324b7c24290e89ae7287c3c786df158e2ac407c8a4e9aaf277c5638a5e97a7129451048cd937e197a340c3850d011fee3c7879924d21b7c36187fa918f037c46344d58a762332142c39117a503ee14280fa836313540d8440b8816355a0a8c4a502a111ee132847a82f312a40bc4a038656280a0b0c161109d0a4625382908b8f173c2e34cbf8ba232fa6b7c3b71c5d331e00a8cc69adb116c2ca4d63864e4bcc30982109aa3081c52f4b418a7a1e3c3c6838313d10836106831884bb09745a0887a9a9f024404a849a880b0a0420282fc9a670ffc44a4d2b991a213c6768d1d058906c614181b082e71c6c0b993349a4747049c082c49a3f06e48d4435f865617d41af4d0b84fe0baa2cac0e10b2a342c2ff475589961d5268bd1311e4607d48c24d159f024b7a3ddc7bb04160e843ba4ce382ee02aa4e3c9c725be26c2272c4e51b59338667690688d03116c3404cd7a3da1f5207dc5f501f5331e0538d7323da127a64aca2b0ad2289a647c58716a1321e25592b681f70cd407d82ce990b1c243334c838a62393477b422d845a43e4823468f8d1e3f02640ca8505f613da4a8c9511905319e3108da6927f06ec49f4c6381b2014a628c53b0992318c6cd4b4f8ea24a2c0b692f280a72d3c0294c31a1b641e40868eea92a314ec643461f8c3a187c4a84c1b874225ca5f0cc1b18620e845f04767a07a1d9c34f40019efa3f5c0004c4f8c3e186c5cb4c3fa61215ea61bd2d31ae9303e00a8bdd80520e649504b418b2624fa571c4a71855053e0c1814e80e72a1417d807292cf302c4b342fb842e0bec0ba921a95a32b8c5ee8e908f93115c8d6475f84d61d7a1c0c5c307011eee3dd87c9062a2b445a04c0d8c32417a605c183178d301e84083bb1d3524fe2e58fb08ebf478468a893e83ab075463c440188021d7a4e6d04d139a3d1a602c3bb00fd) (q (ReplayFast.packedGroup 6 0x183a07cc70b107503de48e818e81a305ec260409f9666034404f839706a617f42a3909f12b9027e09e85d30942079c07b8d7126d626fc3118b331ede355c04f8ae301a217f44ae80f90dea48d459a41e7827a12844df8623105a0c246ab8b330ba635c49b5809f15c6067c68f413d81a204f404180f6827b027c57180d10bfa2a9c1898b3304f608142a8881b1aae0c1c9b581e704ce163c2b7813d15bd081625089bf0c461dca0f3c0d10bfa1dec3c481b3260e26ca04fc4a1137e188c0f38397105a027c6f289b316660d4c06885fd03b215041028307060a355c6c48aa6840b027c0f383971bca26cc25089bf0c4620b41a9854101a217f40ec8b3312ba132c2f4936b040a0e8428987650ed649a43388b3522e6355c1848aa683cf2ccc04f80d1090a03dc6f289b3137e188c25087730c5a079c6ab8307156e4daa0f3c0d10bfa09ec04f8de51366257429d894a828f128431686f30c8903464df8147072e188c25080d10ee603dc9b18b32828f26fc31184a1105a034659980d10a6a031481580f681a3027c06889b30442355c10285e7060e4dac1a9895d0742132c0a3863f0dc61ae434b87990a1e1abc5a3856f15c6378407b414781a226cc14e839712ba132c1108d57040a0d4c1d081470bce06cc0f481e70a2603dc34b8795168d0a7606889b30442355c183936b0c5a0ba2102c4a71829051e1108d57060e4dac10282e126b60a74361814706910a7614e81bd072e06cc1108d5701a20b644d942e1853a06f41cb81b30442355c06889b30d720b663cc8b4701ee079e2a881e6853b08846ab830726d608144df863f08da49a457187090bea0d14186857b0972027c0554221840a03444d9826d03720a741cb84c70a7620ec32087610d720884149429d81a226cc10281b904da0d4c2a0829d0d7e080403b82d8853b03444d98205037209b431686d124d208cc14982210f322d1c81f80f684431b0c670420581a22a9c184830516664dac13e8d571366328c37186b90d221e6441d8b47072e240407b40d181a22a9c1848305166608144768ae2840b4dac6ab8205072e231407b80c51a3d08169b5827d1aae385407b8e1b0a6a252c4ae40d192ba0a7425089bf040a355c599830726d609f4068822105c20e5c0de89570a8e0d4a170c5f70c6e13345b893070efe27240e08cac81a30a741028d5716660c1c9b5827d01a20e5c266889081a306f40688956853b08146ab8b33060e4dac13e80f726c603141cb845517263262102ccb9166606e410f8341038e039c0c8820505b1093e2f78576845324b44b580db14f1079e00785d309fa0a740f38275147a08a427c85b3049d0a7651e84f90b6608a4184824f88d222942bb82db1272067c8dc4229947a039c27c85b309fa3eb4531800f1212020423488a50aee413482282db033e24fa107d00f1d2207ac81041e78c760fb4128400f8b7227240f384f9245e0fa48f683dd001e1ef46a480fc83cf18940f3820f03820872107c62503ce340431985b909f64a041f4825107ba3f720f3c5b90c66079c536824e83cf18cc2cd84f50c46188410f8317053a0f8497791ef001e0c7c0f382e1079a0f54114880d06d620f433582bf0e62157c107429d843e0c5c1f092ef001e079c1708319053a0f342c38157016e0f5c406855f07ea199415f459b8b1a0932299c5cd0b3514c6255882c883b1ac420e452f9a0227ec6b5821d25220b3c0bd81a10423084448a422d862208b225ad2690e96346222cc5cf1a05106e06f8cd308350b8e4bd848512710a6e5eb80e114f909ce2988b608487188484a421980321e6a105c4730975076e0739215053640e2099c1c7024e36ba081c1bd0205049e0818a51037a2702081ca51146902fe22c8a36809f00b401782fa8007006c0168029005e18943108623000647b402781df057e018c05f800f079a3f7419c821d249e023418c83411b2a090c941821f1b5233540a183d525ba4c641f98272817f0afc03186330c4616e42d886210c4a006c016802f079648846dc84b5063e0ed41f081b7043216342c38087063225f41eb8533263e076c286877508f60d848f783d4809f006c8f680fd017e006c8f68625005e077c15f804f024e1bea027c01b23da00bc05f853503be0afc31185b90b62188431285e51922040c7ee804f03b60b8491084b504160b8c297850704ea04cc1038a008bcb02fc00d91ed03e20c62093c5350b7216c40e881f10a5e2d5418c40bf817e006c8f686210c4a179409381b70a9e26ac57f8b0315fa15c49b783d69357006c8f6802f03c60afc0ec8c011812427c54146fb959a07645ad45e58c46189437d8bf31356179237dc55112e206da05fc6230c4a02fc2f293490c4a067c37d8acd162e2daa37dc125033e189405f86230c422bdc5fa91a919fe06cc8088bee8bcb16e46a381e68547179415191d30df51cae13d81d90e562cd2684d28318d713342a685ef1a1231aa6c4cb3504da362251cd2690e6e28e26bbc56b1aed28e614785a314713896136818699c305144d44405850233842024e238aa20c1c94985f103c21012710c281196d38560628ac69973087c6b94c8b8bee1334531880f245e0e546358c8b1971304e0cf82368a5317dc266882f0a96496c29449d789561dca0c3c1b913ae061c8fb4a818b96173c5404ba79dba44841dd912496bf) (ReplayFast.packedGroup 6 0x185c61285db151e06e459a92450e5615643718c150d2e110428940ad984e01e45d7821f0bda2a3c0dc90bf0a6a1544611909f160a0b44584848f16cd028e3c79269026d01ee2b58c2680f3309c2b5861b013e09b44bc86670e12197c2e78a8e809330542f5872b01e225e2022cde503c9010e1e091f1223d00fe49181b9126500ee0f285f31b1500b663b87d3005900de9788aec805b2d248ce401b808a437c016801b008500b6016920b06f20ebc02491590cba3bc401d83c30782458c8af809b0145006e016920b003600ec80a865d1de200fc6de8dc1006e483445e80b51f46453c1f587ae806f2f94084915d07e601248ac836b0076405432e8ef1006e00fc33a86770d8a198c1c483d109b212c402389748093496c016c04521be47fc8ad804521be41f40168443008747cc8b0402d80f204248ae915b015a1a4c70c890708e600b48b0847d2172011486f816b0f0e04c2016d15b021245741b683f120fa02cc1d480ad0d2638641e984cb120e11cc34c807b09fe01e402290df02e2010c324914b01ea01948ab8049217204c44098017005a0c1452d4049868215bc084915d007640546dd8dbf08fe193c09f85e905323e8c32a804912de4a6a032c64d0b09010e8ad810922ba0db41f8907d01660ea405686931c320f4c26589070d3201ec03c803b202a02ec032808d1b7636fc8b28d5b0aea142c2aa857125de444402186510332030409190b881eb011458e90de81830194084915d011a00ec80a80bb06da010c3288193008a437c0b88e19120e11cc060915702ca06341a0831d05ba1e1c94640c185ee0872056d15b20fa00ec80a80bb007e02b2059c03b202a02ec01f871f242202b634180f5268e458485c9157014302446d44079a0fa456c084915d0076405401f8ef1006e02cc05080790699028605980a11de241f4084915d22b60fc41de91630076405405d804521be04248ae808d007e36f46e083e907ce045c7d180ad195e337c0b290b922ae059c68d40b381423bc483e810922ba456c1f8804521be110c8b0817101660e841de92010982458c239863d0b0e045c483822122c902ce8ad804521be04248ae803f240211cc1f489071f461cb433c88bc814300ec80a8ef1006e41f405d810922ba456c1b683f1008a437c01f91591abe062c8b081712402130423989070e5a1c541c484d9008d01e638f8723242219f4050923e808b00ec80a816d040a01e48ad80452566357a03cc0c1025d011602281fb02ba04248ae80b317864bfc03c834c818304246de920b06f2006c01683eb018104be01d82e0818304bc503929a8147153c23340458182011477880791fda456a03cc1fb00760532022c20522b201141e18222808b08140378257007645640fd804522b6482c4c18468808b00fc01d9015008a028c03c8675021245741f9839b11c61c6483e816f229e162c28282228183028c01d9015040a4564022810922ba00fc0ac907d04a63bc40a1915b1abe03020a1d20b075e2f9401483c30286458c8ab851d04ca459212bcef122b200fc8af83c112d9094e0ac907d02de453c129914b04be162c8b2425382b241f40b7914f007640540a2935f1f4505be12b825322ae452c049814282b300ec80a815902de484433d80a3040a456401f93b90447458c08bc58d0b0e045a0b7cef102de4acc7d142058076081480a41fb83f64582102c3e902d902ce05780b312923e8a0fdc03b202a081404781fa840b00ec0b6901483f702ac0bb829c831f14ac25d41098076405408490df07c205b20a6c14d05c104260c7810883cf11cc904418f807640546e382d883171a0c221869b0e460b0a060c0c100f105be01d818e82db05147d1414d8886079a08bd16504b2453a01dc03b01cd04261f08fa281c7389c0a6403b8076038c8ad925b1b7a370445185b50b8621a2083c6fd090a22ea071c03b0816457c071915917e2041a071c03b22be105401f83dd072245741b680e325023bc41dd8047074603448b040e387ba45741c8803b22be105483e80e307764a0477840e3887e0db401f804707460d345e691610e3e11cc25f921102ee03d485c403b882a00fc6e09311085a3bc48ac803b01c604248ad8d5f06d21a1433e88bd00f23e8c05a87a5229d0426634920a81c745649888ef121be038c1e18d5f22c611bc2a783ae820f482c8ad83b317ca10fc21d907d24324582071c0b3007600fc03c86770cc60da41c3915b06ce482a01fc10721be197477881170cba3bc408390df031605b483e8109202a05bc0c882051f4636f46e082bd0f520d646b8914f01c6157401f82232222333c8a540e3820e437c0c5816f22ae36f40c88dc10cba3bc40b6907d021240543d48359229e095c8f9916102aa08147d180ad00be021c33f86c703f60fec8b1858722c9032e07380e3019610c2102c10721be062c9598ef100be0fa48ac810721be37040aa816b02e205bc0b690b922c2455c83e8089021240543d2914f07c202d412b915d06d60fcc61e883c822f457c5d5811726f24052089c69d0239041e0898ef1040a41f40839311202908166b0820505c342e409c9014840b044c3768ef0822701bc0c0888902263e8c6b08204822701bc0c08113202a1e8444442d9827e42e214ec1392171088623a8730840b04ec85c41e79ac241f20c7c145202904f62f6903d0f0a))) (q (ReplayFast.packedGroup 6 0x2c9a01bc4ab000e174c6b880210106404431187e7022e0b5463b803703f616fc2d984cf03164ba4040813b003507ee80884ab0ba635c4041811718ee0b5427c84fb071a02042c3813b035b079400d413b83d633a201bc007004212ac2e98d710fce045c16a813b163a00da09dd0110956174c6b88083022e31dc2048391163e197449b847717b6062c0f18078822f154409084fd0b7e0f7449b403789561f9c00385d31ae2008416a81170276001c25585d31ae2008416a80371a8d04ee7658ebb027639b201bd011095622fc04085d31ae2020c63b86230b7e16cc0c592e9003600dc2c6845508ce2cf208bc007202212ac2e98d710106045c63b418b8ea61fa208bc16f000e4c1476584ab0ba635c480883af022e3c7a079d03f05b500860c584ab000e174c6b88021254213ec27e852d0f1603ca010c2810956188c003882d07ba0e341ca8021243a24dc17a812d1b5600c2010c4ab0c46001c41683dd071a0e540fd816f0b6a12442758021042e06b20fdcd4f1fc2126c24b803105ea36d20c5c0070c4640440b78ced031606b4048889c835b12ac24d8835066205f43bc418b99da174c18d801300c20df40c5883482f7270c51b81b91579012e2968834800f001c0fd80aa800f001c31181ad0956004c1ec806102f605f441a837d060616dc6c582870b8205bc0fd8d7104ee05c41f082d30ffa1a940259182835b001c0fd84ab015604ac0d68da9093507ee25581b4807f245c01f41b5802a21545ee41ad82564124447419388161eda0bdc6370b5e486a003c1ad05e218dc0038013032605ec1be83dd0956188c2188b6d26da153c303885c82f706b418282ed0c6e001c009837d032605bc38d86230c9205ec0b88277042e339c00c862323da07ec2a9890f036907ee2f886070c1222943af41b585aa37720d6c6230956001c31d85af002649cc3244199894e16520c9c0070126004c59f816f000e0f64009871b012602ac0c9901b0b161efa0c9c217035a16142c79273060a09da003c4ab0c46064c31d82f105da0bd449b8409081e06641f7800707310666255816f0326188c31d82f505da0bc494d80078032001a0c9c5ad0956223c324416f82de12ac1838623105a352c47a80aa83170b04054416f82de0c1c2558623092618ec18385af24e6192490d416f802612ac3118307115a125a0b6c751187d059606e80db14910566558814d833e14f20a1cdd10d3d04de0ec801a825f1334917925b0a49045e08b83a112e6060c5d44117931e060c5db40ada01a407c0f58e8e80f73ca40f7918a80f34b3c7944049951e01e40248b6712f2048c6c98bae80f301ec03c81170aa2308a03dc04916ce048c5d78311185642fc03c4049822e308c03c80ad00f601245058e2300f622ac29640ad822e308c03c9307036602b2091c117184601ec4808078822f2f642a381bd013e3ecc61340b383ca445a03dca8f12f2305403d8c25160a09ec2f4924501e202cc153407b8092282c03c807b184e2a3c5ec81171846074c5b84117960a03d62a3909e80f701e403d80c18bde153c8bc407b8182308c5828a8f184a14ec03d40c181ea030403c85511a5103d603c8551024216cc8bc40ad815a1cec03c40ad815a03044bc8bd900ee4bbc03c80f5184a045c3068c15114a0ebc46f4117a05601e207ac0790be211a428440c1960a111492282d3003502ce37592691a7102b60568d8300f102b66128b05088a17a4922897925de006c547827b17b2150403b81ff0d823bfc35e92070dd2271477d407980f230a467c8041160a177c30087950d2e027c6158237184e020c0608947184901e66148041160a177c0248a0b151e02b461185d300f22d9c67c8cf31fde18040d9878f0dbe06d45d7921709563074092873913cd02b66148041090901e65478041160a30a403c81b3016501e60208c290092282c5928082808330a404f80c5184e186c0208b67015a30ac03c804914160c1c5bf8215066217d414088ab1516174c5038de50956078427240ad80822d9c6138c29018a027c2ec8a1f046e1e545458697015a309460a86af17b102b62e980c5143e0a040248a0b060e1894455809f0bee40444178ca10382219c2088c1500723072020ca8f015a2ebc6138c29018a027c07a8c2b046e01042ab80b481eb03d4455811195c2366207ac0ad175e30a42b780b51856309c4558de5184a2f642468c14816b0c4438840ad985202b45b3884f023e0c8c0248a0b06120af4979897903022a3c07a8c2b11da02d207ac0c5013e145450f40ad985203140248a0b05ba02ec61580ad143d03060248a0b04262a2a05dc27506120cac6b585f525e605c42978b28815b1e3c547926926b6036c4bc407990f6177460a4049813e0124611856d037601e46148111090901e60248079175e087c54780ad160a386c15b854f16ce30948fb8d3f136902b60248c2317b2151c547807ba13e309a024ca8f00f601e45d7821f015a01e45d7807b12022c140248c24815b2404051cd09202101ee0568c2b013e30a405180c500f608da051cc29160a028c80881b3151e02ce0cf8cf2814730a45828c2501462d1a056c8ab015a30a40cf8a8f037202cc6f28c250bb6115441440b3815a30a40cf8c270c3601e45d788ab16ce0c141938617184a132c0598b0506be02d62fa8404816730a403c8baf064e) (q (ReplayFast.packedGroup 6 0x37940d9822d156905864dc80071566153c2f7855b05a229c41368b2d0a8e29fa051c061155e001c559854f149e2a6c0518a7f12622ab435281c700ee151c0788eeb260641e20acc061155e0564556882f0706001c559854f099a045c41990110c4a12cc22685ef13722ac42b5861b0ba2264c3e09283165e1fe41fe809f19d601220acc061155e26e40048a7502b22ad4558861b000e2acc4988161074a29c413688f1190905864988009154a12cc226854f0bde156c52782d314aa012422f87350e82195c54d415990663792030c4ff000e2acc55889b914fe1504030855102c2095c10381592532020454d83a122f606bc10d41599562132c4dc856b013e01242e681591af61cba0b0c0071566154453f8541156213fc4dc80090532298c53a8ab5010217840b080490b9a327c6bf4161872212ec64f865d13a1018653f854115622ab435280611f660cac12b4159800e0a6455940619372081c26c84cb000e2acc352853b1076359c347875714e215bc2b886e90d1a2ad416c88a1149d001e4dc82f1155e0184556856d1562056430d85370bb6416c43d81b3000e29d2030c17905e22abc2ed89b91562067c30d856b02c221ec2508a7500c24b020b0c2f1155e2ac4265819f0ba605e42ed89b905ee29fc17a85ff0f1e1e5418b869702c2293c5788a9a85ef067c558817905e22abc2ed89b906320c5c3c782f6863329fc2e9817905e22abc2fd816114aa293c941844520822a6c233808103b2409a18bc76f0dbe132c2b5861b0bb6172412b831719b2081c17587830aca047c09283fd079624dc5524179956a18641788aaf0bb626e40cf8ab102f215ac195887a85e30bc45568485018a0bc455689b90d4a0c64476861714e20cc41368257197a2ac218cc2f113722ab455a85d918062ac2178c8331bca0c744174159833e26e4558856b0c360bc404f8a75155a2ac426489b904ae081c2b584a908120c643b885650796218421b8a9b070617740ac4319833e2ac43c886d51a6a0e0c50a8bf082f3067c4dc8ab104ae081c55a83190bb2027c53a834d155a05e4300886121ca1e3a1a6c9b90632027c53a8409156a067c558856b063a014c96c8861089a0f2c6b2878f0ede22cc4178aae8657002453a431d93722ad42fd8ab1033e15ac1c8809f208238aa18ccab10ad6304c55a431784ae02ec4dc88a10ade176c0628ab1040e132c2b187710f220bde73085fe85eb11342fd8b8f2081051e12b80c509b2051c450856f017626e455882070d4a1a3a0a3caaf018a2ad4561878f0f1a47740a382f38ad22ac20a3c76f04ae17246648d03154a027c204814715610a66179865d126220cc6f28aaf15360a6453f42f3906637945578a7f05e61834498865d00ee2a6c1d783a1248d0bce53f88331bca2abc54d83af074224c432e924285e321ec2ee8a9a85db174c90b42e99c0e1fbc93342e197e22afc5b642dd94c6374a16cc5111bf6240a12bc257053b0b645c4425784ae0b042a8829d170a40fc097429d89fe0a7416042d984ae027c024906d033e165452f42578582095c16c81b314190b6652f825717122d5c2a482d905ba2e142ed85ff0f1e49a4598829285bb49f4160425f895a255212bc2c10aa24a64033825f04ad0b6616084511712019c2288b8905820a9c12b42c192a62d5c5c18a5f03022e24230854305822d14302878f0f321b0c3cb866f24d22caa160c18117122d5c2308b83090a150c52f81bd0582277c05d8b8b0bb2205c5c342c1958e21bc5c5878f11da17fc2ed8b8483032d5c16c8a5f170606f44a980770302036c7c9418197060b0470d854f170a254c52f81bd24c21134168869d01b60a4c08e86e303021a441b2883b13bd0b665ab8b8314be2d140de895300ee060c06d8f930d3a047422b8b6e858706f4136886f15cd095e5c282c304ae2e0a161cb8515aa15445ab8d6f16de0e840f288c88583297c5ab854715aa427c5c342a78a9a04ba12fcc6b1f59019e5b7855114be254c14e8fad0366097c0338d72853b15445c2895316de2d5c4b88299875e387a12fc049013e231a033c55125264a645ab8b6f101e12b40338b8503c202049778e1284af2d5c2a08ad503b2297c8da81bd12a601dc6e781fe84a70edc719424fa20a44041db8ed68447029c60c8d5284433f3c27580aa842b00249044213889a1b645c7839109e210e46be80ca840b02ac25c8de683f709042c741db8a9a093a035c2db00d50716052875106c1068e0708532831715c44a386c91cf505be1148745074224ba096c70d0b1d045e93284f882130a04272407d899635da033c241001e20b2030c0090615012e2c38078806f24ac78d40218bc235fa004c16f0956188c00381c71326174c4168d71006e353c00980670fce125c010812b05e60bbc2da84f500124a04025858b1ac201f4030844d0aee1152030c4690aee0b54918404b8b6a012c81f8fb6809715ec811846708aa0b540ed4037800e05bc31184ab038e20b401b802109ea174c6b8805b038a009c9b4804b092a02aa025c18f092249740d140378956188c003816f038e20b42e98d712506025403080370a961544084922700950426041844505aa31dc08b81d9021100de9138da90345008694e83ee800f12ac00385d31ae2008401b812d2022020c04889fd0aa231dc16a8117027707640d641178106) (ReplayFast.packedGroup 6 0xfa40f28fa9028a04fc87190bd02d60e6a08ac08123e2368a052c13b17ca042c06c893101c225dc32e8b7d019649844a181d90bf6055408a8351014a4804485823d24c2079208acbe501b224c407089770cba055408a83e9215505565f280d9126203844bb865d24c217ec64b839b02aa079411ecc07247e1a6c3438464822b03646028e3082172f94065926100ee08f41dc81d90cba49840f28efb022a042c76380a51d350ee606d8a4a847b2f9403b80cb0a82498432e823d06ba020410c81e30772076458643b98432039c5f284431dfe246c76c8161171e4aea11ec077161a07640f28e80819704ec9308b1117ca262c03b841b153e34e4371869101b617442568c1b086a08f443e83b9019610c402b85bb171e3dbc200863b113637b21dcc4ad153e262c06d83830722312c3878547037a13b414f8f6f143108f62568a9f21563a3411e8e8907060e441dc8f6f189638b450c4435a5024c4421c441b953e262c06d8be501ce305c22e865d1d1910060de84008277058422885090b6a344430a92610aa204ec452843508821c3c0f282f58b1a377209dc13b0c2a1544228841b1a2247e40de82f5173a40e48988bf111010bd681c9311075e2baa09dc6150aa22fdc21f8d1124c204ec58789450742115c17a413b827610fa228c6150aa211445fb8d1123e24a0421f894f038e11644c490fb142d11660e383a10f9200fc8964451887e131c1c1841b0c2a14d41d3444396a62e7c1e083bb22cd11069888434887f18542a88d1124c22c8c097841b0c2a14d4688843f037a3a4c37186911f8231d221fcd1118d910ee1f38772883b0384619441b883a106c6888744883b142406c841c8837106c09dcd1124c204ea06ec0dd1261106e06c85090b6a1df420d441d8b6a1df220dd26102ca24c4930816526ad1056222808104ea23647558f4508863cf2208c90d2415103e7b98046880306e450b4221832e08821fac30717222dfc7e781770c910fce9ad825687af34ec5f481f503de400a0fbc3d7124107b61f981ed21ba07dc87341ed83da07a487643f3a1a2433c0f890da83f307e40f681eb1e1507e68a681f91dd90f5e0c189ee854709ec85b8313109a07a415143d1870a106a1e6c63f04ad0ea696d813926b50e8e53187a2873721c43be43978aee382c30a4395818a18021c6c4c7125206f429d8d42871300242568c6900a60e4461b438788b227a404f40f981f2411a1bec4a706f303841b5c1bd05260e9c20e86e4829305243dc41d38aa2386c0e943698eb206f471f43678aa216721afc03f0c7d093e54c824e86b316cc57d434d920215441a643538aa22404234834d947a16740e9832b93262cea18ecb791a61097e389825e8633009440343178b8632020eec5f703b90bde0cf895085eb0ebc8d642f181b63ff216cc0c5143d0afe3f58130857b09d4191884f1b8e37a214cc5711a4d08d665b822d846a1d3a096c339060e161493a812c8437051c2a882d50a9615440f2801b0106083659381d918ed06b664d8048828f074c2a8854b028e2c9c63b81d905ae06b20e9c94f04ea341418485d3001e298c64d8dd303a60b5c0738f6f245e0fac2df85c10b66093440388031b4d05e60d9932a82cf027c6b68048828f17ec0a3416180c202d409780b9028f0b5c4a740b9825e2acc05a80c50172059c556814714aa002455881611549059e05c8aaf016a059c2b788a1156a15c4558416780c202d418489310cba04bc5598a7f08c201dc106817902ce3d22106c00f00c105e603080b5025e24c455980c514fe118403b8587061225c47a381b702cf326c23840b9825e2acc06280b500c220cc4768ab5143e1e3c39b80b9105e40442a58383250207040db838f02f102e60978ab3018a02d44768ab5143e1e3c3ac85d900c209d41848aad15623f0453f81b320aa245405c865d267e1d349a9820c825f24c40978061016a059c930822d0cba086a116c44507b602e210dc061016a04bc53f807702ce49845578a4f03b2174418482bf1df618ec2568b72840f0374024416780c202d42e882750cba081c1688166840f29fc0978aaf00c202d403b865d0a82174413a8a4f03b2081c306816786ca0af407e922302cd081e0f28efe825f29fc03080b521c224c403b854f0cba0b445278a9b169e04bc0788aad0a8e3aba0d7c2d11ac505e6024809f153640b4708416194fe027c0248b73080102d60b08ab30106067c55880b5155e05e493e8aad1cc215a430d86051b3a1e3c53a87591a6a0e0c9b641798bee2acc53f80611066027c024904110a61814556878f0ba6133441790110e6e27241c1877f038232b49434161816a2abc2a78a7f14e20584407893120a20644556865d00ee151c76b4161816a1cec55740b5816a150453f40b582f22acc04184ff02f205845598ac30f1a477455a8a71156215c447f80b504ae002464f418b861a38820bcc161156a178427f8a7f02f217c40c58551155a2ac42b881af040e336c3d986db0d5e2a6a103c061061a139c56541af94fe027c4298048831729fc27f8a7115360ebc8288191074244120bcca4f14e2058455a818b1561058614c883315662ac404184cb14fe1eb408841598ade0442051d3610722212c23788a280c32ac40308aaf02b2095c05189b9040e001c559854f0bde156c2b5883305a229c40b08aad2022))))) (q (q (q (ReplayFast.packedGroup 6 0x269c45b41af801206ba0e7ca55035d06b63c7876f0e961b7c0d681af13ba054a0d7c83719e221da0d6c089011a189418281ad13ba23744ca8c9b116d06b618286250112023446b8995193622ba027c1af009e0024182862519361e3c0e7874b24d21aa40d681f51f8e174c6b883eb1229073e2e98d7100ba073c0f4871b033e0c14312874b0d5202340438009193606b41f58fbb1f4e152c47781d903eb022404389a710a107a6046808701160fac7d741cf86360852027c323109e323414083050c4a174c02e85fb011a021c6b882bd0e36073c0048c9b1a3a013c16782150b66229423884fb07da3ee20e7d227191906be12b878f039e06ba0eac4cb0acd073e3c786df19e202e20d7c1af0dbe095c6788089102a1c1442241af8dbe49a4044808b035e073c6788d0b1029073e3fa8819166a21220d7c5d30ede1b7c044808d01160bb40d785bf098a16cc63381530ace15bc2d487cb04e20f9486041ad811202340d641af8dbe022404581af102a342c40c41af8dbe33c493486a90112021c4249029134e06cc58f886a835b20944ca882a82a72ac4678887e82a3039c2ea931282430174071c19f00cf370c302405d80ba054c446405d80ce0174400406780ce06cc47b805d0116038c2a89011024213f42689281042e07840fc40e380ce06e4071406780ce20c2071cab1106e09b40ea40678112021c03381e90306036c071406784da23dc0448087011608ac36986d7246a1ab414989a701b20d9c024405d80ba234c0a9888d0112023404388c3080605440c187d680bb017409788f680bb01740d781cf0112021c12b830700ce1b9435689a70359019e0338d3080bb017447d81af11ee174412b8857060e281c5c8848b1f9d06be0b081af00cf058406d87d680bb23cc0fa815300ba019c044808b10322d7440e406783ea0174678825680bb07d447b808d01161bdc35189dd0eda23bc418805d10ee019c153405d91d223dc044808b260e06cc02e41f5860e23dc0e789d683e717c420241cf9a82073a0f4c7e50fba021c04589dd0d9e08c20eac56b010e022c0dd89dd0d9e08ba0d7cb1b19e1054e0ea88f711a6230c0428089011a022c0978153056e095c678805d0df206e43598801091206bc47d41538fae234c2528089010e04bc0a9885683b716241b141d591ee07546d9880083ab04bc039844d037207540448087013e012407089a713aa1aaa0eac12f0112022c254905900ba095a0e5c39d1b0d071624280c50b2e05820c9c3f302c105be97781b682db0efc0e54165851a05820aac9391fe50466605899c821f2e04087811882870f3405a413b83c233945ed410b898e14ec3654105a50242aa07ad1cb22da07cc79e40cb90be02b63308f3f086501ce0398160814b07d48a24073815a03d403980a524c2229406581050966042c805874504520e841d7913e821706e411c903103ea07a474686a12039041625980f5015a01cc45280cb020a498409d81e50cba0f3c1a783550ee61624255869f09760552082c13b0cba0f3c1ad835524c215dc7fc85b30bde079494481050e2e4c244eb8154820b25b42a3854102422682065c13b114a49842e89283038e264c97781db02020f3c065835b0f261c5c4b6855107ce2d42065d283038e076c0409261088a4bbc4c981010aa20412056c0f500e6498418480ad25de032c2bb83a30bde02042228275038a04166eb8105139a05ba065c551015a01cc07a92ef0f46482c25980a524c21fac08087a31276344c4528db30196111408584bb082a25b41148b591d19042e0238c8f028502b605692b3122902b61848d2d1b6603d403980ad097647cc13a8dd106c102b609d9261015a076c5da8609114a042c0f28155814a34f48ef81d50b4a0e8403b8123875e3cf2085c0a5027649840b68d21075e07941a78272815b49840aa85ef015a25ec085853b0e8902b62f785ed24c2048c0de81e5117602b20aac13b24c215dc29a81551a4240f41a7851f02160f5a0aac53524c2042c09181bd117622948254123814a403480591df08a6048a085c97b0216427c37840f581ce01ce0b2821900e60a1402b8b8e80e7059410c80a524c221f4256843508161c3c109807312223dbc6fc81b9104e09844ff407382ca1c3c052926112da01cc0de803f128a0c2407a815480e712b421a8219053e064c7b780728427029409d926106b6077c905827283272154204819280e704ec10c80a524c221f42568435081601cc22481930b6a15dc90584b30b1a078c1394193827612b421a829f014a498443e85d11146064c06482130f2609cc25981e2842717448f885ef0a3215da039c219095a0c1403983170cc21da20b2ca55095a10e42198ccd0a6a16ec7b783910706498409d908907fa2df421a816506ae1c5c12b861f007e18fc37186910426265c2e3885909662492109c94510b224620b2c4ad107210ca07ac457132e03d44cd415599364c441e7413f86ae1dca08cceaf023241ba02ac39900aa0942052c4b30149045629d87f2821705949ac40cb84ea071a052c3af24c2042c4a180cb03b207945f280a50cba110a052c10b126249844a180a51a621b8c34880cb03b20e0c5ca898903ca4a045f28115027e3a041dd9018827f039c2178212822b40741c880e6814b032c930810b1286076449880d901c225dc08a80a52156) (ReplayFast.packedGroup 6 0x2f8a138c65d0f8d089e234807283ff038418e4099813207fa111c1bf0085088629d8d6883a7154402640f58aa2387402681d305a5013602890bf00a2101c111804d04e6089c1008d6f17ca115423380f504420b5c8dc42219ab2067c63b8a87140a2c0428385010a0606e41104223844e080402890bf08aa119c16b91b9033e150463b42218bce09ec81486e30dba1a5c3748516809b4a0491785b30c42174c27e922f0b7e0132100c20100a240fa100c2710402088402884551ae6088c0558027004a34bc0f08a0304ee2d82111c9ed040202aa110c5c11a8e18842e98d730bea170c05482010442014422a80ab01220254697893716c2088c13b420184020cd42c38d98840317d413982e5040209e619a8b371f9908060558273002a009469791ed040213e2110c5f5044109ce662822703c109c60288466840317045018200844f130c6f2417d8b16183c2d4817d044e36a202bc5f30bda17d416a8445041a006a028c39100a22fc402b826b8aa211ba02bc5d300a22db42048afb09fa16cc02b826a80a318a40298051178909ae3108c5484c324c41af825682e717dc427832302e632320d8c16f0c4a174c26685f7050217141308d73066e06c442542619ae6370c0b786250ba613342fb82810b8a058403389c9060e0cdc0d88cad105e0fd4213826b04c106c60e081b084d703140b34261897617ec233809f17ca16945ff904b00720a6a0b7cb931ae640440e084cd139205bc0b080670f1e49a431f906d0ba617dc39b80c50bf60a3414985a304f233f46568b651bca152c417898108ce12ec1c191d1082e2d8a0b7cd7302c2019c3c79269099a2c7c0d987130ba617dc0e0884b02de18c467785c482df133458f81c103660584033878f24d2031442582610a9605ba130c4cd0ba617dc1c785c50b8609e43bb843684a3019c3c780c50b92197c11b861d18c1019e0628066847f06f4523404f809e11ea11ec04f1b0908e602786688463376c4ce422fa34e29cc8d8422b83ee071456d42298726367a109c26b133a03146e191b8840309dc24f41558ba61d72037c1b9249901165648c57052230e2021c56d10d900060218045000209da021c04500022fac26c815500de14e41098a6f136e071c46585230ec209b435a912704022a54021932084270004465806f17d608a426c81c702aa01141d782130a7208ac22b807705862ec2115c95f130a09b41d0912084272fac0aa80010426232c0378229075e13640e38045152a08bc115913e845f000426c8213038e232c54a8beb02aa01bc11483af008a1834896822b874209b45d8422984260004114891f0c1a000446584d9038e2fac03b865d1dbd08a60008bad119613640e38beb123e01dc1e88ee714120416988810484272fac037853902aa011400088cb04261d8435c82290526036c4af42298002232c5f5806f0a72055426c81c7224e0ebc8a183a104da284a037c155155208a4022800117d613645de8a23037e071c161826d00de449c88d860d152a010c5d342298a8e2faa0aac155097a2efa0aac15503eb15fc5df415597d6151c00088cb008a07d419a833304261d5c3b086e90d7205545268aa914de45cc52e41f597d6151c00088cb09b2071c48e80450d3e0ebc2c390db224e450c89c8343177a0e845d8404580022fac26c8073038e232c022854703ea029c48e832d1bd60d8c30682d10cba0794966912683eb000460c81f484273f04632883b144907d625b93890155011631e861703ea4382008c91d065a4bca000c00107d20042011c99103062eea008cbeb11aa379401183af000218842938247047e12b404e80ab02ea24742f684d90ba2151c458809b002236d402281110b0e330405c81bd035e0edc8a14023813e23546f28beb00460e142a3837902c1008e04f822b17d5000646a80ab02ea24746f28beb09b2084c011809f045200041c2822b951a308460f85391ad108a60118df31aea18e46f5888104a1008e0118bc484271884109843a82eb05d40bb8d20842723546f28383060e084c5bd8a750c562b4a109c8d51bca2fac62e84db0a72316a0fcc5ed0b06153c26941f585a23184196832703d3354c05541d580e60aa20e7cf3d0c1a3d020d7c65d1dd506b603b854707920da439241658c2637ba0acca0901c2299a0aad0291481054e631829282430afc427411981be28e2046ceff1e8214347a6408b82c246d40b240898a761bfa043c2db00b9021623792d880bb039c0c8811902a9013e027805d033e23cc04289dc809f23cc02e819f009e02163b8879100cd013e02e804f0682020c042808711de0224046808b0242164c2cf85a1072a1e3c93486df0e9623a493e9011013e06cc24382eb051a20ac00488188243021404388ef011a022c2b3856f11d2017402783410a52020a043c08d01161db447d408580ba013c1a08083010a04843c786df0ede021c47781af0662054c0ac81ac835f021c47781210f1e1dbc02e804f0682020c6cc856f11e606b6046808b03a9021e0428de4809f013c02e808705b206b447d408780ba06bc2ef85d9010d06be027805d033e18020d6c05d018a013c44688ed1b861cfc4774087809e017404288651bca2d1c477404f911a1e3c02781ad0dbe06bc3f081cf0ede1b44043808b13ba202c2b689d8835f1dbc36f86a9035e277404480871562)) (q (ReplayFast.packedGroup 6 0x17b422a4007812a051c00340af88b60662003c19f1b8602540288006810b1a9404240559276015204ac0cf015e09d406b80bb090a03240cf83090bf6188464d8f7f08de0254171904c81af0c9c16f81650c91033e06480cf090a103c023848511fa058446d8a27164217fc3c792691669033e05785fb018a4b9c5e881c70d4a451a064c0af0192160c96440c991da185c19380af01ca24d205ec467197d02be2a285f3015e160c30b83271aa60192057c8ed0a89025624288fd01b2011c7b9808d8bfe01a63c79269032501966e8860e80bf067c36685991a2a107a003c00700bb0664024400f80ba0d34007405d844e003a027c0690119003e00782770aa2013c0398396809f154400781d30b1e013c2c2800f0aa2322a027c04f06a60b4a027c5510ab60d64838400f801e013c02285b32045013e0228147072e2bec234403d8bce34ca007c057008a4a6400787130a4e0e4412f84fd095a0b7412384991ae900a60278057008a4a4c0a3801500521f8c0f0808123da01740ca800b012a023c01280150126024438981a723b600f202ec029008a227c0ca8b50807b45dc8e58fbd22fa43348e8910b239e4134057803d04b6066c0b180bd052d013e0a380452526033402b802d05b6133408b85f702de2efc808882f09fe174c20992ef00ba46f437e804f233a0ae419d80a71959013e793805f237a1bf45af8075009e46fc06b91b107ba0eec1d5926e80bb03f40ee805c805b011494981df028e033416a8083008a174c06483390fa600b42668045028e0b546a38e04805b0ce43e98e09005a17e444c80648193051c16a801b0106015c5df820c80cb0ce4040802c80af015c06485d31aaa12ea02bc2ff00ae12f406485d3190d015e02280cd2526078494780c9258201940a380a7043a020c07980f5049a015c2d9858b02a9015e022929303c218840a385d3245e47c402b85c51096033a07ac3eb258103ce94984fd07da4a12064c0cd008a18e494780c909f213f42df85b301aa0fa4125858b01e6029c0aa40f3a67202aa06ac3dd031d032602282410b1e03542668585019201140798b3f1ce503ce06a84f31ba9035602282410b1e18e431980650ba648bc1ee80d50b8a192c0c740d5808a090492d80c9028e163c0e1863300ca4a4c2e985b5109632ac43384bb097a160c0f080fb0106033e07a810881930114120858f028e2c741238639252600940538887097a160c42a921d03c232ec2df922f25021f42032c5c300ca18e406480a72671032603280450b8213e42e18639245e0f740c79281028e0334949877f019e0322032c0d50286379402285b702aa019494985c103c2033408b84f9028e174c09692ef019236dc691929901e5032604182d3051603d44ce80c908de0c820a1c0d50ba6029c64384bc825b17042db85bd0fbd035625d85bd0a6103360228147028613e491781b1019a104c2db85ef0bee0b5418392750e1a4a043e640cd8286011427c80a5019a0e8c06a410985aa119c22a92e318ed03561838045022e13e41168a5a819b051c06680450286045c27c80a507460cf40538289025903360228143245e029431281470ba60a0410d80cd25320dcc1ba856105760acc2338d47042503361978281066e011408b84f90c4a051c2e98e0d046a0c0406a80cd018e15846178109033e370c23791b8846b011411684f884270644109421b850201140a184f9014a08d20d8c04525260784022929303be011427c922f0c4a4a4c0a385d3066e0a042fb81b119420e3c43380d5000a3524870805c8287133405283070b82161493a80450ba6281c2c7870d07ce13f2052c3070286086c2e085b324ea02942bd8231866602aa052c3070149086e022922f0ba60f9c50341558c1e36a42d441438ba63572042c3cd02c1011610d8147010a06cc02280670f1e49a40aa8142843b17d413c41c18b0e04420aac21b008a019c3c79269001e02140d98551028e0c1c00483f50502370c977821d0382055423341c18976070464f829301b20b6c52c91de83830b6c8db40458436003c04281c10aa2152c022830700120fd40aa81e108aa119c25d86fd25de3d148ba81ef1c2d01160b082570aa2051c5e38551010a06cc31f86dd04fa152c63b821b09ea13c40e081c30ba631ec2658231188e069c2f38045112a100c62f42318bc20a62022c4ab13d64db49508db7008a17d465641a7889a0a1422a418d83b2295a084d2ef031a08c2052d27309790216052808507ea09aa042c54b010a069c0f08551028e042404182d518ee0a342268b8f026e4092146c1470a9615440848085034e078416a84fb0b82133c2df800f010631dc2e985850a4211bc6a24109814a0c1c04284fb0b66152c0d381e11a5a00242968108843b0c1c6e3818d150a0cbc17e40a5843a2f6c042c085014a15442a5858d2502092c237845519da2d8210ec0850b1a087412540a58aa22832042c5510a960fa427d85bf0b5602141f4828d07d60f8427d85bf256615440a3858d08de063c24b80a505b62baa052c4550b4a3d140529196851b0a34135c55104d62e3c0a38083010d0a4625c8fcc851b16342c387c50221051e14d8291034e051c15e828c8537051c15e9293051b0874146429189ea0fa448a428d861209d412685d3001e1d32139c5d3242e09d41848d0507ce02ac1f581a702ca) (q (ReplayFast.packedGroup 6 0x31843fd82570116059c01a408b98ba058405e88cd18b1015601480630106019c3c6878f18ba0fe40b08c5900aa15a40a684c90116095a05ec0cd0711022e1c1838680d7007c42d406380c601ac62f8067011628840b0878f24d2031401a91f702ce295412b40978342264c17d408b80d6317c0038c61028e058462c899101b608ea035c22702c2018c1688073001e43846c68991097600d406d808b117601dc0de806b26221c3c76f408b806a40ec215842d2622306c8d28f25076e46ba035c65d1d09018e0318c5f00d6121462c406b80d6018c62f406b82c2051c0cf8b1904f633cc18781b902b1018e01a8073089a30ec0978b191322036c69c80f10dca19bc03b811a80ab17ec0358043008f12145904043852a020a019c68b0cda08e411e80630541007e32e9355003e0954665401f8066007c12a925b1c5d007e0198035078609547288587003e09542ea85d30c6a303c2d385ad08ee010c0c74033808e00d412a8032808f17442ea8dcb0baa174c31a8c0f006a0ef40eb801f0c6a16b472883dd031e161c2d3804380ca070440f401f8c6a174c2d385d10baa16b405e80350182095400f803307060f741f4849708aa38e47228cf707ee0ef41b68cbf0b0e16a404588bb0dfa0714033855d0f1e19fc3ac86c51a6a0f4a019c7db07820eec714401f803e095401a80bd24b600cc9aa857903de3732019c0470085007e12a8035017a007c2e986370baa37f41dd83c5012e37dc700836f0e7a365c02a8032818317442ea825508aa393a05ec5d10baa4d542358cca812f007c65a83c11be900ce01a85d5100a273a00fc0bd006600d42e985d1003e067c5ef40338ba6087c0e38032808f0f141e08e32808738bc1e18e50806700cc10f80350ba617442c680970086162c0cf87ed024e496c7f680468087087c2c685d501ae010a04bc58d006a174c2e883af0b2238f467d92b307d2094c6684033843e174c2e880330b1a025c2c587ed0b2202f204bd20b005e085a019c097006a18d406089cb020e00cc1de92811962089465340bd8ba217542c680bc8183025c01a86350182272c08383b5006704241128032821316346d741079b4a08946f140c19b4208946ef408b8ba617440834047994e0f0c6d040438ba6174409940358086011c01a810917f204bc007824521c2153c5fb8bff05a22f940de8ba30bc6022c12b846d064a349a045c109001e2fdc01a8bf917f615a4023812f21c20b445d181bd12da356416380db052621cc93490870291010e021873b0211011e0848043008e0a9c5fb4047821203040b081bd09b225b40398be508d2042c023810917fe2be404581810dba0c54470410b94aa030608480c100872fe401ac1091ab204b4021821f02161784088834106122fec265857102de36cc53e816517ee2a042b4843d006a1e7c606832908f2194c0b4827518a206720b7cbfb025a05941108bf6822305bc0888ab082df04240078bf7030e14ec3b2816f021604b47d98947047d061e084800f17ee172c088812d1ab20bcc32f411182de042c27f810915f209ec0c386eb0eca464c5d284d50221061e0b78af9021249a4494811082df042c2f08043025a04240078bf71502131c29d8187032a2ac42b4872f02de0ca4101818a832b04240078bf71ad22fea0c3c10b0ae22fea0b7ca690651042e0848111008e2a242e78c11025a35642b4865b0d220222021c16517ee010c4d8812d1ab2042a021c12d1ab205945fb81bd0a76010c4ff4165801e0422023c109001e011a096ca7f0c5a0424096800f17ee059404481bd0ec21ae458b829282cb04240078bf702c709f40a9c62d011206f444b412d825a052625081090ba2281c00482a482870524472412d94fe04240078bf710761d8435c81bb23ee0a4c58b8109001e2fdc41d87610d6e1b0c250810920b20b242528009174104460078bf6821304245fb8111013e04b4051c713014504b60848bf70222027c5fe812d00ce1e3c9348a7f028627fa096c10917ee04445fe819f15f2177c300878f24d2027c53f88e700a504465fe8111021217246ac812d00ce1e3c32f8bfb0ad627fa0a1c1b902a504b65fe8bf7033e356457c85df10f618043c79269025a15ac49e412d9362271c8148d31116a27e2088c10917ee0114088811788de1b62088c0d717f904265fe85c91ab2121403387911b1e32cc32c40fb894e068a07ac04901f603d4005853509b224d417b40fb81ea14d47fc819114761bc40738d07089a2ac40de846309ba329207acab10ce62ac426c809f008e0e141b5402980de17ec1008057005203ce5708fcc81af0584067ce8b009103262c18110812b248c2b589a2807b17d401e806f800e020a01ec161019200f42f685f318ee17d458581d90bae00b461a8a11009a132c59a85350dc62f84420403d819217b42f98c77012a101c2fa85d7019e00b40268535007a076406b8b7717ca287462981b90e56061c037807d013209a4137857300ee337a06bc27b189e0ffc06b89e5172e1d5459a40d787fe076406b8a05147e0e8426588750eca144a06bc27b1b3500f658a8add167200b426589d3007a1b748fb40cf8bea17b459385ed012a00240ff8c5e819317b463880c90bda17cc63b80cf0a76035c1ff909f1869035e2f685f318ee14ec84f8c52819f171c313838c819317b42fa8b26812b) (ReplayFast.packedGroup 6 0x31ea014c4090001001e06b80390052001c02981470085014e04680d7000e014c06c80688087023406b8029000e0a046468305109e0c8c271906b1a3a0b3c2d98097163d00a605a80070052010c2fd805d008a045c067405d8106019c01a805d00be1e3c93492b90091017e0cf80af13b615ac5b4405d8106019c3c7926900a6036414981b314d5010e021808300ce1e3c39b8009006a000422d87c301c202d2021c007017a0122014c0290106019c3c785c90086094432f80091731010e003808300ce1e3c934809f00a602f406c81928073001c20492e725b1001e02e80390052067c00380350182071c033878f24d2022c021800100be018451b809515790186033878f24d2067c0378061012b12b4204849d03720a4c170814b02820f8c7ba406f800e26ec03789228087019c3c8800705ce17242528043017e1962021cdc3033e001c11b8d790f1a47743c7874b0086056a02fc0c100ce1e3c93480390052067c003805f046e1b3404a80db0d4a0a4a045c0c100ce1e3c93480390052067c003811f01160004252805f046e1b3404a80db096a0a4c258840081170304033878f24d200d401c802900be022c0378060811700e4004826080df01dc2ec80670f2e19bc3ca86970f1e49a46e1819f000e036c95a8293023a06e420081831466278457989f1021628c202fc0c100ce1e3c9348007134a05ec5728abc80bb00e4014819f1b86017c02e841f03321b3202ec0670f1e370c00382e7033e0174037405f805200e40cf8dc3000e26b42ff878f24d20b9c02f808b00df3fec5484039807200a40038c72808712c42408555193900e6003806f0086067c1408307000e287c62080090002250401c406f800e067c50f878f24d205840c980db132d00a6014800700de17d463788eb1882032401a812118d906b65708173852202aa090c48d0ade0552062c84f095225340b5812080832db400040078bf61214033878f0e6e00d40628007001200043408040800f03147c48006818b1364160848500ce1e3c9348e3b01721212003c1c5000e05cc24280670f1e49a45588d510c7e3e4c4f18a55141d001e0b9848500ce1e3c3ac80c5000e13647e0817b038a06b40b98485018a019c3c787591f8215a43c691dd0ede06ec182828119260e944de41bb835a000424280c500ce1e3c3ac8fc10ad213642e48cc9135d06b624280670f1e49a426c80090109066e2dd819a830f125c00041818f3a00020b9c4d90456121403387990d861e5c337878f24d207144f78921069200d42308af500c1056e3c6874123ba1e3c3a58c9d0962056c132926c82b7100c223926303961202008c60d0bda42ec0088d211a6e0cb40f440118c1a42ec0f2800f067e37ac3df81c70fc2004425e41578bda18842a790e103f2185c2c182af02e6061c0c084e08237003c63640e38616046a050c44f006901d61938f0280e3002452a803d05f1016607180350a8e0e0c1b486bf034e06f40508059035a055a02cc1bd09b200d42a3838325023b7c92d912d077644c41f48f9b00ea01c44b380e3028a13b48038689085a01641f88371225d055e2c39136814305740ad8157226644a405090b4835b096413181fc81c700d42a3838306d21e3c0719281037a06ec0d68077089a3b140e08b4c8377496c01a854707060da43c780e3034e4a040de899d03763b1486990d70c1a0eec86c41bb834e06f4940829f037600d42a3838306d21e3c071899d038301cc0c841bba50211bc23484230363181c306858d21c206ae0548ddc834f06f4940829f006a151c89a8eeb00ee069c8a381ab21b611bc23483dd19361c841ab9149075603dc8ef41ab837a00d42a381a7228e13641f48f9f108e051480741a7a50200d42a381bd24b64c6a0d2d1a5234211f486141a3801e071a0d0c8091d11007e00f8c868077007c01d419d803e090a0cdc01f1681065600f8c948153007c054418b803e22120c3c01f1225060600f886882e7007c994416f803e4ba20b4c01f12d1059e00f8b2e82cb007c3a4415f803e1e4a0acc01f0355053e00f8d8a829b007c1bd4149803e0dd20a1c01f034904ce00f863a825b007c2e2411b803e4ada088c2ad059901a6034806682170a040b94109803e383a083c72901fe103421b40f1806a104411740e589560002046c0d70182039402880f10a963f6c29a80830722295402980d925a62f147ca844d011903c600f80c12532039451e8d2f132603c42df85b90b66057c02940f195f60302072c0c10bf600b2058c0b101c903062428042808f007c1df875a8087011c0218b20808f00d40b08047090a4d1400380c10f1e49a4045c97b25f6022a066c01f1ae1011e24281611efe011c4fb8485019a00047bf800701821e343a0899718e6195c620404799ba011a066c48502c2001c7bf80c10f1e49a4066935b19ba002456b40cd881212a406c92e708650306521872681172a446988b0680d702048f88a7a80c709ec18986e080ab088c263814280470e1401a401d803e281a000c1611322018c011800118c20154060808b001e036c00e8c5904ae0a040de82930dca49a43568709068e26a41868a211b5a01ac08f814e8003015400780008183015400780c10003000462c40c19632018c0118c6101162ae48ef834a8117018c5dd405580c62eec031816118be020c0cf806700aa)))) (q (q (ReplayFast.packedGroup 6 0x94002853500a20112032c025000a14d4033803d0bda014403240678076183a032c0390296011202dc053003e003c16a4053803e01c4008401f800a161c00f80251b32228419880e2808b01d4003401f8c7217d401d8d990b520cd400f84bc804b00942fa85ed03820042012c0250022019c01d82310c1d00ee2c38004804b00140228025004f021c2a9402587ea009c00280450a6a009412b893115b2265a012c087000a0ebc05d8035008a064429a816104ae09f401d8053004a2aac620405395562b6a01dcad90235009e1fa80bb000a021c01c8035075e064451d899b18ea3114012c45707420056879860d2205001600280110076003c70d8025002a03d46374015810e001400885f50076003c70d8025004e005402985770cba064451d83af006a093c1f48429084602cc12540279562009c63740578a7e27cc5e78b4b011234fc8fb4025800a004401d8e1b001e0054043802500ae33940c88adb04e1015e01d8015010e331c02b80250cba001400885f50076156c2bb8e1b001e0054043862115b607b405481e1035208640ce8ae912f6108c0304057923a02aa029c0050022024c68089fb043a02aa012c569000a0054029865d004a3404954849e804b058400280110076386c12b827d002a03dc32e802500021874043805700b6092c1f483af00c3093c01a405b99ca1f1a02bc9990a76054c43c40538ad2001400885f50076003c0128001010e014c02b8065025d015e30e805702c2058c51440578b9618bc35c808480a7001412b403b800a095c01c803b000e05842b48087156e074a01dc015004a000400280110402015c7e6830d00a600ec0a04053800a0044100805701e500ee3e2817900c100560128001000a00440438267002a003c100805704e6074c01c8fcd09960c3457080d700c2050408583450806179c44a8706804f095c63a8d81145500560128087004e37ac012803b000a00442fa8621010e062c68980148077001400885f502f9009e00081d3000e00e40a5853b0ad2187443c8160804b0014008802510aa06b2012c0050022009410080571f9a12ac6a78ae0804b021c01d80271a26078400ac9ed002a0094075800b114e083a026c08f0126344c125403b800a00440b9800515c20042002c0870c42013401d80530bea080419882811f9e0014275808d092202a2029c04d010e079201dc04d0c42014c2da85f50075014e0338307009a021c0aa83f50b160f6c2228248809b013418386211936014c199804d003a0f7c4018307014e021c310803d0c1e15ec2c5817119c649cc2e1828707d60f9c4548035075e0e040b48cbb17d901360268053014a0ccc03680910c7202bc0538ce3093e489c94e81c9042a37fc02d83ee815f15ec01e8051038e127a048c091244e127a052c0530666162c30880a702aa16dc67186ef04ed01b60298333260a01b469081750972128c8f692810c722b3a036c08703a600e4004803502960134003853902c201b404b40918666128c0bb8cc280a7014c055408d826213dc06980ae80eb049c7d9405380ce27b40294067814a0c1c6a540538126024403a819704ee0054013849f036607340078051007202340a08121013e186c2b5837e8023004402980670b0e1d9a008c0530bda00442ad40b38c4201f2008c2d300a617b40438073016602d4008855a816b014c2f68067016a0cb425e87fe816b01cc30685ed0d3e36440ed40b3844e014a057d2330259019e029800f095606d402980670bda0812033c0670616007a033c053095618847b780670b0e04f203ec14302d9019e25586211ede42ea032c1bf0c7e1b8c36e86a3264609f41744053810e0794029819f05aa021c02ec1d90035014e04381d30072070c265805d0282063405f80c100a6072c2f4827f0ad6006c16a8067007a101c05a80650ade158c3b886e707fe033a033c053010e074c0c680510b2206640e385530165017604381d30072132c02e80510b22001c08181bb1a86055a02ec03d012e021c0e984cb0ad6017409080671c4a01f4057856f00c9017604381d30bd22cd41c686e30dba001c34b86e9009a492429a830d1a9a1442016c02d010e074c16a801b031a06e409b805c82af427c31f8066822f05844118256810f045c0fa8bbf0c42055c0f4819f03de326c04341ef8c72090480880ab036a12f20f4c617096e09dc08bc5830b1e153c0fa8117015507760e38ddc83833e24043819f818a051e01a81d708e2115432e819f01ce01dc74640c58fc2051c06280bb097607041848c9b0cba0f520a3c27506121f845e98be7000249ec64d8d41255a0f849598702818b03340a3884f06464bcc062816b0421001e0038c7083b3001c106418d800e0632043c007010d075e003899c8207001c08141d3800e31da093c007024d072e0038ac4838b001c55941c3800e313a0e0c0070df906ee0038bb8833f001c49c4199800e29420bdc0071911056e0038aa08297001c54e4141800e210a090c00710c5045e00388f88217001c46840d7800e224a067c007154503260038a768183001c53240bf800e295a05ac007152d02be0038aee812f001c5164095800e27d2046c0071021022e0038bd48107001c5cd406f800e315a034c00718fd019e0038adc80c3001c441405f800e2b2202ec00713a5014e00389c0808714e401a4039800e) (q (ReplayFast.packedGroup 6 0x3142da810d114a10cc06c838301d600840488445038e007401b40878072021c09fc58d0205021e06280eb0cba48c42228d1680b7016c78f8077233d016e02d80871e3901a62e68048807f00840e38005012a00fc034413d8962003a051c03900d5000e00180a280af000c02b40078362001a09dc003133104de0e78006826b07cc003413180061eea097c88b000d04ae1628006824f000c4ad4125800628ea090c0031489046e0018ada8233000c45c400d80060032089c003158104368fc80068217000c4ac4109999a001a083c561000d040e30a800681ef000c18540f58aee001a079c609000d03ae2f8800681d317bc00340e380062f2a06bc0030671034e0018bc0819f000c0c440cd8006258a064c00312c1031e0018964818b142400340c3800627c2060c00313e5025e26f8096817b000c16940bb80062eca05ac003032100de00385ef000e000c19c85350c12006c01b87f70eea34940b04015800e113403085350c1a0054530808921e1003e003800f18e601b40038003133e003c63980b5095a05845e48075058628bc00e825715b231f205ac00702c2003c639809f0092008c1bc406b895a01aa058d2812622010202ac53b0c320152055c1d5000d00661d7801880e7008c1b5402595763f9a00cd12d2256022476f4003800e089c00c802500050066003801900e6000c168860d016a496c30180b12502002c0db860b0846053c05d80aa816b000c05a802587d2009205dc0070006029c03980192502183430584290846002c0db877301760d5424f40bb9326050c6ec40b5800e0064168807300064a04306860b0852108c1c881c7001606dc0af816f093d006600183e9003200960038073000610a4184800f04ea2414066802480330064033d0e1000d0066003800300e64a0407e800b001e071c00c86070b1a001c03980032502108c0d54019838e1a9489a40038cba001c03380730006183407e854f0032003c2c684ad1ede026c0e392a1018602460f28ddc8033001c03980030c1a0d940488007003201cc001860d06ca019c02080050416003c2c687b519ea041c6ed803f012a44ca00cc0070006153c0f280188123068c0034067800e01cc001842b084a086430680fd1ede1c040d84019800e01cc306800f0b1a0d940ee40038cba001c0398e1b000616cc2f7860b129e48bc0f281c70fa9000e00380730ab602441ab86391c36019c208806106aa0c240018005001e071c35280650f7e053c0ef8029084a00641058095253640340a28f9c80cb01946184091800e386c0018c9a80cf21f4844843680cb024403280671dc9000e31080271a82000c10581e70e0502ce03383b080df01bc0d240a3860e07da04ec0df0232044a04bc4dd1be10256786899e8117153c003408380ea3c7a037c25d011202ca034d141228a021c32e8ee880bf1a946fc40398966001a010c00f000d007e00384b3003e001c00c85bf0b7616d40398191000a14240a881d50e2e0ac46b084e7095a10e41f4802100a603a2010c00700e62ecc12b81611526312200fcd9f095a08a404e8f9507dd00260928ec10ec5001e00480070146051a004c007016a007c0a380c90b9e02545d9800524fa017c04581d3001212c40108038803f007c02fc007028e00b401380b5017a042200fc01f012e15ac01c401f803e001c05e8146803f007c041800500de017c03484030b9e233a041c0050105007e004829d0c3a0c4404780cf0b9e007a047c3110905007e31786bb0cb248d41d48732800f00140bd808f003e002400381610446025a00fc00700da02ec0b0801f000d02ee0e08256816b00e40a380c5016a49f40938007001201b47d940b5833e02d419580ba816b02d450681468177051c05a80bb118102fe028871c8177051c05a80bb09ea20fa05dc0b50b3a051a049c029012502d60a380c5038e049c0eb85530b2201d40d740b3a35e431423e91aa815f310c2588c78814b05246e24091a1aa3b8c0869074810b031c82e400b8122003c0058085084610a400280d4810b024425980108017496c29a809100224a040058181014a02142568191027e1f62052c3dd0e050216256800b07d2024400885ef010a01cc7b78423085a011c3528580801702441c98535002217bc0058d41010a01cc3ec8e1b084610a430181650fd6057c0a787be810b14d404880110bde00142bb8ccd08520f7404280010f02024a042c0910a6a00442f78577032210b4002806d04162b6c3e7816105e2265a03fce37010a01fa049c02d030d02461c8808f80da001a008c07100da0042046c029005a10ca034c15b00d100d61e3803481130edc01a4087877600d2042c3bd006901de1e0803480eb01dc01a40718a8200d2036c5470069019e1da803480cb0f0c01a405d88ba00d202dc3b30069014e22b803480a30e8401a404588e604d2000c49d000100f6095800080770f64000402d89520002013c6230001009600c8c828023046c0e94009804a052c04f803908122d0c06c80110c5a002493e829d10c2074c1e588b30ee248d49ad81c4804b052c0048007053a071401a8547003f2b6401c401180d2001600f8011001200ec3b3801f010e0094002805b02760172002c027000900960328025000a021c3268553010e074c029801f000a016c27a81e523e200b46874025807616a401e80390296) (ReplayFast.packedGroup 6 0xc400382810c4a00bc05284ad020e10c4277803909ad01160208219000e00641408031005e0cbc167803903c10106013802f095a001c0468045009605ac6b080cb0e2e0102025c0b5005e12b421c800700320a04022832f1b5a1d1c1cf802700960164104404b800e0064197803109d605fa022c02f095a10cc206808d000a009c00380ff019e1c5c1058041803a00fa01bd13d1dd202248a04027805e041200fc0070026024a003c005000d003e017842d0013002c5684007800e006407580090416058432e800f016a12b42ce8411002206dc00d810900fa007c86d910d027a4aea00fc1a70235006e1058061001a04f48e691c701123d2a008c65d00160184036811a801f0064075800904ae058413e800f01ea001c06c842d084a064c36e8741003602d4008401b803203ac00480f508561042008c65d00c2006c07580f5089a0034025813d0bc602fc09d4009800e197401784ad0022007c219866101b2487c12b800f03261b943568009004d007e2dd802f095a001c32e80210b1a04cc07b8257001e009c026801e804f261c04780c88023001c008840d0089004601784ad0159001e0168029000e00bc01a801101da0002008c02d005200bc79c40078052009c00c865d001e010402781811ac200dc05d8007019201d4654400780da00440698007194100de0c0811f04ae0c4408b80d9006d013e00c80eb0082003c0b08257016a00a401680270cba12bc06a80d124ba0184010807d009e01940de811a809f058413e89870192265c4cd83111042380c5554041805200b423b8041012500d60168029005e198401a808c8097001c650811b024a01b4555404188ee063a01bc09307ba010201acf3f030100ce0de90af0626009413d8929037a0a8c36e80630fe20fec374815d04b202dc916803303e22aac2be4025804a00dc018802f015500960128571006e00d4025804f0cba00840e38ab100ea4dfc029404f8042190c0258571156200d40128037006214d42f084ff0c3201d402981bd009e046402b80c1022a21e4140886f03a214340a98743059e168c077806880a701d40e38ab1005e28cc03781b9095a10d462680531dcd013e03a8ab1037a0b0c0c180db1f261a7408e80531435012e2b88ab1006a031c493802100aa268a01ac0250ae22ac401b8031005e14d427f865d006a031c01089a30096190c1888257024a0a0400e8dad09ce039408f86730d4d012e05a812521fa3b341a3807706d21c2201ac65d00ea15c401a8051188900d601b802f09fe048c2b880531889009601b85710ade012c012803500ce12b4027801d04ad013e01b802f0ade15c4186804b004a00d403384ad086a13fc03580211562071c027807500e235440dc8a3280e33b642868ee480cf00c429a806680df01d40178c2d1466017406f81b920164c44773404f818e013c4d1406780422ac403389a312fe008c3788d2480cf00845588067171a2da4263802301be0e9a033c0750c4a197455884ff01ce19cc0d0814d0101013e07c8926806b00dc0108571156200bc29a85e1009e031c0718075098e06f404c863f0a1a1b8c36e86910d2a225427483fd0706228c0858034809f2ac41868d93133500de00c80eb01ea00842b884ff0ade2ac4038865d036e00dc03a89a3037a0ebc4c68051228601bc31c8c9b08d100de2b7857100ce006427f865d00e22ac401083af1e82013c0288037009633b46268f3105860c4450d8cb716e901be01081c703f604ca033c0c90176014403884ff00ea014c1d7865d00cd01a622580ba800f04440034067826e001a02dc135000d016615a800680970abc0034037855a001a018c0f3000d00be589800680570ac400340258556001a00dc1b701660c7a00cc0bd000d005e00b80e7013e0084003821f017a02e435280b5043e071c6868feb023615b4439401780f201a413686f10c3615ac10389310372027c32d865f030a1c246708232800f00140338006801b02ec0c18986800f0034075803708d2197407e8019000e108c00b80a701520e2c1c980311b6e0b2a00bc017001a001c01b8469084603ac32e80fd09b210a403e8025108e033c00d8dda804b0164498401b801a03ac0ca4007801a197401b83af004a03446b08469030201bc00d80fd025e005c26c80eb07be001a012c00d0cba03f4012925d02550096006865d01fa03ac00d8037025e11a400b84d9004a00b4003c07d000d009600d800d025e16342c383af0cba03f407580a9230e016c057401b803200340f0819a8033003401b83af0cba03f423480eb005600bc14187ab02b2108421180290266082c00d812b003200341778d2a8037358400cc1e700dd005e0108997006e11a400680eb002e082c0138029015249746914017806e11a463680171882014409e809301620ddc04140178cba01d4792401580fe0092006c00d2606019c010810103ca1fac17a8021001a04043f5801700ce079466b400d8cba019c01b807b016a0084006821906ba10b4215870f03c6020400a80190036004409d81eb009603c2006c021000a019c03d8131016a376c04881b3038e3c444988257001a035c1d69037027243ba048c0911bba16343ea409180ce0792043c0e114a501ee234803680f3049c06e8048806f04fc01b405b803601ec03c850d1b9100de32e80390206021c1d7805b07ce))) (q (ReplayFast.packedGroup 4 0x400381610042012400680c31246003e02e800980ea0022006c001002d001e003816101c2058429d84c700460e9a005c30700b5002625381830139001e0008048800701b403940018012029c001800101d20044003862518d2146c04d8167051204a409683190fd100262568011000610dc1f4801d2502104400380050982004c04980b500120052001d311003a000407480f5085a002c41780b508561044030811b000e000c0b081bf001a18940088307008e0d7400282150226063c04984b1006d002e00e800101d203d421580268003000400893112502026a004c7a7016a004400e8d61010a10dc004800b07d202547df910d028a413a000c3af00520004002820b016a00746b0801b003e002c8868095001e043a014c3af0002001410580b5003a006c00f83dd00164434883847d2161007e00080050416008400e800d0276046c09e80510086473200dc0050042000405a801d0036018409d80430235000600f8011005a00a4000800700760852014c007007a00142604027800e18940994011816a00742da80f5084200a408480050cba104401080110035007600e802f0145007605a80410432001c00c8281003a00ac6b08db1060500760228041000a1304018840d167600d40038027005e12b4010801d00be00fa018c0190432) (q (ReplayFast.packedGroup 3 0x404f8007009205843a280e7027614cc04b8ffe80070004002809f001e000407580070092000c0b0400f81ea14d40074003800610740198086801f000404f80070092008c0b0874506d5003600080490002027c01c844d011602d40b08023001a038404b80fa801b058407080fb0002039c0908ffe801700040b0804901a6008c036837c800f00040058049000e058401084a7019a017403a811b0139002e000800b000a0084024800702c2003c4d2400b80020084024816101c2129c003800b24d21cdc14785a300221062005c0250bc21ec43238311001a13fc005801880230174050898880170c340058256801b) (ReplayFast.packedGroup 1 0x420004001804902c2001c00580050012265a002c44d00ba00e44d040038002002c00680490046000c226802f016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h48 h64 h76 h78 h84 h87 h90 h102 h104 h107 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4227 u48 48) u112 112),Z7081,(R u1 Z4 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5253 u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2089 57),(R Z5693 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6526,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4408 u117 117),Z7220,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u121 Z1274 121),(R (R Z5357 u90 90) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2316,Z5855,Z2316,Z2316⟩,⟨Z3373,Z6735,Z3373,Z3373⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4688,Z7466,(R (R Z543 u76 76) u107 107)⟩,⟨Z1498,(R Z5452 u100 100),Z1498,Z1498⟩,⟨Z2616,Z6102,Z2616,Z2616⟩,⟨Z3610,Z6817,Z3610,Z3610⟩⟩,⟨⟨Z758,(R Z4866 u76 76),(R Z7689 u28 28),Z758⟩,⟨Z1706,Z5565,Z1706,Z1706⟩,⟨Z2851,Z6322,Z2851,Z2851⟩,⟨Z3833,Z6928,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4266 u90 90) u100 100),Z7105,(R u65 Z26 65)⟩,⟨Z1077,(R (R Z5285 u48 48) u112 112),Z1077,Z1077⟩,⟨Z2163,(R Z5764 u117 117),Z2163,Z2163⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6592,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4494 u100 100),Z7293,(R u7 Z304 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2348,Z5964,Z2348,Z2348⟩,⟨Z3443,(R Z6754 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z4777 u48 48) u76 76) u112 112),Z7515,(R u14 Z605 14)⟩,⟨Z1579,(R (R Z5488 u48 48) u112 112),Z1579,Z1579⟩,⟨Z2647,Z6142,Z2647,Z2647⟩,⟨Z3649,(R Z6842 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),(R Z4889 u76 76),(R Z7742 u28 28),(R u65 Z843 65)⟩,⟨Z1773,(R Z5590 u100 100),Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z6370,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3874,Z6960,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4306 u90 90),Z7148,(R u1 Z42 1)⟩,⟨Z1113,(R Z5309 u117 117),Z1113,Z1113⟩,⟨Z2204,(R (R (R Z5796 u48 48) u107 107) u112 112),Z2204,Z2204⟩,⟨Z3230,Z6650,Z3230,Z3230⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4594 u48 48) u107 107) u112 112),Z7337,(R u1 Z404 1)⟩,⟨Z1385,(R Z5410 u90 90),Z1385,Z1385⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z5998,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3512,Z6775,Z3512,Z3512⟩⟩,⟨⟨(R u14 Z659 14),(R Z4803 u76 76),Z7549,(R u14 Z659 14)⟩,⟨Z1606,(R Z5512 u107 107),Z1606,Z1606⟩,⟨(R u20 Z2676 20),Z6202,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3716,Z6867,Z3716,Z3716⟩⟩,⟨⟨Z897,(R Z5206 u90 90),Z7799,Z897⟩,⟨Z1833,(R (R Z5632 u48 48) u112 112),Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z6412 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3990 u76 76),Z7037,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4356 u117 117),Z7186,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5335 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,(R (R Z5822 u48 48) u112 112),Z2262,Z2262⟩,⟨Z3322,Z6715,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z459 14),Z4644,Z7416,(R u14 Z459 14)⟩,⟨Z1459,(R Z5431 u100 100),Z1459,Z1459⟩,⟨Z2576,Z6048,Z2576,Z2576⟩,⟨Z3566,Z6797,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4831 u48 48) u76 76) u112 112),(R Z7594 u28 28),(R u7 Z719 7)⟩,⟨(R Z1656 u128 128),(R Z5531 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2740,Z6260,Z2740,Z2740⟩,⟨Z3783,Z6893,Z3783,Z3783⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5229,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5670 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z3029 57),Z6464,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4030 u76 76),Z7061,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4238 u117 117),Z7087,(R u1 Z14 1)⟩,⟨Z1038,Z5269,Z1038,Z1038⟩,⟨(R u121 Z2115 121),(R (R Z5698 u100 100) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3106,(R Z6536 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4436 u107 107),Z7240,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R (R Z5362 u90 90) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2321,(R Z5871 u117 117),Z2321,Z2321⟩,⟨Z3385,Z6741,Z3385,Z3385⟩⟩,⟨⟨Z548,Z4706,Z7483,Z548⟩,⟨(R u126 Z1541 126),(R Z5469 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2629,Z6112,Z2629,Z2629⟩,⟨Z3615,Z6822,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R (R Z4870 u76 76) u107 107),(R Z7695 u28 28),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R Z1735 u38 38),(R (R Z5570 u48 48) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2911 120),Z6340,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3841,Z6934,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4280 u90 90) u107 107),Z7116,(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5293 u48 48) u112 112),Z1088,Z1088⟩,⟨Z2173,(R (R Z5772 u48 48) u112 112),Z2173,Z2173⟩,⟨(R u62 Z3182 62),Z6602,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4562 u48 48) u112 112),(R Z7297 u28 28),(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),(R Z5392 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),Z5976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z6758,Z3452,Z3452⟩⟩,⟨⟨Z637,(R (R Z4784 u76 76) u90 90),(R Z7522 u28 28),Z637⟩,⟨Z1585,(R (R Z5493 u48 48) u112 112),Z1585,Z1585⟩,⟨Z2660,Z6160,Z2660,Z2660⟩,⟨Z3661,(R Z6847 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4899 u76 76) u117 117),(R Z7747 u28 28),(R u65 Z851 65)⟩,⟨Z1791,(R Z5596 u100 100),Z1791,Z1791⟩,⟨(R u121 Z2950 121),Z6378,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3878,Z6967,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4315,Z7161,(R u65 Z62 65)⟩,⟨(R Z1124 u118 118),(R Z5317 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2212,(R (R (R Z5801 u48 48) u107 107) u112 112),Z2212,Z2212⟩,⟨(R Z3234 u64 64),Z6666,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4600 u107 107),Z7375,(R u65 Z421 65)⟩,⟨Z1390,(R Z5417 u90 90),Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z6008,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z6782,Z3522,Z3522⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4809 u76 76) u117 117),Z7564,(R u14 Z667 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5516,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2686 20),Z6220,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3733,Z6880,Z3733,Z3733⟩⟩,⟨⟨(R Z913 u84 84),Z5214,Z7822,(R Z913 u84 84)⟩,⟨(R Z1844 u40 40),(R (R Z5637 u48 48) u112 112),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6424,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7042,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4376 u100 100),Z7194,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1183 20),(R (R Z5340 u90 90) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z5833 u117 117),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3331,Z6719,Z3331,Z3331⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4651 u48 48) u112 112),Z7427,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z5437,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2584,(R Z6062 u28 28),Z2584,Z2584⟩,⟨Z3572,Z6803,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R Z4837 u76 76),Z7608,(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z5547 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),Z6280,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,Z6898,Z3789,Z3789⟩⟩,⟨⟨(R u20 Z971 20),(R Z5235 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5679 u100 100) u107 107),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z3033 57),Z6484,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4042 u76 76),Z7067,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,Z7095,(R u1 Z18 1)⟩,⟨Z1047,Z5275,Z1047,Z1047⟩,⟨(R u121 Z2128 121),(R (R Z5704 u100 100) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u128 128),(R Z6560 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4452,(R Z7250 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),(R Z5376 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z5918,Z2334,Z2334⟩,⟨Z3422,Z6746,Z3422,Z3422⟩⟩,⟨⟨Z555,(R Z4718 u117 117),(R Z7491 u28 28),Z555⟩,⟨Z1557,(R Z5476 u107 107),Z1557,Z1557⟩,⟨Z2635,Z6118,Z2635,Z2635⟩,⟨Z3632,Z6831,Z3632,Z3632⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R Z4876 u48 48) u76 76) u112 112),Z7714,(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1755 102),(R Z5577 u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2938 57),Z6352,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3860,Z6939,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4287 u48 48) u90 90) u112 112),Z7124,(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),Z5298,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2183,Z5781,Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z6620,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4568,Z7305,(R u7 Z337 7)⟩,⟨Z1373,(R (R (R (R Z5399 u48 48) u90 90) u112 112) u117 117),Z1373,Z1373⟩,⟨Z2413,Z5982,Z2413,Z2413⟩,⟨Z3469,Z6763,Z3469,Z3469⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112),(R Z7527 u28 28),(R Z647 u78 78)⟩,⟨Z1592,Z5498,Z1592,Z1592⟩,⟨Z2664,Z6176,Z2664,Z2664⟩,⟨Z3668,Z6854,Z3668,Z3668⟩⟩,⟨⟨Z859,(R (R Z5196 u90 90) u100 100),(R Z7752 u28 28),Z859⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5617 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2954 121),Z6396,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3882,(R Z6982 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4331,Z7172,(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R Z5321 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2245,(R (R Z5807 u107 107) u117 117),Z2245,Z2245⟩,⟨(R Z3259 u128 128),Z6694,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4616 u107 107),Z7400,(R u65 Z428 65)⟩,⟨Z1427,(R Z5422 u107 107),Z1427,Z1427⟩,⟨(R u121 Z2542 121),Z6022,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z6786,Z3528,Z3528⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4818 u76 76),Z7581,(R (R u14 Z676 14) u30 30)⟩,⟨Z1638,(R Z5522 u100 100),Z1638,Z1638⟩,⟨(R u120 Z2703 120),Z6236,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3754,Z6885,Z3754,Z3754⟩⟩,⟨⟨Z917,(R Z5218 u117 117),Z7849,Z917⟩,⟨(R Z1893 u38 38),Z5646,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6442,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7049,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4390,Z7202,(R u20 Z157 20)⟩,⟨(R u20 Z1199 20),(R (R (R Z5345 u48 48) u90 90) u112 112),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z5841 u48 48) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3339,Z6724,Z3339,Z3339⟩⟩,⟨⟨Z503,(R (R (R Z4658 u48 48) u112 112) u117 117),(R Z7445 u28 28),Z503⟩,⟨Z1478,Z5442,Z1478,Z1478⟩,⟨Z2590,Z6074,Z2590,Z2590⟩,⟨Z3589,(R Z6808 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4844 u76 76) u100 100),Z7616,(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z5553 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,Z6296,Z2836,Z2836⟩,⟨Z3805,Z6909,Z3805,Z3805⟩⟩,⟨⟨(R u20 Z977 20),Z5241,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1990 7),(R (R Z5683 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z6496 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4196,Z7071,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4259 u90 90),Z7100,(R u65 Z22 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5280 u107 107),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2159,(R (R Z5757 u107 107) u117 117),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6572,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4480 u100 100) u107 107),Z7262,(R u14 Z261 14)⟩,⟨Z1353,(R Z5381 u90 90),Z1353,Z1353⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨Z3428,Z6750,Z3428,Z3428⟩⟩,⟨⟨Z564,(R Z4769 u76 76),Z7501,Z564⟩,⟨Z1569,(R (R Z5481 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2642,(R Z6132 u28 28),Z2642,Z2642⟩,⟨Z3642,Z6837,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4884 u48 48) u76 76) u112 112),(R Z7734 u28 28),(R u1 Z819 1)⟩,⟨(R Z1762 u100 100),(R Z5583 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2942 57),Z6360,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3864,Z6948,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4292 u90 90),(R Z7133 u28 28),(R u1 Z38 1)⟩,⟨Z1105,(R Z5303 u117 117),Z1105,Z1105⟩,⟨Z2188,Z5788,Z2188,Z2188⟩,⟨(R u126 Z3209 126),Z6638,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,(R Z4576 u117 117),(R Z7322 u28 28),Z387⟩,⟨Z1378,(R (R Z5404 u90 90) u117 117),Z1378,Z1378⟩,⟨Z2443,(R Z5990 u28 28),Z2443,Z2443⟩,⟨Z3503,Z6768,Z3503,Z3503⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4797 u76 76) u90 90),Z7537,(R u14 Z653 14)⟩,⟨(R Z1601 u87 87),(R Z5504 u117 117),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2669,Z6192,Z2669,Z2669⟩,⟨Z3710,Z6861,Z3710,Z3710⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z7764 u28 28),(R u20 Z875 20)⟩,⟨Z1826,(R Z5624 u107 107),Z1826,Z1826⟩,⟨(R u121 Z2958 121),Z6408,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3895 u76 76),Z7023,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4344 u48 48) u112 112),Z7179,(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,(R (R Z5817 u48 48) u112 112),Z2252,Z2252⟩,⟨Z3318,Z6710,Z3318,Z3318⟩⟩,⟨⟨Z440,Z4630,Z7407,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),Z5426,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2560,Z6032,Z2560,Z2560⟩,⟨Z3534,Z6793,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4826 u76 76) u100 100),(R Z7589 u28 28),(R u7 Z710 7)⟩,⟨Z1646,(R Z5526 u100 100),Z1646,Z1646⟩,⟨Z2729,Z6248,Z2729,Z2729⟩,⟨Z3776,Z6889,Z3776,Z3776⟩⟩,⟨⟨(R u20 Z926 20),(R Z5223 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1902 102),(R (R (R Z5665 u48 48) u100 100) u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3019 57),Z6452,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4024 u48 48) u76 76) u112 112),Z7056,(R (R (R Z4024 u48 48) u76 76) u112 112),(R (R (R Z4024 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨Z163,Z4400,Z7213,Z163⟩,⟨Z1235,(R (R Z5353 u90 90) u100 100),Z1235,Z1235⟩,⟨Z2306,(R (R Z5846 u48 48) u112 112),Z2306,Z2306⟩,⟨Z3353,Z6731,Z3353,Z3353⟩⟩,⟨⟨Z519,(R (R Z4668 u48 48) u112 112),(R Z7451 u28 28),Z519⟩,⟨Z1490,(R (R (R Z5447 u48 48) u100 100) u112 112),Z1490,Z1490⟩,⟨(R Z2608 u118 118),Z6092,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3595,Z6812,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z7650 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5558 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2840,(R Z6310 u28 28),Z2840,Z2840⟩,⟨Z3823,Z6920,Z3823,Z3823⟩⟩,⟨⟨(R u20 Z986 20),(R Z5248 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1996 7),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),Z6508,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R Z4205 u100 100),Z7076,(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4228 u48 48) u112 112),Z7082,(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5254 u100 100) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R (R Z5694 u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6528,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z4416,Z7223,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u121 Z1276 121),(R (R Z5358 u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2318,(R Z5858 u117 117),Z2318,Z2318⟩,⟨Z3378,Z6737,Z3378,Z3378⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4692,Z7470,(R (R Z544 u76 76) u107 107)⟩,⟨Z1499,(R Z5453 u100 100),Z1499,Z1499⟩,⟨Z2619,Z6104,Z2619,Z2619⟩,⟨Z3611,Z6818,Z3611,Z3611⟩⟩,⟨⟨(R u14 Z770 14),(R Z4867 u76 76),(R Z7690 u28 28),(R u14 Z770 14)⟩,⟨Z1712,(R (R Z5566 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u120 Z2856 120),Z6324,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3835,Z6930,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4268 u90 90) u100 100),Z7106,(R u65 Z27 65)⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨Z2164,(R (R Z5768 u48 48) u112 112),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6594,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4498 u100 100) u117 117),Z7294,(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z5968,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6755,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z606 14),(R Z4778 u76 76),Z7516,(R u14 Z606 14)⟩,⟨Z1580,(R (R Z5489 u48 48) u112 112),Z1580,Z1580⟩,⟨Z2649,Z6144,Z2649,Z2649⟩,⟨Z3651,(R Z6844 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4890 u76 76) u117 117),(R Z7744 u28 28),(R u65 Z845 65)⟩,⟨Z1787,(R (R (R Z5591 u48 48) u100 100) u112 112),Z1787,Z1787⟩,⟨(R u57 Z2947 57),Z6372,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3875,(R Z6961 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4308 u90 90),Z7150,(R u1 Z43 1)⟩,⟨Z1114,Z5312,Z1114,Z1114⟩,⟨Z2207,(R (R (R Z5797 u48 48) u107 107) u112 112),Z2207,Z2207⟩,⟨Z3231,Z6652,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z7354 u28 28),(R u1 Z405 1)⟩,⟨Z1386,(R Z5411 u90 90),Z1386,Z1386⟩,⟨(R (R Z2453 u103 103) u107 107),Z6000,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3515,Z6776,Z3515,Z3515⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4804 u76 76) u107 107),Z7550,(R u14 Z661 14)⟩,⟨Z1614,Z5513,Z1614,Z1614⟩,⟨Z2680,Z6204,Z2680,Z2680⟩,⟨Z3718,Z6868,Z3718,Z3718⟩⟩,⟨⟨Z909,(R Z5207 u90 90),Z7801,Z909⟩,⟨Z1834,(R (R Z5633 u48 48) u112 112),Z1834,Z1834⟩,⟨(R u121 Z2963 121),Z6416,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z3992 u76 76),Z7038,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4364,Z7188,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u48 48),(R Z5824 u117 117),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4646,Z7419,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1461,(R Z5434 u107 107),Z1461,Z1461⟩,⟨Z2579,Z6052,Z2579,Z2579⟩,⟨Z3568,Z6798,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R Z4832 u76 76),(R Z7595 u28 28),(R u7 Z720 7)⟩,⟨(R Z1657 u128 128),(R Z5542 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2741,Z6264,Z2741,Z2741⟩,⟨Z3784,Z6894,Z3784,Z3784⟩⟩,⟨⟨(R Z967 u84 84),(R Z5231 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),(R Z5671 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3030 57),Z6466,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4032 u76 76),Z7062,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4239 u117 117),Z7091,(R u1 Z15 1)⟩,⟨Z1041,(R (R Z5270 u48 48) u112 112),Z1041,Z1041⟩,⟨(R u121 Z2117 121),(R Z5700 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,(R Z6544 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4442 u48 48) u112 112),Z7244,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1282 u90 90),(R (R Z5373 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2325,Z5890,Z2325,Z2325⟩,⟨Z3386,Z6742,Z3386,Z3386⟩⟩,⟨⟨Z550,Z4707,Z7484,Z550⟩,⟨(R (R Z1547 u78 78) u90 90),Z5471,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2630,Z6114,Z2630,Z2630⟩,⟨Z3616,Z6827,Z3616,Z3616⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R Z4871 u76 76) u107 107),(R Z7696 u28 28),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1743 102),(R (R Z5571 u48 48) u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6344,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3854,Z6935,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4283 u90 90),Z7120,(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5294 u48 48) u112 112) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2175,(R (R Z5773 u48 48) u112 112),Z2175,Z2175⟩,⟨(R u62 Z3189 62),Z6604,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103),(R (R Z4564 u48 48) u112 112),Z7299,(R (R (R (R u71 Z333 71) u72 72) u87 87) u103 103)⟩,⟨Z1368,(R (R Z5393 u90 90) u117 117),Z1368,Z1368⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5977,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3454,Z6760,Z3454,Z3454⟩⟩,⟨⟨Z641,(R (R Z4786 u76 76) u90 90),(R Z7523 u28 28),Z641⟩,⟨Z1586,Z5494,Z1586,Z1586⟩,⟨Z2661,Z6162,Z2661,Z2661⟩,⟨Z3663,Z6849,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4900 u76 76) u117 117),(R Z7748 u28 28),(R u65 Z853 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5597 u100 100),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),Z6380,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3879,Z6969,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,Z7167,(R u65 Z63 65)⟩,⟨(R Z1125 u118 118),(R (R Z5318 u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2215,(R Z5802 u107 107),Z2215,Z2215⟩,⟨Z3254,Z6668,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z422 65),(R Z4602 u107 107),Z7392,(R u65 Z422 65)⟩,⟨Z1391,Z5418,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z6014,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z6783 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z670 14),(R Z4812 u76 76),(R Z7568 u28 28),(R u14 Z670 14)⟩,⟨Z1634,(R Z5517 u117 117),Z1634,Z1634⟩,⟨(R u120 Z2693 120),Z6224,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3735,Z6881,Z3735,Z3735⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5215 u48 48) u112 112),Z7828,(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5639 u117 117),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6428,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7043 u28 28),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4383,Z7195,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1187 20),(R Z5342 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5834 u117 117),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3333,Z6720,Z3333,Z3333⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4652 u48 48) u112 112),Z7437,(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),Z5438,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2585,(R Z6064 u28 28),Z2585,Z2585⟩,⟨Z3574,Z6804,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4839 u76 76) u100 100),Z7612,(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5550,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2781 62),Z6284,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3792,Z6899,Z3792,Z3792⟩⟩,⟨⟨(R u20 Z973 20),(R Z5238 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z3034 57),Z6486,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4046 u76 76),Z7068,(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4250,Z7096,(R u65 Z19 65)⟩,⟨Z1049,(R Z5277 u107 107),Z1049,Z1049⟩,⟨(R Z2131 u107 107),(R Z5707 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3120 u128 128),(R Z6562 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R Z7253 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z5930,Z2336,Z2336⟩,⟨Z3424,Z6747,Z3424,Z3424⟩⟩,⟨⟨Z557,(R Z4720 u117 117),Z7494,Z557⟩,⟨Z1560,(R (R Z5477 u107 107) u117 117),Z1560,Z1560⟩,⟨Z2637,Z6120,Z2637,Z2637⟩,⟨Z3633,Z6832,Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z4879 u76 76) u117 117),Z7715,Z811⟩,⟨(R u102 Z1756 102),Z5579,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2939 57),Z6354,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3861,Z6940,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4288 u48 48) u90 90) u112 112),Z7126,Z35⟩,⟨(R Z1102 u30 30),(R Z5299 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2185,Z5782,Z2185,Z2185⟩,⟨(R u126 Z3199 126),Z6622,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4570,Z7309,(R u7 Z339 7)⟩,⟨Z1374,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1374,Z1374⟩,⟨Z2415,Z5984,Z2415,Z2415⟩,⟨Z3471,Z6764,Z3471,Z3471⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4793 u76 76) u90 90),(R Z7528 u28 28),(R Z649 u78 78)⟩,⟨Z1595,(R Z5499 u117 117),Z1595,Z1595⟩,⟨Z2665,Z6180,Z2665,Z2665⟩,⟨Z3670,Z6855,Z3670,Z3670⟩⟩,⟨⟨Z864,(R Z5198 u90 90),(R Z7753 u28 28),Z864⟩,⟨Z1820,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1820,Z1820⟩,⟨(R u121 Z2955 121),Z6398,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3883,Z6985,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,Z7174,(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5322 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,(R (R Z5812 u107 107) u117 117),Z2246,Z2246⟩,⟨(R Z3260 u128 128),Z6700,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4623 u48 48) u112 112),(R Z7401 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5423,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z6024,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z6789,Z3530,Z3530⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z4819 u48 48) u76 76) u112 112),Z7584,(R (R u14 Z677 14) u30 30)⟩,⟨Z1640,(R (R Z5523 u100 100) u107 107),Z1640,Z1640⟩,⟨(R (R Z2716 u84 84) u100 100),Z6240,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3756,Z6886,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z918 20),Z5220,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R Z1894 u38 38),(R Z5649 u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6444,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4020 u76 76),Z7051,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4392,Z7204,(R u20 Z158 20)⟩,⟨(R Z1206 u56 56),(R Z5346 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2295,(R (R Z5842 u48 48) u112 112),Z2295,Z2295⟩,⟨Z3341,Z6727,Z3341,Z3341⟩⟩,⟨⟨Z514,(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z7446 u28 28),Z514⟩,⟨Z1479,(R Z5444 u100 100),Z1479,Z1479⟩,⟨Z2596,Z6076,Z2596,Z2596⟩,⟨Z3591,Z6809,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4847 u76 76) u100 100),Z7622,(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5554 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,Z6300,Z2837,Z2837⟩,⟨Z3806,Z6915,Z3806,Z3806⟩⟩,⟨⟨(R u20 Z980 20),(R Z5243 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1992 7),(R Z5685 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z6500,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4197,(R Z7072 u28 28),Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u90 90),Z7101,(R u65 Z23 65)⟩,⟨(R Z1074 u117 117),(R (R Z5281 u107 107) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2160,(R Z5759 u107 107),Z2160,Z2160⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6576,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4484 u100 100),Z7270,(R Z270 u38 38)⟩,⟨Z1358,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),Z1358,Z1358⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3430,Z6751,Z3430,Z3430⟩⟩,⟨⟨(R Z570 u28 28),(R Z4770 u76 76),(R Z7512 u28 28),(R Z570 u28 28)⟩,⟨Z1574,Z5483,Z1574,Z1574⟩,⟨Z2643,Z6134,Z2643,Z2643⟩,⟨Z3644,(R Z6839 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R Z7737 u28 28),(R u1 Z823 1)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u57 Z2943 57),(R Z6362 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3866,(R Z6949 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4294 u90 90),(R Z7134 u28 28),(R u1 Z39 1)⟩,⟨Z1107,Z5305,Z1107,Z1107⟩,⟨Z2194,(R (R (R Z5789 u48 48) u107 107) u112 112),Z2194,Z2194⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6644,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,Z7325,(R u1 Z389 1)⟩,⟨Z1379,(R Z5406 u90 90),Z1379,Z1379⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z5992 u28 28),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3505,(R Z6769 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4798 u76 76) u90 90),Z7542,(R u14 Z654 14)⟩,⟨(R Z1603 u87 87),(R Z5505 u117 117),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u20 Z2670 20),(R Z6194 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3712,Z6863,Z3712,Z3712⟩⟩,⟨⟨(R u20 Z877 20),(R Z5202 u90 90),(R Z7765 u28 28),(R u20 Z877 20)⟩,⟨Z1827,(R (R Z5625 u48 48) u112 112),Z1827,Z1827⟩,⟨(R u121 Z2959 121),(R Z6409 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3984 u76 76),Z7025,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,Z7180,(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z5330 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,(R (R Z5818 u48 48) u112 112),Z2256,Z2256⟩,⟨Z3319,Z6712,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z452 14),Z4632,Z7409,(R u14 Z452 14)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5427 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2570,Z6036,Z2570,Z2570⟩,⟨Z3550,Z6794,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z4828 u76 76),(R Z7590 u28 28),(R u7 Z713 7)⟩,⟨Z1649,(R Z5527 u100 100),Z1649,Z1649⟩,⟨Z2731,Z6252,Z2731,Z2731⟩,⟨Z3778,Z6890,Z3778,Z3778⟩⟩,⟨⟨Z943,Z5225,Z943,Z943⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5666 u100 100),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6456 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4026 u76 76),Z7057,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4404,Z7216,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,(R (R (R Z5848 u48 48) u112 112) u117 117),Z2308,Z2308⟩,⟨Z3355,Z6732,Z3355,Z3355⟩⟩,⟨⟨Z531,(R (R Z4671 u48 48) u112 112),Z7454,Z531⟩,⟨Z1495,(R Z5448 u100 100),Z1495,Z1495⟩,⟨(R Z2611 u118 118),Z6094,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3596,Z6814,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R Z4862 u76 76),Z7671,(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R (R Z5559 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2842,(R Z6312 u28 28),Z2842,Z2842⟩,⟨Z3824,(R Z6922 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5249 u100 100) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5689 u48 48) u100 100) u112 112) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6512,Z3071,Z3071⟩,⟨Z4216,Z7078,Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,Z7084,(R u1 Z7 1)⟩,⟨Z1030,(R Z5256 u100 100),Z1030,Z1030⟩,⟨(R u57 Z2100 57),(R Z5696 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6532,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z194,Z4418,Z7224,Z194⟩,⟨(R u121 Z1277 121),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2319,(R Z5859 u117 117),Z2319,Z2319⟩,⟨Z3382,(R Z6738 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),(R Z4696 u117 117),Z7472,(R Z545 u107 107)⟩,⟨(R u126 Z1530 126),(R (R Z5466 u48 48) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2620,Z6108,Z2620,Z2620⟩,⟨Z3613,(R Z6819 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z775,(R (R Z4868 u76 76) u107 107),(R Z7693 u28 28),Z775⟩,⟨Z1726,(R (R Z5567 u48 48) u112 112),Z1726,Z1726⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6328,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3837,Z6932,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4275 u90 90),Z7107,(R u65 Z28 65)⟩,⟨Z1082,(R Z5288 u117 117),Z1082,Z1082⟩,⟨Z2166,(R (R Z5769 u48 48) u112 112),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6596,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4508 u100 100),Z7295,(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5390 u48 48) u90 90) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5972,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3446,Z6756,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z609 14),(R Z4779 u76 76),Z7518,(R u14 Z609 14)⟩,⟨Z1582,(R (R (R Z5490 u48 48) u112 112) u117 117),Z1582,Z1582⟩,⟨Z2655,Z6148,Z2655,Z2655⟩,⟨Z3653,(R Z6845 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z847 65),(R Z4893 u76 76),(R Z7745 u28 28),(R u65 Z847 65)⟩,⟨Z1788,(R Z5593 u100 100),Z1788,Z1788⟩,⟨(R u57 Z2948 57),Z6374,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3876,Z6964,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4311 u90 90),Z7154,(R u1 Z44 1)⟩,⟨Z1116,(R Z5313 u90 90),Z1116,Z1116⟩,⟨Z2209,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z2209,Z2209⟩,⟨(R Z3232 u64 64),Z6658,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4596 u48 48) u107 107) u112 112),(R Z7355 u28 28),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5413 u90 90) u117 117),Z1388,Z1388⟩,⟨Z2507,Z6001,Z2507,Z2507⟩,⟨Z3519,Z6779,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z663 14),(R Z4807 u76 76),Z7561,(R u14 Z663 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5514 u48 48) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2681 20),Z6208,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3725,Z6878,Z3725,Z3725⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5208,Z7813,(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1838,Z1838⟩,⟨(R u121 Z2964 121),Z6420,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z3996 u76 76),Z7040,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4367,Z7191,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5338 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2265 u48 48),(R Z5828 u117 117),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3326,Z6717,Z3326,Z3326⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4648,Z7420,(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1469 u30 30),Z5435,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,Z6056,Z2581,Z2581⟩,⟨Z3569,Z6799,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4834 u76 76) u117 117),(R Z7596 u28 28),(R u7 Z722 7)⟩,⟨(R Z1658 u128 128),Z5543,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2744,Z6268,Z2744,Z2744⟩,⟨Z3786,Z6895,Z3786,Z3786⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5233,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u102 Z1959 102),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3031 57),Z6468,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4035 u76 76) u117 117),Z7064,(R (R Z4035 u76 76) u117 117),(R (R Z4035 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4240 u117 117),Z7092,(R u1 Z16 1)⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z5701 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3117,(R Z6548 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4443 u48 48) u112 112),Z7245,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5374 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,Z5902,Z2330,Z2330⟩,⟨Z3388,Z6744,Z3388,Z3388⟩⟩,⟨⟨Z551,Z4708,Z7486,Z551⟩,⟨Z1553,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1553,Z1553⟩,⟨Z2632,Z6115,Z2632,Z2632⟩,⟨Z3619,(R Z6829 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z4872 u76 76) u107 107) u117 117),Z7705,(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R u102 Z1744 102),(R Z5573 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6348,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3858,(R Z6936 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u90 90),Z7121,(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R (R Z5296 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2177,(R Z5775 u117 117),Z2177,Z2177⟩,⟨(R u62 Z3191 62),Z6608,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4566,Z7300,(R u7 Z335 7)⟩,⟨Z1369,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1369,Z1369⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5979,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3456,Z6761,Z3456,Z3456⟩⟩,⟨⟨Z644,(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z7524 u28 28),Z644⟩,⟨Z1589,(R Z5495 u117 117),Z1589,Z1589⟩,⟨Z2662,Z6168,Z2662,Z2662⟩,⟨Z3665,Z6850,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),(R Z5193 u90 90),(R Z7750 u28 28),(R u65 Z854 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5608 u107 107),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2952 121),Z6392,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3880,(R Z6972 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4322 u100 100),Z7168,(R u65 Z64 65)⟩,⟨(R Z1126 u118 118),(R Z5319 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2242,(R (R Z5803 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3257,Z6672,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z4604 u107 107),Z7393,(R u65 Z424 65)⟩,⟨Z1392,(R Z5419 u100 100),Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z6016,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z6784,Z3525,Z3525⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4813 u76 76),Z7576,(R (R u14 Z673 14) u30 30)⟩,⟨Z1635,Z5519,Z1635,Z1635⟩,⟨Z2694,Z6228,Z2694,Z2694⟩,⟨Z3739,Z6883,Z3739,Z3739⟩⟩,⟨⟨(R Z915 u90 90),Z5216,Z7830,(R Z915 u90 90)⟩,⟨Z1885,Z5642,Z1885,Z1885⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6434,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4012 u76 76),Z7044,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4384,Z7198,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5343 u90 90) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5838 u48 48) u112 112),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3335,(R Z6721 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4654 u48 48) u112 112),Z7442,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1475,(R Z5439 u117 117),Z1475,Z1475⟩,⟨Z2586,Z6068,Z2586,Z2586⟩,⟨Z3575,Z6806,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4842 u48 48) u76 76) u100 100) u112 112),Z7614,(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5551 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2790 62),Z6288,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z6900,Z3801,Z3801⟩⟩,⟨⟨(R u20 Z974 20),Z5239,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1968 102),(R Z5681 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z3045 121),Z6488,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4190 u90 90),Z7069,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4255 u90 90),(R Z7097 u28 28),(R u65 Z20 65)⟩,⟨Z1054,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1054,Z1054⟩,⟨Z2136,(R (R (R Z5754 u48 48) u107 107) u112 112),Z2136,Z2136⟩,⟨(R Z3123 u128 128),(R Z6564 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4474 u100 100),(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R (R Z5378 u90 90) u117 117),Z1341,Z1341⟩,⟨Z2339,Z5950,Z2339,Z2339⟩,⟨Z3425,Z6748,Z3425,Z3425⟩⟩,⟨⟨Z559,Z4732,Z7497,Z559⟩,⟨Z1566,(R Z5479 u107 107),Z1566,Z1566⟩,⟨Z2638,Z6128,Z2638,Z2638⟩,⟨Z3635,Z6835,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R Z4882 u76 76),Z7716,(R u1 Z814 1)⟩,⟨(R u102 Z1757 102),Z5580,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2940 57),Z6356,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3862,Z6942,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4290 u90 90),Z7127,(R u1 Z36 1)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨Z2186,(R Z5784 u117 117),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6628,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4574 u117 117),(R Z7310 u28 28),(R u7 Z340 7)⟩,⟨Z1375,(R (R (R Z5402 u48 48) u90 90) u112 112),Z1375,Z1375⟩,⟨(R Z2425 u48 48),Z5986,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3472,Z6765,Z3472,Z3472⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4794 u76 76) u90 90),(R Z7529 u28 28),(R Z650 u78 78)⟩,⟨Z1598,Z5501,Z1598,Z1598⟩,⟨Z2666,Z6184,Z2666,Z2666⟩,⟨Z3707,Z6856,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5199 u90 90) u107 107),(R Z7757 u28 28),(R u20 Z866 20)⟩,⟨Z1821,(R (R Z5621 u107 107) u117 117),Z1821,Z1821⟩,⟨(R u121 Z2956 121),Z6400,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3884,Z6990,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4336 u107 107),Z7175,(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,(R (R Z5813 u107 107) u117 117),Z2250,Z2250⟩,⟨(R Z3261 u128 128),Z6704,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4624 u48 48) u112 112),Z7403,(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5424 u48 48) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z6028,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z6790,Z3531,Z3531⟩⟩,⟨⟨Z705,(R (R Z4822 u76 76) u117 117),Z7586,Z705⟩,⟨Z1643,(R Z5524 u100 100),Z1643,Z1643⟩,⟨Z2722,Z6244,Z2722,Z2722⟩,⟨Z3763,Z6887,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z919 20),Z5221,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1895 u38 38),Z5652,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6446,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R (R Z4022 u48 48) u76 76) u112 112),Z7054,(R (R (R Z4022 u48 48) u76 76) u112 112),(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4396 u48 48) u112 112),Z7207,(R u20 Z160 20)⟩,⟨(R u120 Z1223 120),(R (R Z5348 u90 90) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2299,(R (R (R Z5843 u48 48) u112 112) u117 117),Z2299,Z2299⟩,⟨Z3351,Z6728,Z3351,Z3351⟩⟩,⟨⟨Z515,(R (R (R Z4660 u48 48) u112 112) u117 117),(R Z7449 u28 28),Z515⟩,⟨Z1481,(R (R Z5445 u100 100) u107 107),Z1481,Z1481⟩,⟨Z2602,Z6080,Z2602,Z2602⟩,⟨Z3593,Z6810,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4848 u76 76) u100 100),Z7627,(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2838,Z6304,Z2838,Z2838⟩,⟨Z3809,Z6918,Z3809,Z3809⟩⟩,⟨⟨(R u20 Z982 20),Z5245,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),(R Z5686 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z6502,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨Z4199,Z7074,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4263 u90 90),Z7103,(R u65 Z24 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5283 u107 107),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2161,(R (R Z5761 u48 48) u112 112),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6580,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4486 u48 48) u100 100) u112 112),Z7288,(R u102 Z292 102)⟩,⟨Z1359,(R (R Z5384 u90 90) u107 107),Z1359,Z1359⟩,⟨Z2346,Z5962,Z2346,Z2346⟩,⟨Z3433,Z6752,Z3433,Z3433⟩⟩,⟨⟨(R Z572 u28 28),(R Z4774 u76 76),Z7513,(R Z572 u28 28)⟩,⟨Z1577,(R Z5484 u117 117),Z1577,Z1577⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨Z3645,(R Z6840 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z7739 u28 28),(R u1 Z828 1)⟩,⟨Z1767,(R Z5588 u100 100),Z1767,Z1767⟩,⟨(R u57 Z2944 57),(R Z6364 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3868,Z6956,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4296 u90 90),Z7137,(R u1 Z40 1)⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z2196,(R (R Z5792 u107 107) u117 117),Z2196,Z2196⟩,⟨Z3211,Z6646,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u107 107),Z7328,(R u1 Z392 1)⟩,⟨Z1381,(R Z5407 u90 90),Z1381,Z1381⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z5995,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3508,Z6770,Z3508,Z3508⟩⟩,⟨⟨(R u14 Z656 14),(R Z4799 u76 76),Z7543,(R u14 Z656 14)⟩,⟨(R Z1604 u87 87),Z5508,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2674,(R Z6196 u28 28),Z2674,Z2674⟩,⟨Z3713,Z6865,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z879 20),(R Z5203 u90 90),(R Z7766 u28 28),(R u20 Z879 20)⟩,⟨Z1828,Z5627,Z1828,Z1828⟩,⟨(R u121 Z2960 121),(R Z6410 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7032,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4352,Z7184,Z88⟩,⟨(R u7 Z1143 7),(R Z5332 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2257,(R (R (R Z5819 u48 48) u112 112) u117 117),Z2257,Z2257⟩,⟨Z3320,Z6713,Z3320,Z3320⟩⟩,⟨⟨(R u14 Z453 14),(R Z4635 u117 117),Z7412,(R u14 Z453 14)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2572,Z6040,Z2572,Z2572⟩,⟨Z3563,Z6795,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4829 u76 76) u107 107),(R Z7591 u28 28),(R u7 Z714 7)⟩,⟨(R Z1654 u128 128),(R (R Z5528 u100 100) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2732,(R Z6254 u28 28),Z2732,Z2732⟩,⟨Z3780,(R Z6891 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z958,Z5227,Z958,Z958⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5667 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u57 Z3021 57),Z6460,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4027 u76 76),(R Z7058 u28 28),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4406 u117 117),(R Z7217 u28 28),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u57 Z1242 57),(R (R Z5355 u90 90) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R (R (R Z5849 u48 48) u112 112) u117 117),Z2310,Z2310⟩,⟨Z3359,Z6733,Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),Z4676,Z7457,(R Z540 u76 76)⟩,⟨Z1496,(R Z5449 u100 100),Z1496,Z1496⟩,⟨(R Z2612 u118 118),Z6096,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3608,Z6815,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z751 71),(R Z4863 u76 76),Z7683,(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5561,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2848 u56 56),Z6316,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3825,Z6924,Z3825,Z3825⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5250 u100 100),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2083,(R (R (R Z5691 u48 48) u100 100) u112 112),Z2083,Z2083⟩,⟨Z3079,Z6518,Z3079,Z3079⟩,⟨(R Z4220 u107 107),Z7079,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4236,(R Z7085 u28 28),(R u1 Z12 1)⟩,⟨Z1032,(R Z5257 u100 100),Z1032,Z1032⟩,⟨(R u57 Z2102 57),(R Z5697 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3105,(R Z6534 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4420,Z7225,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5361 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R Z5864 u117 117),Z2320,Z2320⟩,⟨Z3384,Z6739,Z3384,Z3384⟩⟩,⟨⟨Z547,Z4704,Z7477,Z547⟩,⟨(R u126 Z1535 126),Z5467,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2623,Z6111,Z2623,Z2623⟩,⟨Z3614,Z6820,Z3614,Z3614⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R Z7694 u28 28),(R Z783 u48 48)⟩,⟨(R Z1734 u38 38),(R (R (R Z5568 u48 48) u112 112) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6336,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3839,Z6933,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4276 u90 90),(R Z7108 u28 28),(R u65 Z29 65)⟩,⟨Z1086,(R (R Z5292 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2171,(R (R (R Z5770 u48 48) u112 112) u117 117),Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z6600,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4556 u107 107),Z7296,(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R Z5391 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5974,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3451,Z6757,Z3451,Z3451⟩⟩,⟨⟨Z625,(R (R Z4780 u76 76) u117 117),Z7520,Z625⟩,⟨Z1583,(R (R Z5492 u48 48) u112 112),Z1583,Z1583⟩,⟨Z2658,Z6158,Z2658,Z2658⟩,⟨Z3656,(R Z6846 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4894 u76 76) u117 117),(R Z7746 u28 28),(R u65 Z849 65)⟩,⟨Z1790,(R (R Z5594 u100 100) u117 117),Z1790,Z1790⟩,⟨(R u121 Z2949 121),Z6376,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3877,Z6965,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4312 u90 90),Z7156,(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5315 u90 90) u100 100),Z1119,Z1119⟩,⟨Z2210,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2210,Z2210⟩,⟨(R Z3233 u64 64),Z6664,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4598 u107 107),Z7367,(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5414 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z6004,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z6780,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z665 14),(R Z4808 u76 76),Z7562,(R u14 Z665 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2682 20),Z6212,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3732,Z6879,Z3732,Z3732⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5210 u100 100),Z7815,(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1843 u40 40),(R (R Z5636 u48 48) u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2965,Z6422,Z2965,Z2965⟩,⟨(R Z4000 u76 76),Z7041,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4372,(R Z7192 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z5339 u90 90),Z1182,Z1182⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z5831,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3328,Z6718,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4650 u48 48) u112 112),Z7421,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5436 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,Z6060,Z2582,Z2582⟩,⟨Z3570,Z6802,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R Z4836 u76 76),Z7605,(R u7 Z723 7)⟩,⟨Z1659,(R (R Z5544 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2745,Z6272,Z2745,Z2745⟩,⟨Z3787,Z6897,Z3787,Z3787⟩⟩,⟨⟨(R Z969 u87 87),Z5234,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5674 u100 100) u107 107),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u57 Z3032 57),Z6472,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7066,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,Z7093,(R u1 Z17 1)⟩,⟨Z1046,(R Z5273 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R (R Z5703 u100 100) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u128 128),(R Z6554 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4448,(R Z7249 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5375 u48 48) u90 90) u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z5906,Z2332,Z2332⟩,⟨Z3390,Z6745,Z3390,Z3390⟩⟩,⟨⟨Z553,(R Z4716 u117 117),Z7490,Z553⟩,⟨Z1554,(R Z5475 u107 107),Z1554,Z1554⟩,⟨Z2634,Z6116,Z2634,Z2634⟩,⟨Z3620,Z6830,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R (R Z4874 u76 76) u107 107),Z7708,(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1746,Z5576,Z1746,Z1746⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6350,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3859,Z6938,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4286 u48 48) u90 90) u112 112),Z7122,(R u65 Z33 65)⟩,⟨Z1099,(R (R Z5297 u48 48) u112 112),Z1099,Z1099⟩,⟨Z2180,Z5777,Z2180,Z2180⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6614,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4567,Z7303,(R u7 Z336 7)⟩,⟨Z1372,(R (R (R Z5398 u48 48) u90 90) u112 112),Z1372,Z1372⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨Z3458,Z6762,Z3458,Z3458⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7525 u28 28),(R Z646 u78 78)⟩,⟨Z1591,Z5497,Z1591,Z1591⟩,⟨Z2663,Z6172,Z2663,Z2663⟩,⟨Z3666,Z6853,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z856 65),(R Z5194 u90 90),(R Z7751 u28 28),(R u65 Z856 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5610 u48 48) u112 112),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2953 121),Z6394,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3881,Z6976,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4330,Z7170,(R u65 Z65 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5320 u48 48) u90 90) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2244,(R Z5806 u107 107),Z2244,Z2244⟩,⟨(R Z3258 u128 128),Z6690,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4608 u107 107) u117 117),Z7398,(R u65 Z427 65)⟩,⟨Z1393,Z5421,Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z6785,Z3527,Z3527⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z4814 u76 76) u100 100),(R Z7578 u28 28),(R (R u14 Z675 14) u30 30)⟩,⟨Z1637,Z5520,Z1637,Z1637⟩,⟨(R u120 Z2697 120),Z6232,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3752,Z6884,Z3752,Z3752⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5217,Z7838,(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,(R Z5643 u117 117),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6440,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7045,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4388 u107 107),Z7200,Z141⟩,⟨(R u20 Z1194 20),(R Z5344 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R Z5839 u48 48) u112 112) u117 117),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3337,Z6722,Z3337,Z3337⟩⟩,⟨⟨Z493,(R (R Z4655 u48 48) u112 112),(R Z7444 u28 28),Z493⟩,⟨Z1476,Z5441,Z1476,Z1476⟩,⟨Z2589,Z6072,Z2589,Z2589⟩,⟨Z3579,Z6807,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4843 u76 76) u100 100),Z7615,(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,Z6292,Z2825,Z2825⟩,⟨Z3803,Z6903,Z3803,Z3803⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5240 u48 48) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5682 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3046 121),Z6492,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4192 u90 90),Z7070,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4256 u90 90),Z7099,(R u65 Z21 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5279 u107 107),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2157,(R Z5756 u107 107),Z2157,Z2157⟩,⟨Z3124,(R Z6568 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z247,(R (R Z4478 u100 100) u107 107),(R Z7255 u28 28),Z247⟩,⟨Z1352,(R Z5380 u90 90),Z1352,Z1352⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3427,Z6749,Z3427,Z3427⟩⟩,⟨⟨Z561,(R (R Z4768 u76 76) u90 90),Z7499,Z561⟩,⟨Z1568,(R Z5480 u107 107),Z1568,Z1568⟩,⟨Z2639,(R Z6130 u28 28),Z2639,Z2639⟩,⟨Z3641,Z6836,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4883 u48 48) u76 76) u112 112),Z7727,(R u1 Z817 1)⟩,⟨Z1758,(R Z5582 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2941 57),Z6358,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3863,Z6944,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4291 u90 90),(R Z7128 u28 28),(R u1 Z37 1)⟩,⟨Z1104,Z5302,Z1104,Z1104⟩,⟨Z2187,(R Z5785 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z6632,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4575 u117 117),Z7313,(R u7 Z342 7)⟩,⟨Z1376,(R Z5403 u90 90),Z1376,Z1376⟩,⟨Z2427,Z5988,Z2427,Z2427⟩,⟨Z3501,Z6766,Z3501,Z3501⟩⟩,⟨⟨Z651,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7530 u28 28),Z651⟩,⟨(R Z1600 u87 87),Z5502,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2668,Z6188,Z2668,Z2668⟩,⟨Z3708,Z6859,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z868 20),(R Z5200 u90 90),(R Z7763 u28 28),(R u20 Z868 20)⟩,⟨Z1822,(R Z5623 u107 107),Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z6404,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3886,(R Z6999 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4343 u48 48) u112 112),(R Z7178 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5325 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2251,(R Z5816 u107 107),Z2251,Z2251⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩,⟨⟨Z436,Z4627,Z7404,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5425,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z6030,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3533,Z6791,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z707 7),(R Z4825 u76 76),(R Z7588 u28 28),(R u7 Z707 7)⟩,⟨Z1644,(R (R (R Z5525 u48 48) u100 100) u112 112),Z1644,Z1644⟩,⟨Z2723,Z6245,Z2723,Z2723⟩,⟨Z3775,Z6888,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z922 20),Z5222,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1897,(R Z5664 u100 100),Z1897,Z1897⟩,⟨Z3018,Z6448,Z3018,Z3018⟩,⟨(R (R (R Z4023 u48 48) u76 76) u112 112),Z7055,(R (R (R Z4023 u48 48) u76 76) u112 112),(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4399,Z7211,(R u20 Z161 20)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5350 u90 90),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2304,(R (R Z5845 u48 48) u112 112),Z2304,Z2304⟩,⟨Z3352,Z6729,Z3352,Z3352⟩⟩,⟨⟨Z518,(R (R Z4667 u48 48) u112 112),(R Z7450 u28 28),Z518⟩,⟨Z1487,(R Z5446 u100 100),Z1487,Z1487⟩,⟨(R Z2607 u118 118),Z6086,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3594,Z6811,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4859 u76 76) u107 107),Z7628,(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5557 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2839,Z6308,Z2839,Z2839⟩,⟨Z3820,Z6919,Z3820,Z3820⟩⟩,⟨⟨(R u20 Z983 20),Z5246,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5687 u48 48) u100 100) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6506,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4200,Z7075,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4264 u90 90),Z7104,(R u65 Z25 65)⟩,⟨Z1076,(R Z5284 u107 107),Z1076,Z1076⟩,⟨Z2162,Z5763,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6588,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4488 u48 48) u100 100) u112 112),Z7290,(R (R Z294 u72 72) u78 78)⟩,⟨Z1360,(R (R Z5385 u90 90) u107 107),Z1360,Z1360⟩,⟨Z2347,Z5963,Z2347,Z2347⟩,⟨Z3437,Z6753,Z3437,Z3437⟩⟩,⟨⟨Z599,(R Z4776 u76 76),Z7514,Z599⟩,⟨Z1578,Z5487,Z1578,Z1578⟩,⟨Z2646,Z6138,Z2646,Z2646⟩,⟨Z3647,(R Z6841 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4888 u48 48) u76 76) u112 112),(R Z7741 u28 28),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5589 u100 100) u107 107),Z1770,Z1770⟩,⟨(R u57 Z2945 57),Z6368,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3873,Z6957,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4298 u90 90) u117 117),Z7145,(R u1 Z41 1)⟩,⟨Z1110,(R Z5308 u117 117),Z1110,Z1110⟩,⟨Z2198,(R Z5795 u107 107),Z2198,Z2198⟩,⟨Z3229,Z6648,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z398 1),(R Z4592 u107 107),(R Z7333 u28 28),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5408 u90 90) u117 117),Z1384,Z1384⟩,⟨(R (R Z2451 u103 103) u112 112),Z5996,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3509,Z6772,Z3509,Z3509⟩⟩,⟨⟨(R u14 Z657 14),(R Z4800 u76 76),Z7548,(R u14 Z657 14)⟩,⟨(R Z1605 u87 87),(R Z5509 u100 100),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u20 Z2675 20),Z6200,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3715,Z6866,Z3715,Z3715⟩⟩,⟨⟨Z882,(R (R Z5204 u90 90) u117 117),(R Z7768 u28 28),Z882⟩,⟨Z1832,Z5631,Z1832,Z1832⟩,⟨(R u121 Z2961 121),(R Z6411 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7034,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4354 u117 117),Z7185,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,(R (R Z5821 u48 48) u112 112),Z2258,Z2258⟩,⟨Z3321,Z6714,Z3321,Z3321⟩⟩,⟨⟨Z456,(R Z4636 u117 117),(R Z7413 u28 28),Z456⟩,⟨Z1458,Z5430,Z1458,Z1458⟩,⟨Z2573,Z6044,Z2573,Z2573⟩,⟨Z3564,(R Z6796 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4830 u76 76),(R Z7593 u28 28),(R u7 Z716 7)⟩,⟨(R Z1655 u128 128),(R Z5530 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2735,(R Z6256 u28 28),Z2735,Z2735⟩,⟨Z3782,Z6892,Z3782,Z3782⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5228 u48 48) u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5668 u100 100) u117 117),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u57 Z3022 57),Z6462,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4028 u76 76),Z7060,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4407 u117 117),Z7219,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R (R Z5852 u48 48) u112 112),Z2313,Z2313⟩,⟨Z3372,Z6734,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4678 u117 117),Z7461,(R (R Z541 u76 76) u107 107)⟩,⟨Z1497,(R (R Z5450 u100 100) u117 117),Z1497,Z1497⟩,⟨Z2613,Z6100,Z2613,Z2613⟩,⟨Z3609,Z6816,Z3609,Z3609⟩⟩,⟨⟨Z754,(R (R Z4864 u76 76) u117 117),(R Z7688 u28 28),Z754⟩,⟨(R u65 Z1704 65),(R Z5562 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2850 u56 56),Z6320,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,Z6925,Z3830,Z3830⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5251 u48 48) u100 100) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u57 Z2086 57),(R (R (R Z5692 u48 48) u100 100) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3092 u64 64),Z6524,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨Z4224,Z7080,Z4224,Z4224⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
