import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s38842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 8560145015501272629268) (lf 57349)) (node (lf 11476967587) (lf 119852807929867) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 123151745466422) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777095) (lf 972881981371777086) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 3482023) (lf 7674584209669826576410) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 837755296490618908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 128655746220096) (lf 7449731147) (lf 7449731147)) (node (lf 1941739) (lf 909811792090447880) (lf 1941739) (lf 1941739))) (node (node (lf 46732801122323) (lf 1116978478823964700) (lf 8560081973902582349860) (lf 46732801122323)) (node (lf 864788446912544912) (lf 1053936877918666796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1117018059967332438) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 1071965570347876360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 1105974) (lf 1044939579503476798) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 1008911876090232884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 1103475376589717516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 8191102043237306908684) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3342673) (lf 6125039690877872898070) (lf 1138823)) (node (lf 125905692565667) (lf 1026940571136852058) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098593320968) (lf 1117015860944044086) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 693631310173929480) (lf 1908841) (lf 1908841))) (node (node (lf 1187975) (lf 3219847) (lf 891813891624452122) (lf 1187975)) (node (lf 11068532859376786243596) (lf 8412553052910864777244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750363153) (lf 8265123239698251857992) (lf 53331750363153) (lf 53331750363153)) (node (lf 1076488969238724782) (lf 747687700647411720) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279781031942) (lf 1035922481624170540) (lf 828759099599880230) (lf 84023517546408279781031942)) (node (lf 1387172460461703188) (lf 900814489111822380) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 128657491050586) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941725) (lf 6272559594774731063308) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 12483354682) (lf 7674737351848366751806) (lf 4228112411)) (node (lf 1441187619047604256) (lf 136347495596084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1013431976714698912) (lf 1103509462121775126) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244321) (lf 1044936278015803404) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 8560036930209727168534) (lf 2483200005)) (node (lf 95668720124038) (lf 1117015861950873696) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893198019) (lf 8412697184591615311930) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093924) (lf 720657306387382280) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731789) (lf 774704906874748956) (lf 7969741125347505913888) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 1026906483659030556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 704596) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 972868784883023880) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 119856096297012) (lf 8560181054193896308774) (lf 1269787)) (node (lf 32439015923739) (lf 1116987273641639980) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 128658296356966) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 7674521151578461880332) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 109960223178824) (lf 8781695132953935151192) (lf 1318945)) (node (lf 1597507) (lf 15033172020) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1103496268921569316) (lf 15772442819) (lf 15772442819)) (node (lf 3375405) (lf 6125012668180596998164) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138699) (lf 3424613) (lf 7674755344256643710998) (lf 1138699)) (node (lf 1333122667527831560) (lf 16643981323) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14832722061) (lf 1008911876090396736) (lf 14832722061) (lf 14832722061)) (node (lf 131407546245291) (lf 765694402843820040) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1204243) (lf 85771235786780) (lf 6494001601647080685604) (lf 1204243)) (node (lf 7449600047) (lf 864785690750517292) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 15704342612) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 108863999754248) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539877081226) (lf 5637586955) (lf 8560262121186212380714) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 9150638997438796218412) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393488019486) (lf 134702925594632) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 9328836692) (lf 123705863938193) (lf 123705863938193)) (node (lf 1876101) (lf 12885426230) (lf 1876101) (lf 1876101)) (node (lf 15638241445) (lf 1103492971191943216) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 7305649324896429572116) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 8191246162823429537812) (lf 155659)) (node (lf 12013854883) (lf 125353386082390) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 704566) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 972886379418288198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10537246853) (lf 3473779) (lf 7453232287984164061210) (lf 10537246853)) (node (lf 8633913991695749628042) (lf 1026906483658752028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 981894675970031688) (lf 14027448523) (lf 14027448523)) (node (lf 1941677) (lf 738678302235164680) (lf 1941677) (lf 1941677))) (node (node (lf 10182981046450943836164) (lf 837764092583575563) (lf 7305766427282834440228) (lf 10182981046450943836164)) (node (lf 105564995960976) (lf 8264979109117012951084) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900403601495457864) (lf 16643981398) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9187586568371679461560) (lf 972891874627551240) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6936696433977169445004) (lf 136348770959414) (lf 999907981276201030) (lf 6936696433977169445004)) (node (lf 106115691405487) (lf 109956800512052) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944727638820388896) (lf 1103500665357533196) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162395) (lf 7969759128750899150860) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3473749) (lf 8191075027137100775446) (lf 1204363)) (node (lf 1026915284114751620) (lf 14630469643) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 15435874358) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500755017) (lf 765688905285599240) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302667) (lf 3441021) (lf 7969885237237047148570) (lf 1302667)) (node (lf 130304007577771) (lf 8412580074508629049372) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 9150593976835685220424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974899) (lf 891802890870751240) (lf 974899) (lf 974899))) (node (node (lf 12416458903) (lf 1116987274916986924) (lf 7969786164642314584102) (lf 12416458903)) (node (lf 30239992635415) (lf 9150485875051465343020) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 8634103170363527299168) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577847519) (lf 7305577262904345001996) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375858207) (lf 1116994971498381370) (lf 7969930297422576746566) (lf 6375858207)) (node (lf 106115691389105) (lf 126450683002932) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 134702523695130) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 7674737324360576057356) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 7674638250666331865110) (lf 11074183301)) (node (lf 1035923583015338118) (lf 15301640203) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246211) (lf 9150593969139103825978) (lf 15772246211) (lf 15772246211)) (node (lf 136355080077512) (lf 101165002031112) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288473609) (lf 85771235524636) (lf 891813892027105312) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 119857237147676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860928987282) (lf 1053962166686400596) (lf 119860928987282) (lf 119860928987282)) (node (lf 1859763) (lf 792726996127137800) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 125353654517812) (lf 8560226090190170095654) (lf 85232590957989897410068490)) (node (lf 105016045559987) (lf 119858310889516) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305051) (lf 134701181263908) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 6272586616372495335436) (lf 3326211) (lf 3326211))) (node (node (lf 10625612834976808796176) (lf 1008916276754251848) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663171) (lf 15435874356) (lf 1663171) (lf 1663171)) (node (lf 59930430972003) (lf 101166210785318) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522861) (lf 7305604288900155785236) (lf 3522861) (lf 3522861)))) (node (node (node (lf 614411) (lf 3359079) (lf 8560262110191096102934) (lf 614411)) (node (lf 58827831861283) (lf 6862963500321660567580) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712269) (lf 1008911876090413120) (lf 1712269) (lf 1712269)) (node (lf 129207851638955) (lf 891795194289242120) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 981870486713761803) (lf 7674593222366639472676) (lf 10134659219)) (node (lf 16040468655) (lf 1008900880973856812) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 1026940568519524438) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 122058139484168) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 9328836662) (lf 999900284157935664) (lf 15944730714125)) (node (lf 12685107373) (lf 5771804724) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 134703730999304) (lf 15101321423) (lf 15101321423)) (node (lf 3326221) (lf 6272631652368769122316) (lf 3326221) (lf 3326221))) (node (node (lf 15101075617) (lf 123154362794068) (lf 15101075617) (lf 15101075617)) (node (lf 47834058006599) (lf 981894675969933366) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 1103509463866605616) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 6494001592850987663380) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8560226080294565445652) (lf 548883)) (node (lf 1351717) (lf 1106006) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1035947767908483126) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 1103509466014089296) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 3375481) (lf 828755800259641370) (lf 253969)) (node (lf 24741897609229) (lf 900805692213346332) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1053952271081701448) (lf 13893198023) (lf 13893198023)) (node (lf 1648378493358686254) (lf 101165807435784) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 85771907383428) (lf 94563637493771) (lf 8560181053094384680996) (lf 85771907383428)) (node (lf 3959857203) (lf 864785692092792876) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 123159932829786) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 1044953867785797640) (lf 1007675) (lf 1007675))) (node (node (lf 8117414155484147122316) (lf 102260219002891) (lf 1044946176573243466) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 13422362676) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 1103473178103300116) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 7453277316283856453644) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3408215) (lf 6493992586751244533782) (lf 1597587)) (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 105565599039546) (lf 15638077641) (lf 15638077641)) (node (lf 8121032805) (lf 891789696731021320) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433735) (lf 3383707) (lf 6493992592248802672672) (lf 1433735)) (node (lf 103915460059277) (lf 8265042150715703230492) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206729) (lf 126457259802696) (lf 15101206729) (lf 15101206729)) (node (lf 811091) (lf 1044925280483049480) (lf 811091) (lf 811091))) (node (node (lf 14563942549) (lf 105557411659787) (lf 909828290939273254) (lf 14563942549)) (node (lf 11437512784544503578662) (lf 1026915279752036396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 9150621011627589025888) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16510730462) (lf 8191020978444014092300) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966595743) (lf 105562176667712) (lf 8560262136579375169606) (lf 14966595743)) (node (lf 106115557171361) (lf 1008926169741606964) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024035) (lf 1103500666699710496) (lf 6913024035) (lf 6913024035)) (node (lf 3424553) (lf 8781559983183671934988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 73735) (lf 3408225) (lf 972878684648833046) (lf 73735)) (node (lf 3288653833) (lf 15436177510) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 126456320278586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930565173291) (lf 936830091722391560) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5436219409) (lf 837755296490422283) (lf 7674737335355692335136) (lf 5436219409)) (node (lf 3288719399) (lf 8634103132980131954716) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 1035951066443415636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991349) (lf 101166881308680) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 425995) (lf 8560289140584953397286) (lf 120407060603027)) (node (lf 103916399648923) (lf 123156845821996) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 82471626653704) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7305604284502109274124) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954589) (lf 1053952273296474184) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 102260219002934) (lf 14161600707) (lf 14161600707)) (node (lf 13134604255219359170596) (lf 1103492970520854566) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473717) (lf 6272613642368306118676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1663115) (lf 3441003) (lf 7010483408616565243930) (lf 1663115)) (node (lf 102816082665643) (lf 8043555121041219354652) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472298791052) (lf 8412697187890150195264) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1062978719843958954) (lf 1044917583901540360) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403111059) (lf 1035913685262712860) (lf 7010528450110397169700) (lf 10403111059)) (node (lf 12819226791) (lf 11543150636) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1026943867054456918) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 909831583300042760) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875768844) (lf 123154362794038) (lf 7969885249331675054128) (lf 10478164982626875768844)) (node (lf 12684992669) (lf 442420) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 666609718516678668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260687) (lf 7674584201973245181964) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 126452897726548) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 119852807913526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 134704671424600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 8191102047635353419796) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 828747003898052630) (lf 1138821)) (node (lf 6778363941) (lf 1008926172358901850) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 1026943867054456886) (lf 57730333745161) (lf 57730333745161)) (node (lf 8781695141208057757862) (lf 1103509466953613406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385031) (lf 3473785) (lf 7305703371390492999706) (lf 385031)) (node (lf 59926403915789) (lf 1053928081825644572) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1026930672914841672) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 936836688792256520) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447049751) (lf 981879282806915083) (lf 8560262117887677497380) (lf 47832447049751)) (node (lf 12550824099) (lf 8412580083304722071596) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 125358956118106) (lf 51133398212635) (lf 51133398212635)) (node (lf 1711434936395595868) (lf 5682263784414951669772) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214846487) (lf 981886979388424203) (lf 999917876880851032) (lf 2214846487)) (node (lf 1581121) (lf 123151745450036) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 1103509461987557396) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 891813890684928012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 828753600967917590) (lf 1409359877)) (node (lf 6912663591) (lf 1053965467436007520) (lf 6912663591) (lf 6912663591)) (node (lf 1663051) (lf 12482936890) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 999876089398525960) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 102263641554955) (lf 6494001599448057430048) (lf 1695919)) (node (lf 103915728511117) (lf 9150485866255372320796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 123151745466452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 855775192826560520) (lf 2023669) (lf 2023669))) (node (node (lf 118757994446996) (lf 5637570571) (lf 1044936279760633894) (lf 118757994446996)) (node (lf 16711688377) (lf 1008900880974135340) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 126459138850916) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 135255903944894) (lf 6124994649384040972300) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12819095703) (lf 12885426187) (lf 8191327260602071187536) (lf 12819095703)) (node (lf 869299194305118368) (lf 14630469684) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789603) (lf 1103478676735262756) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 6124994653782087483412) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3539297) (lf 7674737329858134196246) (lf 1237127)) (node (lf 7046832165) (lf 15704342539) (lf 7046832165) (lf 7046832165)) (node (lf 14027415693) (lf 900825484228100160) (lf 14027415693) (lf 14027415693)) (node (lf 109412288176133265261609002) (lf 1071938082556772360) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 11879587985) (lf 900805696441352220) (lf 8560226086891635212320) (lf 11879587985)) (node (lf 4228243499) (lf 9150638988642703196188) (lf 4228243499) (lf 4228243499)) (node (lf 48934106587207) (lf 1053967664244621396) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040053) (lf 936845484885409800) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 102263641554998) (lf 909828291207708714) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 125355869110316) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 91267317153800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 6125039685380314759180) (lf 3227913) (lf 3227913))) (node (node (lf 10805813393) (lf 13422911560) (lf 10805813393) (lf 10805813393)) (node (lf 1646787) (lf 1026922976333217846) (lf 1646787) (lf 1646787)) (node (lf 128108474425509) (lf 1103509463195516966) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408183) (lf 7674566191972782178324) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9887580933094851559428) (lf 3260783) (lf 8560009910810986151962) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 8633850931400998748188) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 792718200033984520) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161240211) (lf 10470088732) (lf 7305703376888051138596) (lf 14161240211)) (node (lf 4362477615) (lf 94563771793452) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348809) (lf 1117015860944044118) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988130267224) (lf 936857579513495560) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506840682651) (lf 125353654517814) (lf 8560226095687728234544) (lf 121506840682651)) (node (lf 35738356244527) (lf 1035930175722176564) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018385) (lf 1103472078054785036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 828753600296828940) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 688139) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 128649974677558) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777123) (lf 134705745166440) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 8560081965106489327636) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 7453376399873705295892) (lf 90117)) (node (lf 12013838499) (lf 119856096297046) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 125351037157430) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 1103509464806129726) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10537279629) (lf 3359091) (lf 6272640667264605274138) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 900805692213329948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 9150639008433912496192) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 936833390257324040) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 94561490010123) (lf 891813892295540772) (lf 46732801187861)) (node (lf 105564995961004) (lf 11543167020) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426865737) (lf 15435874390) (lf 66526426865737) (lf 66526426865737)) (node (lf 1121531563521933528) (lf 936859778536783880) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521223348365) (lf 442379) (lf 909835988728627270) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 1026926274868150324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12986944728738600517712) (lf 1103478675124649996) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 8560036924712169029644) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3375445) (lf 6493974572352735019030) (lf 1204359)) (node (lf 125905692565637) (lf 1035947770123173978) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 1035953265466703926) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 720652908340805640) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 3375485) (lf 999900282681540634) (lf 1302673)) (node (lf 97318390292645) (lf 8633913981795782049820) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 119860189937736) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007735) (lf 765702099425329160) (lf 1007735) (lf 1007735))) (node (node (lf 86871553228934) (lf 11543830572) (lf 7305703377987562766374) (lf 86871553228934)) (node (lf 11363716796102272647188) (lf 900814489246040108) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 9150639022727563657306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1941693) (lf 6493920523659648335884) (lf 1941693) (lf 1941693))) (node (node (lf 6375596059) (lf 12482723851) (lf 8560181067388035842110) (lf 6375596059)) (node (lf 175926222913568) (lf 119852807929908) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976446263456) (lf 1103469879971020826) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 7305766414088694906892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 828755799991205910) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1035953267949748324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 8634058113476532584506) (lf 14698537163) (lf 14698537163)) (node (lf 128108541542600) (lf 738671705165299720) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473613) (lf 774704900767711243) (lf 8560036935707285307424) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 1053928081825906716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 136347495612500) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 999890383049900040) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 123154362794036) (lf 7674755353052736733222) (lf 50031738724379)) (node (lf 11585104751532957909034) (lf 8265123224305089069100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321749) (lf 136354877866086) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 8559964867118130970636) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777233) (lf 109960491614280) (lf 8781695136252470034526) (lf 53328528777233)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1103500666968145956) (lf 15772442787) (lf 15772442787)) (node (lf 3391789) (lf 6272586620770541846548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106507) (lf 3457381) (lf 7969930271034297679894) (lf 106507)) (node (lf 1400875) (lf 16644137080) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 1026926274868314176) (lf 15906463885) (lf 15906463885)) (node (lf 131407411962059) (lf 792716001010696200) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1543675923) (lf 85770967367708) (lf 828753601907441700) (lf 1543675923)) (node (lf 11879702699) (lf 94563637559340) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 1117021358502264916) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147447) (lf 111063023042568) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 9328820278) (lf 891813893100847152) (lf 1286173)) (node (lf 846779546229620890) (lf 136350985551916) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913148743045081579550) (lf 108859503460360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244301) (lf 7674566187574735667212) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 119855827861588) (lf 123708011454621) (lf 123708011454621)) (node (lf 125357748928644) (lf 1116998268757737526) (lf 125357748928644) (lf 125357748928644)) (node (lf 9003074085041039229092) (lf 1103496269726875696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 7674584206371291693076) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3490121) (lf 8560181044298291658772) (lf 286731)) (node (lf 15235080355) (lf 125353654517846) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 136347495612470) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 1103509465343000646) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11610988677) (lf 3506547) (lf 8191102050933888303130) (lf 11610988677)) (node (lf 1417261) (lf 10469408796) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1008916274136907848) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 747685501624123400) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 900814492534374444) (lf 7969849213937586257956) (lf 10182981059645083369476)) (node (lf 105564995944592) (lf 8412553061706957799468) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691900407449987498056) (lf 8412724223781565628506) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1121530463204868280) (lf 999913472794427400) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8117288054694580748428) (lf 900822189115768890) (lf 1044943977549987910) (lf 8117288054694580748428)) (node (lf 106115691405471) (lf 109956934729780) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212121) (lf 1103509461450686476) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195163) (lf 828759097855049740) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3490133) (lf 8560009908611962896406) (lf 1335435)) (node (lf 125355399856260) (lf 14630871130) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035271) (lf 15704342582) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 792710503452475400) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433739) (lf 3473789) (lf 8560262112390119358490) (lf 1433739)) (node (lf 103915460059301) (lf 105563585773596) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 8486529204579442917448) (lf 14027448521) (lf 14027448521)) (node (lf 1007715) (lf 909817289648668680) (lf 1007715) (lf 1007715))) (node (node (lf 14563942551) (lf 3624304651) (lf 8560081975002093977638) (lf 14563942551)) (node (lf 34638307581975) (lf 94563772039212) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 125359358771296) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577847487) (lf 7453151215494289850380) (lf 16577847487) (lf 16577847487))) (node (node (lf 10805829787) (lf 900825487650652224) (lf 8191291226307494019142) (lf 10805829787)) (node (lf 106115691389089) (lf 128649974693940) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1103490770692259866) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 7969885229540465754124) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3318163) (lf 7969786155846221561878) (lf 1220741)) (node (lf 3288653861) (lf 15301959780) (lf 3288653861) (lf 3288653861)) (node (lf 15772377291) (lf 8634103149472806371386) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 855765297221763080) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 85770967105564) (lf 936849888300892192) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995624981) (lf 14630469716) (lf 51132995624981) (lf 51132995624981)) (node (lf 1728691) (lf 101166478606344) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 126452897726516) (lf 8191327237512327004198) (lf 102815008792731)) (node (lf 105016045559979) (lf 9150566939844758159404) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810651) (lf 134699569741832) (lf 1810651) (lf 1810651)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 1035937874518523976) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1728707) (lf 15704342580) (lf 1728707) (lf 1728707)) (node (lf 59930162520101) (lf 134702523793446) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375413) (lf 7674539170375017906196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155211) (lf 3457383) (lf 6125039693076896153626) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 7379472334386467536924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906513037) (lf 1026926274868330560) (lf 15906513037) (lf 15906513037)) (node (lf 1071986469458690250) (lf 936831191234035720) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10403094675) (lf 1008892087498440732) (lf 7969741127546529169444) (lf 10403094675)) (node (lf 11745452199) (lf 1026915279751774252) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 1053962166686400598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040055) (lf 127555697704968) (lf 2040055) (lf 2040055))) (node (node (lf 18143888187405) (lf 119855827861558) (lf 1044936280431722544) (lf 18143888187405)) (node (lf 12685107357) (lf 119852807667764) (lf 12685107357) (lf 12685107357)) (node (lf 15101321375) (lf 134704133701640) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 6493992581253686394892) (lf 3162383) (lf 3162383))) (node (node (lf 123708011454609) (lf 123154631229524) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 1008916274136809526) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1103512762401538096) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 828753600833699860) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 8560262109091584475156) (lf 548899)) (node (lf 3557072931) (lf 704523) (lf 3557072931) (lf 3557072931)) (node (lf 57730333810761) (lf 1053962166686400566) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 999917872787210328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3408249) (lf 7453250302382673575962) (lf 385041)) (node (lf 59926403964965) (lf 85767544553500) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 13422461000) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 855771894291628040) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 94567060389932) (lf 7674755351953225105444) (lf 1237015)) (node (lf 3557187619) (lf 864785692227010604) (lf 3557187619) (lf 3557187619)) (node (lf 16711885001) (lf 9150593986731289870426) (lf 16711885001) (lf 16711885001)) (node (lf 1007725) (lf 1071975465952673800) (lf 1007725) (lf 1007725))) (node (node (lf 8117414157133615890572) (lf 102263910203450) (lf 972891881070067792) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 1117002666804314164) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 1103475377126588436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375389) (lf 7969786150348663422988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3424599) (lf 828752501456273430) (lf 1597603)) (node (lf 3154436131) (lf 1026943869671735392) (lf 3154436131) (lf 3154436131)) (node (lf 15638143177) (lf 109963645616186) (lf 15638143177) (lf 15638143177)) (node (lf 7047258185) (lf 909804095508938760) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695879) (lf 85770966892555) (lf 7305649331493499338784) (lf 1695879)) (node (lf 103915728511141) (lf 8412616103305648078876) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399313) (lf 128656283091016) (lf 14027399313) (lf 14027399313)) (node (lf 811059) (lf 765703198936973320) (lf 811059) (lf 811059))) (node (node (lf 14564139157) (lf 109960223064116) (lf 936849888703545382) (lf 14564139157)) (node (lf 11437512784544503578646) (lf 1053936877918912556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 128657893703776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 16510730430) (lf 8559955859918876213260) (lf 16510730430) (lf 16510730430))) (node (node (lf 10671579287) (lf 1008911878707740736) (lf 8560289158177139441734) (lf 10671579287)) (node (lf 106115557105825) (lf 1026940568519524404) (lf 106115557105825) (lf 106115557105825)) (node (lf 106993846205060452603936802) (lf 1103509462792863776) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3457321) (lf 8560226075896518934540) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3440993) (lf 999900282413105174) (lf 188423)) (node (lf 7046832167) (lf 1117019160485757030) (lf 7046832167) (lf 7046832167)) (node (lf 1712331) (lf 128655343566906) (lf 1712331) (lf 1712331)) (node (lf 61030076604459) (lf 972858889278226440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 837755301926486044) (lf 7969885240535582031904) (lf 10805715085)) (node (lf 4228259887) (lf 125354795368476) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 1053965465221333076) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958565) (lf 855780690384781320) (lf 958565) (lf 958565))) (node (node (lf 120409073885339) (lf 1138740) (lf 828759099868315690) (lf 120409073885339)) (node (lf 103916399583387) (lf 9150593961442522431532) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 134700509380616) (lf 1810589) (lf 1810589)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707))) (node (node (lf 12953329823) (lf 13422362631) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 102260353220662) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426148) (lf 1103496269055787046) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506485) (lf 828750302298767380) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3457387) (lf 7305631313796454940698) (lf 1155085)) (node (lf 129204361732267) (lf 8264916049926136627228) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 720660604922314760) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 1035913685531148316) (lf 7969759141945038684196) (lf 12013723795)) (node (lf 16040452263) (lf 1116987273641361452) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 1035951066443415638) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466164312) (lf 936853181466918920) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521223397525) (lf 123151745204235) (lf 8560181059691454447664) (lf 88521223397525)) (node (lf 864795044787617948) (lf 136347495350324) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843297) (lf 1103463281961631756) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 7969732107153134878732) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 128652189450324) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 123151745450038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 118759604838488) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375425) (lf 8560036929110215540756) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7010456384819777716246) (lf 1204357)) (node (lf 6778429477) (lf 1008926172627337306) (lf 6778429477) (lf 6778429477)) (node (lf 12101532535098593321030) (lf 1035951066443415606) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 9076843046387410583718) (lf 1103512766159634536) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647215) (lf 3506553) (lf 7453277323980437848090) (lf 647215)) (node (lf 11068262641749675245580) (lf 10469425180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1053952271081717832) (lf 16040845519) (lf 16040845519)) (node (lf 16040943791) (lf 972865486348091400) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 981879286095626284) (lf 6494019617145101828134) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 8486367059599694495788) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 9150612001129799385178) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007277) (lf 5903624713299868942348) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 1026922976333217803) (lf 1044953873154637912) (lf 4228128799)) (node (lf 35738356162593) (lf 125351037141044) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 101165137092630) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 936849886958714892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 7305658333195195957270) (lf 2483101701)) (node (lf 30239724199971) (lf 15033491552) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175256455500754599946) (lf 1116994970223018042) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835915977) (lf 1044912086343319560) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581133446) (lf 109960223064075) (lf 828753601639006240) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 1026906483659014172) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 125351037157460) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 891803990382395400) (lf 2007267) (lf 2007267))) (node (node (lf 118759605059732) (lf 9060401204) (lf 1071957877524906022) (lf 118759605059732)) (node (lf 16644571321) (lf 1026915279752052780) (lf 16644571321) (lf 16644571321)) (node (lf 1810525) (lf 128658162139236) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 6493929530858903093260) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1116998269764829248) (lf 8560262142076933308496) (lf 14966579351)) (node (lf 869299194305052832) (lf 1117012562409111604) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772475619) (lf 792723702625468452) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 6493929535256949604372) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3195235) (lf 7969885235038023893014) (lf 1368199)) (node (lf 7046733833) (lf 15704612970) (lf 7046733833) (lf 7046733833)) (node (lf 1810635) (lf 900825484362317888) (lf 1810635) (lf 1810635)) (node (lf 109412288176133265261412394) (lf 720658405899026440) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14027071633) (lf 900805696709787676) (lf 8560262115688654241824) (lf 14027071633)) (node (lf 7449468971) (lf 136349911810076) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 15301640276) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 972874282441244680) (lf 2007269) (lf 2007269))) (node (node (lf 8043492070650799079562) (lf 105557411676171) (lf 999900283755282474) (lf 8043492070650799079562)) (node (lf 102816351084699) (lf 9150611975841031946284) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001951) (lf 134701314785288) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260681) (lf 6272613637970259607564) (lf 3260681) (lf 3260681))) (node (node (lf 12953329821) (lf 1117002667811340360) (lf 12953329821) (lf 12953329821)) (node (lf 1876163) (lf 12482723894) (lf 1876163) (lf 1876163)) (node (lf 15369789605) (lf 1103478677137915946) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 8560009907512451268628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9887652990688889487364) (lf 3285391) (lf 6272631660065350516762) (lf 9887652990688889487364)) (node (lf 102816082649251) (lf 94568469331996) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 8634103152771341254720) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 101165404733448) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 10469212171) (lf 7453277329477995986980) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 981879282806997036) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769431) (lf 1035953265466703958) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 972886377069330440) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 126452897726518) (lf 8191327243009885143088) (lf 86322065875085)) (node (lf 35738356211759) (lf 12482723892) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 747674511809495052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 7305658327697637818380) (lf 3227925) (lf 3227925))) (node (node (lf 3422871587) (lf 1138772) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 688182) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608643271) (lf 127555697860712) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 891813891221798932) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7674737328758622568468) (lf 155653)) (node (lf 15235063971) (lf 123154362794070) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 126450683002934) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 1103496271203270726) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 3391859) (lf 828753601236353050) (lf 11611021453)) (node (lf 8633913991695816810634) (lf 85767544537116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 1941733) (lf 972862187813158920) (lf 1941733) (lf 1941733))) (node (node (lf 46732801122309) (lf 94567328546860) (lf 936849888569327652) (lf 46732801122309)) (node (lf 97318457409680) (lf 1116987273641377836) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 15704342614) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933496) (lf 972888576092618760) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638221) (lf 1138742) (lf 936857586492899398) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 12885426228) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738600517664) (lf 134702523580428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3391829) (lf 7010483406417541988374) (lf 1335431)) (node (lf 94569074278532) (lf 1053962168632688730) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270279) (lf 15301640246) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 738667307118723080) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 3391869) (lf 8191210137324945391642) (lf 1433745)) (node (lf 103915728511147) (lf 102265050841116) (lf 103915728511147) (lf 103915728511147)) (node (lf 1513254010252492816) (lf 8412724213885960978504) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974947) (lf 792723697592205320) (lf 974947) (lf 974947))) (node (node (lf 10805764245) (lf 11543085067) (lf 7453277330577507614758) (lf 10805764245)) (node (lf 1387172460461588500) (lf 8265042159511796252716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584816600607743361050) (lf 136354072559706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1810621) (lf 828743704692031500) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 12483387450) (lf 7969930293024530235454) (lf 4228112407)) (node (lf 106115691421881) (lf 123151745466420) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013430876934635680) (lf 1103472078994309146) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326241) (lf 8191210129628363997196) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 7305676347593705472022) (lf 11074117765)) (node (lf 126455045701766) (lf 1053967666190827620) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 119859250413626) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 747678904554258440) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957261) (lf 774704907143184412) (lf 828755800662294560) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 10469687324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1008926169741606996) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1044926379994693640) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 123154631229492) (lf 7969903258232626429990) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 8486484153190006341676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 136355146301546) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 6051225687487578062860) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293661) (lf 981894678989979720) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 15301640244) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 1103509463061299236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 828747003763834900) (lf 3457325) (lf 3457325)))) (node (node (node (lf 221195) (lf 3506533) (lf 8560226081394077073430) (lf 221195)) (node (lf 58827831877675) (lf 774704901304713244) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810641) (lf 12885590080) (lf 1810641) (lf 1810641)) (node (lf 131407411962027) (lf 101165136265224) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 85771235803164) (lf 7305658340891777351716) (lf 1812111379)) (node (lf 11879702695) (lf 94563771777068) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 16643981396) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 114361557975048) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 9060401206) (lf 909828291610361904) (lf 18143888236565)) (node (lf 855786745484361882) (lf 102258474139700) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 134703462531080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 8560009903114404757516) (lf 3260685) (lf 3260685))) (node (node (lf 12953329809) (lf 119852807913483) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 109956800512054) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8191093040436098662420) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 8560199058696801173524) (lf 548875)) (node (lf 12013887651) (lf 126452897726550) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 1008926169741606966) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 1103509465611436106) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11611119757) (lf 3539315) (lf 8560036932408750424090) (lf 11611119757)) (node (lf 26941055131685) (lf 1116978477548339228) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1026930672914825288) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 765699900402040840) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537312403) (lf 900814492802809900) (lf 7674737337554715590692) (lf 10537312403)) (node (lf 1466419) (lf 8633913990591875072044) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 8486511200076538052698) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007723) (lf 1044949469739221000) (lf 1007723) (lf 1007723))) (node (node (lf 8117414157133615939732) (lf 900822184887795723) (lf 1071965575314260038) (lf 8117414157133615939732)) (node (lf 12953575611) (lf 1008916274136809524) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212113) (lf 1103466581033435156) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244315) (lf 7010555458514021908492) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3539285) (lf 6125057705276382412822) (lf 1597579)) (node (lf 1026915284114751620) (lf 1117012563415990362) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 1117021358502264886) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 101164465094664) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695883) (lf 3506557) (lf 6125057710773940551712) (lf 1695883)) (node (lf 95119232770189) (lf 900805693153017884) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 125357748158536) (lf 15101206735) (lf 15101206735)) (node (lf 1007699) (lf 936838887815544840) (lf 1007699) (lf 1007699))) (node (node (lf 14564139159) (lf 9328574516) (lf 855785095410728998) (lf 14564139159)) (node (lf 65425170161703) (lf 981879282807242796) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 9150612004428334268512) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577716415) (lf 7674512144379207122956) (lf 16577716415) (lf 16577716415))) (node (node (lf 10805829783) (lf 105562176651328) (lf 8560226107782356140102) (lf 10805829783)) (node (lf 106115691323553) (lf 704564) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 1103509462390210586) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3342687) (lf 855785094336987158) (lf 1351813)) (node (lf 2617548809) (lf 15436144742) (lf 2617548809) (lf 2617548809)) (node (lf 129207314800843) (lf 125356808634426) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030211084363) (lf 891794094777597960) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288604689) (lf 85771235541020) (lf 999900283084193824) (lf 3288604689)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 1117012562409111636) (lf 51133264076821) (lf 51133264076821)) (node (lf 1108019663920054450) (lf 855777391849848840) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194837147) (lf 128652189450292) (lf 8560262118987189125158) (lf 120407194837147)) (node (lf 105016045559963) (lf 8412724198492798189612) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853149) (lf 134700106678280) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 828747003226963980) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 1035937874786959432) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1859779) (lf 1117021358502264884) (lf 1859779) (lf 1859779)) (node (lf 13134604257418583777378) (lf 101166210834470) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391797) (lf 8559982885914686996500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1269899) (lf 3539303) (lf 6272613645666841002010) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 774704903452196892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810573) (lf 12885606464) (lf 1810573) (lf 1810573)) (node (lf 1071986469458690218) (lf 972859988789870600) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12013707411) (lf 1008892087766876188) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 12819226795) (lf 1035922479140732972) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 14630469718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 130854232637448) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164982626875817996) (lf 119852807667723) (lf 1071957878195994672) (lf 10478164982626875817996)) (node (lf 12953559213) (lf 123151745204276) (lf 12953559213) (lf 12953559213)) (node (lf 14967070927) (lf 134704670638088) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 7010501415318493364236) (lf 3211535) (lf 3211535))) (node (node (lf 8265006124671624773776) (lf 125353386082388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687883331) (lf 13422362678) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 108864000188486) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277119) (lf 7305658332095684329492) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 8560289130689348747284) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 1138774) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852041) (lf 14630469686) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394310) (lf 1103509466550960216) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 3424633) (lf 7674611231267590848538) (lf 647185)) (node (lf 26941055082509) (lf 981870486713974812) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1117002666804412488) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 891800691847462920) (lf 16040943847) (lf 16040943847))) (node (node (lf 47830836371475) (lf 94567328825388) (lf 7969930278730879074340) (lf 47830836371475)) (node (lf 3557187603) (lf 8043645201829859950636) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 8486529214475047567450) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007709) (lf 1044957166320730120) (lf 1007709) (lf 1007709))) (node (node (lf 1302559) (lf 102263641784378) (lf 999913478834339920) (lf 1302559)) (node (lf 12819325087) (lf 5772050484) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 1103478675661520916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391773) (lf 8191147079233580695564) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7674584207470803320854) (lf 7158066364012550996100)) (node (lf 3691307043) (lf 1035951068658057312) (lf 3691307043) (lf 3691307043)) (node (lf 128107668971721) (lf 1026922976333430842) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032777) (lf 936825693675814920) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433759) (lf 94567060045835) (lf 7674584212968361459744) (lf 1433759)) (node (lf 97318390243469) (lf 8633977032190565351452) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 136352864600136) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 792724797103849480) (lf 679987) (lf 679987))) (node (node (lf 14564139169) (lf 109955995041803) (lf 972878685722574886) (lf 14564139169)) (node (lf 11437512780695877238806) (lf 11543412780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 9150639026026098540640) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16510599358) (lf 8781316788803793485836) (lf 16510599358) (lf 16510599358))) (node (node (lf 12819095707) (lf 1035933476472012864) (lf 8781650087062056714310) (lf 12819095707)) (node (lf 106115288670369) (lf 1035947767908483124) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1103473179177041956) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 8560262104693537964044) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3490145) (lf 1044936278686892054) (lf 319495)) (node (lf 7046750217) (lf 1117019160754192486) (lf 7046750217) (lf 7046750217)) (node (lf 14832771275) (lf 9150639005135377612858) (lf 14832771275) (lf 14832771275)) (node (lf 58830516477995) (lf 999880487445102600) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456909) (lf 864776894657298443) (lf 8560181050895361425440) (lf 11879456909)) (node (lf 7449485359) (lf 126454307012636) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509879316) (lf 15033172052) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958549) (lf 891809487940616200) (lf 958549) (lf 958549))) (node (node (lf 120409073901723) (lf 136348502523956) (lf 7969786166841337839658) (lf 120409073901723)) (node (lf 105015911276715) (lf 8486529189186280128556) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 134700912082952) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 7674539165976971395084) (lf 3178761) (lf 3178761))) (node (node (lf 15100813471) (lf 13422878792) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 981886979388424246) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418583777316) (lf 1103500667102363686) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3522869) (lf 7010483405318030360596) (lf 3522869) (lf 3522869)))) (node (node (node (lf 24740957921293) (lf 3539307) (lf 7453205266386399789082) (lf 24740957921293)) (node (lf 102815948431523) (lf 8412490002516081475612) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 747682203089190920) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 1053928083772227612) (lf 828759099465662500) (lf 14161207443)) (node (lf 16040583343) (lf 864785690750533676) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 1053965465221333078) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583272) (lf 972881979022753800) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223397517) (lf 123154631229494) (lf 7674755358550294872112) (lf 88521223397517)) (node (lf 1564735) (lf 864793387331960884) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 1103466580496564236) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326223) (lf 6272640659568023879692) (lf 3326223) (lf 3326223))) (node (node (lf 3422855203) (lf 688135) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 125351037141046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118569510) (lf 134705074077790) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408193) (lf 7305703368091958116372) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 7674539171474529533974) (lf 1335429)) (node (lf 29140078338053) (lf 1026940570868416602) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532535098123534344) (lf 1053965465221333046) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9076870068535266164902) (lf 666609712007053320) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 8560081968405024210970) (lf 81605370723245044590002182)) (node (lf 11068532859376786292772) (lf 1116978477548355612) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 13422477384) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 999887084514967560) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777031044682629126) (lf 1008900883591462956) (lf 828755801064947750) (lf 10256777031044682629126)) (node (lf 102266595197074) (lf 8633941012189639344172) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909840411) (lf 126458467762266) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 6051198665889813790732) (lf 2007261) (lf 2007261))) (node (node (lf 6375612447) (lf 1035930177937129530) (lf 1044957171689521246) (lf 6375612447)) (node (lf 175926223028272) (lf 128649974677556) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764496) (lf 1103490770423824406) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178785) (lf 972878683977744396) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 7674593214670058078230) (lf 1409392645)) (node (lf 56628540137507) (lf 15033171979) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175328513094792527882) (lf 1026922976333447226) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899593) (lf 675621309442588680) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 9060401163) (lf 7305658338692754096160) (lf 1187857)) (node (lf 103915460010125) (lf 10469670940) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 126450683002964) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 909818389160312840) (lf 2007251) (lf 2007251))) (node (node (lf 118759605141654) (lf 5771788299) (lf 7674737338654227218470) (lf 118759605141654)) (node (lf 1531963) (lf 1053936877918928940) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 9150639028225121796196) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 7305586270103599759372) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1116998270033264704) (lf 8560289163674697580624) (lf 14966841503)) (node (lf 869299194036617376) (lf 1026943867054456884) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7305586274501646270484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3375461) (lf 8191246163922941165590) (lf 1630343)) (node (lf 7046832137) (lf 1117021359777448042) (lf 7046832137) (lf 7046832137)) (node (lf 1941707) (lf 109964048269376) (lf 1941707) (lf 1941707)) (node (lf 109412288167125515646877738) (lf 738672804676943880) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14027202705) (lf 85770967351324) (lf 8560289137286418513952) (lf 14027202705)) (node (lf 4228243495) (lf 94561624293420) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1117018059967332436) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1044931877552914440) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539944263818) (lf 109960223064118) (lf 1044936280029069354) (lf 8043618172539944263818)) (node (lf 855787295844221098) (lf 126455380754476) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105784551419033653416149022) (lf 134701985955848) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 828750301761896460) (lf 3326217) (lf 3326217))) (node (node (lf 15100813469) (lf 9060401236) (lf 15100813469) (lf 15100813469)) (node (lf 1876169) (lf 1116994970222805046) (lf 1876169) (lf 1876169)) (node (lf 15906709733) (lf 1103509463463952426) (lf 15906709733) (lf 15906709733)) (node (lf 3522871) (lf 6125057704176870785044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9887652997286160605194) (lf 3309935) (lf 6493992588950267789338) (lf 9887652997286160605194)) (node (lf 129205167055019) (lf 9150359765465805717532) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302214727) (lf 125357211287616) (lf 5302214727) (lf 5302214727)) (node (lf 1639370194860933164) (lf 855768595756695560) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1220629) (lf 10470121500) (lf 7674638258362913259556) (lf 1220629)) (node (lf 106114751783085) (lf 1008900880973873196) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 1053967664244621398) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456441) (lf 999907975236206600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186389) (lf 128651921014838) (lf 8560262124484747264048) (lf 103914386186389)) (node (lf 34638576148527) (lf 105558888153140) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 1103473177566429196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 7453232280287582666764) (lf 3162391) (lf 3162391))) (node (node (lf 6644097059) (lf 136348502523988) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 136347495596086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643239) (lf 1103490773108179006) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 936849887495585812) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 7969885233938512265236) (lf 548869)) (node (lf 11476983971) (lf 123154631229526) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 128649974693942) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288167) (lf 1103500669249847366) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293049477) (lf 3424627) (lf 7305658335394219212826) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 1008892084880834588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 109956934828104) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 1044919782924828680) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836931262867980292) (lf 94567060127788) (lf 1044936279626416164) (lf 10182836931262867980292)) (node (lf 864788446912544912) (lf 837764094328520748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103972048137830297584173128) (lf 1117021358502264918) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1121531563521802424) (lf 1044946171204288520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506840682637) (lf 136348502523958) (lf 972886383511928902) (lf 121506840682637)) (node (lf 11732412989545260630046) (lf 1116998268757737524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600452128) (lf 1103490769752735756) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326231) (lf 7453250294686092181516) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3424597) (lf 7674566193072293806102) (lf 1597575)) (node (lf 125355869642914) (lf 1053962168901124186) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012103) (lf 1117018059967332406) (lf 15638012103) (lf 15638012103)) (node (lf 7047274597) (lf 747674506507681800) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 3416479) (lf 7674737332057157451802) (lf 1695889)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513262256791076880) (lf 123158724870216) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974931) (lf 101166075904008) (lf 974931) (lf 974931))) (node (node (lf 14563860629) (lf 11543863340) (lf 7674638259462424887334) (lf 14563860629)) (node (lf 34638307680295) (lf 109962706092076) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610379350219) (lf 8486529217773582450784) (lf 122610379350219) (lf 122610379350219)) (node (lf 134156258083004) (lf 7010429357724455305228) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6375596055) (lf 1116994971229945914) (lf 8560262132181328658494) (lf 6375596055)) (node (lf 106115691421873) (lf 125351037157428) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 765696606900404250) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3211615) (lf 7305703369191469744150) (lf 1155205)) (node (lf 126455515504774) (lf 15301927012) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698504387) (lf 123157785346106) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093896) (lf 792714901499052040) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 2214731785) (lf 85765396856843) (lf 8560081971703559094304) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 8412697168098940895260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1026940568519524436) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 1071947978161569800) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 125351036878859) (lf 7969930279830390702118) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 8634058105779951190060) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 16442679304) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 6125012663782550487052) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293649) (lf 981894675969933323) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630403) (lf 1117018059967332404) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1103478676869480486) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 7010456383720266088468) (lf 3506477) (lf 3506477)))) (node (node (node (lf 352267) (lf 3539301) (lf 8191327228716233981974) (lf 352267)) (node (lf 58827831894059) (lf 774704901438930972) (lf 58827831894059) (lf 58827831894059)) (node (lf 1941713) (lf 1116998268757901376) (lf 1941713) (lf 1941713)) (node (lf 131407411765419) (lf 855766396733407240) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 981870489734168604) (lf 7453232293481722200100) (lf 1812127763)) (node (lf 12819243183) (lf 981879282806980652) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1008926169741606998) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 118759604551688) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 5771804683) (lf 936849889374634032) (lf 18143888236557)) (node (lf 12953559227) (lf 5637586996) (lf 12953559227) (lf 12953559227)) (node (lf 15101321435) (lf 108859906113544) (lf 15101321435) (lf 15101321435)) (node (lf 3293453) (lf 6125057699778824273932) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 119856096297044) (lf 15100813457) (lf 15100813457)) (node (lf 47833655337027) (lf 109956934729782) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 972874284790382640) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 6272640663966070390804) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7969930269934786052116) (lf 286739)) (node (lf 15235113123) (lf 128652189450326) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1026940568519524406) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 1103500669920936016) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6494019610548032061466) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 837755296490635292) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1035937872303784008) (lf 16040730831) (lf 16040730831)) (node (lf 1648378493627121710) (lf 792721498568917000) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10537312389) (lf 94567060373548) (lf 7969885242734605287460) (lf 10537312389)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 8634085152666482901082) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 999917870841004040) (lf 1007707) (lf 1007707))) (node (node (lf 8117414157133615939724) (lf 102263641767994) (lf 999910180299456586) (lf 8117414157133615939724)) (node (lf 12953575599) (lf 1026930672914726964) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 1103472078591655956) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277083) (lf 7305703363693911605260) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3359063) (lf 6272631657866327261206) (lf 1335443)) (node (lf 125355869642884) (lf 1117012563684425818) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335817) (lf 16643981366) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 855760899175186440) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 3539325) (lf 6272631663363885400096) (lf 1302663)) (node (lf 130303739125925) (lf 8043681221830785957916) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 9150611991234194735176) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007667) (lf 972867685371379720) (lf 1007667) (lf 1007667))) (node (node (lf 12416458901) (lf 102263909990452) (lf 891813892429758502) (lf 12416458901)) (node (lf 65424633159703) (lf 1008900880974118956) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 126458870415456) (lf 122610245001371) (lf 122610245001371)) (node (lf 16040845503) (lf 7969660049559096819724) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819112095) (lf 105558753935371) (lf 8191327255104513048646) (lf 12819112095)) (node (lf 106115557171377) (lf 136347495612468) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 1103472079396962336) (lf 6913024067) (lf 6913024067)) (node (lf 3408169) (lf 8191264172823892541452) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3375457) (lf 891813891356016662) (lf 1105927)) (node (lf 7046750245) (lf 15435874315) (lf 7046750245) (lf 7046750245)) (node (lf 129207314768067) (lf 9150611983537613340730) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084331) (lf 909808493555515400) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5436088337) (lf 837755301658050588) (lf 1044936279357980704) (lf 5436088337)) (node (lf 3288719403) (lf 123155772080156) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230546) (lf 1026943867054456916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 891806189405683720) (lf 2007157) (lf 2007157))) (node (node (lf 102814874558611) (lf 1105972) (lf 8781623047872106397734) (lf 102814874558611)) (node (lf 103916399648939) (lf 8634085127377715462188) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 134700240912392) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910173) (lf 1053952273028038728) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 16643981364) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1103490771497566246) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424565) (lf 6125039689778361270292) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1400971) (lf 3391851) (lf 828750302701420570) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 774704903586414620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1941645) (lf 1116998268757917760) (lf 1941645) (lf 1941645)) (node (lf 1071986469458493610) (lf 999881586956746760) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161191059) (lf 1026906486276390940) (lf 6494019616045590200356) (lf 14161191059)) (node (lf 16040452267) (lf 1053936877918650412) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 1117012562409111638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023655) (lf 891817184522125320) (lf 2023655) (lf 2023655))) (node (node (lf 10478164980977407000588) (lf 119856096297014) (lf 7674737344151785357360) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 125351036895284) (lf 12953559197) (lf 12953559197)) (node (lf 14967070879) (lf 134705744510984) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 7305649320498383061004) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 125351037141003) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 5772050486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 134704134553680) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 7674593213570546450452) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 5903651740395191353366) (lf 1106053)) (node (lf 3557138469) (lf 136348502523990) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 1117012562409111606) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 1044953869060997208) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385035) (lf 3449251) (lf 8191120065332397817882) (lf 385035)) (node (lf 59926672416781) (lf 1026906483658768412) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 981894675970048072) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 909815090625380360) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47832446984211) (lf 981879285827190828) (lf 8560226089090658467876) (lf 47832446984211)) (node (lf 3959873587) (lf 8265006130714777223212) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 8634103167064992415834) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 5534689831825006821388) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 102260353220619) (lf 1044949475108126800) (lf 2214846491)) (node (lf 864796144299262110) (lf 119852807913524) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 134702523645972) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 8560081960708442816524) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3178841) (lf 6494001593950499291158) (lf 872488965)) (node (lf 3691372583) (lf 1053965467167572064) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874766045382) (lf 1053944574500307002) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835916005) (lf 972854491231649800) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 9060139019) (lf 6272640670563140157472) (lf 1695903)) (node (lf 130304007577765) (lf 109961632350236) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 119852807929940) (lf 123709085524113) (lf 123709085524113)) (node (lf 111830139851395718072385586) (lf 101166210138120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165808402580) (lf 9060384820) (lf 999900283486847014) (lf 101165808402580)) (node (lf 93696104730988573316399126) (lf 1116987273641623596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990912328639266970) (lf 136354475212896) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 15973728446) (lf 5682272791614206427148) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579355) (lf 12886007872) (lf 8191291228506517274698) (lf 14966579355)) (node (lf 869299194305118384) (lf 1053962166686400564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772459235) (lf 1103475378200330276) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3514795) (lf 8191210135125922136086) (lf 581639)) (node (lf 3288637449) (lf 15704580202) (lf 3288637449) (lf 3288637449)) (node (lf 15906513099) (lf 136351925076026) (lf 15906513099) (lf 15906513099)) (node (lf 109412288176133265261609034) (lf 1044916484389896200) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14026940557) (lf 864776899690758172) (lf 7969930276531855818784) (lf 14026940557)) (node (lf 3154468903) (lf 128653330300956) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262711230484) (lf 1117015860944044116) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 958517) (lf 909823886718533640) (lf 958517) (lf 958517))) (node (node (lf 120409073868947) (lf 136348770959412) (lf 855785095679164458) (lf 120409073868947)) (node (lf 105015911276699) (lf 8634103141776224976940) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 134701180551176) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 8559982881516640485388) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454623) (lf 13422362635) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1008908577555300406) (lf 15235375299) (lf 15235375299)) (node (lf 15638241507) (lf 972868787232243750) (lf 15638241507) (lf 15638241507)) (node (lf 3359031) (lf 7305631310497920057364) (lf 3359031) (lf 3359031)))) (node (node (node (lf 80999653353768227677749252) (lf 3178861) (lf 7674566195271317061658) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8486276978811053899804) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 123158187999296) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 765696601867108360) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013756563) (lf 1053928084040663068) (lf 7010555471708161441828) (lf 12013756563)) (node (lf 1450033) (lf 94563637575724) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 15033172054) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 909835981346619400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914654638235) (lf 125353386082358) (lf 7969930285327948841008) (lf 103914654638235)) (node (lf 35738356244535) (lf 1026922976333217844) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690051105) (lf 1103469879031496716) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 6494001588452941152268) (lf 3178773) (lf 3178773))) (node (node (lf 6644080675) (lf 1106004) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 126450682986550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563297027211302) (lf 122058139721822) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440961) (lf 7674638249566820237332) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 8191048005539336503318) (lf 1597573)) (node (lf 55528894341157) (lf 1026940568519524363) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754527527676485877768) (lf 15033172022) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870067985174806694) (lf 675616911396012040) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 3187075) (lf 855785094605422618) (lf 1187979)) (node (lf 11068532857727317475340) (lf 837755298235498524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 1117002666804428872) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 1044923081459761160) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 1008900883859898412) (lf 7969759143044550311974) (lf 10256777044239291965446)) (node (lf 1387172460461703204) (lf 105564659515436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 9150621008329054142554) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 6124985642184786214924) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 1053944576446644282) (lf 1071984267011932264) (lf 2080595991)) (node (lf 175926223028256) (lf 688180) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764448) (lf 972859991139221526) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211553) (lf 999900281742016524) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 7969741119849947774998) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 15033524320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 12482953274) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 693635708220506120) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140957193) (lf 1105931) (lf 7674593220167616217120) (lf 1140957193)) (node (lf 130303739076749) (lf 1116978477548601372) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 128649974693972) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 936839987327189000) (lf 2007219) (lf 2007219))) (node (node (lf 118759605141652) (lf 119852807651339) (lf 7969885243834116915238) (lf 118759605141652)) (node (lf 34638576050203) (lf 11543429164) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869909) (lf 136354743648356) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 7453160222693544607756) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 109960223162440) (lf 8560289168072744091736) (lf 8191210140627843104918)) (node (lf 869298094524989600) (lf 1053965465221333044) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007331) (lf 1103490771363348516) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 7674521155976508391444) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 8560181045397803286550) (lf 9740205138888510980100)) (node (lf 1333122667527847972) (lf 16644104312) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1663117) (lf 105558888316992) (lf 1663117) (lf 1663117)) (node (lf 131407546245323) (lf 747680004065902600) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 936845490254913676) (lf 85767544340491) (lf 6272640672762163413028) (lf 936845490254913676)) (node (lf 7449468967) (lf 837764092583641132) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254343) (lf 15435874388) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 104465953177608) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 9060384822) (lf 7674737340853250474026) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 128654404042796) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913153249393756454942) (lf 16443179016) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178765) (lf 7010483400919983849484) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 5772050443) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646725) (lf 1026926274868150326) (lf 1646725) (lf 1646725)) (node (lf 130307766132901) (lf 1103490772168654896) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359035) (lf 6493992585651732906004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9887652997285959254020) (lf 3342703) (lf 7453223280784909303834) (lf 9887652997285959254020)) (node (lf 129205167022243) (lf 85765531271196) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 15906726117) (lf 891797393312530440) (lf 15906726117) (lf 15906726117))) (node (node (lf 29139004465171) (lf 1116978478555529244) (lf 7969786163542802956324) (lf 29139004465171)) (node (lf 106114751766673) (lf 1026915279751790636) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 15301640278) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775325369) (lf 1044943972181000200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186381) (lf 128652189450294) (lf 891817192172601406) (lf 103914386186381)) (node (lf 34638576148511) (lf 981890277923356724) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555735073) (lf 747674512212148236) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 7674593209172499939340) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 119855827861590) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 119852807929910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726957799) (lf 1103500668712976446) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 7305766418486741418004) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2763b8809ca53700fc060929aa5fb015497e53438a1e16929a0c0dd091602ea99fc0dd267b123405d533b805e00940915299a53201ea99cc2e906114cde03392a2a66b01ac0388470a6671ffc3aa529780a201a494b9314a65b1e2c400476d813a4cb43b6530b87864c2a998c0dd265d203e450880ea65f01bc17180baa6230144988532d9142203c21d532b80a24caa947c09d251e0472995c05f000e0fba228c07108a14ca60398470a64f016c17280baa64306840329320a64b029c991c0b906094c86073832b25454c7e37491e68ed7102c252473d813a1cf43b5531d806e01ea3b9c09d0ee64c6e425887d0d214c660538308a62b11d402883c326294c5e028931588160fc2989c59b09714c46003805e8eeb1dd404e530f80a20472986c0a3016a0c12985c653087d4c2605a80af04814c1e3ac881aa60b1dac04e53038816128a442c8a7110a1ada980c57d09511fb643d87eca437027490d81cca5ff0a2c18052fd81ce067c033833f0656051496f92fb8f021e32941c015013a4a0c39f47bd90961ef2943c06f250d4be605c84b8a5ef15f423c91faa5eb205c25452f384020b1a403c7f1100d4bc61d48308a5334a6404e52ef808a0ab4976c20104494bae3b6809ca50b0cfc04e9285028947ee04e84a923f61daa974d2c907454b9e06a8300a5cb4a940e452e380a202fc03b805f25c31d643b152df81ce046a135c33f04d54b7629e84c10aae148a95bc05b256d4b6e05a92d0a5b3019c13552d785f60e8a95cc0fd25711f8645387e0a5ab014406381990392046c969c7810f414b460518308a58f035496352cf81b20c223b4c8210fe21da21fdc05d09160f1c1fd47678f7a212c3b352cd85ca0c2294fc06b01aa0ad494f52cb83d21692964c8950fed1d2e3a58820a58f0ad418252c585ca0902961c6f525831c6444988a711494afe12f92bd8fa21ece44087b2a57702340c952b989e204e23a7c74f10554ade172927aa56b49142c2483d914e20f2959c6e30dea0cc4129839c912b225c44a52b18ee60272412c8a710491f7e36b831106411d4e1ce87530fbd4abe0f183baa55b0c4418f52ab897e479a954c48f01751ee604e92830f711ede44f87b6a54f07e42f7823e8f53223c3d452a58f421d664478758a547014c04e928f02414a8645887de8ec322843b051e78d6e1c648f38882a53f0114047529d91421ee294dc19702ce027403c92998ed6227c3af5297900e1d2e04e874b0ee91dbe3b7809c9007223c40152958786139c1fb529380e2122405d5291a51e02723a2c74501391e064478780a51f1e04447876e8e8b1d143b8477d913e1df2946c21b15e14a2e178878f80b609023c1c87b0f1d1d163a2878302354a260cf811a8f1722843c5528784020a223ffc89f0ffd4a163c5928391421db2940c79d039549fe04e921ba4fe1e720aec06d02b91eae3c1887b0f551de64508778845f01bc11747ad80e2486a3a3c7470f5921be453886e845f0bb41424227844e0074117416180da03c40b0527f913e1daa93ec05b05e249ee0ff8240a4f301741e383fea4ef007c01982249147228c38c527580da05823eec4970b391d463a887dca4cf499c3ef52738412082c366524d86de154c926474f8e9e226a92ed25d0fbd49c644987cd914e1f323a6c8950e9a1fdc1ce473d8e7a49be40b84a48fe71b941f584ea8ea71d4c3f9526d8b0a1b5425e8853104e1342935c7f30faf22c43eb5269904a229c42847cf8f9e0e7c3a687f6a4cf22c43e552658642487e38c921f0f9d1bde36886f6a4c70c3c11c8330910f221c35b4827912e209a930c6eb0e65497e42088570fcd20ee458883aa4bb22c4448525b83c6169292cc4eb24af208c417c8b1105d49561af836106320a0a929c8970f9d49462a9808303c2063a927c20f05de0a0a926c1df0106063a8f6c6bb23d9492e1b78726a4930bb4140524785d60a0a922c895112e214a921c6d509ea12f4267524186be0d8c037820105da0a0a91fc20105560a0291ec38d06bd48ee0388491079e114291cd2391e12102477d523988263c342068ef8a46f0da41b152358146029c2b85233892e06ec2b8523186da1c9a209c413080e3bfa917c05d07f500060038005000211dc20384e107de0474916c805245721ec3c1522987fa18162fd86050d99489e0dd8122a44b02b40598034a4471b4c2ea92218e32218490fc8971151081610182050d99487602e849107f5486e2498450a433017438186ed0805485e5b1836918ad485624d80baa427153c2385211891a483e0d88570a41b11d42534845913e2112905c0a1015e07b2904c6890e4d481e36c86eb0e0d48162ca9203891a12e2900c30923ff02d40f651fd81b20ed418451fb913e205a8fcc5990e4d47de2c68726a3eb1c641ce88a5114e1fd28f9c6890d7a47c62a983710e4d47be35e91ed86de47ae2a98726a3d31c6441d91e79162228a330c66123cb0bbc14251e3840e0a028f0c6d10dea173c8efc89310bf229c42f51dd8d7a476e34491d98a9e1c9a8ebc53d0a4512be25784b70175475607c815aa3a71b1c361861b0c2a0bcc12051d1a3a2335427b8cf6a3a313ec2808cc0a39f1b4437186f6a39b1b4437b86a9063d472e388831706ee0d0a124c20705d609228e4c53d0e1e155c2608520a38f08e412f46f38da21bca8e2c3eb0835) (ReplayFast.packedGroup 6 0x4ffc80d81a721494ffe0d281a10352407a9fec1a30342415a99ec1b101b64cf29fdc05309ce22ac9168120a7f31df43af53f78db608aa9fac5bb0cd50e06169839b25621fbc1c053f38aa2064a9f8d33300bd3ec67d885ef1f4d4fbe17493ed891e1a829f5c06d0ad2159c05d802302b54fa629691d4a7cf0b9c18253e580ee4e6c0e553e3834a0cac08d53e181d606ac0b98158a72719fc9c953df82b2057407c8530a7bb037418253538b864d4a307c5170ae1182e01880ed01de100c1e9c60b0c1e1b321e8c3d307a21b32942c06705b24a123b8c06705b20cfc3b853db85ce0ea49e753d987661c9a9ebc3a7060d4f5617380d9075a0c029e9c4bf0a414f462ab81caa79f037418453af81b24eba9e6c42707f94f2e0b381c8a79311e440653c781460e5a9e2c5e10c914f0e1d78726a783208425453bf806e059c03c53bd8d0219c29ddd26b07394ee60b48078a76f06e417383a9072d4ed617483048f7301643dc53b3a716017a9d8c2e7259d4ebe1d68308a75b11ec40653ab837a0e5a9d4c3a905ce0c229d3c38b01754e9617381bd267d48560de9214a74716ec33853a181d2048a9cfc1cb273b01e49cdc7610f3d4e6694c83e2a72f125c201521585ea48529cac49708014e4e2db8670a7231dec3b1538fa60e128a9c6c497245d4c0601b80bf26014e2e3ab876100f14e261888342a70f4ab49338342a70b12f49b05383806608aa9c0c48b245d1dde3bb879d020e07249bfc31f0f9a1fd41ce537d884e48ba9bdc60108054de608e87ab047d1d0e08e922b0e850afe15f82bd0e4d4dde95088a2a6eb17943235373878e48ba9b8c4e702414a064069280a6df164425c536d837a15c29b5c84b0d1d4d7e9af8396a6d30f1c2015367804a08929b2c33d072d4d8e2f28402a6c31d243e5535f85ea1cc2162c0b9072d0b06162872305814d761e3842707c54d6e02280d3057a0614047534b8d021c9a9a0c5e107c54c8641a8876a63b039c0cb875f0eca1e243d1814503920cf41cc8396a62f1784113530f878e0f8a985c7bd04d94c1634182c6a60301dc3b3826ca5c71c643fd839ea54f153c0f65299879a0f2c36652978346203294ac47b094948e619887d70f9548a60319298a44f0174914476b81a21daa90cc47d252d09ae033826aa40311e498051d780d24c2a458c4870ac522be16e9320915b015c95348ab88fe4a52454c06325c5229e36c9218914b188491c48a181b2480244fc1992695225e02e9340911f0664987488b88ee4c5a443c06326392206024822488271054209487f80b2489a02fc05100bd196e386865a8cbb1c3432e46598e1a196232bc70d0cad148638785208ba31b4c2e845d38da6174a0a2c065028901ee031807a80ff018c03f426d80ce09b20a3c065028d0526032814887e7015c1f943f180ae0fc203bc06300ed10f6034843c87df015c1f743f780ae0fda1fac05707e908fe02a823e8243014c090411d80a6047208fc053023d046e029811a887701a421d407980c601e203ec06300f90c8e36b832286431b5c19043258dae0c92269c6d509a5135e36a84d689ab1b5426a44d18daa134218fc6d7063d09be033826e887f01a421f46f58da21bd21a1c7110685149638785248a471c3c291487d8e1e475a1a3c711068d0d1638883448df31b4437c44cf8daa133a2eac6d30ba9173636985cc8b9f1b4c2e7487b912e221a419c89710651f6e44b87da8f63225c3d84861912e218242bc8a711151f0e45387c28f2b229c3ca4741911e1d023bdc88f0ef5203644f93048e77227c39d47fd913e20323fdc7fd0ff51fa63fe87e88fab1ff43ea47c98ffa1f223dac7fd0f691e6e3fe879a90ab215c42a484190ae210241ac857106920ae42b882a9017215c405479990ae1e62439c88110e521ae440886a9013220440448639102218a3a4c8b10e9121a645888688fe31fc443f484d8fe22132410c7f11041212e425887c909321ec424483990f620e23d1c87b0f4516ce45085b28e7f228439f4719915e1c62446c8ad0e31222e4528718911322ac38c488391521c6235bc88d0d6d21de44586b690b7222435b474991061ada33ec8770cf916ce42d85b2802b1d2400a47438e8600523a0c74100291cfe39f80148e771cec00a528981ce014c9445355832e4d52962c05b25894ab636b92aca5bb1c3c96e524f80de493a923c06f248d49260379248a47f01bc91f470b8db21c2a902c0db2409178e36d85e2848b016c122424380b6090a123c05b048d0a260378288850301bc140428380de0a0a142c06f0509478e03791e2850f01bc14347038db21c0a330c06f0cc10ff602e83fc82470164091408f80d6023a382c6d90e091c2636c87088e0f1b6438351d580da47520adc06d02b50566036815882bf01b40af43ff80ba0ffa200c05d080148761e7921c8493016c12453598d0a1c9a9abc28b04494d5603280e502ca05129a9c5c100691f163e8818b91021f120c4c18b0e4a06229a8c68905854d3e1b691daa5a7068496f92d303914b7e0d0805506564b7a908c5952421100e02e8402a69b1e043f547ef90961fba40ac7f110291e2644f87888483016c0178240a697038c08d534981aa0c229a3c06d036e4cfa9a2c581094549ee02d927aa3cb07fc179878e8f7306b405d47718f7209ba28fc06f23c9146628f851923cd)) (q (ReplayFast.packedGroup 6 0x39dc13290af12fe3d1273bc0ab00561e3c037806d2106423c1288e76929b43c40f4894c9f1b09341258ec89edb0a441468f8c92ff01c400c806f005625d6114939314b525361d883ab076a02ac015878f051601c4035801900de08947b6892d12fe0cfc4a6939312923d6a496c7110da225d4a71892d0a8a085c513d21f255925fe145801900560894037902f12921b6c9ac48f7a6ee0ce453190f1144e3f0c47b88fd29ca35d24a0d02f1282233247bc8f7129b09944bf8217129923de34088f692ff25fc37194df0dee253487bc8930f9a4ab283ed0af044a3d127e8c295060a423a7e1c06b00de01b41d78fd11f8641f4857c06b00da0a441468f4a9f870e941d78f6d29ca3f0c6ba4fd1874a0ebc7b6828b003200ac1128f45128253947e1c33f1ebd3db6145801900560894055878f00d601bc46688c9042e3d14817833f1eb73db414790f6944f43c447e828b003200ac7ad8225075e0e94878807100de3f0ca728d751ebe289c19f939312923d127e1c28b003200ac11281431f863d124a4c217043225227e1c21712a53da61328da69eb743c447b94e511fa35d4132868114b5368e2d585ce944f35d41328a269b1b01c40368d8c944f01c40368a271b1b159c29a4d7580de3f0c6ba816702d23f426bacfc300d601bc79081651eb52506035806f1ed2059c85748f780e20064037802b00da1c9c35e86bb29ca4fdc29b867111ee35d44a08d8d144d23de00c802b27ee01bc46488f71b1b085c1328db69aeb01ac03681431aea36340b58da2a9f753ec47b54398aa2078c0c754078a861b44280888d110620aca1c50f1815a02ac054802100da076ca03502fa1e240bc19590deaa1f12fc268496f89a212fc4b7550d89a2542e19095098faa20b283ecf49052a423a7a2c06b00de01b47a2907b051e41f27dbd06b06563edc80b816b1e6d4dde0548029024517e62fc86cca0d701ac036906b1f8205ac7a34da78e2201bc03683471b4e4ddaa83c36d00d60064037802b246254169fb82c88fcb19e413283470cb221cc3f255039112218c2e64fc380d601bc0368f4920da05ac7e155018156027c18454ff803200ac115542ba8561962a7ec33329d753ac37a54fb8286289aa76c71110ad241648286791299533652d8679124d531e38894c69f8f292c33b8a5a9ebf01ac0368f5f1f8d41c637194ec9ebf53347ea81691ebd3f1e7e39070a9f30adc18254cf8faa533aa7bc8ed11c253d629e84bf0a0253ce8e794f1912653be41284cea9db0ccc37b94eb8ea22272a71c07100de19e433d94e312fd53a625c8470a9cf0c4493254e58052006408852e1806e017c9708886a9c74e4c4bc54e193ce140450d54df93e6140451c54dd92c614044ba54db80d601b42a894d983ba063aa6bc74f09a124be081892e9eab05ac0b28f54a9ab02ac04f8304a87f50fc44154d3a8b6133aa68c70f10ad533e44e86f49f8f3f1c0b58f4ea99b05940b38f26a9830b94a6054cb8d4a1ac427554c98dae1f3442b82990649531e33c826511464a841a154c5841a083c36654c380ce0b3c95854c183fe090aa5fc05503e21cea9e6c3c7279952f606c83b5060152ee24083c30bde0fdaa5cc0e7251d52de034847f101952d612e9138a9670b740d4876ea963030c0668e229e1715ec2c08f0aa95f06d41ac8158a95b0364a55c1af017552a61da8302a94f0364a52c1b10175528e24c8400a9430b8c182549f85c60a8ca4ec2010501526e3888341110947361cf87f50fee1f3444a91cca93318bc65854978c52188c6565495a3be1bd2a49c5ab0ba55246a4180bb00da0d8aa47d2c1239d4fc69f883eea91b036c0698f2ca91700dc03c54898a3a10ea3b3c1f900ee1d9c96c4145833e039c0a2548785ce0e5a983d3070949521642a888ca90701bc17680baa9031a04336547f81c6039c78c41878b1e061c0f6547d81ee49d2a3dc73f0ead4a3e029928ea5f7038c0b4819f028a4bec08e5479809a51de2f0822aa8eb0bfc1b68689010a0b1aa39c1b328e303c4091529183324a4408f546f836a0d6417683968617209426b430386160294181546da4a61fda95dc553257551ae5e78631178951a62d485cea8cf12f427984d0a8cb14442a8859ea8c703ac0ac523f85de48faa30c3390e0d517e187945d8faa0c7aa2dc82b11195166412885f0b9a1ac426754578a9602340a98190a8ab140437b5453904e133aa28c7e324a61f7aa27c279246d513627b944309a1512e2db866aa893152c2258530a88f15340a98532a88b16e401a54439056510644d86f6a87f209c268543d8cf21972a1dc8930ded50e644a84d10d4e1bdaa09c545282550de28084cea86b1b0c298543386d21c9aa06c53f28194b26964839e83c307840e880ba82df040c0b754318f920a7aa17c4f70ded50b627b9416a85721cc444542986ea0e7aa13d2a10f25509613c866ca84704cc0c654218e321a8c37b541fa5821bcaa0ec27906b9506e1888346a8330804141540f80d2019ca075417a5821bdaa0ac72d06bd504e032806302db07140b65411a5ba20fc44a86f6a81f16ac32e540d897e1492a05c06b01a602eaa04c01b0449501e2a9924d06de02ec035818ea80b152c29b5403878e109491754018be221ac42d539b83924e6c03b53ff867e0e1a9fec3c908a14296024822aa037406c0cf93fca037) (q (ReplayFast.packedGroup 6 0x16c121802b0175280e449885f0b9927ce1b3872693d71bbc39849e78b5617324f0c6a70d5254324e8c5510b41261639192ae92c716dc9c9923f0cd5249e2db82730cd921a61b88689011a0b1a150c67b04320bec150470b80e201bc9d143378e16269403a8337124d17ce36b8a26866f1c441b6807100de2614528831704721b9c4b18a4b0da60cdc2d486830cde1a2ca008a15097a27ea19bca4b14a23f1c19b885d1e8a51a219bca5114b616b405680ab0d42292c36986e704721f5c43487490be649841ba833709ca28524b1c06b00de1a1c16382c912a60bdc10892bf2559249e055802b0f1e0d04056807100de249c32093930d4226145288a5b0472251688e91310ca644ea493c70b015600ac3c78341130a294411c91388e17249c310834114a218ac3168a6313b2144c38549278dde18844d2807506da0d04035806f0e0a298c4c286e30c62292c34382c912a6084495687d513f6285444e942e922b1bb438245879106494c18f4075934a0d042c3891500e9247e34283e2922b1bac288870680eb01d453148ed8b5a479a472c3750e65161e03a858714c5238610c85d48b0f161c47088e506de1b643888a0713c2245448f85430daa01ac03688ed053212fc0e08a030a9a063a48fc34109e2481a48ac67523d523b62a186d500d601b414c888d038220ac0c480fd09a123962c388e511c2161c1a08963015a02a40368a030ae223b2470c07100da1554470854b0a6923862c383410dd6238448a807100de00b400c8a0f124e4e4c1f1491594062454037806d04ca23940a1909091c3154c1a086eb1289231616b880c8b0f23141b78341015a02a404f86eb0b0e15c439881db276a0efa2c3c36f00d601b42a68586918b1bac1a080ad0152258c2b8806d118a23844f589d113cd23b60a190a2918b0d044c28963118a1c1c27880ad015215c418b84bd123e27cc4768a1b0a8e050c39a8375068a514c3f149f38aae28aa48fc06b1f3e027c037915b051e45a49da8730923700ac3c748c5815a02a42b8806d123e231448d89d18286155c851496386821bac2a589458e0a1c1c219802d00320f8c056809f00e201ac34294e8924f144c38348fd863a1b3214cd4850b0901d64c2892700ea0d0414c88fd128a27ec1328679062e01ac03785471b4e258c7c2816703d243124b1c6790a8e1b44388885711261b8ca178a06928b249c03a829911fa1b44388807100de27444f58a390a8e4e4c519867b0e321f544b1894493a328fc4e88e7713e5274603a8299147e23f438885471e9e1b8c36894cd10ae224c37b84f10a0627440f48f5b896216927a7ca3f1cef01c4037939300d600b400c86811ced3cde3458736947f249c03a82990a9e14ec39083170dc61b44388807100de23b44f5854b143612fc0a18a3f14724e4c3388a330b4e19ec8f34a3f862e19e47b4496f90ee25a641584ce8533253451f4075924e01d414c4963843e4ab214cd0f1053124162a9847085330d0448286e30da21c44035806f11c2150c28088c90dee224c3e68857255a0a641498f84920b15cc368871100d601b4a7188cd06de53744b18543111a20ac0ed818f0312153407e896e8b0f076c0c74075920a258c4828545124e1b44388834126ee01d433d88571126473c27d89e086ff15c439b40758dc61514368871100e201ac030806f00da25a4446885710aa224c37b84fb00ea283c9c98a0a80eb0c5c2a28265298e42448218f8522b20dfc1be807502ce52e423a847f0b0d25a6038806f0cf2292c9c989f2920b151449386d10e220d04280890512d21b8c37b889310ae19ec52549698a02151436894e310ae224c37b86e112d124162a285011e6e20ac0b1871100d600a400c89050206044426886a70dee3c94a648892920b01c403793930a0215143688711130a473c449890510ad3cde3688711113622348e794e29b1b3f4c7e281671e4923de2a48d8c86834ddc19c8a630682269447b89269cef11c425883e29aeb0c843ea889d0ded23de73b80ab00561e3c1da83a906da01ac03789850dc623dc6ba8687059208444a992ad1e6e1b6c39387d511fa154444e89fb28aa28fa79bc16329c935d61d483b511ee0db4035806f0056292c8528f37059123de035806d031223f46ba8f5f067e23da79bc6e30cea1a0c52d8f371e8b086c4a94f378b5618c48f04e7786da01ac03782c705821a1ca7f4e618b9e25fe43187d092eb0c3c1904341868226924a6c36f00d601b4a1c494189021dca1a0d37721e20d04015828b003208944ba80ab00561e3c145806f21be25044a690ee928301b4037907b015600ac3c783a9297a25024bac0ab00561e3c145809f00de25d44bf8eb304ae0c1488d497f815601ac037824d1f1a398471483a9297a3b34746832b02ce23324bac28b0156027c035806f00da3f447a4494d84a23a8a4a4c63114950d06055828b013e0c141a0492d9e6e3d1c1958f4e91ef01ac0368fb71ebd0d0613288f70672298c015828b00e200640378341215e25d47a243418e4a43c44a683bb04ca1c84038806f00da0d044bf93930cde19c439786c70a72153c4a48e7711263d6c49688cc9eb71b8c37b94e1028653da73bc7cd063e254a4bfc54b29f52536145806b003200ac1d5894d067e3db41128f5a929b0a2c00c802b20f923de9bb833914c60a2c47b83b5129a) (ReplayFast.packedGroup 6 0x38824d5c21f0cf61752427c079272204223f9c06300d238b422f8ee28a1322f49474117909e14243f981170e0226ac05880a100ba016c4e4912f061243124e4c4050162028402d8027002e102c75b83e30bc20c2483e49ab8a12144c4ea48bb80ba3b842048eea8dff017472b84091c99161e2a185848aff017402c8e71081239a21bdc05d1d3e102474a41178fe626dc42781171e2a02cc05785090ae2282409a81330fe628ec2a5837b080a12742bf8a570a96009c00b844b07c64e4c23885b725de178a2bfc68114ad0dee20286d9004e005c1bd891f0e4d0dee38680b10142005c012837b0602089490f894f1302248c2bf86d7061e085c33c858686f702c4057836906e20e5c4a789f71302268447c8377038a040c7ea411794121fcc284884f0dfe144c4d589c912ba270449989bf097a1ba41878543117613c40278027002e0f8c26790f1104620b441289cb0fae20bc3ea8851047213ac276831f06421614198847707da046408b80410426033c1bd9282a4af0dac95747f386721fcc504c6eb0e09272e28989ca8fe7142428989d524ae18dc50480fd13ee142427887f2a4af14242898027002e0f8a470c67b11c128262848513141214242788027002e49b41f1863713ee1fce51d8a4d1422150c25e87f324ae519a936ca090a1213c402c89c9137e04dc2a189c1038249b246cc9bf02062362504c50929f64cac2898027002e2822995c059026e076c2848513109e017402d912f08164cac4df54fb8a12144c02d8027002e3adc504ca0907c546ce01380170bba0f8a78ac05d1e2a46cc20b8efc9e2b102c2048f14a9cb08aca42c6870e4d1426284884f240e1bac19c94850e0552f625e84cea90b017402d8017004a52f4a42840b227e2824126822b221d521605880a100b6005c0128ec1141208aca4254bd8162028402d8017004a539411594bd1d825216757824b2909539631e89d4a97b02c4050805b002e009411594e521d6095ca5e54e5816202841268251061243faa00c63b086d14262848a478672481a284c84f093a01742848a47086e18eca00537f861e4dfa523c509109e02c4050805d002e0094523822b13aa101c20a8ea904960c2476a4a4780ba2824209895d0472272c37690f0941318dca004509909e02c40508027002e14245238a090dd61c0ca7d83e30bc25392a7dc0b10142005c012863d0456539618494f69413127402e94df086e18f4504894309e624ea504c017004a08ac05080b10612016c02c94e5206e43842708a08a9cb016c02c8257142240b6270902c948f1bac3818a470c7a537a523c05b002e00941158ea1129e086c5234509909e127437880b10142017402d8059002e0094a7284370c7a08ac18494f70a12470c72f4509a9ee11dca66805b00b2032ca7d902d09c2142441c902ea9f7016c02c8257007640dc02f84e10eb620e428454f780ba016c75d90e5a1ca095c89154e5909e26fca66c05d00b6101c20a8eba909f213ca6689f6a1d3016c75f90e904ae449aa6fc9d509fe28eaa66ca3b09e62842504c21b141151569b0831ea803260411c8a4c909f1bac4278703280202c40508017004a533431e83090456537ca2a94e38496093476d54e192fe0c7aa6fc05b0862451aa2aceaf222a0944a2a54dd80ba3c4c2f78efaa99b02cc05880a100b60c2425c8f09228e45de1289176a8ab02c400b8025279e515411590fea97b0c24894548586123b6aa2ac0b301425152a31c9f10472257aa2ac63d097145ee9e7917aa8030ce4a0054538d021a82a1cc05d00b23c3c73784e11df950be31e822aa803213c90353a3941a08e44b251c389c228428dad1c3236617a48da51c38bd617bc8e1532b91b2040c4995321873248fa95fc24b1db94aee1b892baa55f15340a9818ca4e73a2c1298e8ea47f02c40508308a43f016c90f8fb71d3d487e02d91eb1d16093c74451eb84aa097485c5169871a458e1b383baa2b7153439351599ff2391c12a8fe8a23754243ef511780b6445c88d90e904aa3ab288dc05b049e096c75f511780b63c34857d149049a445a83ecea704963b424dac05b1d6e448412b90e29297094412690f4909f144c42790af20f9213e28986eb09e202cc05880a100b61c0419c884f09720c2475f914904ba449a427c9b5129608e44ae897112ca213c4af49b5816602c40508017004a43c411584b9061226d488b90fd04ba3ab24dac24f049a3c324a5ca3513e225ec4da894b0a860c3c2c1885110a621643e688330ff60c7c125839d141a12f4374832b09d943c602e805b21df16d430d50af816602bc2b886d9014242bc25c8ee501620284128824d22ce4414184830506da0adc86fc54b0e4d431602e8ee104a2458a857c0b30142016c25c9132a123005c012822aa11f1b9499087f2909f150c25e87f30b0620bc427507da32a41ee05980a10971410e38f9504a05f1d6c402840b26553f4e1b4835e9fa315340c94fc5a44a0ff27e1c49907f93ede8638251218514b629692749f1b49cc3c74f85811e3db61b591ea9ed314740a44f4f833e039c0904f4581a605d404743d787ae1b326d3c2d7047d296e07a8122949705f4a314a3f89a2209c3fb4a3983d612d42d04a3386e2063c9f980eb24e928ae37086e31811289e0a084390a69286e0f089d0942b22244398656941f01640f48138940f)))) (q (q (ReplayFast.packedGroup 6 0x3b6c7478e631dae38ac73c84e108fa030445748b587320bdc45a836d059522d672994b10162017402c804f004a0a0445a90cb219a46b47548e5d1d123aac0cc918f08fa49fa8d6c05b00b200fc03d87650f46092c7458e5f231f06640e650cd80b60b441678eb2a197016c712824b1c4d394e058802505160a048658e25051a38a2491c02509d2546420294fb08ce11a42299009054a162c2ca80b100ba01649e791f71ca60da48c789231422433414a8ea91cba138475751a9a99e25d28c7c05d00b601640278ed51d6a3b6c7478e631dae38ac0cc84e100d211f406086911da60d341a58e791d920b5ca5c4e5389d21014a7d846720120a942c591f701624f3c012951908d2008c00b811106e20a044918e531422432c866c05d00b238dc71884e11c3d432e14782951d45394e7158ea505223b222c5d43914210a9680484e91ca60a942c8858a854b394c27482a50b1704cc77442a589d2402472990cb231e0ca420280b10142016c2c9858b219a04cc75b8d5f1d22247c39391a905ae0b741688ecb1dbe3b4415293d6a35310143f9805b1d6e3bac9a08ea7019e0164732819908ee02c4050804f101a1e740e6839904960c2476851958162028418250cd89d2394c866518f881243360998ee4a197394c274805d02663b8280ac53f2a1d394e80484e9080a017402d8e530b2204cc80a9185202744cc20891972682404a80ac40500ba016c2058417231644bc9a0824d2205247e0138017123d3e7e865840b2191394e729813302624332729c05d1ca604cc8c44e53880a102c80a8597018e016c02c804f004e005c1f186db0d0a114c234872702664cac851913720a6463c7cf80e7033e394a80ac1332329404e1269104a0130ca451d4ff191261f344ba4fe5865646827f0d519049a3f827f1c05d00b644fca66913c9fc3443c20a910c9cb3396420a8417236139668d48419235913a6274805d1c9a396480284172016016c7f6840526823d861268fe0861714fc18588929cb30174274900900b2396472ac40520f513a620280b3014213a42058411081e3954809901126de405272ac4e9080a395483d840b1ec242447f14f6180b609347f74e55880a13a4205805b1caa544402c8e598b22165409c4e5580b63fc49a0824d1fc9394e23e8e4b82ce3d820fec05b1c8a02c405082dd05a2392c9788e4683f707f40fd874894631bcc3a488908dff394c2038e5089d3395402c8e3d1c920ca42748e41026a394c20384e11ca2165450244e980b6391472a80591c7a101402e8027002e070409c84f1272216442888e510dfe10241f185d7146239642f784e91e2b1bbc30f4a319a9a01640e081390b16164472884050dfe46cc3938027002e0f8c2eb80cf081211dc28884f11c7a39240118f1507d613a4518856709913c5602d8e4500b238f402788bd0d221cbc72544e994a627c450684e509d2134c51bc74f0de528c66a685ff1e2a1b3230ec5a70bae16ec5188a370cee1732194c405016602842b9868f0c3a0ca4a91c4b91ca15486402880324561dbc004811c865315cc08b83290d1e187420280b30142548425c8ee4aa4304cc30e80b30142101434784b91e11547e2da85e2a57f4afc762480b9016226aa89c8ff038a26eaa6ec0b10142192434383048c3b1874a89813329b9545e40787a6aa27545c20795130c3a1a3c20280b30142016c01284b92a3b451ca8c951b849a4452a8cc5e12149545e08b83290d1e101405980a100ba5462a89c61d29ba1a3c20280b301420174a899517083204cca8cc4b92351545e08b832900ba04cc8d85513881e104430e94dd0d1e101405980a1026612e48dd461d8d1e101405980a12a26187420895158972404230ec68f080a02cc050805d2a29186630e86c10c31545625c9004aa271a3c202907b00b654467f79341049a3f8aa7dc027002e1b6c1f154dd8d1e101405980a129ba12e47fe54dda9f604c4347840501660284a6e811706515416a828419081e462aa82d1870822466aa7dc059272204f2a6ec4b923254e46202926ca683009c00b9340936b252c4da532b8046005c0be81108d1f1a3c02e92af25df3b8420b805d1dc2462c948c05b225e093488190918bc24242839c5e1056a08a27b0c063006e01e43b1875f0f02203411b811a909f05ac427468f847a101408b92af0a2a1a3a7a8cf5120e605a47b04f5182d605947a8468f882e1054202805d00b6009c00b91b1227e1a3c1f1508f889619aa6b3c2b906011a4619582dd25211a3e2f084a1849a443a11ec117047a0ca628284f9142d08f6957805d1dfa22fc6b1805b1d76359c02c8e69093e128405980af009e3bec09981351c9a3a540718199265615c428b92ef0e8a1dbc975877506520cac40787f11dde1cbc780868f0d2216b411e908f09861d0421d803d1dee117c71852ef80b601749778ebaa657017402c8e690332038c02d8ebb251e4bbe16f82dd1e021cbc77752af822e101c2048a5f0df2224c41289f70a86490c508526d822e145290fc3c3087543c60cf94b8a18b02bc011815b1eda49d283ec4bf099e208c41d92a10a4605949aa81c906f20d0a7eac111026d3c560118025063a0d9c19d4f1380b63b040278f1329ba0b7c3b94e3f912638863e6831e94af086c95649cb9392390470e81671c7d27264e48e2302d239ca4e4c16b02ca) (q (ReplayFast.packedGroup 6 0x39ee20294fb20f61c0473d8ff729ba3a6c7b0d3c3247d3a6e02d8fef00b23efc057804f0046154c2a5813502b63f644ff8fca9cf7016c1288fee9c9b02cc05095149c8302cc050952283fb0a941c08483061613a420581fd0afa39020fece4d03fa016471e81a7009e1d2c0678e41826a39023a5c74b094d393603180691c3a117c7274381861613a402e83811cf6401402e8e4d082e402c380805b1fda101432485e11ec13a461d4923e9cf70c2c09984e89ca709948e54e4b8e9e1be21c0c30b09d20a942028e550266165c02e94fb08ce1c9c2cd83811fad2866057802324ea0dac0ad438180ba393402c8fbd018e069c02d8fed0ae61554057804f08a611a48018f2900d211fc01b89ff1f920e049ef8163273d0e0602e8e4d018e01647de805b1fda02c4050804f067a0d9c1b4834d060e3ffc7fa832b070127fe0638e4a86171014a7d84e9054a02cc050805d00b22864729846708a611a41858ffb209e460c7cc81a708fe27fc25c4e498faa0c924ffc05d1dc202fc02d912f00b2413c027859b21921c9c9958e4b21410c2e729840508a6119c50c94fb054a155402c830b1c92399477184e70e4e4cac73d85350a3a27fa185c2a51ca6101450c84e90aaa02cc050805908223a4474d905509ce0c2c25c4e9b9d2210447298405143213a4152855500b601649a0907b0616139c81c824d20650c2e229846729f613c4393932b0a2214d44ee8a1713fe0c2c37c4e919ca6101427480b30142016425c859b026d394e202805b1ca63a448098ee49d230a947298a1909d215542058e4902623a442be85a100b240247324e5380ba461402e92ee94331014a7d84e9054a0174390854f08ca152c22d90c51d36394c7fd91852306428428e8131143215f48644e9b8e4253ec2a590c508b611942a78ee51c923b8c73d851d026228642be8e909ca7005c2a984650046102c0888ffc8dff1b8437b44e98dfe11942744e4b81ce392a37fc2a50aaa0174012858b0dfe401c0978e9b1ca63f8c7f08e589d371554803812f080a3a6ca6f84db13b93a6e250805b004a3a6c205951ca00f04bc2d14f0b84a245ba274c4e9054a01647859007081e40ec86b911184a2412a86bc2a5117a401a81dc05b00b222f481f5007854a017402d805921ae44fc803903aa1af13a4785805d00b2435c1289046a1af0a94274805d21ae401c8b850d784a23c2a807c6f524e20c82785c2a500ba01647858efb117a39b2785c2a500ba01647858e69200f13745084f0b89b62842274c4e90dfe101405880a129f64f3c233923106091bfe02e86ff1e16401c20a90049e17103c205900e8dff017437f8e4c89d30a942748f0b0b160ebc91f4f0b8e3e1c8c2aa8405016602c405084b90b3e4f649e744e989d2162c20280b3014212e42c5840500b253ec23391f90279162e02e858b1e16103c20591929e17461c20a91848943017419488a50942101c78644e989d20a9245ec4e7142113a620294fb0aaa1c9c097859f09d248fa194c40f065113a6202907b07523c2c45e8e9b080e0ce4a6e84e89d37016474d8f091cda15f4804c4e7140922f6241805b00b2013c205840f21ae451c83191a5018e139c45e86909e17101483d805d1ca6396419c94dc9ca7155402e80591d2a3bec7858e6909ba2812274c40d081e3c32250c05d114a3c42194c40b082246ea152c0b109d2402415283290942102c207854f1ca644448c991fd0b494446202840f0a9e53ec02c84670e4e444409e80b11169394e15283290942103c208805b1ca64534128917c9ca713a415283290942103c02d80251ca644a4a8c824d21fd394e27482a506521284207805b004a394ca8c825721d544462ca812f2331432e4bf85d49ca70944194488188ce1c9a250c4e920120a94194805d0942220420a8e532309220602e8e53230d1286152832900ba016c440913f094209548d844a1854a017444084e90652016c89f80252a321282440d00909d20a9419490cb0b2a016409e83290832402427482a52196163402e91ad1c16119c393805d00b645041268881222146be9048304a35b101480484e9054a0ca4865858d004a53eca8c8467231f463c8d5c2f704a253da8c7c72700ba016c8d583af231d46ae02e805b247e463e891917b849a43e2865c05d235e462420a91ab08ca04bc2cf4edda2f646e2194c2a5201213a4194858b1ca7153c09785a48b1701747708ee7080e3b92194d009054a162c02c8595065204f2525ce7f12470da40ac48b5875e4f3a194d00909d20a942c5840508ce53ec8fb83291103008c00b802511020dc40884329865213a480482a50b16114c2348467080a53ec49188b501620284525830900ba394a525d009054a162c229846908ce1014a7d892323ee165405880af0142292c1b593eb1db9292e23484e9015e1014a7d846720120a942c591f71496248c22985951db93c1e37587029dbb016ca58804f1e0e3b747608e9b1e0a38dc7578e8505a201a423e929a9e0f017402d8ebb04963aa276ec05b00b210347388ec51d3e3c1c74384e105a20664034847d297122d62ca858d13e63b7445a858d004a48c44404edd80ba47dc1d78e539dba3b542068eda92471014a7d846708d2114c80484e9054a162c2ca858d065202bc02e805b00b20094a8c892313e622d48fb83a5075e292c7698ed51d6a) (ReplayFast.packedGroup 6 0x3bee126910c86a701fc02e805b12460d4c7bd8efb1e7b09447c74efd816202bc1a683969df7016c02e8f7b0e4a1c7c39180b101424f0c180824d05663dba24fc1fd01fa016409b435383fa05ac491891d0e4601fc01c80af00ba008c77c8ef71df605641b483531182127c8af4efb80b6017489e80b101420dc41b78251060245ba77cc199018e02c405093e511d60a2c1b78d67860238f40c2491d83fa017402c904f20b23cf477b891c924702bc0508023002e05fc491808e923b1c8c058805d00b200940b588eb06d60dc4140891d208a127e1478291093d05de0bb819900b201740ce905d03fa03f472a8591027105de20280b3014205dc25c479f8f02038c44f82350e811a462a988e6893f1c9438f805d1c7a38c487c441b816202846b34185a35601748bd94f682ef127c23481fd093a03f402c818527e605dc09c84f10a22238c47f86e10c6a1bcc44c88090835061603f81fd018e00e43cf8761030a01e43484e3d802e4d9a718c0b10142292e9e183008d231c9438f872300ba02c402d8f991ef609443488f8e830b02c405780a100ba016c011816302d63d447bd815904a20d9c1b48184893f15cc03f81fd018e02c405780a100ba008c0e581cd02c605ac1cc84691ea205640bb8369069a3e8c1cd818586023e3a0bbc0af02c6008c02e81fd08d23d440ad854902d6119c02e8d870e4d01fe02e81fd0162028402c8d651dc239a4071818500fe3bec0bb8e95033204743c087a1093e3bf477c8597149603040668e311daa38f423593c31acd292e2cb857300ba016473481991aca072c525816b1c7a38c277ec57300ba0164734819901c604743c087a11aca028400b80cf0396292c0b1816b1c62476c047449f80ba016473481fd1dc206140bb8e950332038c08e87810f42101483d8ef9019e3bdc0e5816302d6127c7184ef78afa1a3a24fc05d0142005c047828b093e3bdc767449f819e017402c8e690332038c08e87810f421dfc94e805b1d7602bc011806705ae07e494792d9093e0cf40e5815902ca39fa77bc0a1002e023c02d805d1d7627fc1538ea91c83092c76a42b182d60ac24ffc0a1002e0ab4047441f80ce07e439f4387807a0ac6060807882ef017403f81351df501fe20280af0142277427f85031c82107c03f854f03da0ce4520407f923e01746b2872700ba016473480e300b63aec057802307623fbc08e87850fde01fc73f815902ee0cf477782dd06560e1a03fc05d00b239a4071811d0efe1d8400b805b1d760284032807f1c62117c234808f1dee3be415882b908ea3b544ff80d1297101fe01e92fb02d201fc19e828b06e5390620289dd00ba13fc02c8e6901c6154c7208efd00ba38c407e8e95032603045254efd83ba537a720c405002e154c48f805b00ba3aec02c8e691aca117c234808d1dee3be403484751ec23b5416880d1251e06640cf8e951e8a39fa20fc059257106160fe805d00b239a4071805b1d763b846b28405015e028401180171c82107c7f08efb09ba13d477e854f0b4a3efc3918ff51dde4f8c3bf8779030a3fdc73f8a1902b214bc1b48f8524253fde02e80591cd2038c02d8ebb27c61dfc3bc8185253a0b7405080171fee38c49ad808f05623aa41458ecf03e209aa7fbc03d02d204220c2c05d00b239a40718163030a042401e8e309feb0ec402e80b1015e05dc73f83970e46017402c8e6901c635940508017067a0da47c28e31007a05a40a281090ef61e320bbc0af004605da7f7c05d00b239a40578023034a067c7778e7f02ef05dc1a681589f7f153c02e8d651f7d3f8602e8e411dc204d42a781fd00ba3b8472085731d2a107c77c80cf149635942028fbf923e1c9a525c05d00b239a40cc80e300b63aec05880af1496072c3d0879f0f021e2c9f18eef074a0e5c19e834d26aa39fa525c05d02d638c405780a100ba008c00b816302ca292c0474e9b82d64e7a727c017004a0afc112441f9c8207f407e841f1c9e144402e8eff0c6a297a727ce4f00b204e220fc1fd00b2390472780fd0272188402e849d1dc213c4380841f1012226437c8a5e9c9f017402c8e690b2a166c77e84dd1df5390620280b3014212e402e8ef91dc201647348e411df604d474a880b901615f451d480b8d1e28ea20ec6f310161072720c4dd09f213f408b8a409c7b11ac39349ff85a227fa2b0c84d0ac127fe16b8ec88d234f0c9e744e9852a01ea210c59b20f50c2e44c86f883fb0c2c274813303f90e0602c819d034e396a152c05b1d7e033c74541fd854a0e04241830b080a53ec2748555016202bc050805b009e07f4720854f1c7a069c27384211c9e10448088ff308ce114c234859b201a3ccc7ed872700d202fc4ff82510d223f347fc9001069a4f0c18392bb27bd393e27381a70ae6120c02d804f1ca2391472b84530bd6393c455880510921582210c2a5070213a418581fd1c8238f427384f10c421c0474d84211012226437c8a169d3713a41858e9b1c813ef678f8fbb84a23c8a74dc40529f6153c3808e4d080a19242f08e9b00b63ee612882571fb93a6e02d8fe91cf709347ef4e4da9ba3d8271ec54f080a53ec05880591f7e119c3938e3d116a3eea71ec0591c7a016c1288fb89c8307f4152838109060c2c20294fb09d2016c02c8e410822393483d8fbf1fde069c73d8f2d08da11bc7b082511fed))) (q (ReplayFast.packedGroup 6 0x7f40718f0908ee162c05980b1015e028402781ed02c618743f98ef506a60e5c19e8179013a4a3c3c184e72872051490781531d0905e611985091e1205e40d38119047a28120bcc23300fe14242508f0903fa038c23b858b06a61fcc05780a103da187445d81c11ada016c7608405009e1d140d3819f047a045c74289b3148205e472689431db6092c8e648bb80b63b0405882d1109b47f476d43539ada03140688e371db60d4c2378f608fe7016c1978ec08c3b018c0328e3702ea3a122c5c05b1d82013c1da83ab1db63bd416880d1065606944ff450980fe07f420280b3014212e407180af004615cc2ca8f0f034e120c27381770f0e077442688e30aba145c0ad8e8502d2147471b84591e09127e76f832f86562602119c07f03fa016400b802504663994071891d1dca11dc45d832f034e139c2848ed1093e00f40208e2d20e63a9a24fc58b046610140fe80591cca038c48e8ee500fe11dc19781a709ce142476889b50efe1d8424f88bb00b63adc6af80b10142013c48f93411d4e07c439f83c31dc6116c22f93d91c5a031497f807a8b1708cc3f9450980b2399402d8eb705a20344284432f893e08cc03f891d1dca22ec204858b09e23ba42c992af12e2045c5208ee900b2399402d8eb700ba0cac1978edf0de6224c397872d10be3bb42f78a350c3a187a4dac49f046601fc48e8ee5117610242c584f103fa016473280e300b63adc02e93e31dbe05dc7748593255e045c520872f0e5a3bb42f78a350c3e1874431897111320cbc379423b807a018c0718199056203043b1875f0f021d04406823b02351e7e2cd813a846708cc06480bf00fe102c3cf916708d23e2a3cfc233018e02fc03f840f080a02cc050879f097211a47ae859b1f391e7e02e807f081608cc05f8f9b018e3e7c6f780b101420c2418283b3057611b4393423380fe1044205805b046644cc8cb824d21224412119c4050466108484889b48843119ca7d80b101424f3c1828465246108ce03f84110466114c8c8423380fe10440fe805b227209448b5824d220e016482a80e300ba541401c8405009e01a423e83c304661dfc21090cf113e06643cf82370edd08ce02c905500b644e405880a1009e1cfc20f8235046645743a282a30332069418090cf075a460248ec49f080a02cc050931303fa03f40c2c059027505de0d384e7023901fe48e807f00ba06140bb8405016602846ce918b082e4c4c8c24d9d80ba0614948807e93ff22dc3a2491d83fa01640c280fd027506160bb807f00ba1d9c4ff818522e210648b9805d00b6448c126909121f106164ff817700fe017402d8185123a10646b3c251228106163b39091030927fe09a8176923b017402d8251227d1d9e1da923e86a702bc0508553254d05de03f817700ba016c85e8405049a0954859934121a905de0bb83530ecd20d641084a68ecf01fc02e805b123a01fc202805d00b6105c0c2876704a24d048a0476780ba4d048b94353893e1d9c0fe80fd016202841a983a925760c023bbc5731ded0d4e20281fd00fe0d4c3bb841702ee1d9c4ff84151ace038c990883493ff0174202805b1fc6373c4ff91409acf017402c8d9d20b6417c4ffc7010aa6393241ac05d25aa0cac12691a3268244223bbc35302ee01fc0fe805d00b601648c2913d20b2038c91f839907523f9496a476785ee0d4c0bb807f03fa031c07e805d00b60164027813702721d9c41a913d20b2429c3bb8145067a27fc1cc83a925a646824ffc03900b2017482c805b227a031c05880af014209348868301056a527c1458fa922be01dc97e931d23411dde0cc80e3018e00e43c687890ef61e04126810727c6227c1878776906b13c4459807f03fa031c202804f082e23ac2b98511106a237447188ff033a11e425e86e103961bcc3d0879d112622443c0880d104a20bc26784ef0a7e227c473823713fd1d9e459807f03fa031c20280af009e008c0ad8767082e27fc6b388eb0ae620d40ce8479250127fe02e805b1b9e27fc8a04d67815e008c0ad82dd1d2201746fe91a313ff152c3808e4c8ecf008c0578159067a017402d913d0ece0b7416b91a1295e457a3b3c05d00b644f40638039002e0094126910d044a0a2c15a82a31f521d9c8af435382ee01fc0fe805d00b6058c0b58353227a3ea44ff929f1df527fe02e805b123b3c2c89e43538046058c05781fd00fe105c48e815b02d60d4c0bb805d080a028402d80171ace3f8c6e7912f1ef64504380854b011e39342378e4f13fe0612727c05d00b6152c6e787011c9a4f141614d6783fa02bc0b1802300fe105c48e815b082a05ac02e84051ace3e647d68d871f561c042a58e4d1e7936ae2a584709acf0d4c0508017011e1a24057802302b6152c20294fb0e4d24760b2805d00b636ac7a89087214211b42378f6104a242621a9c17700fe07f402e80a1002e1c8c38f872506a616846b3816302ca24747a8808f057a463c8504d6780fe0d4c0bb87250b4a16842aa883506de0dc405880a11acd24763918a19124614bc909483589e2144446e88e311fe12f437084eb106a51021a9c17700fe07f401c835300e605ac48e8ef91dee016c02e913d1e8a094471e82b322dd0d4e0bb849f06a607f407e805d1c9e06247a88fa911d73bdc4754e4f8e4a1c7c391807f1c9e061420dd3c308353d1602e805b227a) (q (ReplayFast.packedGroup 6 0x43142a989c911d601e47458e971d120a963af83c3297d08f60fe807f02f208cc0fa8387020e08dc039849d080a247c238423b8812016c027837b04763b1211bc07f03fa08cc0bc81f5070e041c2048477093a1014a7d813500b608dc1528e8b1d7a389c762877700d211b4380823d1c9a3ad211ec05b026a3a2c0cc80e3004608f408e928f0f020b4c86687a11d72072c0b18165295e39d211ec46d00b604d474584e71d8608f416982d51d721cbc763423d83321014a7d80e300b6013c1f481cd03960e641cd81651d7239d477e846f0e4d08de0fe807f046605e40fa8387020e1014a7d8135047a153c48f823706f64d047b08e8904963a3a11bc40502f208f40fe807f046607d41c38107093a247c2a784710ae653ec11b835300d2019474089230e4d0d4e067819908ee013c3a5423780fe07f40bc823303ea0e1c083823d009e0d4c3c38237113d0d4e03f80cf0ae611dc41a423d80fe07f4119817903ea0e1c0838a3b117a1a3a083c13500b6013c1f381071d7e08ec74c410787ce1014a7d8135047a00f403184f101c6016c02783531d163ad475e819902d60304158847d07863a6c42787630ebe1d942a1877b0f021d043c487fd101a1e8c0838177062610ec167907c86a701cc202804f04763a3c74b94b105a211f41e18353034e3a742c8926c86a7013c11d803d00e6018c07180230e8a0d4c1958761083e3a4c03c8e8d02c652bc4e4423b807a018c0718199018208ec15843e7826a038c05980af00b6013c1f384691c66388c713806908fa0f0c0cc841b1c56033416884a106a6139c4078e390876162e2c8860e88371014a7d823c87cf101409a8e991c6a0f9c76c846d29f6247c20d872687cf101423681991e0611f4034805b1d7e53ec071804f019a0b4425083e90e8a139c1958ef324da15cc0e581cd123e05941cc87271dfa3a0a1c3c40529f608cc22d845d1ec20e1a11dc7630ec21e041a9811d01360f9c11d438788be101422981f500fe016c1c380631c6a389c71584091c764d041258e24870f117c22d817908a607d4119813500fe07f407e80af00460e1c74c8e8f1c4611dc1bd80d10b16069c0cf8e9d1ce614bc50c819302b5162e01e805b1d160b440279229052a4244744438788be05e422981f5046604d40fe80e300fe02bc02d804f004606641c38e351c4e38ac23b80cf0eee0b4425083e909ce072c71c816313921586297815a870f06640fa81fd01c601fc02d804f007a05ac06083871d361d843bb83531d7e0b4476c451b897214262cb872689430664066928e86a71dfc1a992ea87d31e843ce8781101a0d4e1f4811c857303049cd423d880a04d405980a1097246542cb8689016202bc050802327861c9c183837105720da40ac89c911f107de05980b101421c049e794dd0972192418285970db648c20fac1f5047a01fc2088179046604d4202805b03ee430c84890ad0842095c85c41f7847a08cc0fb840529f6119c2328f6083ef07d40bc823300fe04d41288411218e093484890b083eb08f403f841103fa05e41198405016602840fa825109720664063803901c615cc2c884691d3607dc0bb93e31f4a4f6c7ca41f7818e02c405087810f420734126839906123e5c9a08f6a83eb031c11e807f082207f401c8179080a41ec288846902f216442b9819909e207f4071807f080a016c027845306a612849a08e9b1afe35ec7be8f811ece11f41e184e702ee285c3bf87870df2203c39f8807112610ec0fb81f51156146c36f88848943038c7c1915105624fe40bb435380c601a47be423d80fe104420581fd02f208cc09a840500b653ec11e83530a1212848a487011c9a424487444a1880a102ca7d82510ac2162c380824d0941162e20591168ac30944202840b29f61044848846f22f20ad4718450988161044284856121223eca2b0c4110816016c2b09091229115860b58063018e00e40278017004a15843bf876126ae01da2b0c199018e00e4071889f111e08dc11a83e707d24a0a284c4110816016c8578701080a102ca7d85091c9a43a2284c701080a102ca7d824d04a2128672690fc86a7102c208805b217e436484884a0847b01fc1198179047a10442058135080a016c1a990bf21b24d04250c24d21690d4e03f8411081605e40fe80e3080a11b41a9817724d90d4e01c805b0efe1d841588f7f1f6609349a08f70847b153c202840b082208f41a9923f00b612821a9d4fb00b60d4c250d179224e4d0412690fc86a7247c9e1423d8822102c20282f700b609448a4934121d105e60fe807f01fa016c0bc840f081608f41a99147141e48fc8bb435383fa03f402c813903fa03f411e8a0f0b2a15cc03f817901c60d4c03f840b081e02c402d914b04a23b721a9c1a70906139c0bb85610f0d08f620280b3014212e403f81790816103c02d9147094210149a0951a82f305e48e1807e82f307f407e8059027208cc03f81fd0a123c2423b88bb047a0d4c2c581a502f23bd22c5c0e3009e1d1403180691c6e117c7824353816203444264179847a01fc2848f0902f2153c23b80b1015e028445b81dd0b1616749f58edb0e5e3a140cf8352847b01fc2848f0902f2153c23b805b1d8202c405780a106563bd42ce872f047a4fac74280650b16067c1a98eda8b171d9c119435381a23c4a11ec1dd02f308cc03f85091176) (ReplayFast.packedGroup 6 0x1f7c190830f17b1407e3178b90a03b18bc55b50178b0a4914379501380621142808c36d1ed1276e03f89da939f01fc4e7500d8da21b5c4aa500b8dc23a02804c1412835401e2808ff70df1401625e887aa007473c6155001896602ea7ffc2f707453ff697486f69ff713ec65d4ff989e634027fbc893104a50da7cac70d0b5a1b7c4428f949feb12f46764ff1a4ce4e227f7c7111fcb1b5ca734fe3905621927dfc49505de3efa7f0c20f0402178a7dfc2890066114264dc4f70a06326a7dbc4f70a0632727d9c5011f5b140c6534fa9861e4d844ba4fa589ee2eb27d1c1b301e2056a7cfc6f71d37224c3e688251d353e6ea8484d09f3338fc37c484d871a21327cac8930de93e2e31b85b51f153e3ea2d84d49f171bb430a4f8595ae040c6704f818f960c7a7bfc4fb0a0a321a209c1031efd0ca619484129eff07144ba946d07453d0e25e8f429ef7494c41f4f718d721c9a7b7c1ab07753d0625e8f409ed7213c09e4f698db21c9a438d41b24ce4ab232ec87b10e219727b3c61f0c2e18ec917423b89e6040c0e2823b19553d16258850d0b393d0e0818f418dc2513279ecff1239d3cee4168f398faa25d2789d2c9239d3c3e56d810319c93c3636886d517413c2e9298974926701fc4994caf89fe14046574f098a0213cc50b4f0585c60c22781c2ef250e0b2a77ec10309ae54241924efb80fe26fa77cc4ff09e62e2a426c7370e6a1bbc4264ef7814a028c144802f02b13ba637587349dbf03ac0884c9f89fe14042798c9e9daf3b5c56b4edd835607b276bc67715a53aae6d98e190afa384274ec67719b53a6e2688e978d6a0c82748d2c10df13a3628084f3175d3a1619d8df09d0713fc2808b929d0313eca0b4e77978a19dc5e54a338aa228ca739c1a125091dc60d087708eef032c3bb42a58c460a920bcc0c102f139c638d90429cdf032c8174e6da3d63eda72cc0552965395606381ca9c9f069c9fd4e4d85b24ffa71ec1b727d5182e24c860a8ed711ec3b54e398196486245ec6c9117922ee06c88ba89d300fc27449638e46258a71bc1a31ed138d633b89e69c670774a324e318c4652620c3c1b1030d38b617394ac9c470daca2b426b85b209aa70fc0cf240137f623e91d6916306a445848ad85b622b2455c057115522a601b88a8941f15345074767809a1d9a6d3c2e5083d36760db856087cf03541f342b1807a0ac2493c683124d35fe2a78e769af719dca494cab8a86519a443c0bf110d2ace1b3923c94b319fca25452d836e14b2525c1b727d128d6332924e94330bac8f1487590ea2542507c1530a69281603280672835280e24d82ef017527fe4ff8eab04a243ea4ffc24b049a3b5a4f4c6c506b926d617b83ba9367078c4e849718c6e1c0c30a8943892e500a43ac685149219d403180670d121a0452c8925281e087ca18887492470e34399491f8c4e086433d9468923b0b9412348eb805e006c11548bd86be0d941b4924e91770ed40f648a583fe091244fc6c90c3522062db867f0bc5213e9d0813e909b125417786670d4120d60fc8da680930124088432986522292405c36305464902209c3291e1a104c78847f3971e32340818ab286530ca472c477b995e525c655452d81f214b23bbc41526891d9e15185e104530804114468f818a11ec914461d8b7e00d22cbc6011f8515fe1039246855f1784026822905560abc2328726894306d4a384421a1ca09448bd441f8c06091a20dc6810b821124335440d881a299410d8a74881b085c10c8a8887d3076c1b783b887cf0a9c1d2c047011d0dee03280e7033e4a0a152c6df0b52280c37a4233846627a427d89dc8467140427b8a0483fb0c3c8f341f78b52188c37a889310be221438985cc820f02cc058945280ff07dc083807f00b2016c0fe840f207e10142059063084244420fec059080a016c7368e5f080e10347358e710842398c848824b1cb907de02c8107046601fc0fb81fd054a04d472d42a5880a02cc05084b90816016409a902683fb07dc02c8107046601fc0fe840500b60dec01c840b082253ec1f382a520f640f483287011c9a0e92152c40529f61c842a590c508ca101402d8059207a41947a0901d08b64d0403182b101ca4184152903487cf11b420280b3014212e420294fb0816016402d903d08de3d841d2c25120910e062a9819286f7041c02c81f71caa202c73541f7820e08cc03f81fd080a0dec1c081f729f60e1e2cb888083ef16442cd80b1015e01640fb83a5032e066c0ce901f070e415a1d2c059016202bc81481a30352405c8128387869a0e941cb41f78822166c02c840500b60e1c810902b03ee09448114387882210141c3805900b611a47a18f3903ee094479d4387818e00e42b98e9a87030dec02c810708d2387c02c810706f6119c2cd85911cde0e0472d85970ae607f401e80c102d60e1c14593e4870f041c02c805b1cbe353c11980b1014238f472e824b1496398a1bdc059020e0dec73582330afe10142a794fb00b2247c9a08e5d070e3d84731438780b2016c1258e5e86f7101403f810700b2016c205841120ca40f49a0824d20690d4e11b86f8847b14fc25f84ce847720944288588846f224c0fac53f097e53ba0bcc03d1d35041e0bc81fd01c608cc03f840500b604d40fa94fb070e041c11b806300e600f4062823b047a1c842a7854b2682))))) (q (q (q (ReplayFast.packedGroup 6 0x150c57a8d210e1e2d7a57ac543044e1b5c3868af523ea223444187191082494c3fd949f073e516c2be857b222a092c8a34af58a86546c58d8b1309e62bd258dc70d0dae457c4468c6b10824b7257ac22716322bd458d821b047243aaa8dc6d7162a457c6385445a8a6525c36b888d10825112573cbcb0db23db433a929b07b205040a985131e0e1884386951b0daa150c5738bad2a4b47a496e551d847217c2a8dcb9b172e2e5457186d30a7a4b744209182a84702e4a925225a4c2126c77443d98db23db42a986eb06d6508c31d951b2a3a0f6405480ab015a548a1ecc36b07b2489405a9525872615c47745225a4aa0e54a9143d986360c641ec83df2449548e2b886a1214154761b59514aa3742bc365845d280942be2a9951906d650c4904836306be00941768395215d54662b684430a69400624985709fc712ac80049e789aa3f8c4f354bfa97e516a8e6c31f0c423982573cbb3239a2b9aa8ad20906c600bc01984c92989409e3699026aa234984a87c2ef050554161798f8ca9f7013411254f78a2653a631e8f06a3071c348c149718b6a25c2a73c0b905de0dfaa6fc49b0ae153763778732a9a71a2c1ba9260a99b20ec29154bf907e209c11e54239412508c78354b989fe52ce2798c9ca9634a1459354ad808e0642a4fcc1529334a145a44b5f8e321f545af92851855525e29e8ccaa92b00bc01984c8a6cf4d6c0a99366a84704d4a114e81973a2d9c5ca870d1d0151c68e89470a6b70e349ad549381fa0632921c6e1146e490aa2fcc8128be2f82a38cce128be2feaa34d48f16e1519e1879264a85b1b84a1654658aaa1cd2290c5550a41517e3869282a8b712fc43e4d0f8e1e1c3468746a9a70a1f5418f86af0d52505a647c62b191d271603f89c4a8af338433c8b34991f18d464754538e1e1c346644e4b8dc61b7c5fb44d39c96134a9ffc30f0dc60cc2689c5430a7e344a64fc36b06be0d8464f831927fd513617d839ca897344c25f8cd69d073a0c5c98bc309fe2e82741d44b1d0614145c4544b971a140c5cc52a781524a9a7bfc06b00e2027c05694e8995312f485f4c9f80da00849f44c959952327c7bf8c94a88b332c96e8cc0a87346ec86d857d237d3eb69cf835c995350e47d68ca8a88314f466653ffa7fe4f12a1cccb919ae13f46455437a45e1862a18c06d00564822654cca909ea33e264accc309f232529b3c6eb071a4c74930849b0ae202a49b3542189261254850541f8e1e1c345db540f8dc61b845b453ff81620a0a9fdc63517214fe63158bc8a7d71b4474853e986be0d84037939ea7cb01b40378360a7af126c90753c586d64e7c01a93a1829e48224eac07f13a94e7e18c831b00694d6e1b0835f00de1b149ad52658dae499281dd03b26394e6e1c683b8a7231c3c3868d22a70b2274a10536f85c60a0a9b3c1b7254d4d6e1c6925506c24d5e1778732a6831b843718c00a65702e42b8532186ba28d4366531d871a1cd297dc70d23c14bc6690867916914bbe6a2867916c51c2631b8708a5d319e458152d583be0eea969c217063d4b0633c8b50a573186c30b92af893248ba953c0b5037a495294dc6db0d0a3db2740c6e31d014a461028224a15f42bc05d5285842e4242941c6e3205d45ee387917aa4ff1fd41d15223843e488a88bc295064921361b3884d222d49b669d867b16bd4786370902ea007400c33d92c09c43478444986b31c41493e35494e0a48f010c0475245843e41ca920cad10cf629e291ec4c10a4148a65a59099182d488610f91b8a43316fc366520986c60d7c1768282a4032ecc29e8bbca3ef306429e8c0ea3d71b44a0b51e38da2507a8edc6c906b9475e95a86f6a39b086481351c3a3be1bca866d0cd1af529d633b867914e9452633b9148a3731b5c83951b38d8a186a8d6cb2d0a7a2cba8d5c4c116551d363a686f4a34b19dca4a89e6a14f0bdc85351a38982330a4b4ce3512d221928d0c4bd19dd466691089e6a2ef1f548bb51938a7e150c687518f89fe133a8c3c78f0c35460e33c888ca2f712fc85f5179861e2214a1d51778d520c7a5d8c53f0a862ec28b7c02f0505459e2808c18a2bf087c813515181a6023a8a4c6791631449e35c86bb0c29445e1c689e8a223542c26b50598206151c82c8d7a82ab05541ca853322131b0c39a5105861e4e1287ec5a90dce3ea287dc30f0dce1d22872c6770cf22baa86bc5e307c251127fdcffb199d43364bf8324a18f140c2808ab09e773cec65550c5897a3e6e7cd8974a17f1b54a6950b5843e408e81191ce9c7f0c3c71f86f6a1671bdc449885f1af542be04181d9031d429e0e083a2a1431bac39850358dbe40d284cc21f21230c3c18f43d787aa0f5a724ce490e31421e1b38f68a0fb13dc2808cf0a0f71af43935073a8be1c62832c4950175418e280906182063e7a82fc1c525c5416643288670faa20ac82c8322a0bb0bdc161505b8a023e7e4f08f9e87431e6c3fd81c506d248dc1ae814106ea05b41d0807305ee0b1a82cc6b509a9415e28a9134a09325d493886f2a08b1f5c1985043898e055c299503d89ee2b0281dc6c5156540d631186f4a0671f4c3ea882b0e321ab426a4f3982063ce274bce9709a940be36b94169ff33fe469649e993d21cd2815c35d036a056a814c33b026d409e38685ab0cee409691085cea0470c3c71f50218f9a) (q (ReplayFast.packedGroup 6 0x9413194830e362ffc14f856900e61cc424a921292271c3c857829927421b4c36c8c1324da1b342d38cf51a1e33e44899529120d33e61b582990db249b4a1893a1215e545460986cd0b4e320c1c98cf51a1e4a6466985c5003a33e2687c4bf235533e60a0870f0da61544451883b0a4615547a283e299eb1c3c369821f1112218c2e786210a223c1a673cc9f215e4bc4690870d0da61c643ea951a993f327c936917b173d334e14c814b17fe0dac2df93c50112334c2b481e100960e02669c73113a21a740f04cc5897e468a65cc50d0962500264fd0af1771320e9908732983b1bac6924c138d864a642644c0787264d5c1ae4bff896a12b405d4bf3842e408a5f1c6d120152d1e60990b5168d2c0636993850faa0c7c10f8d1716012efe92785ce8c3b16f430e44478dc6111a580d28316012eae8f0928315f12e963708ab302825042185c30b0b9d2e8e2a18b9e970f13ec2808b2a96af53846bd4b3d843e0c3c9b043d98cf619dc5b0429985320f6494d8d2a87b30f6414c929b19b6150c59e8b570e1a1b445c38b3a967b0f6494d829919b614042a18b3c970f49b4a164b3d9a761b443868679291e2dbc8f08c0287b30a6494d83d91a7d21f63b484a290f72f3c84c8c2e8cb31ff43af430b90c60c2a223c6d3061e25ba14cc65906d60a649ad8153088e343c369887b268221f467a8ba51802339c33b85ab061e14fc955487d8532111c1b5935b02a6196443d8d0f0da613dc25e887d167a307460686770a7e50b259ecd0f0da62dac2d58b4f232619ec941487d8cb20a641b5935b02a6111c43d84f726822efc5748677043218c46d1487b9a1e1b4c1ec929b1a6a33e45e1944b1a26308493685ab2a5119661b5829926b6054c2238d0f0da60f646698cd7165e32e46628bf30b564d0426094551731111e14c836b26b6054c7408543088e140432c887b10fa2cf46038ceb0cf61c3c941487d8da61c3433b85ab10fa12fc6048b6b8dc645e243ed28317fd21ee280854306d64d6c0a981410dc2504443d867b0cee2d1a43dc6d325f62d1c609821f061e0c7c3ea93848cb314041b5935b02a605041c686d3283e503c43d8ae517562e8c33d85ab097e50ec41e886f110a21f4186855506ba1cdc131868b0cb121ee280941116d612f4280854329e5111e740854305320dac9ad815302821b4c1ec929b2722111c936887b16824914605487b8a8612f49c886d310f616aca928d2290f7220c446887b10824b7460b4447975e2eec7468557297d0a6614c8cd5088e2e1c64f870d0cee320c5f14c9f969e33d460e821f09ee408a641c71526821b4c2d58c6f043e2ce457e84f7097a45e2637d0b3099a43325f1c6d3110650b49298b39213230025c3c29919aa2e9425e844709ee1b845df85ab0cee1c3457486d316da473ca478893220a2f8c442444787b234da14cd29b24da2e1c74085430da60a64280844718de1aa410f8d17285a2cfa637ce81170e0a6422385010a861b4c1ec929b283e51ac74844478a02150c369836b02a615346378f9f270a42bc07e87fb0d9606340c88537038202242238c9f073d31be28085431796218638686d328d10a6674085430da60f641b58c6f27220a644418861190613cc6838b41043e35ea641c6d30a860f649c8836b0532220c929917b24510a669c885430da62bcc5d78bbb1d1a2f348c185571056210414c945b195607040a08553292531be1ec8d4507b23a0463785430da61c342d5888324a6320c10f8b41200a2c12641c3d902a615348488989130e42bc36593670a6d31be2a186d316e62ebc5e686e9097a1c342d58be323cd2e1e94d8b870cf6452458e4b879d022e1c5c285010a86517a5f1c30d215d2e1e74085430da60f646378c83170e12f438686770b56220c43d8be2a3bf19ec33b8b329d030f64672929b24da477ca4b86d328e23a028efc1530a9a42bc365853700e227dc9b350af82a642ba6d1c6f323be368a8f4c6d323d154bea8484d4aa5753343e552d5a5aa02ea255c21f095547368e68f0689570c3c2d584bd26c10f661ec929b1a560f642558d32a8ab087c187945489570f64255952aa7430dac01793a0aa5754ac5a8552d9a2214fc66a552b8b561c343698c1f1a222f0467b821f061e13049b0c6e926c2424242ec74910ba368aa94c87b110544163698bb10a7e087c6738c0d21221ba488255278dd20c3c9b0552381120e029b3c54d02a60dac2239367273d546e5a49519a132305243dc30f0dd221ea802c30f0dd24012936d26d0cf219dc5ac55118a8646b2a56c5ab0cb1527e10d915ea88b150c59a51998e1a46623e4c21f13560a7c3e48866993f0dd464f5367821e52b21ecc36b26ce0f62a11c5430a7a331a1ecc6d91eda19d494d83d90956508c36b8af5288a2d646128d190a7a1c643ea9284a88b086c57a9445292f150ca4b54458dae1c6444187d510c242446bd8c2aa8472ee45e58bc517222bc429e86d3230620ac5cf91f589fe08f2255c6d91eda154c1b581532a3242bc36584ab280a511c1b0807108c615542b78393031e045c0ec80baa2bf42444bf8da29a2f1c3c3868b4696bf0c3c58dc21f162753846d14af58e1e1c346904ae78e1e1c3468b44ab86320d54a8843d98db23db433a929b15ce144c1ec815302960504783863b0c421b5ca1182472a4612ac9128375288a) (ReplayFast.packedGroup 6 0x28c0ec8f928c23184436650cd86de078c9f950cb8b7208842f150b3835e062262dc2650539244e48984f70a06316a691c2171a4542be146839ca01701b403783629f2749d40c74f0d80e23c327c4c1bd06bd3dce7b991551f260a4487f4f739ee60a3414a8f889ee73dcc14790f296232c442a18b16a00b16b4132943ca0070b8c174866c96a716dc2f1804d16a53fd60da92749f2b09944384f5b805e5022786c3c900693be6071811c9da30bb41444e3f8ca609b23e7c7cf063d38ce36b8f0c9af70bc41214d3189ce43c2691d44d28da4ab268bc33b027533d666291a11999316601c805e92973164753894b21c533be10b82fb0535334e10b825e9987085c9564cbf8812105c7704cb7964a14045904b538b6e19c497685e2966f1b5c188896e89ff2ca45a984ff166d325e3688f9498b3325c62c4c9b85e6090a64bc25704963ada648c33b233532267758c83a2d6094489c4c6f9df22e5427c8b88920b02344824c59a242252c7684c2d863a4a62609c5511ed12fe607680ef0d992f962898702979b03e43664b47968e448412a8ed0977715342984bb783f21dc25d7c2391a612de60f080bb010228ca5afc10d03192d2e1bb937e968f094c12e8eb696832de411c8b6493b7276c2db868304f219c4038866d06e202342a983e110d2112416482e904420c2405080d9006a053c0c74b2b8e561b32591c5150271276e36d86830aa648c21c4c389274d25769da873292170ba43994441a4264ff422087ac853f01cc936829f053213c42a881dd02ea167c4ae89cf0ace1c3448589db0a0613dc29f8be724422e2a4edc9db0c5e13f45ca8b5f17dd276e5f28b88939f273c28184f71645273e59584fd1641257664d8c9109fa32fa489cc5909fa317a485c90b0a0613dc64b490b996e13f4644487b88ae1c9a255c4bf0a7e228a14fc073053212ac43d8b370aa22d0427a829e90f712ac14c807309e233e448582991e0e0dac4ae44aba4da01cc2558d45053213c45a38ce50aa20dac43d86cb061a1afc6d18baf0e4e2d2c10f846b198a14fc0ee859f031e064c2aa814101fa148c7bd832290f70a643868b470962276c25684b519ca0daca1890af19ce273c5ff8b4b0282244c662853f0aaa21ea5a3c299160313c44f3c5511839273e1af9209168e0d8a255c29900e613c41b58f0719f212ac4e7895d9c66536c68b8b010c860e4c34f9260895701cc27882991e0e188467c836b0aa23da49368bbb09562edc365830d1b462c6c5dc84bf0a7e07742d2846b032603f44f344ab8e1a1b4c499807f12ba12ac4e04bbb80e613c414c8f070c4233e49368efb176e0c3458d8b9e976f1bac36c836b215e2edc6419514976f42bc9d08c129757432c18f4b9d8c462f22485c07f12152d860a98536968f0094a414b018aa22ffc577c59d0b4a15a40f049b58c4a350a43dd1e90a45218625f8ff48d530dd44da407380e621ec354830d24da2f345a38861160214fc5b048618e1e2e74577853f176d1aa65dd807317f21aa4430853f17711aa633b870d0d522d2429f8baa8d5319dc369821f0d52408c29f8c1497f321ec5e6c6cb1b460a62430c67710c12eee039887b061a2cd433b8b9f043e18c45894bb78da6400a5a3cb47176d2d8659990b517f121ee857926d00e61b4c5158af510f630b45dd8b61179a3482616caf116922f3629f902e97772bd43698b61043e31bc8174b6195ea2ee429f941690f728ac59a8b9f043e38fc5fd43d9a8ba20b2039c0731af60c3436583d90da60a646d19391175e2eec43d8b611a4630b429f924490f70f645d78bbb272216ac5e68cc510f52f3667784bd19a52eee9c88cc3166e338c5fe8ccd098233d25d7d3910da62eec5d08bcd175e2dcc662853f0b564c7a7a2c2ef06c135ee6bd829906d615447b486750d96368c6708e911a413a06a84823c9af735ec14c836b0aa23da433a830d0d96368c7408e918a7e45ea740cb49177216ac10f85112399368e2b394469af735ec59a8ccb0b561c347408b9e97cb16ac3868c871b462f92740ccc117f6368e2608b3c9af70a641b585511ed21b2c0a9853708c653625abcb63043e2f3a5a5cb4b1776305c10f830f16ad345e1b5814b254d228ea6688a299f315440ee89c499731bb465c485d8b561b4c10f830f10b932e62868c9f8c761c0a4e2c50d1eb51716288946080e701cc2e289c50a7e33924e2d0af1a491716857829927420dac36c86eb2a2a304c3668c83004a009c02e85c51972271429f8efa99070dac36c86eb19060e4c64f86cc99eb16ac59e4ce786d60e540a5835e967b1b4c59e487b8da635145b18d0910f630bc2d5952699a71b4c60b95272451327e0a586d906d650c414c929917fe334c64f85c5003a0f8a64fc5510a1a30760ee85a48ba71f4c0fec82b297901ce8578c9f00e61bac60e8cc5215e1bac9c883d90dba1b4c2e98b61160a16ac0fe45d3a15e1bac9c883d9043e174a489c39306ba0bbc39b45d38da6222443190bf1af6338a039cc9f19ce244c1ec807322f62cda14fcb2903ba05d6258934280e71c3c1ec86d3114620ec444818b10c63314857829927420daca18821f00e605040a585230a4a155421c873507260a7c38d81750962276c5ff41758aa227440ba8470853f304c36685a70ba501ce857829906d650c41af920906c64944a8a8393072a))) (q (ReplayFast.packedGroup 6 0xdec3969028909b0dd41bb898f06d60d7c0a0815325ba278a396c05b038204d432fc3a305ee252a1bdca3b22f2237435c86c3016602bc02c813903823c4c1bb837b131e15c45b0845d1ed9138e37b8893104a32ac6ba830f12bd118e5088a3b020e1b744d686f10dee224c41280591956475c1c1c0fd07050f162c38383838240a21bdc05b00b2452c195906686671f842ad410787064ff49d386b9147602cc0578233020e15c43968333078a118c3628ab30dba1bbc37b889b10aa224c43787cd0da21ae436180a1002e50142a58439089648c404784e30a8a161432a885706f625f433c890686f70dec4ba46558e221c344cf44e3919e23c447a90051181118e29493a0878b041c3968a3b274e4ff411980af016615c419987230e421b1436180b1015e008c01286810d120a0c1ae815908ba14da199c9810d720dbc2a687270e521b7437b88930f9a1b1436183330a6e2d840a089a10cea1f8436886c10e22506c42b82630a8619cc3448685121e42d41328a44866715341b7852f156626843ef80fd08c60642083c6dd274e28ec9fe86ef04661bdc44987e107061ae436183c5020e0ccc2a68bbb0a664e840a0865f0e6e0dd42ad89a08667041c36180af004605640fdc54b0a65041e36e86f7112620f40508017020e0db41b7808f03f625944b589591196050c96e41fb80fe1b7437b889b10aa0ccc2c28583019e02bc0119275112220bc1cc830f204635d402081fb06ea066c1bd88e711c61304276832b10990dee02d805902ca05ac49643338a7a151447341fb8dba1bbc37b88910fae226c42a8893116614f42c180cf03f5041e36e86ef0dee226c42a88910fae224c368810706ea1cac27185830b0a033c45981fb0e1e20f43f086dd0d8225944ac84c123920c449c4888508721954131867312f907ee387882f0fae20f43f087cd0da2013c1878331066608e4506899d0982472496e87df255a4e2427581fb078611f402082d706f522ce4b592631445138e36e86b900ba1c5c29d853d0e4e25ac511830f06621a043428689236a289450e89170c422c6a083c6ef0d721cdc271853b020e1c9a271c4e30dba1bdc44d88550b0a07042bbd1950775138e057802324ea016480d87370dba1bbc37b889b10aa224c41287cd07321ae42bb92310a76160c2c280cf00fe2844271899d12b2263c11c8cab020a2132271c07f0fbe4ab402084e3109b016c761908b00be05949724577816602c434186a089c74e8ca5e9462878b1bbc1c193a70dba1b1451d8367071a27a439b83c509c608cc4f18ba513b9138e1c68367016602c405085430a021bdc44d88550b0a07041dd93b504f21a821e2c54b10990e0e9fe8a3b274e0e0c1e286dd0dde13ec37b8893104a138c4f885758a8652f2277c10312e9138e273855709c614ec2bb85430a8a15d42aa86b90d8601744f185310a6623749d081db08ae4342271c07f0dba1bbc27d86f7113221ac44987cd09c6139c2ab81a70aaa1b44360805d00b613bc45989bf12be263c1878711255a22145f182110b5219d44f694630bc610cc89f48b3871a1cdc34586ef0dba518ca00484d8d8616ce426853089df209427d8cab020616cc27745f591662814a2388b889df1ae4361896b11961534a23836f0e4e256433a84ee8b6701fc1cc805d00b616cc11c8fed227d16ce11c9366878b1bbc51d86dd12ca0c3c11986f711262264448882510d61f5c4ee854300fe259450681a70aaa4e8c315833106ea1cdc34585f50be2120c35883c509a20fbc9168ef88ab70c441a244ef8e222f8a1c1d3fd274e1b74377838312ca283418793a30c5653ac19a43838dde15549fe8a3b274e1b4436e84fb0ab61564a08897b061e1bfc838889311220dd43e687d70e6e0cd41c184bd13e10e0e1cc8d5105ba20bc03f80b3016213bc0fd8749078a0fc440088050fda0e0c956821b0b66192c3504d5180b23544126831ea82328ec9d384fb27fa1b7437b88910fae260418782390669197e05980b10cbe1a82a04c3170661500631585f4a7fb1b749d38a3b127613ec37b89370a8613ec9f8c893217b2094a5e4fed80ba016c75d8133026a3fb485e8103020a4f1606381c9254a017a9d3c6eb14bd4e86057802313e61c9c1b78158a3af150c28091d6a737151c26b536780ba016c89784e7226d4d8638883110e914d5ea6b86f2a687139c4475341862e0ddc198531f86d2507297dd2c904f2476a964c6832849290611989fd09e62902959c613193539360d08e4c938b153c4e24b618a9a2d82955c67729593efe3338fbe89d3030c274418781a6061a865c687219514663878518a4ff1b4495941f78da607da4a0c06912811d160298744a22f014ca9049718dda25c2737c1991df1223e737840b2456223c008800527e143c603290f0852f445c3898297299249fa88bc85711061fd4929911707454a9e17f82fd0175460e2a49182a4a30e341dd82ff26b516f62de922ea49f1bac39882f51dd14916377869f0e6548a69f78736a443040c3ef52098dc250ea8f4c56b0b41479e39982ef180e0d8407b815aa3c34b2437a51ab888614c28d1c3b723430ba4a53519387220e3c05d4985871e1ccc1748984a307159c2d0517b86ce4e6a8bcc1c50a8a16128aac66d1432187a8a4d0030609441603680710a6d43ce28e921e9f271b0c36280fa83b3) (q (ReplayFast.packedGroup 6 0x515606580c91bc5512e9938616a88f086c66e543d8926126c335543b8dc6533c84853a1a71e017a574cbbd04322ba2838d07117594e0e026938307c541c627880fd02724e84a399070969b086c10b8b4ca7434e84660486d856a089a359c6b3063d1d463a8886ca8631b6c36c8648a84b1b6c667821b17314b5695392d4a6674ccc39e51a18cf64682a0fc1e30b3d50763b082b082f306740bc4c8b9916040c5585417810a0b2aa0ac4271add466633b9198a3c31b8c8f054118466285a657ccdd195e34b2a00c503280150266528caf191950062828ccea7fb1b6c9874113822604ea9d3c19315b54e8e67b8bad03ba4e860818ac4a6e318c467f53678e3a12de25b934583ce1692972c78506561fbc1c24347862209941a352bf8d064af62dd866ca4e31b9ca8e5265a2724154195918099a74af466951a3871a4894774926106ce468c8bd525f8b761a54336505d86ee472c1ce826320b949662a39264a45b267c30f43d587aa14ac22851b5871a0eda472c68b11c9468610f8916a2e31a5430a510d9d5a103c886514b8436245a895c6870bc525c64b890a0a203126c8d050ed8d2a4282507c44b141d42f624d849327e93e260db8f88a16b1bbc34a8616a11708e4a044eb1a1164afc758508ba11609441269100a11743b412b912a9cd3014402980571cd141e602880c9059e0272585cb0b04362b7a837d4bd097a49627edc68304f20d841ae86c901ee36743384f4da0de3f6c7a650718e3e1c740c6506f82d63d327a3c16b02ca3d1a833c19b019e1dd282dc6a109361cd27ebc2ef05113f3e373823926811d4e8e583770ea53f268c987349f831b542a388569ebb3f0479449939eba3c7a497c92f13253f067eb81671f913d767e081671f9d3d367ae81651e993f6e0b4906e9f9b3f6c79981671f99406e823901aa09f05ac0b49078a097085c10c8bc6a08f18ac3188d38a03734fc3138d42a00b18cc69f491b923602ea7c1c2511f053fb601d805e9cab412c731840f208d01de01b80769c43039c08e4d5181ce051a641c36f031d30b6a62828097c706d41ac93de977f13f437086350de649c49694bbb83324f125d2d4c524912dae378864894a704f40dd884e948b0b4c90d4a258bfa1b32511c42307f528761e1847d07e1283601b805e93e31b8c3708be6868b0c5c1a249bf95e21f7c58749bb836e05624d8c06700ca3d224d6c033006230b201fc167007e01e24d0c5b50c6e178a4cfc20705d61e3a4cec491079e100a4cac407268917b633f85ec92fb121c349496b889650124acc5490ace14ca496c2f3048d245e48b86a5177d245e71086f4920f040c2a38f9e8e9f1d3c37f48f58dae2daa478c475094908b6026822c91cf1a047b4416d862e15140b683770f264a841a24523a4be148a45ccb47190522ce2f785e923150d7e1b5835f0d7e0d840378f6d0d021a2492a48538356056203ec3c308fa015c034819f0eea4bac40a929d0ec210ec96c814300f921363448302906718249e64831834e137477c473d88fa0f0c1f7472d81ca065c0a34285850a0a04107866a8cbf15ec0ce8e548bef03c46ce45f5834e4dc22f6c5b70cd90f162fb83c506690cce19987f48aeb144c90345598fbe138ea848caa88c70dd4a3243c589ca1d221c1c5bb25910dee402922b02390de682584e722e1071e2a1905a820f1bac0838233020e290450b4107820e071c1bd8117201a25541e28383022e1b7451d83790dde294c4c3830f13fa12f42a184632a2642f43ec85590aea045c4c386dd0d8a28ec9a08331134e0dd41b584e306be28b40a094be8aeb0c3c2f6896e89c71b1436184e28ab31b14361870f0e2228b44d384e382a6511c1b5941488c7150c2c390bd10a10e0e0e3837b022e25544c3830f020e0f1451d86dd00b227f42a184bd09d620c441987cd10a60c841c18584878b071c1bd8117142d0dee0e3837b0dd6285a1bdc6eb038e041c3778a530d860cec4c38a3b0aae28b42aa80b1015e017402d805906f6413c897832b078a0e5ca239513241643221bdc05b00b2139c11c903886f31bac4dd41c7820e071c51d86dd13621bdc44988250aea26b20e3c37b14761b7437b8893104a071c2ab823d13b9071e0e3894f0dba1bdc44e87fb11261f34378810712d60c3c8488d75042203f419d805b00b204dc0e0865e838f041c0e3854d24161bc401180170222118a0e3ca3b06f6253c36e81070d86155429981410bea06740e381c506f20c3c6ba80fd03821bc4231c05920510de651d86c30aaa1b7437b88930f2a1f8423187cd0da2013c4b2855911961cb4a23895912be138c38883110ab64ab41bc941b097a0404082876f03e622142d787408beb26041bd8a3b129e17d42a285430dba1bdc44e87fb073e224c41e85550d8a1b0c1bb873d109a237239ec8e3288e2652396c6ef12f517d636e8a3b0dee22743fd83a3113621542c480d1009e0e7c16981a908f21b0c2aa88930f2a1f84231807f0e79118ea0985f4878b017402c904d09ce45fa1bdca3b0dba1bdc44d88551422224c412810706f624dc378805919560e0c2c3437b94761b7450881070dee226c42a84e301fa1bc402c837b078a257a1bdca3b0dba284408386f71136215427180fd0de201641e28a3b0dba284423181070dee226c42a84e311261f34848821101fa22743fd86f100b2) (ReplayFast.packedGroup 6 0x3cb405e840b111e139c7f68f310eaa1d644068ef105b63d7c7934f7f8066029c2014f7788ea11dc7bacf2b133a3ca27afc72f1e693d762738ec29eb33cb42158e1d1ea309747994f4d85460c0a780c19b05a62032778c06705b21dba751c47708ea11e423d8f291e563cc479a8071133a44047518f229ddf0b4416b8f2326623c82767c20703fe0da434482c89d9b0ea47924ec382463c5a75cc3b51e493ace06884a89d63102c70e4ea79e4251bc78c4ea584a23872751c6130c023c7c1298f329d433c5c73f8f249d0b04b470e840f1e5d39fe0948f1b032e51cc78c45ffa8a2156a2fcc5ff0bf139f621385969ceb5134a3692d298871c346214d8d9e9a36324e6c3691399310e3878711188539ce24c92b30c2600cc201499588ee265272bc1831cad39b6988888a9ccf02fc9704e578086044271dc8f10ca62064407843c9c5f012c0884e2b833e48ac3c187a3023a4f440a34e298db23a12713c0cb082a4e826acc6d91c4e356427984fb1741356671386d91ab25092713c6db0db2389ca1284f7043634b2713c6db0db213cc27d94469c4b12642014c9989ee32626b1c6d90676357a6acc4f7178532263b484a496971b6419d8df89643011c9fe4a6b87920f8a52ed28f222e295600883ee94a3290c8839139049a3baa521ca4304aa093c7534a43a1c6096c75b4a2f8a221c0a4e6d237036a0d724e1c1d50b3d26f64de89c31c56094c71349c384aa09747bb49bd9f2e3e0c71d49a9968e32224c9ce6d24e63a7a4c4cb6d15fa087c60c48cda2b2233472b82511fe5255e07b8158919b23341298e4492933ac44ab890112923ac44ab89011d49255e758825904b6093c75a494984a63a82497cb210a8e29aa494c3e3045b00cc1164921803a00cc1f14021804225241ee89d90c6a0082486c4bd09ee13421b2c07100de01b41b083650e4a1b2c29b48f38206496246dd1cf24ba472a385c6750e163f1a46bc5510e4d00860108a62919b095412e8fe8804302b40168021119a48ba469c06b005200640368111025e063a466c6211193144c78348b986ce402a423c6830e150dee34491f086031b14364861480fb151482f402180fa298c45c890d0c42095412e825b1e0e0c0405580a9072e0084056809f123601ac0368133026a06241bd88d711a623345a588c886f701ac03688f31ebe41ac4c9833f125d0c063108f070dd6095445c8021015202b404f80ab12362434035806f00da2f94099813503120c0491b884706f6236a180c0ab013e00640158301044a240245cc021015202b404f80ab1236243431080ab013e0c2445c490d8c4224341a08915066d24361c694cc9203095412e825b21c123ce035806f00da420c7ba816702d242dc0978fe6917b1a141ee8f7e8ac717ac780437ba0d6264c0b281691eb101f61bd8621139a01f4a6a8563066e0e34a644563aa0201f2146c7cd212109a67a88f5c80fb0dec03e828d0ac609a4035806f0d0e22f2134c019005618841128269125224843758be50c5a24322b1c0ab01520cdc1cb428d86f602ac01586210f1e270a134c06b00de099e71482671c4a0a347154267851e0a44752407d86f60c54038806b00de01b43108a431ac6262452e89bd1202158c9bb89a914a20ddc73e8ecd1c5e3bc47698e6704ce099413480c300f9158e18a80ab00de01b41b085630e4623ca480c37b062a297438689bd131202ac037802b00da188452a82431ab239cc4d4836506c253244ab86cb0d921c8c392836b125244142f189010cf228bc108854120e539ce52883770bd63ae26b1c37b015600ac31086eb1ac616d48c34d63a4c20c5405680ab0d4135666b185eb1ab12946037806d1d9e3bbc73f48f3a4f6547a46dc8f30c5a236a521c06b00de533403a868706da0b1a4e6c09f004202a405680ab1236270e2da86ef0c3522f61b482c6913f02ac0548075072d211e362889e8ac71864037806d06ca22f48d9437b9d4652fc055802b04860dec2b18ec70bce29422b1c6210bd6158a1bdc37b0bd629421bdc62106f6158e5218a551e0e144c31989cc86f700a405480ab0056090c1bd81231cbd0dee055802b048601c475e83c308fa01ac713806d1cea01bc7598057015a02a403080e7033e158c761872f1d720b6419f837b09c23b0442385710a2e05243c88783102a027421f80c3018a192c75a93ef1d7d211e2c885931d7e3a2c06281671ce50dee0368e75033e039c0388ebd108e10141bd873c908f270c3128a0a8ac701b473a819f00e23af41e1847d09ce14742b18847101e10eaa6bc16703955336037806d26593a8e7518a62a99301bc036836906c14cb61b383609d471bbc00c802d0c422f941f148ab91564cb471b4e299c523a8c14a8ec8a2e31bbc2dd91709ddf0cfc77754bf815600ac3c78ebb0032093c1158ea8a1af1a1486b54ad806600c418e522d8b6a48b2a4fc677293d48663779218a387470c71a54938e2e452e318914aa91f15142a18abaa5ab0dc496a427586d2523c13a8faca91f00d40ab93e8a8e3110c2b28530a8d31a2417e92a717fe110c909431580de01c49c940ff862a03fc190486d8db621b2a32c6db26ba377aa2fcd6f28be3842a31c4450cd5517e2058e0aa8bb2e745e253a38d7e1c7c015806f003201ac8058e7100e941c666090710db23422838d0710a024e8aa2dc52f241d)))) (q (q (ReplayFast.packedGroup 6 0x2560788f1903420dd41208f1f01e6025c0708023005200bc08f8f350c1a02f40dc80bb1e5a122c24684891e523cc479585ef0a3a184426d8f2f012a21e4409897d1bfa051e32581f11e4102560dc8f2d091a3cc42448f2b0a3a02543c18849028e157c0e1812b1e351846a5d8f831161183679a861101e23c6403280970342090478f80550e724ac442580310e823cc430685ef0bd23ca4799842707fd183604b897d0c9618323a0c73900624e5c7948f2504823c7c2f7805501e23c64032809703421dbc3ac88031d0a22d470e4739890a12047ba46118dde1842306c0f11e3206841ba82411e3e0154079802f03e23c840fc833f0c1a09ac1458e1d049a3d6c78e46119e6a03c478c81a106ea090478f805500ca03d4079809701c200c40178d730d9a16ec0f88f2103f20cfc306826f0ca63cac308809d0f06052428b87ad0e71184601880230052047c23d84851e5a3ca47f193808c1b019404b80e10f764a743c192eb0292121424085171e5248ec79541f185123f4c1414097859a00bc3c780968133183430840978062006c01180291e3e0b7416882d71e4e3c8c7908e1d01324e7c1ac834b012e202c1268f1c812f3c7c16e8f2705be3cd47bb8f1f05ae3c8416f8f350cce3cac32582dd1e4e02641ac8f19067a0b447918029012e38740118e2d1e36026c07080310a3a38dc3c687910eb2205421f800707863ca4957840523e1026678f82d11e46047c01482cd012e0b74793802301760b5c790802f24920bfc1cb40979e3e0b7c79a84951e56126479483c309363cc416b8f2105a23c8c16e8f270132025c16680e1005e1a64141828905460cf41ac8f1d1e3207c471b878d0e8200ec70e4eef85be3cd408f848f1ddd4c4639586650d994c2621393039e664bde12a8e1ca5c3067497b52b38c82406c7994f4f85be139c2f78f4ea55311ec24284811e5a3ca47958071112d4a660dc8d732532017c202840b082e3ca4799860907fd49ce02a8f2100ce1d544068f2524bb3c9c0d28f17033649660948f1aa4330ba495451f99d4a3c8a8f8c0c700bd46ce1f2868b1c3a03746b98f1f0c3209347928f1d23fa52a415b82b3017247e421884b8a2b345640d4819d1e4e3c6c76693b0a2b3121416d8067236647c42f79158a3e3019c16d848500ae06e43ba8807101a1d542058e6ca367015c0dc8775100e20343aa840b0bca39b28c3c6530d2538fe16d8e3e8fd717943f59159923a3c7a3f5c5e508ee06e402b811f0bde3cd424d82e90d421cbc3258f2700124cbc05d8f2100da07e43b88f1880130b7402c8f17034a0cac91f8399070a1fac3f687810012027288bd11707dd082e3a38834823f38741058f1f023e09547994f7f9042387a08fc11f1e5202dc2cbc3c726f906e60658e1c823f047c796820b1e3e01540ca84770b2e3c5c0dc81b3037606b47938f191e623c6c16e80650afa033c40688172606387245ac05f000e0fc22cbc11f1e5a11dc1058f1f032a165c78d80cf116a139c79881bd036e3c9c78c947f05ba0cac7bf48b5823e3cb42cb8f1b08ee033c457c88f1c39165e08f8f2d08ee082c78f81ab036206bc70e8f191e623c9c06584e7115d047e08f8e1c8a374d3c25c411fa2b23ccc218811f07f63ca208fc11f1e4e06d478c8065035e3c6c06381bd1e6206e478b820b1e3e02d424182511a623c8c16b8f21049a461c78e411fa2b23ccc1058f1f032a02dc05180b505ba047c78b81b3037606b478c8f311e36019406388b51e4646cc2cb879d0a35165e1058f1f00aa0654a5b880d1e56121c2418f351e5210ac1e78596a3670e649e748b584161fbe1288f1e8a3707342b9857b097210d4797411f84163c7c1958195016e028c05a8d730fde4b7c08f8f19036e0944798824d1e4613742738f251e3a4f7445a8f2f1e520adc214851a8fdf082c78f832b05ba065405a87850fde094479193cf07320e128c3c2a327b9456610582551e3d4386a628288a16f16ec3338616a107032470e420b9c3a028c05a878f03fe3c7412b8f230612387479282571e460ed41d4820b1e353e0e424880487ab10d4989420b87aa3ccc70e80c71e4e065405b80a3016a01446b9927b0f1e267c1238f251e3a082c1048f210c12181c30182570d9a3ca479a8f23090a3bc43ac8fed080a102c79688b5060a477425c4f7f80ca1d121eac3d51c393d7e151830487ab4c2412d81ff1e39081e2298f2a822b081c790806703fe3c7478b8f5f05e2139c79881bd03de17946b98f7f1f060f5479581151e5a037412b8f2287ab029c10382090b7e4864a4083d49f073c7478b84e71e6207bc0158025017612342498f2d1e56387408ac3c300ae00ec98a8e391002045439f4f7f83fe3c747c180331c4a3dfc7944f5f840e3c840ff8f1d006600ac01282db1e6a3d7c90a8f3109ce3ca43098e249ebf0b6c79a82cf1e463e0c7af50738372048a835c4e102363cbc0cc81351e35417e2498f308f7303643dc40098012046a175c5e505d63c841728f2305e63cd402982cd2636530a7f3c33f02913f1e0d280530656002c3b792a30f52003c11f400b8012002c9bc4f97859a0b941738f1f1e4e07e41958f4f847e1eac7a74f839c3a180c12d8f329eff139c7bbc72f1e613d7e06e8f2d1eee38741268f1f014a3d7c7948f7f04853d7e06c8f1b1c3a0664033805101ba) (q (ReplayFast.packedGroup 6 0x9bc794809701c2008c014811f05d2070c2c580bb01ba3cb423b8d310e8a1ce4798458b82923cd404a8f17033e01941378f2900a6025c23984950936123c3ba8f2b1e623cb440383c309ce3ac41f7433f81f606820a4c0fb1e3e025478b869302923c8c84185fb1c3a0cac3b68f2682931a4c05c826f1e5203ec78f85ef012a3c5c0cf80e1023e0b8c1738f211e4e07e47cb833f06563d3c27088ad0bf63cc479787a703721e2c796858b02911a4e1378f2901f63c7c2f780951e2e03840118029023e1a4c05e81b921061d0405d8f2d1e460cac24684891e4e3c947988f2b07524d94455469381f63c7c8fc80951e2e03ec78f85fb1e4a0cac793826f1e5212140cf809700ca014c3ba88072562212c975878b0bde0384018811f07520e5c19e86930292192c28b8e1d06124f3c0538f2d08a21d1e98a8f2a8bf709bc2fd8f288e8309bc79480951e2e03840118029023e02f40dc80bb1e5a12342448f311c9e3caa07dc0fb028f00bc12240fb805e4a2c2f28f2701f63ccc2fe8603028d17ee24280951e2e01940cf843f81c2025c3a2414784de3ca479a8485012a3c5c0cf806500a6025c0708031005e0f4c79190830f1e267c97592b101723c843c5884b067e052428b948108a2051a07dc09504de050431080fb05e6090207dcf930602185436380fa84df387413780951e2e008c01487471e3e0cac793843f034e06647988f1b092e38b47dd443f812a3c5c13787471e3e3c941958f271c3a1d0421f85e500a6025c018801b004600a408f8d730eda3a94791889707523cb41cb81b90dde4e7c12a824d1e663c742fd86010d9a3cd407c8f1900ca4ac442586930c960c0c1b4880a8edb0b9c7dd47479c3a10fc0178609258a3ccc12e8f228e833874239843f04de025478b8029005e047c3a080a50e8e3ccc12e82551e464c9c78f47478c12180478f8f350656094423d8f271e460c9c7964741823e1e3c78f825504a23ccc791860125523cd239cc32b0e5e3c9a308c0951e2e008c014811f0c2110fe018843f080518469d280dd1e4e4c9c1958f1e887f025478b809701c211cc24b849109163cc47958f2d034e01a40dc928f012a3c5c24b8f31006213741ff84251e5d09be13784971e62025478b8473034e122c79681b901c2025c2488f2b00d21d12137c031245e38749848f1f04de3c8c12e88331e6509be017811f04de0b9421f4519884e3cca137c0951e2e014c04b80e10062146417482e505ce0b8c79a8f1f1e4e3c840d2806704de1dbc0dc8f2d245e10ac79985e9106a1d1c3c293e28abf1eac41a4519812a3c5c04b80e10062008c014811f1ae602ec44b80bd01b23cb470e8f1b0332046c3a2922b00ca000c3ad8f1900be03dc07c8405082e489c799443fa5523cd4309824287a70b94120426f8f524d8c41a4147a30e3caa04ac095028e3cd41748f2305e606867528f1e828f051c04a80f11e32019407a80f3012e35cc0d08f2305ca3c7c13783d31c3a0954799843f0c0a3ca221fcf1f00aa121497581b9018e3cb48d98f1a87a709bc04a81a11e460b9478f805501e23c640a38065012e1ce49758f251c3a031c92c426f81e23c6404a81a11e460b9c79382e31e420cfc1728f1f03f2051c05c809701c200c494e878b04de052432586530a2e114479541a19d4a3c7c70e802f01e603d46b9825d1e6609143038a24828f025405c80f11e32008c014819703423c6c7938e2d05e23ef470e4095828e090478f80f501e600c46b992f71e6602547948427244d02560148023023e051c05d80bd012a3c9c1208f1f00aa03c478c8065012e038401883d31e6a17bc75284851e4638b406e8e1d1e363cb40cb8f25013a4ac471c93b70f06212c795833d0292145c349864b08a10f4e01880f101e603d40a380290046047c05d8d7304823c7c97b8f330bf2157c05e80951e4e015478c8065012e1cac366872f1e62068c3ba881521e63cac3318812865b0f0c3b64327a7b63c920a3c0a7012a3c9c1208f1f1d4a3c8c7668308812b090478f805501e23c6403280f3012e03840178375034202540e183d30f060c9c2398499093612543ba8f291e623cac40a851d1c6e0f0c19f8147087d0c9e04a82411e3e03d40798d73064e17e4981432787a61e0c04a81c301e23c640d0837504823c7c07a80f301c200c4017855f0c220c9c795879103e21eb479085171fcd0c9e01880950c22070c0788f1900ca025c0d082411e3e015407980f50abe4ac43de83d30fda1e0c1ba80e1005e35c46b9874103e23c8439481f9067e393413586cd0ee2052419683270b4e19e428c474180aa35cc32587290d9a19943a04611812a070c0788f1900ca025c0d082411e3e015401880f301ea157c3ba881507a61e0c1ba80e1005e3cc44248f2b0a3a38dc19f8f2103e2192c21f83c30c21212678c8791102707ec228479180aa192c3338741976e3c822afc55f1e62120c308ce251e51157e6b98e251e52184423e8f2a87a702540e180f11e3206841208f1f00aa019407a80f3012e35cc04e855f08ee11d47948f2b07a626722afc03101e603d404a80f11e320684032809704823c7c02a81c3013a00a4011811f08e602ec2af8f311e5a4cfc8fc46118d42183633187290d99157e6b9847909063cb479480dd07a63f0c7ac8f228387008c014811f017a06e405d848f1e59) (ReplayFast.packedGroup 6 0x267948f2d08ee38740dc823500a2002c08f8071264e3c7c00482411e420c2499c8f2505ce3cd4793925d1de21ea445682d986563b0a120c11f247e4cba004c235023e01c49938f1f1e5211dc0dc843f1c3a01441208f3505d202ec01280591e2e0adc790866705120e340048f26856f11dc70e81b900a23c941d48f2724ba0cac77887a91069090623b8e1d081606e421f805105be093478e8f25076a0ea478d8f2703360f0479092731de2200c45a42359e5202e411a8309264611cc21f841f1c3a0adc78f8eb91e36031c2af8f2d04823cd424d849505b23cc4795880300d239642facecd1e4d090670e82df049a3c7479282a307523c8492e91591c7209022afce1d1d723c6c0638473017202cc05680510016047c0a3933f09123bbc79a8f311e560674034876f10063d74a5d42d99c3a051c24a87471e590ade99187250e420aa64cf92b7059108d605c830508e602e470e80510016047c145855f0e460c2415482b71e423c7403381f3049a3c7c79291fd07523c6c0c98f27018e066c16c92b1258a1ef4767826b0469157e05c83090a3335cc9e18f2487ab0f54793443f8abe4ce479a843f1e3e17bc79485e50a3249e22afc43f1e3e179420f8f330abe4ed41828f35017217bc2c5d3cd1e51157e20f8f330abe162c2138f288a33107c28c458b883e10fc78f82fd0b163cb42f287eb0bf617d495945fb883e3ccc70e824d0bc23c722afc41f087e3c7c17e858b1e5a179479986470abe3ca43f585f59d9a3ba22afc41f1e661794323811f0abe125c2fa84991e6917d634590a08abf01742af80ba8b171794799811f028e3cd42f78f290916225c215855f805a0ff221fc5e51239107e70e825504b63c7c95b8f1c87ab0eb478d43d39e463c741e0c2e31ebd0bae16a876e84df0c141458e3e8483417c795420b88ee066420384e10416003452e420b880e082a11ac1591e31082e0cc84e1222d070e24b840312863cbc20a81b900660f041e78f2b08ea092464d8f211c763cd20a3c1c31c3a051c7918f330fde029420f41c3828e3c8c799848f023e06841798603140d055e06d848f07a905261e38e7c828f3ccc2478d7301ba0ba421881191e4a03749e793c302431a2418241198a9e12e207dc42b1e66008402e811f1fc5025e06e9218812b387404a80971e460174794847d1e56016c78f8f25016202846b9824d1e3a0c1415b84551ec1025607d811f012a0ba499f40fb801600ac00c802d00e200847958f3308fa3ca4300842b1f89025e02d87ee812b387479182511e3e387404a927b04ae3c7204ac2f30fdd002e6b9803104de3ca407d8f1901ee03e40058473090a120c23e8f351e623cac297860d08a1002e0e18f35028e3c7c0058f31004600a404a8f1b220247e204ac12103863cd40a4800b1e62055c08c80951e2e025c0708199251d070e0058f310242055c08c80fb1e3209bc79480951e2e008c1058f23268e3cb40e188af1e35070e090800b1e62082c7918119012a3c5c0a38f1f02ae025c1378f290bde070a105c1470341048608c81471e3e09bc79480951e2e025c09082351e6a17bc7e382411e4d048605c8119028e3c7c0058f3104de3ca404a8f1701c202440dc90831e5a3c8c30882e905c6048479a8f210f0a17bc10542358232051c78f80951e2e025c07082f505de3c9c79081a506564cda08cc1471e3e002c798826f1e52025478b811f09c23cbc08c81b92106055c7968f230172164430882e905c615c479a8f210bde20d4a8b83d2823309bc79480951e2e138479781471e3e002c79880fb1e3203840118029046a06640d281191e363c9c2c9872f1c3a0cfc79a8f2b0bde0f0c175933d1e5a222c402922b20d63c92175c593014a02e4907838f02a23b7211ac1471e3e162c793823504830b9c8fc4235846a052421f8f34846b025478b81471e3e0904792858b1e4e03ec78c8053012e047c975929d046a3a9479183a928de0e5c790833d25b20a2c181424185d6157c79a81490481162e04a8f17028e3c7c04b80e106560bac2af8f3502921d122afc0951e2e025c0708745087f09bc79481471e3e17bc345800b1e6203ec78c803100ce01a45278f211e56124c29784510cd23c52175c1471e3e002c79880fb1e3209bc79480310172090403380691e423cac177852f08a23cd433485ef1e2a293a120c095087e3c5a0a3c241028e0b947919083012a3c5c1788f27034a0baa1e9c0fb1e3209bc79485170a5e37f4795433f8926516a0abc0230052047c05e81b901761234796400b80163c7c1e98f232106025478b81a7005e0914175878e8017025478b800b06560cfc793400b9d4a3c8c1378f2902ae3cd42f7855f012a3c5c0d384e7012e03843a0800b25450cfe19f8f1b1d4a3c8c1378f2901f63c6404a8f17012e038479283a928de3c84033858b018e38722c5c1a709ce4a3a19fcea51e4609bc79481571e6a17bc19f855f84de3ca404a8f1701c20b8c1738f211e4e0cac2af85f4867f025478b833f03721d04796832b064e3c9a19fc26f1e52055c79a85ef1d4a3c8c04a8f1709ce025c0e1cfc71e4e3c941d492ce82af3a9479180951e2e069c1378f2909ce025c07082e903864a3c0a4c0fb1e3200c4017806700d23c8479584950cce0a240ab845081f703ec19f8f2281f7052479a80fb1e3e025478b819f00ca))) (q (ReplayFast.packedGroup 6 0x1b449c24e4f8daa40ca726c6ed1ecd08ee2a3823a83ef1b7c0fb4b1b8cf22c6a71dc67722bd1f2633d87c89c730e3ca7341758a9e05d271bc5732a2138c61b3935a82ab15bc0aa4e218a8e418a1fdd21d07f611c21a0c52f0681387606094d69bfb067c7104077851e01da1fed43707f935ce0da94829ae30e9c3934d318a5e1eb2689c2ef0cce50623b9c1a90ee50bc6178824699af0a643448f6c99370d9c9284c5f83be0efa5dbc6e721152eae95a86fe955f08047eb4a378dda3e2c87791e52a3d289637085010a864fc437b48a38a82050c4514a078aa2496a4dac551283d25f60ee89d092371a24a1949058db65212458c377068a059478948af891e0902456ca37047922ae0428440911f040c9cd48338b9e25fc4194883891e12e243cc21704322f12339c69527ea19cc3418a1890971b4c36a8c8c8b7f16ec2df82889093012c1f148359eb60122419c31106451d463a88734902b49ac19848138d023db2405c6e30fe31b4496147ef871a1d4498e47ed8422471a3f5c21b0d651ef61b391b48f571c4418b88848d671b5c444871910c61f5435947a98cf6087c42f87cd0d671acc2e747a785b21b1c4b5479189f61bfa3c2d1752226092c8a1477b88ee223a3bac19903951dc61888baa8edb180c49647678dde15a434e87308ea30ee41db91010e651d1e1e8922e8e830bc49d54739805e00cc86b83e28d4f151c77e4693808e4e62334c6ef0e69184e9af87348c23197c95291f08c1b11fca44460791061aac2e645fba1161d4493845f581d6056a2e8c0eb0356056a2cbc6a723c5045608a85970c5e18a469c4597936a34fa2c9c681211d162e35c82068abf086c21583248a3314048f144ab89561464747824d2171146612b824b1d1512ae8588e8904a242b2248c3590a5910fe341827906d20b22215c97f0ba1107e35193ea87ab151c55743d380e2016c1799064879f01c424994a4868306dc800433f86de0d9c0ac432781ba480a175c29b0f8a0c7a16fc68304f219c216cc44b27790b46689944119ad0ade38786d509550ace344890484df11e40d4880c84830bd4a55423f819a0baa104c36f0775070e0da90b2823f033c9e441158ef638c465a40fb808e3c3204dc0c72685025606a82a72941003e222868127e9002e19d8701027100260048e1d00163c7c16882dd05ae09347918f271e423c7479283a91e99002e004809b00163c9c16982091e45002e004809b0015002600480a1001e0254751948c812b003c08f800901be025479581151e52029407d921c812b120423f8094823f003c08a8f290012029c052811f01ba4aa47968f3508ea070c7958f1f079e4bdc9bd8f32838704547948e1d08f211ec7988f350c26070a08ac477090a120c79680959e6a0254798400f801e08fc78f800b80163c5c00480bd014a38743c7824724fa3c7412b825b1e463ccc06e80d90c123cb478d8f29022a223a11fc00f00163c5c00480bd014e3874028825125ee3c8c7998f2501ba03641d48f2d1e360664120880d0ede1d54401823f000e00143a282391116165c794424180ce0194753423f801202f40538e1d00be10542058f2f28063ca2007c00b1e2e002405e80a71c3a014479381a5047e3c8c06e8f2d04823c7c1958255049a3ccc0078f1c848308fc7918f270413387495b8f1d0076002448e800b1e2e037479681a5017a014412d92c5133e3ccc1048f210c0e3bc43ac9298847f387412b8251047e3c740ff8f1e847f00240528e1d04a21e3c78f42358b260cfa007c235101a1dbc3a287550f520014007805f047e102c2f2858a846b019c3b38f20837313ec2808c5e8343101490e400b8016047c09141198b22480a004c009023206820a3c595067d04660048e1d1ea2002470e82571e3a07fca3c40099e46107c799800902323c7c304891c823304647968f230012017408f8235028e11ec23a8f351e560ba403880ba828f08d47928f230012017408f81471e6a0ba499c80bb06820ea4a6641479e4610fc0a38f2105ae046479681b91c3a014412080670ede1ea441a823500120174005811f04de3cac03880bb05ce0b64793426f9e4610fc0a38f2105ae046479681b91c3a014412080670eea1fc48c342419e4a3c8c9d4925c846b051c79081f905ae387479281191e5a06e4791800900a202e42398497092212647988f2b1e6a08d473f81a71e2d08d603392b10f7a09ba0a3ce1d049a0f4a08ccf23023e107c7998009091608d478f81470856046442683031c3a093478e82b31e4a3da419d423585ca18245034147883e3ccc004848b08560902004c41f1e6608d400481470862090608c84670a31081e3449230828f17ec00482071e52107c00481471e6a121411a843f1c3a0f0c12080c71e360adc1f88801253a0c2418182e305163c840fc8e3e856f3874202840f0972166c797424180d2107c00481471e6a0b7c79484851c3a0144193830906063c94171828b24ba3c84958865303f24c2a004c2351e5210fc08f8f2d00123cac15b8f2100de4cbc9938f1f0482016478b8e1d07aa38e416e85f487ab06640d283d4856f3ca421f8e1d1e5a0024795855f0c1a3c7c16b82b71d4238e2306c235023e016c172891a8abf00247958f291e5a157c2fdd2cd1e3d157e21f8e1d262a200494e81f905ae38e499c8f251e6a497471f82e725fd) (q (ReplayFast.packedGroup 6 0x16c7ee8e4304a23f7a73dcfe91cf6391a72bc9ff149b439c89282571d79284602789bd83d205d24dbc5111cad264e126903691f3264c0b589bc917f11dc1f7483986ee42bc8e5458980b6095c1258ec0809f013c4ea437989f62eaa0c2c30f1ee9013e02789f681a30dc441c404f81a2013c0c2813503ba041c19d80b3016202bc36c8f070c76045c2aa90a10c26204c350418586f20bdc4c0804f136e016c02c8017004a16240c2863b0c7a002c11580fd129e2934187897509561b9c11c87cb0736411241cc08d0d120b2a2c4c5891e0e06123a7c3710d0e304a2c4c04f0a260cea1bcca111302013c05880a100ba016c02c83090676144c1bc8cb90b12293411c903709c2448a2c4c05b002e009476d9129049a095487f942f22f90de602e80591476045c279837881a303444c080af0142016401180170b12297c2898111027207b42b9874f107223e4081894e9073005c011811101620284184805b004a08e44668e450c7a095c1158fdc8e9f005c011811101620284184807f00b61d3c11c8fe88e9f1d3c02d8059047240dc75a912901c600e4285883710721df43ad811d0123024402f474f80ba016c02c8239206e448c27091288b1329342c4874f1972297a3a7c0590046005c90585868b13144c52f4587822204e22bac4f70e9e0a5e2a391b6830b0cec02740d19e62013e02789b7243e061451d89dd0f22224c3e6805901a204dc07e893712ea257a068c1c1126e28ec4ee8791113a1fec119805b07460bdc4af92192045013e2ba804f12aa034451d818593aa143c72b40d1944a24ec027c9d5080a15d44db8059009e0a5c07e8105030a28ec2a1813b026e13c40e08587243e259437b8ffd1136227442a87fb0b120e7c23c80d103520b4c50891f900be1d5445f880ca43f15d452f458780b6161c42888590f9a1fec1d182f723fa261c84892198422252a8fec96523ad061607e850f030947e602e80591cca139c770429793aa15d48fe8297038e28ec72bc05923f10a5e4db857513aa47f436a840500b2008c50b813d02763ca40e08e5702c6077451d8a410a863b9c6f98f9d052e22a28fcd1f9027947f627891fd1f3e150c2878a3aa3fb285c2878a3b195620b43ea8975130d47e60ee8f288aeb15d44ea51e780b6252a518c4bd146147962a094eca37b16ec34a8f14a36f13dca5e51b584ae3b028d9c27f06c5467e366835b18591fbe1b3838d27ca1fba4b2c6e10dc625928ccd1930ea10c0636486c50d96186ca828300a31f19ac33882ef1859461e1768ecea2eb43d438090fe9f1f1a544b84e4f9c9e0c8435786b51f1d459631391c69fb316e40ff85e296732e1c59c84f7165d2d362808ae2813746748c584832316433c8cb905501363baa574cb4d15d13d8e7b1816902ce3f627b1c00902ca3d8a8afc65322c9401680291598c6218d46565005a00a32d286ed0dd0b0246f2240c47b090e12048db511787c61a14a8f4a5d911e040c77e47698ed2129a006ca5d001a445a7a9c06300d23d4a8a1c36906b9446e17d8b628ed31da403d5113819e4b8287bc6cd098e131401a50f3985e32141bb8c56a1af00f49dc4fdba79e02e47ed50b98e6a167c457859ca16b0b7c24a92c8808b011411550b383ce037a858d1d11a6e34242798ce4a15b317455b81c5194d09b60fc82d704d9423e1b482792609392636b854702063922501c06f1405422e0329296a10713746fe4957836a0d5c4ab5079a1ee1bca835c38d20cb0d9c1ae505f8a061404592457b8af643642bc94388af715eca1c504f843e17ca819c10d031122ce8cf88b32271407e2a485650a693f9e39991010e693f460c48fd102c13f9603382cf0edd3f6e06e84b89fa70e341044fc784f217b27e2c37115b53f0e3a3861e866705041994fbd91023eee1ee8646902b0ddc40a839e9e4f1c0c2788f269f2f542480a4f9386ee4eec7e74f838da646627bbc1b702b9228e4ba92671e49165e2cb88a29eeb1b8c8074f678aaa45e27b2c4391ec31a549fa4f57a09e3d940b28f569ebf1b7c31586f49ebb18e4a8f4f5986e22ada199c333073d3d462d692709e9f0ddc18b83210f961f543e687d7113a1fd493f4f4d803e04e279ac06b05811f76392848b0fb9007e018801f02213ca600b80231e513cce0a1952b0fbd148e2a38143097e0d1629183449e631bc419d4f2f96ca2a3c0818bd09e5b040c7934f2b809a17849ae4f29822204ea793d11b20293c961bb83449e47407c5e74f218a862a1a78fc3111627086c5894f1d8a8e040c7f24f1b9e3630e278bcf1717953c6e552810316f53c6621385e29e2f2a8c0818c369e173c2c3cb4f13984a19dc6154f0d98fa19dc6404efdaa120c8a777cad3178a336c8308d3e9d9f1b1435f86cb21c13b3607990729d871a54a404eb9a7ca495270ec1971c3919ce2dd8672915f036c4574cd79026335a105c0cf0415265606789949d63150c8c74ea786d23f6a62dc67918b53a960339078807f030401f429f8b8e0a7a039c5c700e538e605a8e3882df151c0b74ea384a252d2750c47d243d220e06e88828b17153c2c54e8f8a9251c2744c5bb2169283605f8a0c9d0b143c9b3472d82ca1cb251cc54f147117460b985d09363018c4d8416183660582157c201055d39fe1c991e690bb19ec42e4e7d8daa50b24b7c6d512dd2c4e33b8b129cb3) (ReplayFast.packedGroup 6 0x482112c0a106760894027839506ea023c38a86a30e26093c2788cb51cb21bdc3fd87d511260e7c41281c105760cbc6fb85150a92460c82181231b360d0c2738ded243a4e04262853086872f9c5c58aad09de321a197c22506ea1c543898e590ff60e7c04780a10ace42b215dc04f0e2a1abc356925701fa0c842688b88849f37cc047824f0ace3252127cdf3009e0e540478df7193a137426d8d9b1bda51cc52d921d0a7108ce5c584f7171108960508c5c83271a541c141218ace1cc208bc54b2695041e268926922f102c61c9869b0e65028605080b10ace023a058c70f19460284027856d0166041c19c80b0820f005c1c694cd0fde1ef48bd86c5294e09f483540b1992a005c0278367071a5334050856d0ade02c438a8713022e0eec9538cb51cb2041c3ea8beb164a4a145c64117802e079409a80bb1c2e49143234107802e02842b7856d0aaa013c1c694cd06ce1c543518713202e39640e087d507764a9c5f694b1172102ce3868cb28163013c1c680b10e1a1bbc3998695196502c600b804f071a53340588339234502c602783670e1a045465980af8db619fc86f40a1809e023c03f804f071a3ba439b8669294640eca39836713d2092464a85151c2638046eb8e091b3e139c1958be6811f1c3c651407fa63a1b0c2a485b280bb152c2258681289214d48f784c702b1016e2b3859e80b31a0c393404f8e2230ca013c69513d5009606c8f04802f013c00b8339009e005c02c89b71476045c2aa810700fe1c1c774838d0a2624cc77d89c11316156407e88d903b604da011c6a30d5a4d5a00bc9d5002e152c5088a3b0046255449b8a251275008e50880171476008c4fe8a2d004a1f4c41580270206154c47f402793fa12fc29d8f0909a10096011898713fa13bc47f8553002d008e00b8a111476009c012802313c614044838690804f257c28089070aa6232a012d1cf0a0227da011ca11002e1c74806805b020e1c943908a3b11261f340138025255a008c108821b0dc61b7c4bb8f5d12f5009e02780b3015e15c498e4025931e14044838553119d008e44987cd020e008c012833d0622330c956831d0422224c3f088910e1e013c05980af004e008c2b884c90e6a1b341ba83a90b4e0d0c3a482630586343a02dc017142228ec02d8a17130e2554047838500b9023e0278059026e45ec07e89a680bb005c29d804f03b623fc4fe84bd02063e6a02dc1071476259411986f71136215402d85530b0d016e027853b038216142aa8735075a479c10889812046253a01dc36d1209005e50880af00b600ec1c2805d011e005c12e8255014222ec09a91288143016c5218b471b9615da00bc08f009e02841d5801681430894047804f23ce0eb400bca11011e005c01d81c100ba0e1451d8405020e1cd42aa82bb0a8a0cbc50b8965202d005e027805b002e00941b683b107663cc2047c05d14220e1401d8a3b080a013c05780a100b6008c00b8589024204cc0838225049e02c41b6833f075e023c72384ab1202064c15d40b1844a017405880a100b6127c480825504b636d48d7449f942228ec01d805d0b1204840998107044a093c1c28405057615141978a1713ba418449d432f865e27f44c38955086b040c79d432f8df2224c3e6857512be24dc9429023121e086c48289ec8577013c1cc88ff11ba238c37086f9097a47f44498891104a20bc65584ed00722eea127c04f080a0e64057805b0046155498e873502b20ea472384ab129200e42be819d086a4f148748165049a4202090c03b05750176112849f0ab600ec05880a10caa04cc197824f019e017409089c880bb016c02e8e470e8a1c9c6ab8d5d116f092c6ad4745809e02c405780a10046005c012836d067e0d9c460405d809e017402d805927860ea46b08d4d1ab6353c6b281a505ba0cac0718477116e1d124e4c723009e02c405780a10046005c01283bb1c8e0e340ac86891183023c14089c904ce2302197c04f00b6016472d8e8b09560ea41978e928cab127c2c4c03b0b0f016401180171fa9127e2ad8135093d15de02780b1014253e49ec449f809e016c02c8e651d6e08944a583ad093d156e5088385007602bc02c82bb044a3ca475788bb0b110e165209410849f00ec0e08023002e0aec08881c100b6016409b8225049e10bc75f424f809e02c4050805b070a10d44a483050d1248c46ab824f1add0e16027839900b239447358ead0332038c1258ed907523bcc16e832b27c64d341c242bb80b2008c00b8586832705ac0b28f4704a23d2a01dc04f03b6297c0278a11044a0aec1b78233007604cc0c9808d009e0dbc112805b0ab60ea421989488ab715dc027403b809e0dbc0b18405016202842ad803b06ea0eec1bd8304844b005c0128f75044900ee027839900b6016476d865521d640fc860803b17753b6e0278ef51d5e0ea42c4c5891db51956126825122160ea487f455b80b6005c01293f71ada37541268dc28577013c508836f1476016c02c8017004a04f41f4917b026e13c41ba80fd134e0aec39393f71b7a357c1268dca8577013c1b783bf0cea465434182bb0caa063c0a0855b280e257a4d3c95513fa285c2ac89a68ab7473c44987e1280e24dc2ad898e9d7b1a0c3364e4780b63af47ee8e450496391a7eec24d04ae3fa27bac04f06da005c01293f729c93cc6112894a9d7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224c8a690690f9a209441e832b068625ec96e8be8934f0e3498e94df0e65263e1c6836719ae076c1f486bf0776419404a8649200a0e040998e148fe732945c787f3038d262e525815b06364c824c3c9b50caa15ac3d7407f8ace01fa32ac5510ca9260637087f092fb086448f82fb10ce1ed48b2497b971a32846459014802f005c50147ef802e1fba4bbc017217125be00b8fe692cb005c8d148af802e22ba4afc0171ae51d4600b8750879f005c1e74739802e1ce24aac0171435187600b861c929f005c94940fb802e03ea04bc017012d090600b82409277005ca344937802e4b5213ac01704e924ce00b8fc8925f005c7d6490f802e4a9a480c017232523fe00b91008713005c1c448e7802e2ffa471c01716f1237600b8fe291b3005c9cf48cf802e4fa2465c017294d230600b94829177005ca4848a3802e38b242ec0172815078600b81e09097005c90a4833802e4e923f2c017268d1ebe00b933e8177005c05d44af802e12ba01ac01700691eae00b91d280e7324c62e80730db205c4425804f0fca1ebc3838cad156e329c5c8810310661eac3de8369022e064c6518cb1097e43f45f648338206013c446882b195632723d7c7e500e61b640b8804f195a2adc5c881030a9e246c5938c9d043e12f42888f0717da190c11383030c422cf471d82fb0f521d9c2d38cb31fbe1ebc34a801f04be08c472647e580e61b640b88cd702e201cc36c8551088e32b21eac32f259101ce039853b07aa172464a854b196a327465390ad19461a462ab8baa8b93153c03943d58aa601ce64e8073192a12f42e48cb507aa329a2e4c543194d0f567fb91cf17d901ce0b88cad00e632742e483d50f7a013c25e86910a8e2ae455a84f70b562a4447a8a828f7b19dc65945c986d21eac3de85c919391ef62a3892f15722a0c80e91a08f5719ec59345c986d2013c2e48ab917262ca410f8e4887ab1a0439386bd0e8a0f5464e8cb517223d0c55b47458ace5122348ccb50b931b8427b804f205e3c8c8f14073802e32b40b8836b088e1af438d86bf0d72402c6738c0717fe195427885c900e625f40468da30881195600b8aee8b93005c5ff81dd12fa15a405d808327e611c42c4c4491091111e48d8813053d0ebe08185588477487430f41f7a86a04820b8cc93088e152c0fb8c3302e216cc11d86910e0e32b46538ab7164e52e433d8589196616ac19c8a090c420ebc5c84589809e112c3408f61193a32c425e8b910b521b9459b423b91ee16220b8cc33088e212c2e486910e0e32b465390ad0caa317455b854b009e1a245c88103193a12f42798cab047650fc416849d0cee1e6c659817108964ca2383c5470a862ac2348c5c9186607dc36c837b195a329c32acb270cf6150c027904f172117260fb86eb088e152c288824e8b0f4f7c29a41f7996a32b46198447009e324c0fb8567194e3ecc64e854317da1b8425e83170b0e42fc2e4896e8b0f1b849f886f283ef07dc6498cad1866111c0278bed0b0e329c7d985430caa4a0c5c846558a9619d433d8677164e32cc91886bd2891161e00b8bed062e276451c85870b9632c432a85a9095a3f248c9851b0d861cdc593895928921a2c0a087e5196507de649844703ee159c64e84bd0dc2401465385431f663fdc37941f793e24014649884b088e30cc6568691194e150c7d9804f23c619d433b8cb3089651247b084bb03ee32c21cec39d04c60bdc434469189da31745f68a2b239e224c3f08f252396050413189590f4e12ec65985ab0f55198e02793ea8cab07a48c145cb802e1bbc3b38fc88b671a248084589802e152c3758567249e3ba451c83911f922ffca10901f13664f7a2c3c0170d721af42b38e8f14723f222c2c21b0b520c3c87d8f808ab7144460e41d98aa6020c0ec453985123f5c17687328a4716ec8aa43d58a7e0f52223cc930ab6111c375804f194630cc65684bf0a462c9ca30833909e232745048bed0dd218845c8885d196614e41b7855311cd148e00b89d90dd61b641b6868906f6476455b8ca7067232743a8855706ea148c5f6455b9926111c37586d90ab618846198ca318ba2e447938103156e0dec5938bed0aef0ddc691455b888e30cc2ad8ca30a7e32b45938b910cf6087c02786b28ab7328c36c837b18ba2e4455b81030286228c5f644479926401422345399e5a2ada223ccb5195a30cc6518b9117da14fc25f804f0dc613b422386f320f2224c2e5945889db13dc64e44ab8d12023416441f797220c440fb449f802e1d441c89199254e317a1d7c21f020620ca112c27923b60b7a083d00325cd02ce059835912d502ce340844b0e5e19ba047d449141e1b1c1d8404f8166013c278808f075e329ca598c92809f324c027822481431c543568103020d013e02780a10db2204a1d8c54b08960b645f18534844b1c5435786ad156e2e44081950c8143028405940afa43a48b2050c0a1011e0ec41128725015d0ec604780a1069f16dc2c94225802e023c11280a1062a16dc33f86db009e1ca439382d907c209fc1a790f6844b089404783ab0e6902860508c950142145404783b1076716ec34a85928763045431f8e16875f15242b3824f07571b0ca2443858a92159c36386c10a62198c09040a18142023c2b380270676045431f8dfa87071b34197c01726a50aee229859c849f005c2b388f72172) (q (ReplayFast.packedGroup 6 0x4a145c04f818aa61bc41b8808d1f020644a398d169f0303f479e8b809e1313b46328c6d18eb12f47844c6387ba318c27686e303721bcc449885f18e9318e0dc84ed0dc61c347ba8c631e1a14627bac6e3238531d671a8c7496fb25d45be4b75861e2dd2586c4ed1ea64a145864f5d843642427a9c6e321221d3412593fe9e970bec59f4f47a50a2cd2012d2bb01a200941a14f438a8a4faa799c6e323492b8610d821915c13cc633c8b1e96eb0c5c5ba47bf900e1efa796d1a115ed394e25e8c96987f2cfc7298c3e92ab23dc4aa4f298dae4d824bdc38d12f5111e2a984469e4f031486b4077817e01da39cc02b0e711dee063877a8ab715442ad422586d20892791c0651ea53c861aa91869e13150c8034e2b8e1a50aa303c6d30c0d17ee37385fa874315141d045198a861462073c0e71c5539fe05a8e7e946f18dc51b4739803a1ce2780c0cd1e01047e0ce811e996f1b5c87d45f38e2217ca5a9c67f16a513fe65b84fe84eb532413a492fa7ca24ba586c37716193c163719048996f32dc82f8505165d3bf634285e2822f1b0c08b4efb836a14d254acdf71df6474454a4efb853237da77acc1f0a862fea646ccdb1f822b4a54acc8d0a8631945fd8ce1166a317c61c453d8a7a15145634a939526151c29f8a9495272fc42a08a929db72a5c2a08c0e9d5b2fd42a18c189d27202c60c4e6b94ce151457e4ccfa846333a45dc395072622ea728c3951f1219a2656caf71f82299a625c1e30aa243340758c82973b31443118c4c956b31f466d8c4b178913b62768e51173913b672884ed1d5a3a4c3868cad0e2e18c466d8ab5239e3fdc25e9370995b1b8c7568ab5195a3b6a276ce6b03ba05d427649558ace1d9c4f5869f12a93bce67f86231a053b6e3188cda9ae704f46b990729d5b18c46954e938c6234ea735c4ed1cd61bc41ee946a9d17143c9654e6b89da0f747358b9d061e1c5c38a86311c1139ae5ce863119b62b4c08184ef0fa620ac4868cfe9ccb15548374e5b8dde093a72cc38d0cd139461ee84ec9c9b52f45624e49983e14045fd4e478e1a34ea5b3cb6d0a022d9a71bcc250c4630a2716d457258219e408185011e7a2c0a712d2290775384e3158ad49c13336c4798ad2973b18c46124b8f971e2e72700c48d091e1cc26fbcdf7157a151466a4df78a86151c5674ded99b613dc67f4da3861e33426cfcbc10a022e7a6cdc6e10dc6300a6bac62b185135ce09f80e9027935061878bda980b1b8c36f8c2286031afc1804ab1a0fa3fea53aca751a82241c5584bf78dbe30123b9cc1b0a022fda243c4870ee529d653a9240944b0d9c5124d6187f215c26a0d1df166219e466c4a41a91e29046674ba7973613dc5d34d0f8c622fd2602c6e10dc63012276c4ed171533462a38103222132fe3788c94997716b46594cad8a8647aa5c7ccdf1a5e2e3c8318ad4994b2f2c5788b8518be2dea650cd3b184a2d646268c5f18f9262e0db898a8c6b32fc7728411230913b631a8c9322b213b431093fb0c6a16d4895821117da3edc81144ed89da18d46494c998db61a148ec44ed993218d42764c99a7f618d45f68bf3164d323614c8d3318ee307c5a88c5f188d322e388870d18a5321e6598679164d31a611e8bb898c313f42818cba98bf099446d4c4b861e1b8c8e78907204635d444e8ad3042203f4255461d8c3a185a60ec13102660ee25ffc0b526552fae388870d161924161b88904968738dc8d6853f16852fa62b480ba97cf38949cb873097c718ac66f4b99921e07ac1b683ba955b12bc2b48976944f16d487783c72571196e5568a850a8a2e621a3c265068e289c32d4bab8aa2492a5c9c3b901b20c125c7ccdf0a8634ba5c6cd410cf22d725c5c6350c5632c25c4d3d90b412de65c58b7909f62e225c5c50109ee18ac6794b898c5633425bcc62b197906e60dc8c6909ee318259bc0a7016e07b2594ccbb0a7e33a2592c5490e4d292e3888a4a850b0a143374aef85ee011255cc5310e3a1b3255acab50c623fea55ac63120f918661e392ae8b7b186430b84970b7901161618045058d1a4e3498470956343945e54aad8a8e3c82348c53d0d212a460f3824093bb150479944af8a1e270c25789dc849f15241274a838a8e3d0a535c5470a7e2b1a32ac5510caa167c2b584ae926f126c49b4a5f8d3e1a7405d4a4b8e1a312a521c4bd02063bf42684a41a91e151c5664a3b86d24bea516c2b3009a29aa512c389125d286e3eb93fe942f54bc3ef434589820d12508cc991919283e2a785a494070dc44fec08d0aa6063a255c7fb095527de0f18208847708ec9fa49ed8a8a1fc24e1c56b13851a4627d869093c7416c39949dda68a02ea4bbc9770e61276634a841b245e45c24eac0a523fd272600b87329383052c48749b7875a25ba4c7c0df120125ee44f890091c715ac35087368fe71cd49eb87328f7b49d464147478ad215ac383c38f11c5198e8488975042203f425545c98dd625dc85044aba576429c068434386e212aa0e1c61303861cd20b8d4ad0e8d045e36386cb1f8501ce0b88073071a045ca66833912c9045e64985c9192a32d42e4851502e201cc4c7870706ce1fcc32490051c2a0d0c08b87bd0cc50d0e1c6836706864c744d381b1036e2adc1dd90db265a42ac04a81671f690d0e1c691a70d8a1b74377906515661bcc124814128e6) (ReplayFast.packedGroup 6 0x389622493bc9c1319ec69f4d7389261cc2329c6531289342e31f8634999f1b8c28c48f991f22332663ce4304963912652c03107c5328624c8730992f24047124c8d933e1db42f645e9991a3ada2f3c5e70bd217ac8c645e7a25e179c89d45638ac63aec2f38ec6991b44bc205913298eb0bbc1404c63a58a4a2c1dd4c6198c2538c757825121fd318689491b521d5317e75791150816443a2b1c5e90ac524a62f089288183030490d465398be09443294c5fa2a6457c8b64c3f987e3afc2038eba987f103c20a913c974f3b0489f840b228d2e565fb91e296ff0eb46b94b4f9ae60ee259ccd7316720ef2194c3291ccd2ce69868f6a801300e401b8008839b031c0e646358c6a3bac8cb840b23152cce9ca94a321412c7631b89149597151c29f8aca962f0ba43504acd9996150455e4a9594d6331c2a08aba84eb09d46158275162e2b3454a827509da2c3464c836b18121b8437a88930f9a2dc45818cc317b52c5e54d8bfb18122a0c5b84b0d86e23262566c275159a3092533d1a114cd2b365158c5e956b0bcc3994a9fa55a2f5254ac27509da307c5fd8c75181129e68b38bf4921b28ac37a427584ea1b8c2768bcb061e243454f4a7594f2040c599490d84ea2f2c4868ab5152a1b8c2768acd0dea224c44887cd0fae29d45864acd963a1b8c27686f511261f349424ab5956a09d44868bcb0dc613b437a88930f9a22443eb8b0d250a2c7255ac275121a2f2c37184ed0dea224c3e68299250a2d3c53c8e211665181e37a8893112a217c303490d921a09d437184ed17960c3c54fcf85201d2a5613a8bcb152a34ea489c6e312252a5637184ed12271bd444987cd1eb9016e2a4805a89ab1ac426a490d84ea1b8c276890d0dea224c44e87cd0ff6198c5e5490d84ea320247ac06f00d60b22328d417017513f601b82b889a7084482e44cd999e508c29f8d0a89971b147eb8f210e650cae6858541159909d613a832b068d08ce119850309fa2e521a3cfa5173d0cae13a89130dc613b437a88930f9a0cac1ee829709de140c55b432b8dc60d1c27686f511261f344ba8275113a1fec386866306562e0414b84cd0a06321c3f8432ba50a2ce214bccc109fa324a13ac6e309da1bd4449870d065609d414b8a8b173e233c7e04297868e244c14b832b04ea1b8c27686f511262e7c41287e115162eb42a3890d1162134c78d42758656244c14b86e3068e13b437a88930f9a09d42658907250a29ea265c4ed0dc61bd444987cd1e8d09d637186f511262094265890707c20f6c11e86e30dea224c3e6897511221f5c5648f5306ea0ddc13a8f1a8997132c269c3691931132e37186f511261f344ba87e1152a22c478d432b852e244c19584cb14ea3292265c4ed052e0cac5cf81dd257603f45d684bd09a50cae14b81dd12261a14371834709da1bd444987cd0e1a50ec4ba821117020cac32884cb0a7e23d42d385e3153e1b8c37a88930f9a22743fd866329321b8c37a88930f9a25d407e925712aa1bbc0e1c56708d2070a54fc6f10c8d194637184ed0dea224c3e6889d0ff6198c3288a7586d63262195c6f1052e1b8c1a384ed0dea224c3e6897501fa22743fd866303ba153c53a832a8ca73b8c77686531d952a5655a8a9e86571b8c37a88930f9a4a1458b429789da2dfc1958296919f19e457842978dc61bd4449882515162eb414b8b9e86572dfc48986e3068e13b41958a950e1a40bc33c8e2d14f50cae37186f511261f344ba88910fae1bc419d8f5306ea0ddc78d836907ba14541ed83e1119e24bca39899f20a20cac89a4b7f89da2dfc5e08bad18ea2e7a5bfc6e3068e13b437a889d0ff6224c3e6866305322a54328c6e309da1bd444987e10e1a40bc33c9457187e2c3c25e88db0ca223d25bac0cb00bd2c5e55a8b0695d7130465b4ab58dc61bd444987cd11221f5c58b491389da244c55a8f33174d2ad637186f511261f347998ab114222e0455a84ef20792ad637186f511261c3474e8c8c9423318450849138dc613b437a88930e1a244c55a8aeb15122e6c73b8fc095d71b8c37a88930e1a19dc5cf8fc115152ad627686f11eea2ad438b8eee956b1c342768f75061e3822489c91316ea2f12489c4ed1eea244c55a926c9227244c371834709da1bd444987cd12ea03f47ba81dd113a1fec386902f0cc6336c29f8ca124ae346253ac36b031a2906a399028922713b43868aeb1482196c4898a89177a39dc7a14a4195d61b8c276870d1eea29048178ab514e92bae37184ed0e1a2dfc5758e77177a14645cd4aeb868e2dfc37184ed0dea22743fd88930f9a198c14c8aea98bf13b48d24b7f89da3cca5beca8b0a822ee25bac4ed1ee92c2e12b8eea95d72c2c5758c5f16ed2c2e37186f511221f5c44987cd28762c2c58bc3771ea52c2e9428b0a92271c3433b880a868f0d1c2768912962b159c4f54913970a1b8c37a88930f9a2aac2778c64868f13b458b8c6503ba1b8c5c089130de6224c7848c631f020d1c41287cd047a2dfc9428b14868f159c79884ed0dc61bcc449886f0fc21f342a8870d0fe22df45ba89eb170a30c458f868b068d2df626584bd16f92dd62768b75192e31fa7c0cf310dc61c3492b87f10a7e31ca784c6e30de603f444987cd12ea2e12631c1dd25752e060ee8174962f06e437184ed0de21bcc44987cd18c614547848f81162e))) (q (ReplayFast.packedGroup 6 0x19ba32dd1a100ea09d41c28335011e39aa32bc07523422a6c13a87171606064c614903511261f3441286a317f5188e5b88a2b15363504807810317f50e860e283a107460c64577444381160f8a1d8c5a9196d0b7e37c889328b24fac3878b2c80eb01d4276862f0c42171c03989bd05be1a542dd859304650b7e3118b8e84671a542dd8d6080ff1a54757407595ca08cc16f807506ce0e3403f93e5088601d403f86572342273c1d8465780ea2b9433b870d281e01fc5be87f08887162c98e8e7f0ad615a4571407580ea08cc572407580ea0b7e57286770e1a196c4058a7f16ce3d0c5b6407595ca01d4119c677229501d603a836d23ba162c2a7868915ca19dc3869507199e159c7478a39126501d657286770e1a01d411982df2342110c371830f13da23cc597444395fa388457b42df8cee1c3453386e3061e2c6c539851914d908ce57280750cee1c3416f865b10162a0203acae50cee1c3403a91a1139e1be444987cd204a32b203ac54f00ea2b942d586770c9608cc37c8a871126159c4378a390b9614f42c384390886195c4808f3695cb2d945c38ae51c792a667ae8a989c7b244c6154ae586da38f45728e970dc640da74bc6f5203e224c78d87cd14ad2b961c2914b0b8e28ac37a8893137a1f3474b8ae500e53c16344854f1afe48c435f86bb216d2e1e5c38bca9c7b0e3456f4b87970e196c5cf8b7117821b8c28086f511262094a5e8bac970f0e145c34ccf96fa40f25c3cb9f14562ee437a8893046607d25b2cb651c7a46846678b872295333e8578cce9c7b2bc45b2865b0cf60cd21f3c3670a9e4d2c35c86bf0d020e34559906b180e4c7439981b71c7a199c0f58f7507ce0eea5b2cb652342273c1d8838514eb30ac53a8f0487630ec466749cf937a273a667cb351d3629ea5b2cbcb070a08cc5438add8cf62bc2119c9bd04652a1e5be86f9173e51644494a8195ba2d9c5b28b6d0cf61c447a142df94ca2a0453f8a85150e19ec3888cce811f112c16f82250d8e023a85bc279263e42d4a3a8388a15f2d442a28a7a95cb20943e687171f522b947ae8bfa9f532ee47fb8b9e9d2f2a2c7ae8a9a9c4b00c40ad4d418622350262ac6f11bda3bba351c1031d2d181e0c98c54866b1b4430386a50d46540a089c30f12ea0cd407e81128997083426540238e2a008a2e0c5c11c492e6636b8fa8893f0db424f4a43813e2e62243c2e1090d261e2a38a428b0b25344c340b38dae1612047c0b3011d15ee2aa857a983b0dbc5038c1d219942b61b7907d0e664c3499286b911ae0dfa53cca7927d52bb648782c295cb140c74d4ae3973202ea56fc2791d4e27a2518cadd15be2bb45728ae3062e16a436884f71461429e34a94dc861716ac33b830aa14735b46f282571b85270613c8225265a28ec24a89c0a10318c45ac497f92fe26aa5a6cae90432086c5a6507d83b60822834c2f50775418e03680710a6941861b7915aa0bf140c9215051842e43d2827c73127da274261bc7110e1a30da794c4bd1e5141263278bcaa08b10847208ea8a07f2fe47174c4b8c8e44aa3dec1e30aa2312c3de4caf886632ba1a9cbfb1c920d4c60a4673991a19ca634cc69173d3a6e08189e11d361bca81ed40f0fe140ee081952f09dd40de60f8a9b1c422fea812cb3509de29ea80fd00f23520c445ed501d97962e7c5e08b710e1a333a808c1d303ca3f7a806c14317711da606287688ce719cc323500b8ad602ea803c72505953ff64478a7a9ff710cc28a4b9799be33041f58c92944b1c3c5cb427b84f628927fcd2e918553fde281823c9fd3188444084ec9fcf51145a84ec38b763b0a0f8ced105c607c27f1c6950bd93f7e18a86989fbb123c24687369c8310847208eba847716ec11d4fd9a2363212339c5b70cfe1bbc34a867304751a6634d86990175239613294c711ca38aa1fcc6ef0d2a009c39983f926d9358637789eb0e6618540de8d609faf215c3ec8fce9f873f0c9f54fd5a98a14e27e4c38f24893f0e36f87f09f831b8c18b94fc9f6f098c21c9392931f1bbc3418695131e3d8278ac6ef0d061a547b080270e66124c1c88570931f263c91846738bda296431c899f216d0fe634a85bb07f2124c3398f149f673fe466e4fad8cfe09146468fd89f3715242b39183026a16724c7c5270e61238e4c783ba8a7b02d405b839111c50cae29e832a9f0b38e4a4e4c558d2a4afc01394dd04e631527c0cebf1d113dd647392129ea7351433b8d3e9e8f493c3504d0b9a1601ca556c50f155935ee338866b0d36527255ac2431af62ad262ac56b072d147e388870d18a908be28f822f0e653cce1cb89e29e6305740da81b70e693c2634c866a852f3edc14b4eed8cf62d72566cacd0a8e14fc56443b18762151c2a08b2c9d7f1a5437780270e821cca666c67b16052e1e666867b170d29c6626867b161d1dce7928ebf23951b7e36f86e30ee50ec6536853f14e10e162b383850e8a0ec48844eaf8dde3aba771cc470a8630e2765c68123b13b1ea4b952c9d832c7c33d8c7c9d7f098c0a087a69d5f16eca408a190c2d0d8e1ae81b506c5115e284859108ae14c2704ce0916c5333633d8b50896f143c39284b6995f10c42d247dd8fba100253cc80b14f12b2ea049401195d2afe5658ccd0a822afa74ec681277a31d43354e458da64092721c70f0e223102716c1a72145) (q (ReplayFast.packedGroup 6 0x498245dc9cb1176102c1344913a25e120c89b48f385f62d62471cf472141234e2b8873091773d8c83b8f631eaa3f2a44fc10d03d921be36c837a90cb33944c38ada8a5714ac2b847e58aa64d623ddc6d50dae2e7a3d7c6d50dae2e6a3d4cad90206338a3a3cd370e8b150c67247158436409a32dc08501bd195e5d18bc08c6331dc2a18c648c2f0bec578421984324a322eacbc30a862e822e6cc670a8631e2087c36f03b6043a284c5cd0d5a142443245bb97863a345d045898cf6488a2c2c06f00d60b1a284c82b1d6111261b180ba883f006401683e28837409c5e543538a9e441474780ba85bf01bc79a41b986d6154c20d40cd819a0b7c258829703710b7e03a80cd160206e602082750d0201d416f8371019a06e471488d6837301d416f808d06e2033402082750d021bc42e381dd0a1e162c1a981b90c6237e428442df80820b7c06686f10b8e107c25886490c62324220fc075019a279c16fc0cd00820c0c37885c70a1e1924318833b044e45ac585910683731a04909858927e503363188075019a010416f85d503721bd216fc075019a1bc4020833b04ea171c1a9919b05be112c159842f0a290d4e046828b0c9210cc2028f9d1cce3b9a16fc0410de21be444988250f9a01d4066808d05160cec7d08eeb1cce3ea47ae8352819b1d1c02082750d020b7c2258f6100821bc437c88930f9a16143f085c7044e0cec13a80750c8237ec8838ae91f86150c2208e4b019a2e7a16fc6f911261f342c285c708920b7c0398617083e010413a86810892010413a85bb0de20cec8f586ef0d2a497c6f9899f093d185e37c88930f9a171c02086f1067619046fd8bf723d616162c28adc8bab1b8c72441b9913a1fec44987cd0372367c3318e4885bf1be4449882508920b7c33d8b491fee2cd216fc6f91126516416f93eb234228922c5c13502664aea220c6810aa60dac83d858a819b46840208b110e2a09d4325807502c6171c2208519131203345844441808209d458387731e59106e0878441083511265a191a10891127e30f842d0c2d010631880408883053c5af43bf8ada46aa197c55306de0e04641810d1fe90ae68099274808301d42a9836f0882010434482072a0e3dc435f832f0572076c1d0c5530d12541c1b78f71040e1afc19791ed23e6023495d8c8301d60e8432d83ba87433fd42c9872f28910cbe1b7838d19ce301c98e89370e650ae61b785530d123dc4a83832f136e0ae2197c8690742034215cc36f0aa61a247b89507040e023437885c72576320c07591d105723fd41978df9093e1d34320432f8752195a020c07503b60102185c49709321cda0d1c1a31c5a40620d1c19f0346414a020c07508820cbc1c8838d113e171c11387450de20dbc2a9830b0e4e1ea48f6839902c61d1ca3986f91126217c1df8381010625ec1b185c724da04e428a84051ff617546d98da11b3235bc0208bba8f530dbc2a9818d23a20efa185c07506de1d14197838d113e0e4422085530cea1a0423783811906043493a874706161d3423388e28e9b15b434e89ea8e8f171c7248d9f169a50ea3a2c5c7065e01d42a9836f0de20ea43a287271bf219242198b388e8b01d41b7832f27ce020c1c080fd0d0219d42208744865f110403a855306de0eec19780830e8e1d3433a83051f920c2c8a58d9e86171ea48d0821906162f2a3d4cbf700ea0a645f5914b14611d367b8895c8e8f1a048f69148865f01d41b783b90882043c1dd85530702320c07e88d3021a0cbc14c865b0cea1d168e886f911261f3403a8299203a1ea44df465b9ee21cd439981b705d21ebc93a852f08e10cbe340934b065e3dc435f90030e6a1ccc98687e508e2112c333906b24e9188e4e0908e85734aec046828b0732058c15c8649080a10cc27e86230d12154c9e1865790d2034410090a48c473b9c4548f9c89fb35b44548d88857313f486791811f42066c15c80371dd513f609990db234e3ed4788819b09f90efe1df81332145106e20d948104fe00d2087c10f2a45162e2258b60829b154c225814d0a6911265d88b9e888301d42a981e308920234344858b095e320c32b8591036e188c2208f050f79112603a894d0b8e112414f865b0ace15a42b587bd010625ec05d89f705d211bc8564449929a154c1b78681269647bc35c87450cae15a42b58747014a020c8668f75009611244de83e28e8f25ec34c90ac8cb725340f1836f136628e42e584ad192d195e4a689b3147212b4499462383c6154c0468c83036e1a244a6893b0a5e21a44fb82ed1ee916167ae8ccc895f12bc17e8584895f078c4a689b513ee016c7e987468743080429c43638d021a64a3143359516151c5cf42a5a4be267c74440758c6201d44898334819b1b8c37a88910fae224c3f083772682472c7e091e10e9a09b406687bb0f461dd203ac3350dc601d437a889d1126209413a86d306c62a2c15283a116fa53445dc43a18ff61a042e3867b170a2bc41b48279095e0e845e044af8cf62bc41b489530b8e153c7658adf1f521aec1c98073216a12ba152c68108963d8431182a51791188e33d808f15e10d8e03a833504ea2a2c37186f511261f845c28b7b0ee64034792433580ea2dc48d082750c462a6c32b89170422196c0458afb0a820cd2045c68106d209e421f808b010a170403588d9125e0d8c45d8699088a) (ReplayFast.packedGroup 6 0x1d6445a42d19b321c9a0c5cef505a20e840c582650b9a0bec3a9418b899a062c5e544cd8742062c26643a19bee0b44145818b05323b8a0c5c65705a20a2c6fb8ec716860e840c58ee287430b441458df71d8e2d0c77a83a11dc618c459787730fc6494c84c86568bab1b6466b429da4ee3d6c264418b8b6e0e841688717042e330c3e8818b1d8e0b64131829d05f618c2266c4cd07420b4457b86308b9b18c41d0c5cd07422cbca4986568743195c1d085cd8e1237da1d0cb2f1bee14ec1b783a11ed21d1a1d0c74705a2087c763828b1bee2d0c3408ee30622133413283a106ea4e1a1d0c2d104ca37dc763828b16860e843e8887325561a2c93043a185a2087c95690990741133667085431a650e865e8854317ad0b467f38df70b9a14ec16885d50d120e84103950703be073c35d86990b250b462e68df71fce2c1c4b582d1008213322eac96b0b9a175402087468bab17346fb8fe7160e25ac5af8ead09da25ac2e68df71fce2c1c5af81db257603f40c28bbd0a862e6a0c8c19104c640222e6c96b0baa1d142e645d58b9a3f9c5b085430e2e452c5cf45cd92d63f9c5b080cd1bee17344f68b4d13da17341688b61167237dc1b8844102a6388c2ea8d3513fa03f471d81c112ea08443e680d10fea3ffa5b0cdf716162cba5afccdd0a8634b259ccb390e8d2d365a685d516b70ddc1994b4d9876150c6244b398c6237dc59c8b0b019a133259cc4ed1bee110458583b3173a5174066833306ee3ab24b5cb391fcd05460a884c712d52d0e2208298967321bc6fb4b2f99b6150c6954aaf81a22abc4344b2d8dda1c0a595c8c113912c9e7878bce963723647674b119fbe1a82585c6db06f52c261ee8514960f154c01d4b01a4421f2c41d92a1281a3edca0d439d897e040c5cc4333866603f43ef87cb0f9a4a843fa839d27110cce2a9808d06e24aec0c881c106652bf636a8e4e844b4c7c13c8a3b044a3a9c3629475092a24ca57dc7d51eb9135641584d495e7031c9404a9d8a9e167232cca9d02062ff2210c42118c1183601b80bf0c1a196403c47af8da61eba55bcc3f174d2ad66178041184927c61138dc5121b2434825821b15e5275e9868f6e921b412c5ad47e5a84e05ba384c36f09571b6c3f241c78dda1c22027c1fd196a0a5c027862103fa32d403984ed110208445f690231721013e0fe8cb517222ad4619804f04224ab43ea889d13e21bd2027cab5186607f44eb8c5d172201cc0278ab7196a243457d83711932324c6538cbf038e1be407e84ab1139243695687d5113a243257dcb27042e2e4255ac9d700e6013c55b81fd196a0dac64c8ca717da09d42208ca329ea324a4ebc0730db6013c55b836f0fc9013e0278b9092e31c648bb87f0809f25c40278c930a8e040ca338bec93a73fc43ef497183fa32d438b8c9302060a5c7cf474f8a9e167a1d7d277042716d431b86ed257249ec05c82f3245e3e2a0fecb91075e30cc37581fd042631722b1c6eb04270ce43f741fd97da01cc1098b2703fa188431b8cb107db08e41f441fd9e0e13c41098b2719262fb457e9285194e1f4c64e854303f9084e37580730d0e2bec109897113421a7c93d8a2684271bac0398afb21962ad46588f0709e228246498bed07320c3c1d78c33009e3274599812d026604d425e821307da42444c387cb156e32dc4ed8cba87db084412d88811292158c4c48b16842708e418789d713a61d3c8a090411fe63b14861831f07da038c08280c700be084ca3d4afb875e30cc0398c9317da0c3c37586210c6e32c43a784ef25362ada3a7c6e704720da403987d10f9621ac3eb833106ea1ccc57d868b1ea232ca2e2c36915f6278a1f4d28505f6334a1d7cbed0b8a329c5c88c9d0e9e0dd41bb8c5d06720fa464983af156d1d3e039874f0c6e2e442e28cb10dd6327436c8bb70fb21f6c3e687e1104a1fdc66192ad164e08443438b0118ba51849188c9309e214eca5e4b01994e0e7c82e81c51eb11d3e504874f067231723a7cbed0b8a329c5c886d906ee348c64e8b2719261564081837b156d1716375874f0b8a31723a7cbed17221bac0398a2f15fa18dc5938cb10e9e3f3c55b87d90f9a48846494afd97da2e443758073250a085c17d8a2f0fa2188431b87b3238e32c2351c8250f9a151c3514afb93b62b7a57bc2fb15c92bbe34192bf133e08ea572c2170f8b316c3e28cc292e325c40394ae391e631f2570cc5f221a10542038ea88447088c11080348013002402f4a87950e2b8477f82531d752b8612e8d66950f45cc76a825522452a0602b806908fa1dba53fcae11706085c58c4a738c6e44aa533c76d0e8129565988217173528c60208274944b347c11c8c168c470da41c6862315bd27b65fe8543184127360a9915b0d7e48da2e0c3690db6023c2db8fc704f20f842e0892f11b2513c4e691d5165505c60b8922e93cf0a8c11349cf814a4f1a49bc6012945030e0618fe486af0d5ca3e48c580ce231243dc77d0ffe139c2418a5502ed0816a4a820488ab115443d4421926e10844e7824b1c82138472f49cf9d52138472e44218842095c128902c932706bc0d88ee887a30f445f34937926e138481889931cc52706a4382e725a126fe7a58c6c936b1a5411d4741a4c21d04850498981724c624bdc01b1949257617392609277101c76c49379c8243e248bc2f1125a)))) (q (q (ReplayFast.packedGroup 6 0x128c40e87a3039603dc7f580db2176034c051816302ce13a207bc07b2266027c89b80db217615f423c80c3017a00f40b5887d00f1034e04f80030d9607ec07d816300f644cc04f913708f2000c05180f712ae0564896835b035244741018f7901aa034c75b912121763a942be839b0f460732101c00301f6058c4ab912d01ee028c0ac835b223a027c89b81a900f644cc23c80bd1d6e01443a28ef081f703ec85d80db81b2036a07dc09f226e067403d91330afa02f40e5809f226e01ec899857d08f2030c05e93c10f49027e75b809f04de04f404f90bb04de40e40cc8051000601ec89980bd128644bc23b822d01aa011c89082030eb23f9488e820d041601a40329131210a03dc07d420b813e42ec4a1912f045a0354890805104de40e40cc807b226611dc02382030eb210b421d42038006252c105820328ed10b604f90bb128644bc11680d5224201ec899847700a2030c78087551296082c21985e100e509be00180a3045303cc091409f813e029c05288cb2242028c42e82291ef1082e75b80c3141a3de406a89a881b73adc89080031d46252c1019478800710b489a80db1ef2034c85d807b2266035489080a30ed644bc001913b05aa082c4279038800701ec899876b225e11dc06d8f79085a44d475b80d321760354890826f018616048f8800310e613360288f010999160603d91330ed644bc23b80db1ef210b489a80d32176160406a9121018618c23b5c0db1ef2035405383c7245e109c4d440db813e029c13780a501b642ec465912104533adc0618e6705160a5414790e3223a013411485e11d4517d623a913081b73adc01b842d226a09bc061807b226616048f887570eba1d8441080c300f644cc05e80a3056201e42518feb08ea036a274c5f5210910b62748f79085a44bc75b807b226611dc06180bd260e2832116cf791d6e00dc03d913308ee030c05e87450ec6204440d84a30ae648d428b80bd01460ac403c8ea1045913a606a89a9018610cc027443b847e44b4397913a885b250c137c07b2266029c6e5913704de15f42bc90bb226a036475b9121087644bc751842d126e100408b8604887744dc21d913101460294053807b226615f485d885d1ef23adc06c912108f213a41458295051e438c88e8d13283244ec32582d50ed64dac40f44e981460294053807b226615f485d885d1ef23adc23c80c3017a3224443443b80f644cc2be90bb01b2448405180a5014e21747bc8eb708f2030c1e184e9110e1d8c3af88030ffa1cf42ab843a89d301ec89980c3017a02941458295051e438c88e94190c9610f43fe926e84df44dc13784e91ef11dce09290388e8b030c157c759141909be137912f08be44dc898806901a642ec06a912100ae01ec89980c3055e4474167c2cf22250abe02380d5014a252c1569419045217845a9426fa26e0abc137465788be3de2274ceb700f644cc23c80c3017a4e3c0618a0c855f01ec899847901860abc40d875909d2448406a85618ee63de2274c2d51d6e52d40a4913a855f030c03d9133017a128a137c07b226644dc23c826f1ef203540699121055e3adc85d807b2266030c05e811f80a2206c40b8759023e000c02f42af818601ec759913284df01ec899913708f2030c05e806304de40e402981a723f509be031807b226644dc23c80bd014e029404f84e921761ee475b8051055e422c13790850ac244b2318c75d10423aca2b0c0f11d6e00dc89080c3017a28343ab87610cad13a6031807b226644dc23c82af023e12160288eb6855f030c03d9133017a4bd2061c07b2266029c20280c3226a101c9b9912e845b3fac06dc5612261030e06180a72805030e2f4807b817a372c06e80d701b644847bc90bb1d6e018c01b8051090a44ec03d825700be438c202896b1d46030c897822d055e1d8488e8453059e44c423e92ea8187121489d80dd22423adc06b8f7900f63a8c01b80bd00be101449b407b890a44ec06d90bb01ae3de406e9121017a1d5c3ac87610eee25ac4f68feb00f6288c75b8051006e44bc48984110096030c89c911d0c6217843a2822880f73adc01b89fd225e1044025913909d201ec871828b051e1784114911c93fb27f44a1913493fb10642079139029244ba3bbc7570ec2121489d8eb701ae3de406e9121116a1dda2b0c16302ce42140758560916b399c274828b051e438c689911c8eef44c43bb912f0846013a3bbc777226a1d543ff848522763adc02880d71ef2018c06d90bb01ba448423e873d1e02136c45a477781b642ec242913b12d6035c7bc89ed1fd61ddc214804e93db50743ab496b833a066c45ad13710e71cbc8964777a25e1d6c3d1848522763adc02880db2176035c7bc80dd224202f43bb847d122644c42c8872f068244b4842839b27951dde3aa80631e0244b4397913710f6049c81c4773941a3ada3a3c3592239195e03d8079051e058ca57911c8c6313a4871448581ba448416a8eb700a2035c7bc803700c6036c85d80bd144644bc2428631226a103c8f88755101a066481c80db0146213a318ca23225e121406e912105aa3adc02880d71ef2018c06d90bb017a10bc32b92eb0ec2252c116c0371d461784318822d0e8b0a2c03d465781b642ec0cb8199210a51cc81c463190920ac47f545cd8dd642849d58732899b205c3bb43a188ee032c251881b1006) (q (ReplayFast.packedGroup 6 0x17c8718007253e0ab421e89a90292194a014c3c7008644d4000857301c203a40759039210a014c032819f00523de4234913300f207ec08e878710423adc04fc4692266010c89a80010ae6032c20a817280f3117c8988475080a109c75b9139019605cc40b880d059a068c5a3402981d240e40759085033e01940298029078e010c89a80031b9601e4202842708463adc89c9133017e28340cc875502ce1df485d9083226e06c424b860b017644ec16693ac80f303a481c80eb210a067c07780ed01c2010c89a8dcb03f60474915875b1d6e283420a8419226644e424592268087000403c8043028a012c987854f0d0a0fea021c12700ee010c03c83c7084a38bc93c809f222d049e000800300ee153c9238dcb057d01e6001800100ee3adc2b9912f028a01e489985e908ee032c1d084a30bca206c3ac81fd141a3fb47bc90e3248e11bc2a785e1057a3da43224079828a44bc000859b0b2242ec89b81270a2240e42738078828b143c000407780ee3de423480771ef2060c85d817b210a065c000857302c644cc06781cb0f4a20840a2817388be17d4251414580ee3de40c18173000101de00081631d6e051485d8077226605cc0e34077839a42140be814521763adc0008dcb00ee0e1c89a407780da02fc0b185730006288c897840f141a1d5c3ad87610f46072c32f819b226e44b4246895f1066447403b9120839b051485d8eb7006e02fc00081630ae64e7470e41738aa216944e889430bd105160b1800102e607440f190850ee6067c0a285950b3644dc89a90830efe1e2c6a8851d08a644c20a2ceb7017e01440319133033244e40e6814508ee11d48979131084e48720e6ceb7017e1d7ca454145833e1df43c4880d25120514166837d067a0e5c8964199806e105c01f410d83ba42ea01fca0d017e4e2a008cd9f0b750006000803f085e108c008810c823f11a47bc410d9d6e44bc89a903909c20432008c00108a644c401f8001024a108c8978eb7085e44d420284691ef2036c26d8a53226d001624d80ba800344cc01f811f024a40e4000847708ea44bc898842700e201ec4d44001800a44dc08f81b10096066489a803f00060004270912f078e109c24b939722721bbc01080bb14be3f2444f861c8003047c0258011225e00040cf908502e63b7a008c005226e06c40259133007e000c1e38427092e44e475b8021019602ec16690f1210a03ac0b993e11dba09ec01a4001833244d4899803f080a0004008875516ea3ada008c7ff0efa0fbc008811c827b033c001806b248e117c898806908ea128c40d88190eb2203c8f88fed000e438c21e929f055a2514890884b099a44b208fc199023e04f20e3c0cf006e4eca08fc0e9000a21fc89b4005833244d4899803f023e058c75b8005038e42ea002c0050ee5071e202865f1efe1e92002c11f02c644cc23c8199226a15e401f8405034e137475b81c70efa073408e90bb000a184208fd13308f2066489a8579007e047c85d81252072073475b81c7880a071a0e6c4dd034e1df442290830aba421428b85d0838f032c23c857925e9047e8998199226a15e401f84051d6e387c0ce80cf1036207408f87590f4628347f681cd1ef20be4871929f2241066601f8199084a44ba0ccc1312176049c81c81991d6e014489980cf007e101423b877b09ce44dc21991390042071c842806503fa1d8c3b7820b2242080c9df8f788417000c11f82d32276212c89642039d6e014409890bb024e40e40cc9133019e00fc3bd84e7226e10cc0e3908500ca11dc20281fd0ede0b340d141fda2720f9475b88030eb2283402f8f79000e26a4528888b0bce0ba496341c7a2723adc01f8405068206dc89881c70eb228347bc89a914a205ec94f41c78042000c40d8a81059a02ec24d92952275068e9638a5081cf23c4898403f807e44d49038c94807f00fc89781a308a644c41e184691ef2119c2328eb701ce012c6e581c7226e1c9c088816302fa183484241c78346000c90141a3807e17a40fe851480f33adc2348f7908a644c406d8411227211f41e1807926ea0fda03cceb7017e00dc02588010ec201e40b181671dbe4212086c46908a63de407b913081cf25ec0749039007e44bc6e580e7226a145475b86eb17f2175c89c841103f9039e2708c9d081e3ada01fc04b1b964c3c01f8e2f24f216d45fc86ed192a415a04fc0ef01da0f1c6e5809e807f012c9878553117a0434025930f078e00d401f8b0b01ce252c39c90e3226a000c18280b9279a071c27f82171d05039e1e380031e5626a418280b905d20ff201fc04b261e2c2c0b18203210a250c0938131226e068c75b90392176031c073803f1e5649e428a86ed144d00fe3b280c700a2019400190e30e7200fc12b81491ef2448489d846908be0c1424082cd0139080e0758e2f00964c3c342855302f60fea0fdc4dd271a44da0d4c47901f715e471340f7881e036e9998a0c81a7288c89740c3882e013a04fc60507fd01ee23d8479227623fc89b400381a63de475b80d52242027c89b80db217601ec89980c301ee447400182ad129503de0288067059d000e0698f791d6e014406a9121013e44dc06d90bb033a01ec899857d08f2000c36486c50d9602f40528dcb041a0a048cf8355210a44b4032839b1489034e04f913701b642ec0ce807b226615f423c80c3017a) (ReplayFast.packedGroup 6 0x44dc00191332422001c85d81ad001a296ca399404800744bc03b91350052001c85d804300f63adc20780011fd600e400181ad03da136426f800d22620f0c23e805700d237246e680cb00f2017c27d84f30eaa1d5c3ff87610ef22874091947300360384842873b02163c9c2d883131ef21d24442846d22a21f2c3ec85b302262ff203dd12f00ee44d426d9137000e42ec006913108fa15cc2ca9133080e3adc03cc0011fd600e406593a080ef001c85d812b0051010e00390bb005204ac897804302c6001c85d8029035a003452d812328e6038403b854d0a6d01de89a84db226e136426f8eb7081e00047f58039001a44c41e18057000e42ec0348dc91b9a484490391330022032c02f87550eae1ffc39d8779143a16c418981090e92221427984f70f961f640898c208087001c0864029a07244bc006913100023fac75b8039008601dc014873c80ef010c0008feb1d6e00e481c80e3001a44c489783c308fa015c00390bb00d210142f4840f082244d489c8157227601dc89b81a702ee1d0c3bf878703de203c403843d07ee192c4a2868d251e032405f91211ef20a9c9b74077800e481485d40439d6e40e489780072176139c89b8043080a48142f4404380023fac01c800d226244bc23e80432266032c983805e808744bc00390bb001a44c4908851708d23a847bc82af102100a6402880724561d740488ef8800f12140038043226615f4067800d226211fc0ce80690e9601dc03c807b0c3244ec16a8029224101ee02185e90eb2010c89980cf00023fac62c8eb680f3010c00391330afa033c006913110364832014c2cd008600a47bc80031b960b8416d912d223a0a9c237846d1ae20c1a03bc077225e010c0148f79000e44cc2be819d001a44c40348eb700a201e203bc405008600a47bc8007226615f4067800d22620f0c03d913509b622fc401807680f7101402180291ef2001c899857d019e10cc0fe8077903605ca021c007033a00047f58043012a40e404e8e6f0f021e8403b82cd012601ea03bc007012a40e404e80011fd6038c006913108fe06740348077251d027627380d2812b010c0069131000e11fc0ce80691b963adc028809d210a06cc04a85171f46058404f8af30ae6335a04fc06d00060b3405d848f22760b8416d874722590256511912f013a42140e08095001a44c475b80c700a2001c23f819d00d20cb204ac0f1036601b40008003059a02ec247913b05aa0b8416d9121225a44749e78359295e0dbc04a8fd0813b3adc06380011fd60144021800d2262001c23f819d00d2147439687830f1202743ce82cd00f707241cc82f9279e4482021c0011fd605ac08f400780860704003405383e638fa021d1371286010c2f4913700a6000c08c404380023fac75b8039018e017c3ab876100f611a4021407ba26e44cc4a1912f00023fac75b8039018e017c3ae8821001a44c423e84a4805300047f5816b005101de0638eb680a710140069131128644bc1e1847d00ae01a40008feb000610bc21991331d6e44e4067803900be00840fe87550f1a1ffc3be83f10bce212c896819b1e023bc488e8017036e06ec842903901ca05949aa8bbb0ea6046a025c51708a1003600680011fd6117c7bc804b225e114c8998029018a05ac0b490bb210a3adc2f480090eaa04ac81c887b046a44da006c657001a42ec0008feb02d6014a006c0011fd60034842816900a7114c014400d887201dc89b852f242210e403b91370a5e3adc89a8053225e103c24980bf226600a40b185f7241e003481c4053887201dc89b8eb70002014c84281470052058c2fb813a80a700047f581690342014a006c4e108ee000c6e5857300f644dc29783cf1b3a163c7bb82cd006200343d681a526960d34896407b88ee21ec97a4077a26a44c40008feb1d6e00e422981a9226500f6999805e805300a489a913300023fac01e8eb7082a00fa014d13300023fac01e8eb7007e10142f48417128644e40a4802921421452029c0011fd600f401f404b884a4872021c2b11ef100a61e38573226600047f58eb70072032c014922f08e6010c89c84172741010e89983c700524874898922f092e44dc03492af227611cc05c92790bca3adc06580011fd600e402885730006372c7958487241a44b440c87611296012c0218f78809700047f5876905620a2c9ea90ba808711bc2a78b89061100a68998eb7019600047f580390ae6000c2028427084a017c89c87550eb61d74010877d0f46208401484a908e611ec05d913b05d226a2014d1350ae600047f58029226e168c41881ad207100a60008feb037606c40db9039217642140b28774800f04fc000c007225e010c89a8eb7081e010c00091331d6e01dc2348f79000e44bc0259135141a1d543be811101d203ac81c908509c237f2000c007225e010c89a84070002206c3ac80292262117c2b04001800e44bc0219135080e11dc00085731d6e032c2514029808644d42038077000215cc40187590e7a136c270913720723adc0928a0d217604f47bc40079d6e001c5119132800f001c7bc8029008644d420a8a0d0eba20843ad87a30eae1d8405f8077000215cc251847908f611d489b913b2262367403888b5210a448470e807b2175001e021913500ee000c923846908be44cc89884751d6e032c20a809f103620643ac880f1fda))) (q (ReplayFast.packedGroup 6 0x1e20fdc1fd03f628c467e41fb84ea07f410981fb03fa07dc2768a311016300a109c6770129082e33b8dec82af13b40ab8bca83f74744387870d005207ea101c02928a507f61ee829683ef07dc14b41fb99d613dc66441f7831626f413a41f38cca1a820f6cc61208a108428388370ffe1cf472b41eb9cf63ee466341e185d225720ebc78f251649120e8d2ad188d073657f80411609072e187923912e907263768c9e80b30dc402c41c78b523d7410d86271cc1070e2a381b3820606be10d83250abe13543e9415582aa06820d5c50d29d106a67cb8974801f003c4ec40e18882038201fc037007d03be45c80ee834f01bc58d41a587960f8a02ac0551189068e29f93d2834316d4539419f8a960efa0ccc0d3179d065e0da8356801f1a5c007419193163dda060c0630181060e2a3903a82ef013449441738146290a0b5c103097e050c4ee84630bfd055e368897082ab0f6c1094153975e30820a3c69524be064c13985cc828b2c2c2e0409d8d2a1bbc491809c826345f48a682511e21048634382c880b749c4a698bb6807b084ca8f40298ace00a4013814504ea00a458a869f0ace19a43b388f7007a25640da805a807b05cc0a2812100522c542b386690ece1bbc47b85490d7a04c401e891b23ba3f1454891830c2606d429a84591b1900f60148b150d3e159c334876711ee152401e815500b7239c02d403d8d7a00f40a28567005219a458a87670dde23dc2a483731522460c30984551df504c60148b150d3e159c33488f70a923e6c47381b508a614d201ec12100521bbc47b8767007a495c4aa8145038504862a4856700522c5434f86691cb623dc0989183028e048429a41478052396c0988453230504860da88e680b72a448c14029805205ac288805a805304840b5918302ae159c01480b50d4205340a3402982d6054c0a2817702d615240a981450ace1cd401483972086048c81441218ace42840a9816b028a04840bbc6c3148225620abc5670a92122424781f682a7055c0a9838482af05ac8c185490ace12b40ab80290d4204820a9c16b00b6460c2a481530d861ae44ac817d08ad054e2b38735028a05dc0da81530c2505de2a485670a6a05ac014844b209d05ae2a4856702ee1b0c29882bb026205aa0bbc16b0262093a0b9c5490ace23dc28885c882d705ac0a288f70ace15240b98ee90e6a1cdc361853112b251cc0d581e70d320f4c0bb901b03061904932418384ea30ba0bbcee9067505ce0f3816b11ee159c2a4817304820bd4457872b0932167455685111f36342a0b9c1af02e60e4c09086c312b251cc2a48567214205ac0a281dd10a605dc2cd8d1682ef1674287897a82e70484361835282d705142b3854902d614d429881ab0d861cd4309834d193105ae0a285670a9205cc850816b024105ce24a81730d42079c0ea8fde82e705142b38549249e00a40b5c6c3133a2564a39833b0f3e1674287804f0c8e18d20a2c1e90ace28e40a241618c52013a0a2d183028a159c47b85491266055e36184530a61051e1c286a0828b07a42569182827f1a641ea413d86da016209dc4971941049e31b8b2c824b153c48d411f933e49f4161411d8dd20e7208dc10315f9046639a8ecd0d99045e02685e28227143c529410d8cb22dca085c27d06e5042615592ec81f7050c58040f78716458a078c5e7116503be1c4906481db151c74d40e983d6075c7e487670175039e11c8b7081a72e7c7d28a2b01a6039a04ec6db0d2a3f2401386ef0139033e3788fbc818f031c94d80ce81cf510c63440d381a6062c5e08347173e2eb49f8879081a7034c5c280e716e1034e06380d307ba2e445d6834f0b6e0b64177854b0d0a1b6c5cf89f3175648c4a4e83351fd2417a073c0d3068e031c2db82d904c6236c5bd84410709039628180e387ba013a069c54b018e1a1436d80d313e609d2070c6850db62c2c5a18bab04e9034e06382750e122dec5b883170dc609d45bd8bcb0e1a13b42a580c70db62e7c3688953040e2bc446782650a322f042b38a390b962f2429e85ad175a161c25e84390cb9033e5cf8a8b0aea2eb2064cbcb1cee2c2c46740c7819a2f12062c239000102fea018a36813f1a54577409d8b6a19fc7f18523217a2864616949d1e32045a04aca11137a2ac2049c55306e202340c883428123153c7b4407b8d063c2203cc4ed130101de03b805f00f22d645e282172876309203cc07700be086403c8af128762c0a03cc05f00ee01e403d940f0de901ee449885f11c101e602f91a100ef017c113908128d60cec066830315c6414202fc3031fb2089c486833b21e9010e359841a807b00a40f040398d5e4732014c56702420bd439a400d848e1bbc7c640078af64374a1c4003814a0ba4a2540019d6e001c20280011fd600e400184232266032c02f875d10420034073400780023fac75b803900060f1c511922f226611cc24b9137000e03ec89a400780060f1c91792af24f2001c85d812b0006125c89b8eb7144644cc065913b0bca014400691312072069c014912105aa2502014d13b0006125c89b8eb70196179402880072176003489880690052121c896402981724eba001c003225e003489880011fd600a48998eb70bd200e4065803c8053000c00390bb00520034898912f1d6e04ac89a80f7023d000e00390bb005244bc03b913509b6) (q (ReplayFast.packedGroup 6 0x4848ce830b241d05b637586ef0d8205767dd912a82431bac377901b0c82467439480f0820f3f243a680ba81f31ccc52f864681c3533419b40c7a63a269c1b38f88812702d41c5814b06bd023e1c68737012e45a2034c36d0241006e0ae815b00360b6a033c38d06de188c13c89e9147602041b081b70d31019607e809280c71a6439581be80c306040bf80f900c2224c7af8a4f00c6064c063892502da260a031c9a300ce05fc4c180f90ea6018444986e30dea1f64129934080c31f840c0806100c601940cb899100d205144f74069819a03e2032c063107a03e40328069281a041c04780cd143d023e0c0808f0fc203e4066818680c703843e1817f00c629240b782a1122105be52487c302fe018c150890300d2019441e940d12321f843ca818100c628140b789090882230a070c83d0fc21e5407c806500d2018c07087c302fe018c033820d19de24e2106c0f907ba20f4412806500d25034514804f0052140c0c594bd1425060607c817f073209d20bfc0f902fe260c8e789f909ee284a0bfc9b902fe06020cbca051271061e4a38a051335060607c8041149105fe44981078f9a1e544a88983020e4a14492410780ca018c58588fb02de27e2070c903122228140b7940d1212230c070891881f30c4c4dc810701f22492083c107042e2542083c2fb020e0194031806705361f1c3cc817f02de05b44b0417f820e0bec031806705361f1c3cc94130f8220ec0328069178200a449f940d127105b6187806300ce0bec10b82ea81f305b407c817f030223a429f88de830315042a389e482ff0194034817f0f2e1e4c929883b030205b407c88e9127e2794081897512d905fe07c817f11f50606a0685250982277a0bfc9f900ca018c0b7895082db05b453080f9062600a446389311782504c0e2879912721fe4a14819682db0c4c032806302fe06040b689af02de040c785416d82fe083443a8a61030205b436c831300ca01a4a0981c50f2e1e6492987f9212213bc1d1839f04220bdc1ba8ee913220da4a1982cb0a52149c0c39074841b00a40c0817f00ca018c10687d30f3205bc66a420d805213bc66a4181805225cc0bf831312b62584a0981030f2e209c655896682ff03e4530816d11a21b6443a854b286505b6083816d00ca018c0148bc102fe33520b6c18100ca018ca09816d0f264a84502892a832f504c3cd88591dd2155449e84f322f1060607c831300ca018c46a8931140a1f9c3cc816f135d05fe3f28a04820f23ec07cca6106260cb42ea80f900c2019403386eb020e50840bf81811dd242840cb9097139e090483689b100ca019c22c90950afa28f20cbc667045d06060bf80f9020e060422f89b08303508437586d9045e199c93081bd0a562e920bfc10706823ba492781b5072d041e07c86d9032e05fc0c080f90dd601940348067212608bc176810710ea0a12083c06900ca019c84980f903024924100907f041e286484486eb045e065c33081070419060607c81970dd60194034806724c206048498a19045e31d43308a3521120804083907f041b092c84d418181f2065c36c817f82fe060443a8726832f1bac36c806900c6019c7c38f23045e065c77492610a5a198451a918e832f1bac031806900ce3e1c1178f230db249245d2820d09223ebc87683d109423e9c1818f3f09ce26fc7c840f98db201a40318067011a0c1c2ea824305723e1c7918ee92142493c7fa8197005e03e49888288857350842ea8307011a0cf41a3837113620ae443492db24ea03ac96792ba857302d4174930505710d1e12190a0867b090c2ea83071f7e4282121c5d5060e0234032806300ce090c0db81bd1e463d247df926084870c1c2ea808d20021bac36c8f2324ea51f4296802f0d9a15c4031806900ce3e1c05c849b092e16fc5278fb104863df2183c3710db20c1a19ad44f04f20c6c1b08395027d0cb636c837b19f22544288832d10ea304a196c06300ce0dac19e832d132226344cb84f5066a1bb40938703133618843e4433d80ca01a44888909140a1f9c420940d0052246219ac36b131a265c0328063149e1f741f58fab02fe42a2196c06500ce085c43843138626298418fc511148d0c4e51e831314c2291c03083390a260c7c49f8a01138e279425e8965133228143f188271d610c7e5238513066a018419c8a470a260c7c42187e9140a25941964335863e20fc413893d126a24e42608eb0865b0c7c41f8827132247d44c6431f80ca01a4a0691c913bd0c4e530831310ea152c84343138db2268c4fc806500c6254443a8a0520c21f9c47d879902dd0c1e43a915a85f3134c84842f58a96081a169c01905a50bbe5708ab704960934630893b20890b8611c8c1e85b724bc712836085ab4bcc16542d380560c5416642cf863e0662166c721045623d210cc21916b107460e88bc0857b3d4c58592ee8577073c10441b19b2e1c9a002c1b100090aae155938c855f267c48e82c28557125c9cb863b114d0a9e05292f885031c3c575427d92fe426213dc3750395039e0738bc884df177c321424f8436010a07bd30d01ed08fe10980c4846b13d4027422d86da0edc151906484270bc448e83b68417040c54d4203914625ba0fdc635009d07de312804e80f307ec27b8ce1041647440fd84f7040607dc33b8078841747440fd84f7040607f40fb8cd90416) (ReplayFast.packedGroup 6 0xf64a5e43078a2a3d3217cc10303510bc6942946d25ad0bae2db92c9124e1732170cb6904722ea216dc2390dca0c3c84887d10f9621ac3eb83c485a7045c97642b9961e19e4629421f82b645bc00d407b8e421c94377807b075a03644b7873311ea4ed203dc6ef0b6a1c8422d8f610a9e0bdc2f18621134214ec3928fc90db60ae410f807a85731bbc2da8721013e11942f18f310572052439983a91b19027e36d903e80f701ec04f804f218e0b3e2828cd4843f087c16442b99176013a04fcc4300f64fac37c92f1046e515a03dca7d151a2a9c5728ad8801b01ec006809e80f71a1c1b688f50d7e48c4364912b0d8a1b2c52387010ac61d441c8846d08b60b2c164890f00f63f5204fc6c918950036343809f1f920db447a86c50d7e1b2c00682b9059e132c790931d05a6458c0f2800485a70684343809f059e132c18d86c5263a1b2c35f8fc9001a0ae434e836d11ea48c44db890f037615ac2a98e2f16450b3e34386bf246211b403442b986da23d436486c50e66187c3988f210722125c576409f8d8a027a030c06115e50ad60309066802b018400a42af80c21cfa150c06110190a562b48b2a85132294157427b842e3e52127c1031f2e0c8a121c6410482190a11dc67b0d6506d60da81b71dd108ce37589930ad6168c3808a2e843f4384a4a82888357087c68c8c15035631cc19c8b1d048634720d5cccb17723054187821f1a32016c11985111a2233b479d8103159206ac5a4823b1cea34741bb8f8f0532311211dc62d07d906ae5dc8ccb182a34446768f3b020606aa119cbb9182a087c68c86eb0db23c1c09386211a3a1b9c11c83e9169208cc392823b188a093c5648e7f020609ec2e2424f843e2c2c68c423b8d0e3f3c3ec87db0f9a1f843fb82f884671a1c48294331592311408183770395087e37586d9177208cc38b8acd031621bc2238b49188a087c3b88621145d08ce1198bb9049e344402d8ccb0732171c37586d9080a305451786210c8606cca4f8ac91a421a0422386951d7e08ea127c05b0c662ee4665805b049e16245a4886f03662b22127c6ab0e261422119c23300b62ee45a486331356219c3ea951884672ee46658c73148e3054278830f043629740d5c86f1591016e14a8d25009e332c5dc805b0356346465c8d1d0b52143410d8039182a2184059405b80b653dc68c40f78fe603da02dc05b1a4219dc57a8bb90316144c7838621049d016e1198d1d0542311428985a917723c1c3108a570fa21f2c43587d700b6305201cc713007108ce31d8232854333b460a8ccb1a222ee479d81030baa2b2214dc6790622239214ac0e3019a3462148d091153d0a3e362906b1c721bbc1c686a10e6e3e241bf42258a1e12ba033c38d00ce0892142d2ad28762f52125c36915bd090e48b80c48483144c523421386d6304a107c317102908361068291052a376a106cdb7051e36e20dfd3c3060504f61d38391027a1a0c17f82d312021a6475e866f0d8235ca0cbc6ef05e2065a0d6c15b067e05b20cbc16d0dde1ae4361891d001a24b41dd80b90e6e07a490741818dae1bbc3758d430dba1b0435c86c50d8630bc6848239061e060419d80c505e2267c006892d048a450c75e80b501721cdc017803321e6315c6a289bb0246100c198909f22ae16b4826917f0fb21394a4d418186da1bac6178d0902da34942608adb030633920b7c1030ab232ac5ee8f39105905b635c82f500521bac35c816f008206640b6817f984a34ac67f8b5909f621e4811416f82de1bbc3758d4300521ae40cc8c2f1a122d8c1878217250a1f44431891f1a7e19fc8ad90b110c905be37786eb1a862f3c5b18c2f1a123514942870d0b5a1f2c65b84bd19c9043608680db0d7205b62a5935882573504167412189da07f48f1410d821a1bbc10983b90dd6190480d9265035a048c4758a50821b0ee40ed80db00521bbc109800107721bac0908153184e2dcc605821b0219048601486ef008203846018c2316de2a5c27d862b01da2fd206dc3b903d21bbc10980db183e031469740f18422033a070cd270472306206dc16f0dde1bac109800101e2048402085550e6e0ee41db80d9038203840e9869923a213b406d864102fe04ac8cd40db8aaa1cdc37780e103a6243c24a830b012e05b415a85e1233604ac82a918b23223e842738eeb0c6a036a0bfd01b0c8249946078691180505be07883b70aaa1cdc1748b928243350c51281530aae0482078c6ef0dd6084c000818102a60ee40e080f10dba05bc0bf823916e62c1410b810d96e62ff40c381db0219061e271832483030ee40e086ef042603c436e86eb02de05fc00082390302475c3488bf083030ee40e086ef042603c436e86eb02de05fc170800082ff1bac3778d43030205fc5e086911769060660d8691182105fe37786eb1a8634bc34884fb17e62d120b7c21302de350c67991d7197905be0008121047230048eb8bee8243031460540f18dde05bc020817f01e2048467d40f18dde340c37586ef1f7603c20bfc16f00820704377817f030200ec29d8379181a031468641818dde048468a417f82de01040e086ef0d2205fc0908d2682ff07040b786910dd61bbc7dd80f11a5d05be37586ef1a86048407885e102d903c600086ef02fe0c2c078872902dd05fe907936902df46742f5918882431bac377901b0c82))))) (q (q (q (ReplayFast.packedGroup 6 0x37a077c8dd0a29026e1de80dd0bc2026a049c01b0dde0084067800500823e1480885ec80c7006c3778021000a033c0208f850bda4044010801b000a010437780cf1f0a17b498680a301d21ca439580231eb6057c18a83bd00c604b404940e987ba2e2a049c6ef019e229437883dd261a19fc64a831b02610176395828700350106011801b00421bbc3628367071a2acc0678f5b13ae06b2011c7090035008603c84ed0dba1bcc0c5802123d6224c412807900361c2414d4021800a2bd200dc00500360dbc020802300ba02d405b8391039e154c0498e4300421ae43778f71269619d427680790d4203a439b80fd036e0632010c01b00ba073c2a9836f014602a405b8933036e063407e80410126366c0118ab100421bda070ca0306f606dc35c873480bb0014011805d01c20104573818b09da49b453c40e9a7d647dc79e920081c3008c00d836f000a154c9a5868123da1ae49d1809503be4934041838101d6269c0ec40958d320d8c469405d8036076c02e4085876a043202ec05d00360214104890f011e1ae41bd408f8e6a126c399405d8036076c00d808d00b902161b7806d0056006403582cd031d017600d838d000a0cba011c01b06de00144a681e300ba008c04289b30ad2243c8b487070775021600d894d00ba12bc2c88023000a078c047808d1465008e0f18551129a028c05b8391057647a411280230d72146a02ec01b129a001404a805d071e0e3447387bd1366020c5f4405d8036025402e855106de0014399873713ee1b147b88569010a029417180ef08de1ef2042c9f7129a239c0428304812b0e4498682ba80bb078c1b7805d129a239c4d985690e5e02ec042c08318390086449902101a5006e07486f1000a008400d80e107f2406c0208095010903864de8020803704841c68367004200140708e3102ae006c0ad802f050626f471c415782420384718838d06ce275a070c12100820e34a6683e701c104861b3838d15be03a62768079010b010404240218082284402080210de20454042cad301a603b466d405d85d241a2010c021010a3f24002805d0d2a03a41b3838d1cb23ae42b5821e81d30014020805d0d2a2b9c276802124da1a2c074812102e6055c4058bd882e713b44058c2a82af1b4427682651c561a9403c91e282431bc440581cc81d300140208a9480bb010401086ef16d600144f5873306ea0e342de8d9b00fe08c4276807924da017476d86f31126224450d815680bb01e42768e431b3649b48f14021810a1d9c7e48b6b000a048402080e9152a27ac2aa856b004202ec344800f00ba22aa010c0411c861b44010870b108e269451088ef00f2165a074c00500822a5407441218ece3f241c68e59299a05cc80540e98082001434a8ae709da03a44bc870b101503a61b680850ece1bbc074802307761cbc51c89008047243c17f8022810b3f245b58073000a0104195819f06ea0e341c88e4302fe0db417a84ed05e6048434e86750e1602ec4879475010a3c0a17ac68305490bce4f58041000a390c37780730de213b40908f1303321b8c1878acb0dee22443eb8331046216f20bfc0050082067c1c68e4306562dac039807f02fd067e0cf86ef000a2dac18080c700e61bbc020800506561ccc34a8ae709da2dac3788f3102423c4c0cc818515961fcc28a90db15a60594855419f8dde19a400292330de21fcc183938c82ff13b4936812082af1b445d98a8923ca2dda090d3eb0a0a3a4a083d073009204da02ec7671f921bbc25a88e7004715ac4994005804600a4020800500ba366c090836d0ade15b42a5868901a6541c7b88ab1121e1bdc44987cd020e08449a882cb010a24044e44121804600a402080e0820f4ab48118bd881f32404399405d81f20014083873507220172083c3ab01f3001407c854b040e418c35e86b9033e14cc39a873112020bfca3a8aaf1ded03e6011926d008200a40028a4b09da0cb2002c0230052010400280e182fe034a002c02306ce0e341b280411b3605b498e856f0ada155439980f90052243c83e916315be07040f28135000a13b403c810705e6090c0c5914d202e038207cc16d0ea1008e01486f1161200a436d868520c2055c310832301f218e4090854b007601e401186f1065a515c0cc890705e904ae09580d282430d9c1c689f302da1ccc39a89e30a523d1207cc32302ae1b6c34290610de204841b3838d06ca27cc0b687350ade14a407c81e519350bd603c8bf70de6224c3e6833705ea2a8c33c8a68866f2f2c33c8a6485eb0c44969807914ea29bc5368e5314ed048631080290db60bd403c802303161bc4090832d28ae06646438217120e417c537432d80f2062c9f5412180f20484011c7110e1a30dc78b802285371bc4a2b81990536223c33c8ad68647055c37883dd0766191a18dcc8d0c8e1bbc4da415780521bc485881570d0a13b47f482110db6418415293f91c261a9c5f141578d0a055c2db831b05b216dc08b92ed11010c6e36d82f4850f40441dd41578db60bd434286db02ae0d9c1c689f31c6214a44f487371fc2543a0abce170d0a00a40c581572a3e0f7488c92790e7246c41439161172a0a4c5c68c8707d62cfa14dc6f128ae3ff40cc41579c2e0844090c1210de206648118ff88243062c09086d10d4a1b7437086e3281e055c5e9829b15f10c5e3728f288627) (q (ReplayFast.packedGroup 6 0x1ae400280630042001c00d80290dde1b74066809b19d22cec6018b2918d61c3c0628ac102063bcc0c240c59026077461e8175142240bc060d02301670a4c46d409b8d720014014801b00c6008406684f7120e026c3878e4310262b1a04dc021019a3094010801b09ee1ae400280630dba1bbc01480cd01361bfc44e87fb11221f5c44987e12046030440980b310720ddc9318b548183006c01084f7000a1bac01480cd14d63bba059cc410a7e29c473e409b89ee001c0148b1918e22f7c18781a902062aa40ee8175177e01ca042cc3d02063d3a010c02107ba00142a780211932018c33f83150dde1bac3608fbd0c8e045c084948127261ca434d808508a61682042c1d503ce1122031c6eb01261bbc6a1808500c60014014939119ea006c36e86b90a9e066404d837b0d1250cc55f91d91f8a040c0598b9918562f7433b8fee8167309c680811d1a35026e37586ef000a00a40498cf5010a06646a18063272234fc6178d09167a2d8a049c00704e9021600280290dd61bbc6a193911a8a16b43758005005206643778d4319ea30bc65b87cb010a4a145b140858dd60664586818080371bac00d8ce480f70dac46b401b800e006c37582750dde015c078803a80d32fec59a8839187100564178cc101a6337c5fd89f5166a0a5c6658abd172e013c1408215043a4714a6580ff083a16bc23c80cb094e208400a405787ba323a01dc19928762fea00dc00500521bac377801b1a8633d45d08bfd006e337200dc00704ea001436086b90a9e35fc0668ecb003613c450889c302ea12dc1b181dd0d3202eca4082730215006e00380cd04ea2e6c5fa8c650dba1bdc8118f3d112622743f087fb003630d40208a54803722c41bb883915760ccc5984005807601a40668cdb0076001413a807b003601a436e86f7112220bc66a86ef00ae330466f8bfb19960a042ab94cb07ba2e5a03dc6eb033101e625e8cfe80d3062c00d803b00d212fc36e94f10ded01a6002827500ae305443094f280831b04362804080c716a42d68d3c80af1b0436185930e52512201dc6eb00760662020d31f0e564b2201dc6eb19ca008437586ef1a86006c0c58e330dba34dc6178d09061e12f401d80411a8a1c342d688770d6e20ac3ea84d1250a3c3c5858b6280831bac6848c2f14c61bbc6a186c51f5a031419d8ab306ce019c0b681411a4a2d8c96e8f7b250900ee3758c2f0dde350c6848d370dba315c0b78adb00763eb40628709067500ee38884bd061e351415e88ec804300843758d3e8043008437586ef1a8600dc67a86ad0c4e086c2d48e330d8200ec25e949f05b6338c345859280771bac684403781661c4c0e340218dd630ba00dc6eb216100362f0894a800f006c010803b0a9e001600d80210db600dc02b82ff000a0f0409e807900361b6c01b805700420bfc00283c1027a13b402040058036026c02b8007000a1c24798801b0e12008401d800508da0f74034807b001a031c06785b903e1015e00d802100760db4343805708da0b2a02bc02106da006c3438585006e0e44003803b000a015c03185b7012a119432d4063813613b4108806280bb40cca3e8bcc80af006c010836d006e1a1c08f80570c4213b474480e880af026c01b8021003608841b686870076015c768846d058d015e02b82110042001404d8f1517ee024a02bc037003600841b686870b0a0e4403c801b0b6e001c00281e5012900de003802106da001401b87f3077500de00d86f1161200da020c6f911261f34020403780420bf400387330e6a023c04d801b00761b6c00287f30ae202a40dd8139135a00dc38483dd08da027c034807b03e500de36d85db17f2088a003c01b07ba006c01086c10dde031c2f0805d05fa4b1c17f83c106da065c14586f1171649e428a8cbf22c23ed48d8914d1e22001c16b805701b600dc3948327010a469c8e091bb21b6066c34740078036008436086ef018e01745c582fd258e0bfc1e0836d032e0e648b08fb5236245348df82d700ae120c06d8737010a469c441800721b6066c06040db87522dfa02ec02106da006c343805d058e1b0437780c70422026c01d80e908c24e4c031c07900c61be2020c2110136010202ec01b00421a1c04d86c10dde031c0028e39250e0db402e866b08b600ea04dc01b00420db41458005071a533403384ed00f2026c36286c10dde0a3c06d906b1fba0c2c06382a3055a45a409a85e11f6a0ca478840c78de2057204dc01b00420e34a66806706da001498e89a7018e2ffc0db836107c20f6c0d3402180361c2404d84ed00420f7403c86f911261f3402780d31a824b4c06f409d9c422f42010c09b00361c2401086db000a0d9c1c6931d1c620644399409b8136006c18a870907ce0e34010800501ee269a04dc01b0136027406740ed81da08f456440df966a29ec28180ec8137006c04e80e904222fdca67804080473d6c102829d11f9008600d81fd0036008464c802306ce084437786dd01d2024e379806391261f34020c6f10255008e377801b07ba1b0437886471df90086020801b004219fc37786c10db6033c6bd802308b61c9a011c01b0dde00840678f5b00c6048c0118093013620d409c409b80361bbc01080cf008200147c285ed0e561b0407480930e4a3d6c03181231fbe1ca434d867f1af6267418a86db0de2026c0df80ef08be) (ReplayFast.packedGroup 6 0x2d2c0588dbd04b6357a058c6d90675017e4de871b007e1b6c36c805f054a406a039c0070db21b6c69f405f800e1b6c36c805f1f66109470a405f800e00fc35d871b20061c7436d871f0db234240cc90b119ca2ad40398df91c2a0c3c6e28987076a04cc96393a6807f001c01f86b9027500fe02f803f00060bf420286db0d721afc38f86d90176074c04e80b128d6339448089331ca215bc62b805b02d60384059c6d915b502c605d819507321ae448089330e66380c0dd81b71ce602be6d08dad1bb24b7c16e92e4813b1ae458b80f880071b6c35d86b90db24c34992830500f6000c80d403f880a1b6c36c80a3014e036406a82ff010e24346ab8daf1af228343ab8761007e0ac40b181671b1e36940758e2e80bf101436d86d91312025c06a8e852806017c04e828b1ade399c6c5409d83161b6436d805f1ea651ac672828b023642c427e409b8e3a1c6c238409793124b6c35c80bb05ce242a036c0b7014e02e435d871b012e01b2049c6bb0e3650f2044c6bb0d721afc35e844d1571021e36d94ff121e089a040c6d906761b6c1138dbd00ff001c486407b8db61b644f840758db6279a039c6d904360662036c94f0cd501a62f2823e80af084c14c40418f621fb201dc683028d005e67085c7002e01cc0c5863315ae06cc5e54017800e005c69a8ce1000e2f2c3d48d070436061a00bc24119c2005c00dc0071a89005e56b80170c423c1c2788bcb1b4630aa00bc0170b8e001c7a980171796171c76b8f0d1a661a8c0e287f510a20e7c1ba8d051dd213cc7b3401797961b4c0c580170fa21f5443187190d56086c2e740179796005c0818a98802f2f2c10d8324800f001c049401586d2301c2e2400780361bc400a800700d2005c01d833b019e3eb400082110082015c6238b41204602745474057802a01a401d8041019e08440699023062235d47cc4041819e0844020403b8de200542db80050cfe0c5436d8069031601b49c980751102045c1e4821111b22fdc36684bb07ba325437b8893104a133c02b803a80eb0f74378867280db01a413c83dd0cfe16dc37880cf0c8e0b4a034c0050036024c34a8fe314b202bc33f86390549006e00a8017031601d4558801a80c70c648d94017802e018c04980070de201dc36d881280c70dac049864b02c6001c378828b0d06276c13c81930042423c16494c10c82411c011c33b22ba3e8400082d703f24c04775402186d601ac0408087066a053c0a5813e802f001c00a80cd0046008404980050d02112c1d98151180a2ac437b889b10aa018c2aa856d00d2005c335866f0d8e1b2435d806f070602241ef84b91b55005e2b6856f0d3602ec00b806d0f4d01a60668ab108961a040c586f1010636ac24e84b30b0601cc08a8cd520be33c2031c005029a184a011c0210de2024c2db867f1616112c1d98d7b1f7900860108b0b004501063788b790dbe1bd444987cd03a2140461c92ad0331008e066800718fa033401180411126473c612404180f600840668023000e01043fb8895239e01a46874041819a018c020407b8042033401180070df2224c44e87fb008231f4031c06300d307d460740638f9a198c0fa8bb280831f340668c6517ea198c5cd4023802a033455840218de2001c03b80150046008407140238126008c3108fe900fe08441ee81611792408c61440238df222743fd88930fc2001c378802318ca01a401d40238df222743fd88930fc21f34003823701a6031414240218a060b3a00ac007002a008401185510126016430389050de22e0431f8b4a8047154404980070c0e24143788b810229008600a8023004200a40698c151692085ca1d40218052016c2028093000e18840b0862f1a3234740108f8080471c3c02080630a7e008c03d8a2b07ba0a5c456407b8046034c5158007019a31345ac8c251bda31f43f880b32875008e031800701a6024c3108f8100462e740668ef31c6e2d646f68c7d018239f2011c0930052001436d85b700463fa2031c00701a6319461c8bfb0aee2cd2020c70f0126005401080630a7e033400a80930042018c00280b106d6366c04d8675008201ec67f86bf0d763d0467381dd01fa06e49f980830d31026e00a8e7d23d6282c2788a1103ba1952031c0cd19b5008636d867f00f5005603a8029002a008200dc6f11ddd00560498c99000e006c1b9806307ba00a42b98a2b159a0a5c37b8893002a332c43094ee802b0a5c37b88991012224c41287cd11221bc411e8057002a00ea042c1a3247a3302031cec30696429a020c54f083e12c499a401b803601d40148021952a315200dc0210036034a010c021000e024c30380cf042250ec06940218126001c30380e88037001c0498607019e084400d87d5113a3d7c614401b862a4ab419281451e5d0016375819900c6006c00280290dde1bac36e86b900420104042881301ca2e0404d82111f7903165a48c45182a20e4639409b8136058468192090f9a209411e82908137408c83c8bda810b0104010801b01ca0014014801b0042010436e808520461bdc10888931fd2209407640859526082c7cf40418d7200140318021000e192c00d80290dba026c145837b008201d45358e43010a13dc0628c7117be0be455440c589ee01d437f8a83205e224454b8aa10cfa1f5c46d87b704da4d02042c075180631ac0428ac08137))) (q (ReplayFast.packedGroup 6 0x1260a185fe8087000c1bd403fa31609547704033800e06ac692402b8006049200cc0050fdd00462e1802f04fe0c6403182d92055002666d810315a5000e01f80190bca004400480030db61c7c36c871b0066089c1638051008635ac6ad8d5f009235bc32484051ade5054219845f1aca35b46b483c3143a00ac4018d4f103604a44ca8d5480871c6c001871f0db6089c022801d058e23ac36c945504ba09446e98dd90c9210146ec85e51e56117c6e78dd1011a4c54088880700863642028c03f0e36000c38f86db002200cc1138045003a0b1c47580190bca002436c8de31aba371ca2a80491bd21924202946508be378404693150222201c6ca80438eba316201fc03f040201349fb403f802200ce019803f1aae09446da403f84ae22da019c0031aba36e41268dc68033004400186db0db2190480d8d6f1bd209446ec401180061b6c36c80110c82406c1248d6f1bd2017c00186db0e3e1c6c0ff803280231b6c36c803f044e004403f8d56802300440218053007e0064004805080a7002436d86d9080a1924a2f405180a2180c003807a80a3013c36c86db00ee089c35d86b90c2a10cc12b8dc30e3a1b6474590b08087006400886091ade095c0218dc4807f000c38f871b0086016a00cc0030e3e1c6c021805b000600242f280111aba37a43048ddf0c0637ac6f180191b06010c6dc86bb0e3600fc22f8de10cd64c542bf88011bb64a74029403f8db621e200cc0031bc6010c2058e67133e0832008c0030db61c7c38d803f000600446ae825b1b71004612e80030db61c7c38d8259007e355a004c019001235b40018de504ba0042004c0090db212c485840098012004200cc0110db61b64802801900061c7c38d842900a2015402dc99f05850156008801900061b6c36c8007121a36e412e8d5680a3004431086db0d761ae436c805a80230144217801100a20064218805480bf095c6e2401180a212c400c8d57002235b2028c0190db61b64028864900ab371400182571bd1014636d86d90c9235ba024c00304aa094c6ae404380061b6c38f871b007f07fc4cf8033808a089a015c6db11d6089c001871f0e36138483883f31a9a2014852804924560b546fe817b1aa5006602680030db61c7c38d822727ee11a416a40038056006400186db0db240146b740198006006438e871b16420fea00cc003009e1b6c36c80190066381420b86491c1500ce00c8003009e1b6c36c840b0822192470840198006013c38e871f0db21c6ca188469006600647058df9081e385428a85910b3615cc0998e191b6605e416840339b16361c2088d4a8057000ca1840198006002636d86d92009000e001801900de00ac0358e7129a9000e00180330462002431086bb0e36267c6d3866d000e01cc17b86db0db21b3c6848199156a33946a2821b0dd20c3c25e870d0b56097c3d9885a806700cc00480030db6090a019c033008600fc38f800900062d3c36c8ffa808700244de8003084e000c021819500120ea42f2803300aa101436c8ffb086235b46d88e0f1baa37fc703805101960b7423b82b50542201c3aa8e6c8087001c02f86db0db2010c69f405f80120ea400186b90c021cca021c0090db61aec35c86d90c3e010c48682ff14bd010e00483a90006188435c818b0db61b648de808f1ea6021c6a4804280ab1b64858403f8e3a143c089859e8013002417286d90db61c7c38d807726920aa2004c405007e1ae438e8aad000600cc00486d90676358c000824d1b7900260c58007279e1b6431082f70db61afc38f871b042221b411388eb00ea0a2c32083091d8602f47a98055001248d402f835d139a0cec083405f8db61b64367851f0e32010c3ea8bc7255a313a02ac6cf1a8e1c643da826080131b6c47586d900aa002419d8df480ab1b6419d8dee801300242be8054801311e45e08cd5001201567338d76801301440ce800900c222a46be82d71b0100260b18103009236446c9800900aa1d5201fc2e90d721aec96d803300061b6c36c8641093e0cec7b540338d7200cc96780b9040500ce1da8d5f03b60eb41da84050e3a1b6c35f871f0e3600cc6de886d044e23ac11680491b0a0a2c42981b1115205a46d4403383d20ed400186d900223fec6f840118db61b640088d5904362ac46804003880a00fc003800301ba0354742843709e200cc36d86bb0d721c7c36c871b16960204154805b8c36406a019c18b01aa037405380a30db61b6417f80871c12243403d8d571af235246df8dc119ca406c50684770bca1d543ff83f107ea130c85f4003800600cc04b8007007e1c7435d86b900b602dc049806d01123a2c04a405b80f61aec38d9003121e06541cc86b9120245c439a8e03048e06dc0dd80ae8067025c003803f080a1aec35c871f000601ec705828b00b6243c04e81d30bca186c631899f006607bc6ee89010e6a15bc70181b708a236b4706826b0f7e287202dc00700f60bf401f805b048e1a74893405b800e01ec17e803f1c161c7435d86b90db2186c6ec8d430bde26dc0478aad1c361cbc0a98e011d55000e01f86db0db2406c893869d007e1b6436d901b0d721aec30d8097000e000ca358ce5080a1afc38f890f256e267c4808e510e6a15bc02d8c5702d60d0c059403f8d761c6c01f900300be4b6c4c480bb112e035438d809b0162267403a925e8163) (q (ReplayFast.packedGroup 6 0x153c18a871707ba08d4a5e8823107600bc21c844508a602142aa800501be1cd454885a0805f1c5c06d80cf07ba08d4019854f0b6e19d4338802f00c6001402a8f61033203b41a580eb13c21cd408c8e64805f19d42db83db00ce00cc02e8e9d005e045400280888067036c06785b7062a1c5c33a90b1019a0144086867104c60f741ed83e1297a208c9508f61033203ac372811920de1554019805702820404a0d803504fe034a066c3dd2162033c38b867501aa036c2ab94bd10460424085406796160c5433a80cf01ee035c069819900ce03ec02840678b6e0f8491080fb0f960434950867104c609dca0d814100ce044c0808034810f021c0664125998602f206fc0050e62037c290408d80a20232047c08f0c1d047e4508136809f049408f804f1dc904960928eea82431a24028847082230844127410b81d61b9408c906e80430a2c010410580861a040664067820a042c0894023818a066407491b88043010c05e401396160a2c1b5816300361a0c0c9801304f2008480d82890c8253fc0338022821320ec7b28128812f007401781108107020c18f80ec810703f404181e30aa2433409085a0810703f4866808301fa078c2a8836f031a04bc0968141012e010c33a894d012215540988109056e033a098c01b0712066405e827b01a504b609685910ab504be02181e306de0eec1828097000a2612096d0cd140e048623580968187030c86890d9023e3a62061c0c30242013c74f40c39d2a030c86a412b9396047c134412981aa472406d4127823a30a2092c121232d00ce028810d0065013e204804e8243102c027411f8822013a08ec62d009d046e319804e82330fac027411789f2013a08ac517099100ce29a8032822714dc019410d889600ca085c44f006504262b28032820f15bc0194105898a00ca080c4c7006503fe373926281f3000c2ea403d8c6e00f2051c0a31e2903de18a8144815f00a40c5853f06de02bc019402981ee00a4019854101ad03de06b854501a903c6864870121a503be03983e281271a240494007800e34fa076c007164d03ae0038d4281d3001c5ab40e5800e3c3a071c0071c1103860038fc481bf001c66240dd800e485a06dc0071a1103660038c8481af001c56d40d5800e34da069c00718ad033e0038ce4819b001c14f929b1a7d032e00382bc818b001c61740bd800e2d8a05dc2fb17c101ee2a7807a8167393455e40458d12110c23840118d120da413c8011008902461b785530131015e2988032809b423484e82511d0d00c642b87190be61fd43f48838805b495c0194013804210fa005c46700a9000e28886eb148e481c783800300620f2c1e68013005a01342a8858d1c5e02f4005404d805a004c00186eb00e600c44e18123027238bc2338212805b004c001802d0b2a16642e440138026015c0274013800600b49038a0f03ce08cc06286eb00e602cc7838a9d0ad2080c05d839324c21db417740038006015c0268013148e013c783876d0606031405982ee809b000c02b86eb091e02444c981e70b2a16649278977009a107a048c0571e0e1bac3a7856b0122048c52d80f312f6031e2eb80528123000c3a7872f1e0e004c02b804f0eda291c18180c501661bac09c88490bae326425a809f02fa032c0b18c61208a10844df840f1caa3ad47648e7925fa3b4a001c00300af004c5238f070392245c181863d018a02cc90389c50252034c48b8a47060610846368d03181225f467f4003a14215ac93080c501663c1c9038a47002600a4375804f018e245c06680cf0ab611a49ed86430122175c2ee8057000608bc09180d31ee6099c207904481a7108459f40cf802602cc0629261214215ac02780c7122e03347838a470dd6153c32185d70bba027c02a813906e60d2452d8052819b16549ea82ee818f049c4bd804f109242842b581230026291c093856924c203140598029006604e40e081dd03ce16544608ae11d86103453f926d0a820dd4019870f0f5e4b8a062cf0702920f1c15590a081673c1c0099316809b049c5884013802601342888f070bc208ac01486eb0165004e2888013018a037406c8a0e818b004c0f08511148e0c22009c6eb05be004c16080c5018e032c2888976819715ac14a40c7802612d485940138a9e144416f86eb0b9215ac2b480cb014a2cac1a182df00521bac2e4856b0ad2032c7839207148e1bc42b980cd14ce031c02781c908be11a42138caf025e04a463090450842033c2858013106e1ffc39e88bf0f09033e7349045084207b40f58c610a16033c41b87ff0e7a2932067c9ff05c21cf4082810107860abc40040cd86d239fa065c85d0176035c2d240c7880a0b7c2e485691e0e291c3758a67016211a417740c58e42401a048d0a10ad249840de867f0bda23044e7834b0121019695687df0422019202ec0290065000e001805c8183000c94840598006016205ec003023102ce00182048163000c0b840af80062c92051c003131d027600186928137000c1eb409980064d2a04bc0031755025600184468127000c8ec408d8006081a044c003231d021e00188128103000c66b407f8006246a03dc00313e501de001809880eb000c2fc4073800626b2037c003273101b60018bf880c7000c7b64061800650ca02fc0031f19016e00182be80ab000c393405380061b32028c54b0065) (ReplayFast.packedGroup 6 0x50c0048027003e047c00689a8803f03ac00f83ff004601947174089848a025c0444009804e0024059c64300ad02260a1824700cf03ec09b402781b203aa004c0cf0286062c07584f101121884004802700ce01ac0598cff1e763092059cc19218a33c2033c18b035e01b2013c621031603ac2788067178a135c414886311c238d45e5803b15e100260758143019e0224310818b09e200245e08067178a2eb40318a8b297a3e0c4128bcb10a23d9c0134009801203ac0a1818b09e201b408180b315362bec416414381ae03aa0a0c879043104fe72287eb0b522f22076c0ed016e044a08bc235022e3352072c6d50dae019a05dc0a3019e0392000c0010175008e00080228037000400d411f8002047a003c1e1000d04f600082eb000d04ee0da8006807300e40034139963a001a098c001137d04be0e48006807b00f4003403b800e000401d40bf817e001a07cc0f9000d04b60d08006825300042e68006824b00044c4411580022702089c8e3000d044600092da821f0004799410b80021d040034109922e001a012c001004904160008fda8203000476040ff80022cda07dc00113a903c68ba800681db000430940eba40e001a074c001109903965f2800681c7489400340e1a842001a06fd4f7000d0376930800681b700041b940d98a26001a06bc511000d035637e800681a71bec00340cf8dda001a066c00118f5032e0008c64818b000455540bd800231f2057c001072d02b60008c808157000463f40a98c6e001a051c63b000d024e0008be081230004181408f8c7a001a046c701000d02263828006810f000458f4085800231da041c00118610206783800680f7232400340718bc24e0a036c019157901ae00c8aba80d30004636406780322a12032c0070df6175c036405d800e2ccc08c805c80c700045c2405d81e2435200ccbfb00322e7a027c007061e071484887cf0fa60dd442a8f671dd100660008007061e000c00c8c6519aa071446486210c7a336c1788b130436005c3e7837506ee3ba461c8ea71669006600080071982000c66a81170dd631940e28b9f17f60bc459a804f19b600641ba83771dd21ccc9128c390aaa3a9c1b4917900922144108828c809f00040038c65173e0bc459a830f0436046c3e7949f06ea0ddc00b8ee91d4e30e2001c003000d0126003868713422c5c82d827105850066000800718ca0bc459a8687061e0e7c3e787f704221f6c4d080ff19bd000600383390001004e7ab8fcc8003013c0038013141200040248b3500322ccc5cb821702ee440a00cc0070092000400c8c390e22004c59a8a090c42000c0c58b1d0b12336a024c00100323504003800100ca291c2788cd08027001c03380650032000452384f1009201ac03880a9015602b44fd89a50242004c18881108093023400386eb06da1d441ba8049000200646a0805d148e13c4a859014809301740328019000230e4024808c80bb001c1b6800100ca018c001818b00321bac02e8f1b020627ec6608751011a2fec1ba81430aae0d12033c00708ca16ca032c00700c62824310801900ba000452384f100ca2a9455e8711062212f4027806715a62c745998ad50dca04640348a7b042e4b4c88187cb04de1764417831709d616b42ab8ad7021a35ea034c00714120174310806500322a94388806715a62c7456a836d00d22a6a033c007157a12f4001818b0002291c2788969297a005c414882310c626ac53d80a315360ec456a406580ba2b12031c00700ba018c0018ace80c7001c00080030032311c66a818b148e13c408192210fa620ac26884bd19ed01760038241000e0dbc255831f0102043c37580ee80030004027c241000d00060278001178a01740038685075e268202ec155000d00060038339000e245c0738000809f001c12080070672013c18f818b148e13c45d68b9f097a133c4b488291796218c02e88e101462bc202ec0070672015c2e3824280af2824003404f800e18840fb8915179100fe7c18bca806b04745e44033800e1bb431b8a268063091c12280b5267500be003878f163a2482015c051022500a62798d028047000401f89a91fb6013a00dc613011e0b14307401386da1a2447a890f0ca1001e067801b01aa001c015819901da031479d80da800f066406980cf000e035c38880131e39001e06987110036062c06786d500261c643ea87e9000e01940cc40078036008c00380d30316004c0cc80e90be5008e00980cf0daa034c00d818b16161c440cc87190faa049200dc01b00460664067868500f6034c057803101b5006e0cc854f0046033c003802f01ae00a4069807b00fe1a040749059003500a6017802901b60664018c4bd0106285a017c0070332020c021836f010e078c04880bd01d2034c00d82650f8a1aa44e940238332008c07280cf0052004c57e4023804600ae08280628047034c38881990026033c06c80c5004200ac0038b5b004500ae06280d9161602f438886d7006100860c5853f00b9004e01580070cf619dc0028199019e038c01780d501b60084069801301da3cec06240218056001c33d80050332033c071802f01aa036c2ac802101d900be049805d01c205ac06e402b805600bc06d80cb019e0354062819901da3cea015c02f003619e405e80cb01ae00ac069805d019e00140b58198805f033c06d803300ba)))) (q (q (ReplayFast.packedGroup 6 0x178487540018016085c0018007012200340008bfb184a307c06f94b90bc203c2007cb030bca0424001800700a60244006800b04722d640438b3516a2037ca5c9129001e4a6c00f400f9f9e1f643e6909104223182006c00f0196171c0368043044e02445fd897d0019003e00580130206189c00785a90042001c029800b043600e454d858900862c0a009c00b0436003c0018c1f030e3022007c00b0b52189c10d8066801b01b40688b348017002c003800f01522f22005c00b00062f02005c00d0d16005c00380530bca002c031810901ce004c00e813d0c2e0244894401d800e014c0058dd70d1603741ba87bb00be018c00e807d25362a2a00ecbcb0d16037433a88cf0c9e19340308051223e45141aa80e10136012a009c017000e014c00585e50212039c6eb8b71001a1a2c06e87bb0ae6062c031812916f60bb47eb85ed2092447a006c00d023a15cc0c580630016004c5cf8b7116f60ddc7e785fb0fb21ac4a774013802e179400380530016039c084914f002644a4038857300c62c2c07b8a8b038a430407f80fb0d41004e04880f70025005e00685e50023190c003400d81be003a005c00b09e2000c040800d1781003e0058bc4801b2f140478c6e80172e7c0058add0122171c11380630c2e001c0298621028243fc6dd800300422f0409f812f2971002e003800b0146171c021800d179639dc38680031782062c00386210da6018c5b88a8b1792222403e886b06ea3d4434580dc801b000c5e085c700c6039c5b88a8b17921b9c0e2800d05ee00441078b7a801b2dc4003862100c63e4c1d18b7b0fee0104045400b8b8e001c3218621000600ec0c5803e801352e46f3400780f6001600280070e1e000c0c5808100162dc46128bfb0236086c0d9823b15360024581400b800e00342608005010213c4001818b0dd2002c5e08b9f178a155c08d896920de2f2c08c800f1791002e003800d09820014001818b0016336c08d8715006e33840078cde8017001c04084f1000a08f441687d51eba4a14005800916b100360028007010213c46608cff175a30247408f5c800b001c04084f1000a01b40068ac5175a0be4604400d801a001400d86850062020403284f1004e005c54d8127003a30a2013ca8b179200d400ec1c500b9005e002806d002e001a00dc06d00d2018c04984350189005e04084f1047a3a4441686750faa00c48488109042222040138948801b001c04084f1000633545e08c1f0352040c5678005800e0204032805700060014342929b008600c403a801b016a04ec09481890d42117c5a94007803a001c036400b80062b4c67f8d2b184a10d45e2400780a2001c03f80910016003449093831292075c084400d803a0144040806500ae1a141ed803d07f6042447c801680170144003807f01220074040806500ae001422f8469008e0e9423780a5014e0154a0180c30016027c05f810913c6005c1a688cd02ca040c01a804c801701bc0d283510055001e00e80510102000c0028075005a002c34280bf00aa042407680db020e043c1538007001a11c402d8948801b0014076810900ea02c4039808100ca015c22f8d31001a005e5628ad502322a1a005c02d000a01d4058801d01ca0144040806500ae13c4001818b12f624849c180ef0a7201dc023800b0872117402a80db05820454088800701ba1cd40ac810f0d161554006861b002e3b5c04485a71429002e00280ef008e24844bd831d270601d4058801d00a201140058055024203a404640458006001439180db013a0414160402d800a01d40588073003a01440019171021a026408480db005a4e0c0228105129100b64b18880803b0074002808100ca015c01680750162010c04880970d0a02fc0848b97150d027e0868b52812f001403a80b10122025a00ec0050102019402b802d00ea02c40218091003a04345a980979242023200ec6d5000a01d40588091010213c4001818b011a007439c8211018212ec267882d10561f54645888d05724ab4064408d80ee53ec4a440778212042c18087ab00ed02260c58ca91585005e001870d1796005c0668ad1014234a2005c465001501d605c80b7015e038a038c61700c5019e21590908013162c0044065826a002202fc0d50011015e099800880a702340044033803229b2018c3db007900be3558038804f000c0488125022204b430781128047046489f401f85f62c3a009c125162d00360958012801303ac06c80230012015c321801f0019002602b80eb01b2002401381230222008c038894a804f009c00480f301ea01d406e4027801241cc01180eb01b200cc4bd402381d603640048023019e015c2fe802714b602d4017402780be014c05a8228804700c4004401f81d6035c0048111024a04140918a5b080203cc0fd80d3018d0026004801f028604e40758cd503162f042788c1f1a56027c67b4009804e008c00f80090286019403382a7005d019e075818b09e204e403380890122050487a82fb160623cc59a8131013e185a032c03300ca025a04fc5d31eb9025e03380890122252a044c02505660f244244067945a089a032c1051296010c11340238126032c00f8063061e015c07580690a8613c405480bd04360c4a00fc0eb01b2002402b80b30212010c048800c8013050c0048027003e033c2da8033005e027c033401f8112) (q (ReplayFast.packedGroup 4 0x4c11a8cfe80272b4c03584ef0fa620ac081854700f21342007c0070c42002c008806d03862a6c13e949f14f600ec56b400d801602f4003821b019618840e180c50aa602540418f1f0ee202b402c81008003003400780bd00022c2c00a80070c42003c005801301890056049800f801e005c54d80030bca003c00a8017021208e4003805301be01b456794b90bca49e40118ac4802f00045858015801e003456980430001003e0058001001e001c31080df0026000c0b180190206151c2f2801506ea006c00b83208037058c00c85470d6a307c0e2839f297228fa00ac0df000e017c0b180190206006c19087df061a00545ed401b8006058c00c81030a8e005e00b84bd1811005e3e9882b09a252e460f401382c6006408186e7047213bc0e587d106ea21ac06e868b0be21ac40c1400f800e18840b180190016040c000800d184a1b9c11c84ef03961f441ba837710d603743458f511a76092c6264001801e00040628013000e188400583ed0002003c54d40018016003c00982170032040c19287d10f66001c310801705f6471c0004017801e000c00d80848027021c0078a7b1606002c00780330006004c2098b508027040c5818b511e7604c2007c00d0bca002c003862100a6000c084800f042e000411c83e9010a032c05e80df2972) (ReplayFast.packedGroup 3 0x22c1b48048801f001400380a9000230a2004c1171a05001600880070c420014007800b0042002400a8019002e1faa00cc007001618843f5869501ba19d495e809505da04a200ac009000a00840018011000e014c007800d0016005400c803b0d2a23cc113809101ba43fc1ba94b926fe306200ccc252372005e021926c802b003c02181408013000c008800700a60014005800d00260054723803b11e602440048ae8802b002c003805300261c3400a803b1a75005600688f3044e02446dd40138d56086c01c40058022002c66d80050c42014c10d802f0006062c38a821b0476338401d8b34801f003c035800b184a))) (q (ReplayFast.packedGroup 2 0x1400380a9000202ac73a8b5d002a1f343fa839f038a010c56a4015800a000400380a90016003c1878011015639d45ae8cdf212225d4277821101fa009456a4011801e001400380a900be002c00083750e6a1554055837718a200443e9885522f203e456a4011800e02a407180dd00be4244942821116ba) (q (ReplayFast.packedGroup 1 0x30a402791b915aa010c7764011801234e2007c0031a5e00a466f400981be00160018005000e02a40008009000a001c05480011a5e0044005800f061e) (ReplayFast.packedGroup 0 0x280bb00020024005800d001e0044001818b000e014c10d80131a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38842 : (runProg 6 (evenMask 217) (s38842,get4 s38842 0) p38842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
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
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h106 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7143,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4591 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),(R (R Z5474 u91 91) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2645,Z6587,Z2645,Z2645⟩⟩,⟨⟨Z287,Z3830,Z7315,Z287⟩,⟨Z1070,(R Z4938 u90 90),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z5647 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6773 u68 68),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z450,Z4116,Z7520,Z450⟩,⟨(R Z1229 u84 84),(R Z5218 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z5805 u107 107),Z2254,Z2254⟩,⟨Z3117,(R Z6868 u68 68),Z3117,Z3117⟩⟩,⟨⟨Z687,(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7739 u28 28),Z687⟩,⟨Z1574,(R Z5345 u90 90),Z1574,Z1574⟩,⟨Z2472,Z6054,Z2472,Z2472⟩,⟨Z3425,Z6968,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,Z7189,(R u65 Z24 65)⟩,⟨Z897,Z4628,Z897,Z897⟩,⟨(R Z1844 u34 34),(R Z5492 u91 91),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2666,(R Z6715 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R Z7355 u28 28),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),Z4973,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2048,Z5680,Z2048,Z2048⟩,⟨(R Z2874 u120 120),(R Z6793 u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z519,Z4236,(R Z7578 u28 28),Z519⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5248 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R (R Z5832 u56 56) u120 120),Z2316,Z2316⟩,⟨(R u126 Z3207 126),Z6889,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4410 u56 56) u120 120),Z7777,(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5380 u90 90) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z6226,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3471,(R Z6999 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7225,(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4666,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u102 Z1898 102),Z5560,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6733 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4054,Z7419,(R u7 Z336 7)⟩,⟨Z1123,(R Z5023 u107 107),Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R (R (R (R Z5758 u56 56) u106 106) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z6814 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4284 u90 90),Z7616,Z599⟩,⟨Z1464,(R Z5283 u107 107),Z1464,Z1464⟩,⟨(R u62 Z2358 62),(R (R Z5863 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3321,Z6912,Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4478 u107 107),Z7851,Z758⟩,⟨Z1659,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6382,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3527,Z7055,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z194,Z3778,Z7278,Z194⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4723 u56 56) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z1959 102),(R Z5610 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2749,(R Z6752 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z387,(R Z4084 u106 106),Z7490,Z387⟩,⟨(R u7 Z1149 7),(R Z5195 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R (R (R Z5783 u56 56) u106 106) u120 120),Z2198,Z2198⟩,⟨(R u57 Z3021 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z651,(R (R Z4331 u91 91) u106 106),Z7683,Z651⟩,⟨(R Z1497 u125 125),Z5308,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2426 u63 63),(R Z5994 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩,⟨⟨Z799,(R (R Z4556 u106 106) u107 107),Z799,Z799⟩,⟨(R u102 (R u98 Z1757 98) 102),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R u98 Z2602 98),Z6510,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3591,Z7088,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7155,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4598 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1824,Z1824⟩,⟨Z2649,Z6639,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z291 102),Z3839,Z7326,(R u102 Z291 102)⟩,⟨Z1075,(R Z4946 u90 90),Z1075,Z1075⟩,⟨(R u71 Z2007 71),(R Z5664 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6779 u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4199,Z7532,(R Z462 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5228,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2266 u12 12),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3121,(R Z6874 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z699,(R Z4364 u91 91),(R Z7751 u28 28),Z699⟩,⟨Z1581,(R (R Z5353 u90 90) u106 106),Z1581,Z1581⟩,⟨(R Z2480 u64 64),Z6086,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3441,Z6978,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,Z7199,(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z4639 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1849,Z1849⟩,⟨Z2674,(R Z6719 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z324 71),Z3876,Z7379,(R u71 Z324 71)⟩,⟨Z1106,Z4985,Z1106,Z1106⟩,⟨(R Z2055 u56 56),Z5691,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2941 57),(R Z6799 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4248,Z7584,(R u76 Z578 76)⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨Z2325,Z5839,Z2325,Z2325⟩,⟨(R u127 Z3254 127),Z6894,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4416,Z7823,(R u7 Z725 7)⟩,⟨Z1637,(R (R Z5385 u90 90) u107 107),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z6254 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7017,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,Z7243,(R u65 Z69 65)⟩,⟨(R Z969 u91 91),(R (R Z4683 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z1903 102),Z5570,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6738 u28 28) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4060 u90 90),(R Z7446 u28 28),(R u7 Z340 7)⟩,⟨Z1127,(R (R Z5033 u56 56) u120 120),Z1127,Z1127⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5764 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2962 121),(R Z6818 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R Z4292 u90 90),Z7625,Z625⟩,⟨Z1474,(R (R Z5289 u56 56) u120 120),Z1474,Z1474⟩,⟨(R u126 Z2377 126),Z5899,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,Z6920,Z3327,Z3327⟩⟩,⟨⟨(R Z779 u12 12),Z4486,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2561,(R Z6409 u28 28),Z2561,Z2561⟩,⟨Z3534,Z7061,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,Z7288,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z4923,Z1041,Z1041⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z5618 u107 107),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z2764,(R Z6757 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),Z4091,Z7496,(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5201 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,(R Z5790 u107 107),Z2209,Z2209⟩,⟨(R u57 Z3034 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R (R Z4336 u91 91) u107 107),(R Z7694 u28 28),Z657⟩,⟨(R u126 Z1535 126),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2435 127),(R Z6006 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3380,Z6947,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z803 76),(R Z4562 u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1770,(R Z5446 u91 91),Z1770,Z1770⟩,⟨Z2620,Z6526,Z2620,Z2620⟩,⟨Z3596,Z7096,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7165,(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z4610 u56 56) u107 107) u120 120),Z864,Z864⟩,⟨Z1828,(R Z5483 u91 91),Z1828,Z1828⟩,⟨Z2657,Z6682,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z3858,(R Z7333 u28 28),(R u7 Z304 7)⟩,⟨Z1082,(R Z4954 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5668 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z6783 u28 28) u68 68),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4215 u106 106),Z7550,(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1242 57),(R Z5237 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),(R (R Z5820 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6879 u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z703,(R Z4383 u106 106),(R Z7757 u28 28),Z703⟩,⟨(R u127 Z1589 127),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2485,Z6118,Z2485,Z2485⟩,⟨Z3449,Z6986,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7204,(R u65 Z32 65)⟩,⟨Z917,Z4650,Z917,Z917⟩,⟨(R u98 Z1856 98),(R (R Z5518 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u20 Z2681 20),(R Z6724 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z328 71),Z3881,Z7400,(R u71 Z328 71)⟩,⟨Z1110,Z4995,Z1110,Z1110⟩,⟨(R u102 Z2067 102),(R (R Z5699 u56 56) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2945 57),(R Z6804 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4263 u90 90),(R Z7591 u28 28),(R u76 Z585 76)⟩,⟨(R Z1363 u28 28),(R Z5271 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),Z5845,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6898,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4434 u107 107),Z7828,(R u71 Z740 71)⟩,⟨Z1644,(R Z5390 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2522 57),Z6334,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3510,Z7026,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R Z7253 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z4700 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,(R (R Z5578 u56 56) u120 120),Z1923,Z1923⟩,⟨Z2726,(R Z6743 u68 68),Z2726,Z2726⟩⟩,⟨⟨(R u7 Z344 7),Z4067,Z7469,(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5043,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,(R Z5769 u106 106),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6829 u28 28) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,(R (R (R Z4303 u56 56) u90 90) u120 120),Z7630,Z632⟩,⟨Z1479,(R (R Z5295 u56 56) u120 120),Z1479,Z1479⟩,⟨(R u126 Z2390 126),(R Z5963 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3339,Z6925,Z3339,Z3339⟩⟩,⟨⟨Z788,Z4500,Z788,Z788⟩,⟨(R u65 Z1700 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u34 34),Z6426,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3568,Z7070,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7298,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,Z4929,Z1051,Z1051⟩,⟨(R u102 Z1974 102),Z5626,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2770 u125 125),(R Z6762 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4102,Z7503,(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,(R Z5796 u107 107),Z2242,Z2242⟩,⟨Z3071,(R Z6850 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z678 u30 30),(R Z4342 u91 91),Z7714,(R Z678 u30 30)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),Z6029,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3386,Z6954,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R Z4570 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5465 u91 91) u106 106),Z1788,Z1788⟩,⟨Z2635,(R Z6554 u28 28),Z2635,Z2635⟩,⟨Z3613,Z7104,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R Z7178 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z877 20),Z4622,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1838,(R Z5488 u91 91),Z1838,Z1838⟩,⟨Z2662,Z6702,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z312 7),Z3862,Z7346,(R u7 Z312 7)⟩,⟨Z1095,(R Z4962 u91 91),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z5674 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2865 127),(R Z6788 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z512,Z4223,Z7562,Z512⟩,⟨(R u121 Z1279 121),Z5241,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R (R Z5825 u56 56) u120 120),Z2304,Z2304⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6885,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4391,(R Z7763 u28 28),(R u7 Z710 7)⟩,⟨Z1606,(R (R Z5375 u90 90) u106 106),Z1606,Z1606⟩,⟨Z2495,Z6162,Z2495,Z2495⟩,⟨Z3456,(R Z6994 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z7217 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z926 20),Z4660,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1871,(R (R (R Z5548 u56 56) u106 106) u120 120),Z1871,Z1871⟩,⟨Z2695,(R Z6728 u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),Z3919,Z7412,(R u71 Z332 71)⟩,⟨Z1116,Z5000,Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R (R Z5754 u106 106) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2949 121),(R Z6809 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4275 u90 90) u106 106),(R Z7595 u28 28),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R Z5278 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2347 u125 125),(R (R Z5854 u56 56) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6904,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4459 u56 56) u120 120),Z7843,(R u71 Z748 71)⟩,⟨(R Z1655 u128 128),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2542 121),Z6358,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7040,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,Z7273,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z4711 u56 56) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u102 Z1954 102),(R Z5588 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2741,(R Z6747 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z368 71),Z4074,Z7481,(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5052,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2191,(R Z5775 u106 106),Z2191,Z2191⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6834 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,(R Z4314 u91 91),(R Z7646 u28 28),Z646⟩,⟨Z1487,(R (R Z5300 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2406,(R Z5977 u68 68),Z2406,Z2406⟩,⟨Z3353,Z6933,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4504 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 (R u98 Z1739 98) 102),(R Z5425 u91 91),(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,⟨Z2590,Z6442,Z2590,Z2590⟩,⟨Z3574,Z7077,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3822,Z7305,(R Z269 u38 38)⟩,⟨Z1058,Z4933,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R Z6768 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4110 u56 56) u120 120),Z7515,(R u65 Z431 65)⟩,⟨(R u20 Z1187 20),(R (R Z5213 u91 91) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2247,(R Z5800 u107 107),Z2247,Z2247⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6864 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z682,(R Z4348 u91 91),Z7725,Z682⟩,⟨Z1555,(R Z5335 u90 90),Z1555,Z1555⟩,⟨Z2459,Z6046,Z2459,Z2459⟩,⟨Z3413,(R Z6961 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4579 u56 56) u106 106) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5469 u91 91) u106 106),Z1797,Z1797⟩,⟨Z2640,(R Z6562 u28 28),Z2640,Z2640⟩,⟨Z3618,Z7126,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7152,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4592 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),(R (R Z5475 u91 91) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2646,Z6594,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z288 102),Z3833,Z7320,(R u102 Z288 102)⟩,⟨Z1072,(R Z4940 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z5648,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),(R Z6774 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z459,(R Z4191 u90 90),(R Z7524 u28 28),Z459⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2256,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2256,Z2256⟩,⟨(R Z3118 u128 128),(R Z6869 u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z689,(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7748 u28 28),Z689⟩,⟨(R Z1577 u63 63),(R Z5346 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2475 u64 64),Z6058,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,Z6969,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,Z7191,(R u65 Z25 65)⟩,⟨Z909,Z4630,Z909,Z909⟩,⟨(R u98 Z1845 98),(R Z5494 u91 91),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2668,(R Z6716 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),Z3873,(R Z7359 u28 28),(R u71 Z320 71)⟩,⟨Z1103,Z4975,Z1103,Z1103⟩,⟨(R Z2052 u38 38),(R (R Z5684 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2938 57),(R Z6794 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4242 u56 56) u120 120),Z7581,(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1312 u28 28),(R Z5249 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,Z5833,Z2318,Z2318⟩,⟨(R u126 Z3208 126),Z6890,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4411 u56 56) u120 120),Z7780,(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5382 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u128 128),Z6234,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3472,Z7002,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7228 u28 28),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4676,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),Z5562,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6734 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4055,Z7421,(R u7 Z337 7)⟩,⟨Z1124,(R Z5025 u107 107),Z1124,Z1124⟩,⟨(R u57 Z2097 57),(R (R Z5759 u106 106) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),(R Z6815 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4286 u90 90),Z7618,Z609⟩,⟨(R Z1469 u30 30),Z5285,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2360 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3323,Z6915,Z3323,Z3323⟩⟩,⟨⟨Z773,(R Z4480 u107 107),Z7852,Z773⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z6386,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3528,Z7056,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7283,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z4724 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u102 Z1960 102),(R Z5611 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2757,(R Z6753 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z389 1),(R Z4086 u107 107),(R Z7491 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R (R Z5198 u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,(R Z5784 u106 106),Z2202,Z2202⟩,⟨(R u57 Z3022 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z652,(R (R Z4332 u91 91) u106 106),(R Z7690 u28 28),Z652⟩,⟨(R Z1498 u125 125),(R (R Z5310 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2427 u63 63),(R Z6001 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3375,Z6941,Z3375,Z3375⟩⟩,⟨⟨Z800,(R Z4558 u106 106),Z800,Z800⟩,⟨(R (R u98 Z1762 98) u106 106),(R Z5441 u91 91),(R (R u98 Z1762 98) u106 106),(R (R u98 Z1762 98) u106 106)⟩,⟨Z2608,Z6514,Z2608,Z2608⟩,⟨Z3593,Z7090,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,Z7156,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4600 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R (R Z5479 u91 91) u107 107),Z1825,Z1825⟩,⟨Z2651,Z6646,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z292 102),Z3840,Z7329,(R u102 Z292 102)⟩,⟨Z1076,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5665 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,(R Z6780 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R Z464 u12 12),Z4206,Z7535,(R Z464 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5229,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2267 u12 12),Z5817,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3123 u128 128),(R Z6875 u68 68),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z700,Z4374,(R Z7752 u28 28),Z700⟩,⟨Z1582,(R (R Z5354 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2481,Z6094,Z2481,Z2481⟩,⟨Z3443,(R Z6982 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7200,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4640 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1850,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1850,Z1850⟩,⟨(R u20 Z2675 20),(R Z6720 u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z325 71),Z3877,Z7393,(R u71 Z325 71)⟩,⟨Z1107,(R (R Z4988 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u102 Z2057 102),Z5693,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2942 57),(R Z6800 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4255 u90 90) u91 91),Z7586,(R u76 Z579 76)⟩,⟨Z1358,(R (R Z5268 u106 106) u107 107),Z1358,Z1358⟩,⟨Z2332,(R (R Z5840 u56 56) u120 120),Z2332,Z2332⟩,⟨(R u127 Z3255 127),Z6895,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4422,Z7824,(R u71 Z733 71)⟩,⟨Z1638,(R (R Z5386 u90 90) u107 107),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6266,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7018,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3756,Z7244,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u20 Z971 20),(R (R Z4684 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1905 102),Z5573,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2719,(R Z6739 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R Z4062 u91 91),(R Z7448 u28 28),(R u7 Z341 7)⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨Z2143,(R (R (R Z5765 u56 56) u106 106) u120 120),Z2143,Z2143⟩,⟨(R u121 Z2963 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,(R Z4294 u90 90),Z7627,Z628⟩,⟨Z1475,Z5290,Z1475,Z1475⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5954 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3328,Z6921,Z3328,Z3328⟩⟩,⟨⟨(R Z780 u12 12),Z4494,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2567,(R Z6410 u28 28),Z2567,Z2567⟩,⟨Z3563,Z7063,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,Z7294,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z4925,Z1044,Z1044⟩,⟨(R u102 Z1966 102),(R Z5619 u107 107),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2766 u125 125),(R Z6759 u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4094,Z7497,(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5202 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z5792 u107 107),Z2210,Z2210⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z6846 u28 28) u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z663,(R Z4338 u91 91),(R Z7695 u28 28),Z663⟩,⟨(R u126 Z1536 126),(R (R Z5319 u90 90) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2437 127),(R Z6010 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3382,Z6948,Z3382,Z3382⟩⟩,⟨⟨Z804,(R Z4564 u106 106),Z804,Z804⟩,⟨Z1773,(R Z5447 u91 91),Z1773,Z1773⟩,⟨Z2623,Z6530,Z2623,Z2623⟩,⟨Z3609,(R Z7097 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z7168,(R u1 Z17 1)⟩,⟨(R u20 Z866 20),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1835,(R Z5484 u91 91),Z1835,Z1835⟩,⟨Z2658,Z6691,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3859,Z7337,(R u7 Z305 7)⟩,⟨Z1083,(R (R Z4956 u91 91) u106 106),Z1083,Z1083⟩,⟨(R u71 Z2018 71),(R (R (R Z5669 u56 56) u106 106) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),(R Z6784 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,(R Z4218 u107 107),Z7552,Z493⟩,⟨(R u57 Z1244 57),(R Z5238 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2288 76),Z5821,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3181 62),(R Z6880 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z704,(R Z4384 u106 106),(R Z7759 u28 28),Z704⟩,⟨(R u127 Z1594 127),(R Z5361 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2487,Z6122,Z2487,Z2487⟩,⟨Z3451,Z6988,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7205 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z918 20),Z4652,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u98 Z1858 98),(R (R Z5529 u56 56) u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u20 Z2682 20),(R Z6725 u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z329 71),Z3899,Z7404,(R u71 Z329 71)⟩,⟨Z1113,Z4996,Z1113,Z1113⟩,⟨(R u102 Z2069 102),(R (R Z5702 u56 56) u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2946 57),(R Z6806 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4266 u90 90),(R Z7592 u28 28),(R u76 Z588 76)⟩,⟨(R Z1364 u28 28),(R Z5273 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z5847 u56 56) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6899,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4442,Z7830,(R u71 Z742 71)⟩,⟨Z1646,(R Z5391 u90 90),Z1646,Z1646⟩,⟨Z2530,Z6342,Z2530,Z2530⟩,⟨Z3512,Z7029,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R Z7254 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),Z4702,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R (R Z5581 u56 56) u120 120),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z2735,(R Z6744 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4068,Z7470,(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u34 34),(R Z5770 u106 106),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6830 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z635,(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7633 u28 28),Z635⟩,⟨Z1481,Z5296,Z1481,Z1481⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z5966 u68 68),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3341,Z6926,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4501 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),(R (R Z5422 u91 91) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u34 34),Z6430,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3569,(R Z7072 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3806,Z7300,Z247⟩,⟨Z1053,Z4930,Z1053,Z1053⟩,⟨Z1977,(R (R Z5629 u56 56) u120 120),Z1977,Z1977⟩,⟨(R Z2771 u125 125),(R Z6764 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4104,Z7508,(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5206 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,(R Z5797 u107 107),Z2243,Z2243⟩,⟨(R Z3092 u64 64),(R Z6851 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z679,(R Z4343 u91 91),Z7716,Z679⟩,⟨(R Z1547 u90 90),(R (R Z5325 u90 90) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2454,Z6030,Z2454,Z2454⟩,⟨Z3388,Z6955,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R Z4576 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R (R Z5466 u91 91) u106 106),Z1789,Z1789⟩,⟨Z2637,(R Z6555 u28 28),Z2637,Z2637⟩,⟨Z3614,Z7105,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7179,(R u65 Z21 65)⟩,⟨(R u20 Z879 20),Z4624,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1839 u34 34),(R Z5489 u91 91),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2663,Z6710,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z316 7),Z3863,Z7347,(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5676 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2866 127),(R Z6789 u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4224,Z7567,(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),Z5242,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,Z5826,Z2306,Z2306⟩,⟨(R u126 Z3204 126),Z6886,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4399,(R Z7764 u28 28),(R u7 Z713 7)⟩,⟨Z1614,(R (R Z5376 u90 90) u106 106),Z1614,Z1614⟩,⟨Z2498,(R Z6195 u28 28),Z2498,Z2498⟩,⟨Z3458,(R Z6996 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7220,(R u1 Z38 1)⟩,⟨Z928,(R (R Z4662 u56 56) u120 120),Z928,Z928⟩,⟨(R Z1893 u38 38),(R Z5549 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,(R Z6729 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z333 71),Z3927,(R Z7413 u28 28),(R u71 Z333 71)⟩,⟨Z1118,(R Z5015 u106 106),Z1118,Z1118⟩,⟨Z2083,(R (R Z5755 u106 106) u107 107),Z2083,Z2083⟩,⟨(R u121 Z2951 121),(R Z6811 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4278 u90 90) u107 107),(R Z7596 u28 28),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5279 u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2348,(R (R Z5857 u56 56) u120 120),Z2348,Z2348⟩,⟨Z3317,Z6906,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4462,Z7844,(R u71 Z749 71)⟩,⟨(R Z1656 u128 128),(R Z5395 u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2544 121),Z6359,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,Z7042,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3767,Z7274,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z986 20),(R (R Z4712 u56 56) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z5589 u107 107),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨Z2743,(R Z6749 u68 68),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z369 71),Z4076,Z7484,(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R (R (R Z5776 u56 56) u106 106) u120 120),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6835 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z647,(R Z4319 u91 91),(R Z7649 u28 28),Z647⟩,⟨Z1490,Z5301,Z1490,Z1490⟩,⟨Z2408,(R Z5978 u68 68),Z2408,Z2408⟩,⟨Z3355,Z6934,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z796 76),Z4506,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 (R u98 Z1744 98) 102),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨(R u98 Z2596 98),Z6450,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3575,Z7080,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3823,Z7308,(R Z270 u38 38)⟩,⟨Z1060,(R (R Z4934 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z5639,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z436,(R (R Z4111 u56 56) u120 120),Z7516,Z436⟩,⟨(R u20 Z1193 20),(R Z5214 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2248,(R Z5802 u107 107),Z2248,Z2248⟩,⟨Z3105,(R Z6865 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z683,(R Z4350 u91 91),Z7727,Z683⟩,⟨Z1558,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1558,Z1558⟩,⟨Z2461,Z6049,Z2461,Z2461⟩,⟨Z3415,Z6964,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4580 u56 56) u106 106) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R (R (R (R Z5470 u56 56) u91 91) u106 106) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2642,(R Z6563 u28 28),Z2642,Z2642⟩,⟨Z3619,(R Z7130 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7153,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z4594 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R (R Z5476 u91 91) u107 107),Z1818,Z1818⟩,⟨Z2647,Z6634,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z289 102),Z3835,(R Z7322 u28 28),(R u102 Z289 102)⟩,⟨Z1073,(R (R Z4942 u90 90) u106 106),Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6775 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z460,(R Z4192 u90 90),(R Z7526 u28 28),Z460⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2259,Z2259⟩,⟨(R Z3119 u128 128),(R Z6870 u68 68),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z692,(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7749 u28 28),Z692⟩,⟨(R Z1578 u63 63),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2477 u64 64),(R Z6062 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,Z7193,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4634,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1846 98),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2669,(R Z6717 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),Z3874,Z7367,(R u71 Z321 71)⟩,⟨Z1104,(R (R Z4976 u56 56) u120 120),Z1104,Z1104⟩,⟨(R (R Z2053 u38 38) u56 56),Z5687,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2939 57),(R Z6795 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4243 u56 56) u120 120),Z7582,(R u76 Z573 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5251,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2320,(R (R Z5835 u56 56) u120 120),Z2320,Z2320⟩,⟨(R u126 Z3209 126),(R Z6891 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4412 u56 56) u120 120),Z7787,(R u7 Z722 7)⟩,⟨Z1633,(R (R Z5383 u90 90) u107 107),Z1633,Z1633⟩,⟨(R Z2506 u128 128),Z6238,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3475,Z7006,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,Z7231,(R u65 Z67 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4678,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u102 Z1900 102),(R (R Z5563 u56 56) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2716 u84 84),(R Z6735 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4056,(R Z7424 u28 28),(R u7 Z338 7)⟩,⟨Z1125,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R Z5761 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z6816 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z620,(R Z4288 u90 90),Z7619,Z620⟩,⟨(R Z1470 u30 30),Z5287,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2364 62),(R (R Z5869 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3324,Z6918,Z3324,Z3324⟩⟩,⟨⟨Z774,Z4482,Z774,Z774⟩,⟨(R u1 Z1675 1),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z6394,Z2556,Z2556⟩,⟨Z3531,(R Z7058 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7285,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z4921 u90 90),Z1032,Z1032⟩,⟨(R u102 (R u98 Z1961 98) 102),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨Z2758,(R (R Z6754 u28 28) u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R Z4088 u107 107),Z7494,(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R (R Z5786 u56 56) u106 106) u120 120),Z2204,Z2204⟩,⟨(R u57 Z3032 57),(R (R Z6843 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,(R (R Z4334 u91 91) u107 107),(R Z7691 u28 28),Z653⟩,⟨(R Z1499 u125 125),(R (R Z5313 u90 90) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,(R Z6002 u68 68),Z2429,Z2429⟩,⟨Z3376,Z6944,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z801 76),(R Z4559 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1765,(R (R Z5444 u91 91) u106 106),Z1765,Z1765⟩,⟨Z2613,Z6518,Z2613,Z2613⟩,⟨Z3594,Z7092,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,Z7161,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4602 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z5481 u91 91),Z1826,Z1826⟩,⟨Z2652,Z6666,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z293 102),Z3841,Z7330,(R u102 Z293 102)⟩,⟨Z1077,(R Z4950 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z5666 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,(R Z6781 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z467 76),Z4208,Z7547,(R u76 Z467 76)⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨Z2285,Z5818,Z2285,Z2285⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6876 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z701,Z4375,(R Z7753 u28 28),Z701⟩,⟨(R u127 Z1583 127),(R Z5356 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2482,Z6106,Z2482,Z2482⟩,⟨Z3445,Z6983,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7202,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),Z4642,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1852,(R Z5504 u91 91),Z1852,Z1852⟩,⟨(R u20 Z2676 20),(R (R Z6721 u28 28) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3878,Z7398,(R u71 Z326 71)⟩,⟨Z1108,(R Z4993 u107 107),Z1108,Z1108⟩,⟨(R u102 Z2058 102),(R (R Z5695 u56 56) u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2943 57),(R Z6801 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4256 u90 90) u91 91),(R Z7588 u28 28),(R u76 Z582 76)⟩,⟨Z1359,(R Z5269 u106 106),Z1359,Z1359⟩,⟨Z2334,Z5841,Z2334,Z2334⟩,⟨(R u127 Z3256 127),Z6896,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4430 u106 106),Z7825,(R u71 Z736 71)⟩,⟨Z1640,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6286,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7020,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3757,(R Z7248 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u20 Z973 20),(R (R Z4698 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1911,(R (R Z5574 u56 56) u120 120),Z1911,Z1911⟩,⟨Z2722,(R Z6741 u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z342 7),(R Z4064 u91 91),(R Z7450 u28 28),(R u7 Z342 7)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨Z2149,(R Z5766 u106 106),Z2149,Z2149⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6820 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z629,(R Z4300 u90 90),Z7628,Z629⟩,⟨Z1476,Z5292,Z1476,Z1476⟩,⟨(R u126 Z2384 126),(R Z5958 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,(R Z6922 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z783 u12 12),Z4496,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5413 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2581 u34 34),(R Z6411 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3564,Z7066,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3792,Z7295,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z4927 u106 106),Z1046,Z1046⟩,⟨(R u102 (R u98 Z1968 98) 102),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R Z2767 u125 125),(R Z6760 u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4096,Z7499,(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5203 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2212,Z2212⟩,⟨(R u121 Z3046 121),(R (R Z6847 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4339 u91 91),(R Z7696 u28 28),(R Z676 u30 30)⟩,⟨(R u126 Z1541 126),(R (R Z5320 u90 90) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2441 127),(R Z6014 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3384,Z6950,Z3384,Z3384⟩⟩,⟨⟨Z808,(R Z4566 u106 106),Z808,Z808⟩,⟨Z1779,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1779,Z1779⟩,⟨Z2629,(R Z6543 u28 28),Z2629,Z2629⟩,⟨Z3610,Z7100,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7170,(R u1 Z18 1)⟩,⟨Z869,(R (R (R Z4612 u56 56) u107 107) u120 120),Z869,Z869⟩,⟨Z1836,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1836,Z1836⟩,⟨Z2660,Z6694,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),Z3860,Z7338,(R u7 Z306 7)⟩,⟨Z1088,(R Z4958 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5670 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2862 127),(R Z6786 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z506,(R Z4220 u107 107),Z7557,Z506⟩,⟨(R u57 Z1245 57),Z5239,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5823,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 Z3182 62),(R Z6881 u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z705,(R Z4386 u107 107),(R Z7760 u28 28),Z705⟩,⟨(R u127 Z1595 127),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2489,Z6126,Z2489,Z2489⟩,⟨Z3452,Z6989,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7210,(R u65 Z34 65)⟩,⟨(R u20 Z919 20),Z4654,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1861,(R Z5545 u106 106),Z1861,Z1861⟩,⟨(R u20 Z2686 20),(R Z6726 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z330 71),Z3907,Z7406,(R u71 Z330 71)⟩,⟨Z1114,Z4998,Z1114,Z1114⟩,⟨(R u102 Z2071 102),(R (R Z5705 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2947 57),(R Z6807 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4267 u90 90),(R Z7593 u28 28),(R u76 Z591 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5274 u56 56) u106 106) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),Z5848,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6900,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4450,Z7831,(R u71 Z745 71)⟩,⟨Z1649,(R Z5392 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6350,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,Z7032,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R Z7255 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),Z4704,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1952 102),Z5582,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2738,(R Z6745 u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z363 71),Z4071,Z7472,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u34 34),(R (R (R Z5771 u56 56) u106 106) u120 120),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6832 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z641,(R Z4306 u90 90),Z7639,Z641⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨Z2401,(R Z5970 u68 68),Z2401,Z2401⟩,⟨Z3351,Z6927,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z4502 u56 56) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),(R Z5423 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u34 34),Z6434,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3570,Z7073,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z261,Z3809,Z7301,Z261⟩,⟨Z1054,Z4931,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,(R Z6766 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z428 65),Z4106,(R Z7512 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5209 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,(R Z5798 u107 107),Z2244,Z2244⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6852 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z680,(R Z4344 u91 91),Z7718,Z680⟩,⟨Z1553,(R Z5327 u90 90),Z1553,Z1553⟩,⟨Z2456,Z6038,Z2456,Z2456⟩,⟨Z3390,Z6959,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4577 u56 56) u106 106) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,(R (R Z5467 u91 91) u106 106),Z1790,Z1790⟩,⟨Z2638,(R Z6558 u28 28),Z2638,Z2638⟩,⟨Z3615,Z7121,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,Z7183,(R u65 Z22 65)⟩,⟨Z881,Z4626,Z881,Z881⟩,⟨(R Z1842 u34 34),(R Z5490 u91 91),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2664,(R Z6713 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z317 7),Z3864,Z7351,(R u7 Z317 7)⟩,⟨(R Z1098 u30 30),(R Z4964 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2030,Z2030⟩,⟨(R u127 Z2868 127),(R Z6790 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4226,(R Z7568 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5243,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2310,(R (R Z5829 u56 56) u120 120),Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z6887,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4402,(R Z7766 u28 28),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5378 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),Z6206,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3469,(R Z6997 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7222,(R u1 Z40 1)⟩,⟨Z932,(R (R Z4663 u56 56) u120 120),Z932,Z932⟩,⟨(R Z1894 u38 38),(R Z5553 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2706,(R Z6731 u68 68),Z2706,Z2706⟩⟩,⟨⟨Z334,(R Z3939 u107 107),Z7416,Z334⟩,⟨Z1119,(R (R (R Z5018 u56 56) u106 106) u120 120),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z5756 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),(R Z6812 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4279 u90 90) u107 107),Z7613,(R u76 (R Z597 u68 68) 76)⟩,⟨Z1447,(R Z5281 u107 107),Z1447,Z1447⟩,⟨(R u62 Z2351 62),Z5858,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,Z6910,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z4464,Z7846,(R u71 Z751 71)⟩,⟨(R Z1657 u128 128),(R Z5397 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7046,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,Z7275,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z989 20),Z4716,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 (R u98 Z1956 98) 102),(R (R Z5595 u56 56) u120 120),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨Z2744,(R Z6750 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z370 71),(R Z4082 u106 106),Z7486,(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R (R Z5193 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,(R Z5777 u106 106),Z2196,Z2196⟩,⟨Z3018,(R Z6837 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z649,(R Z4322 u91 91),(R Z7650 u28 28),Z649⟩,⟨(R Z1495 u125 125),(R (R Z5304 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2423,(R Z5986 u68 68),Z2423,Z2423⟩,⟨Z3359,(R Z6936 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4554 u106 106) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z5429 u91 91),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨(R u98 Z2598 98),Z6486,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3579,Z7082,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3824,Z7309,(R Z271 u38 38)⟩,⟨Z1064,Z4935,Z1064,Z1064⟩,⟨(R u7 Z1990 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6770 u68 68),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨Z440,(R (R Z4112 u56 56) u120 120),Z7517,Z440⟩,⟨Z1210,(R Z5215 u91 91),Z1210,Z1210⟩,⟨Z2250,(R Z5803 u107 107),Z2250,Z2250⟩,⟨Z3106,(R Z6866 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z684,(R Z4354 u91 91),Z7728,Z684⟩,⟨Z1564,(R (R Z5343 u90 90) u107 107),Z1564,Z1564⟩,⟨Z2463,Z6050,Z2463,Z2463⟩,⟨Z3422,Z6965,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z827 1),(R Z4582 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,(R (R Z5471 u91 91) u106 106),Z1814,Z1814⟩,⟨Z2643,Z6574,Z2643,Z2643⟩,⟨Z3620,(R Z7132 u28 28),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7154,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4596 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R (R Z5477 u91 91) u107 107),Z1823,Z1823⟩,⟨Z2648,Z6638,Z2648,Z2648⟩⟩,⟨⟨Z290,Z3837,Z7325,Z290⟩,⟨Z1074,(R Z4945 u90 90),Z1074,Z1074⟩,⟨(R u7 Z1997 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z6777 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4194 u91 91),(R Z7529 u28 28),(R Z461 u12 12)⟩,⟨(R Z1232 u120 120),(R Z5225 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2263,(R Z5812 u107 107),Z2263,Z2263⟩,⟨(R Z3120 u128 128),(R Z6872 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z693,(R Z4362 u91 91),(R Z7750 u28 28),Z693⟩,⟨(R Z1579 u63 63),(R Z5350 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2478 u64 64),Z6074,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3430,Z6976,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z7197,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4636,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1847 98),(R Z5497 u91 91),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u20 Z2670 20),(R Z6718 u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z322 71),Z3875,Z7378,(R u71 Z322 71)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5690 u56 56) u120 120),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2940 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4244 u56 56) u120 120),Z7583,(R u76 Z576 76)⟩,⟨Z1352,(R (R Z5255 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2323,Z5838,Z2323,Z2323⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6892,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4414,Z7792,(R u7 Z723 7)⟩,⟨Z1634,(R (R Z5384 u90 90) u107 107),Z1634,Z1634⟩,⟨Z2507,Z6245,Z2507,Z2507⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3752,Z7241,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4682 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u102 Z1902 102),(R (R Z5569 u56 56) u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6737 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4059 u90 90),Z7442,(R u7 Z339 7)⟩,⟨Z1126,Z5030,Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R Z5762 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),(R Z6817 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4291 u90 90),Z7623,Z621⟩,⟨(R Z1472 u30 30),Z5288,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2367 62),(R Z5875 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨Z778,Z4483,Z778,Z778⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5406 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2560,Z6406,Z2560,Z2560⟩,⟨Z3533,Z7059,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7287,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z4922 u91 91),Z1038,Z1038⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z5615 u106 106),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨Z2761,(R Z6755 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z4090,Z7495,(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5200 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z5789 u107 107),Z2207,Z2207⟩,⟨(R u57 Z3033 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z654,(R (R Z4335 u91 91) u107 107),(R Z7692 u28 28),Z654⟩,⟨(R u126 Z1530 126),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2430 127),(R Z6003 u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3378,Z6946,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z802 76),(R Z4560 u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1767,(R (R Z5445 u91 91) u107 107),Z1767,Z1767⟩,⟨Z2619,Z6519,Z2619,Z2619⟩,⟨Z3595,Z7095,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7163,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4608 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,(R Z5482 u91 91),Z1827,Z1827⟩,⟨Z2656,Z6674,Z2656,Z2656⟩⟩,⟨⟨Z294,Z3854,Z7332,Z294⟩,⟨Z1079,(R Z4952 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5667 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6782 u68 68),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4214 u106 106),Z7548,(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R (R Z5232 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2286 76),Z5819,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6878 u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z702,(R Z4382 u106 106),(R Z7756 u28 28),Z702⟩,⟨(R u127 Z1588 127),(R Z5357 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2484,Z6114,Z2484,Z2484⟩,⟨Z3446,Z6985,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7203,(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4644,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1855 98),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2680,(R Z6722 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),Z3879,Z7399,(R u71 Z327 71)⟩,⟨Z1109,Z4994,Z1109,Z1109⟩,⟨Z2061,Z5696,Z2061,Z2061⟩,⟨(R u57 Z2944 57),(R Z6802 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4260 u90 90),(R Z7590 u28 28),(R u76 Z584 76)⟩,⟨Z1361,(R Z5270 u106 106),Z1361,Z1361⟩,⟨Z2336,(R (R Z5844 u56 56) u120 120),Z2336,Z2336⟩,⟨(R u127 Z3257 127),Z6897,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4431 u106 106),Z7827,(R u71 Z739 71)⟩,⟨Z1643,(R (R Z5388 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u57 Z2521 57),Z6294,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3509,Z7024,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7250 u28 28),Z88⟩,⟨(R u20 Z974 20),(R (R Z4699 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1914,Z5575,Z1914,Z1914⟩,⟨Z2723,(R Z6742 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z343 7),Z4066,(R Z7451 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u34 34),(R Z5768 u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2965,(R Z6822 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z631,(R (R (R Z4302 u56 56) u90 90) u120 120),Z7629,Z631⟩,⟨Z1478,Z5294,Z1478,Z1478⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5962 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3337,Z6923,Z3337,Z3337⟩⟩,⟨⟨Z787,Z4498,Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6422,Z2582,Z2582⟩,⟨Z3566,Z7069,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R Z7297 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R Z4928 u107 107),Z1049,Z1049⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5623 u107 107),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R Z2769 u125 125),(R Z6761 u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4100,Z7501,(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z5204 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R Z5794 u107 107),Z2213,Z2213⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6849 u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4340 u91 91),Z7713,(R Z677 u30 30)⟩,⟨(R u126 Z1542 126),(R (R Z5321 u90 90) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2443 127),(R Z6022 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩,⟨⟨Z811,(R Z4567 u106 106),Z811,Z811⟩,⟨Z1787,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1787,Z1787⟩,⟨Z2632,(R Z6550 u28 28),Z2632,Z2632⟩,⟨Z3611,Z7102,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7173,(R u65 Z19 65)⟩,⟨(R u20 Z875 20),(R Z4614 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1837,(R Z5486 u91 91),Z1837,Z1837⟩,⟨Z2661,Z6695,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z309 7),Z3861,Z7340,(R u7 Z309 7)⟩,⟨Z1092,(R Z4960 u91 91),Z1092,Z1092⟩,⟨(R u71 Z2021 71),(R Z5672 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,(R Z6787 u68 68),Z2863,Z2863⟩⟩,⟨⟨Z509,Z4222,Z7559,Z509⟩,⟨(R u57 Z1248 57),Z5240,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R u62 Z3191 62),Z6884,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4387 u107 107),(R Z7761 u28 28),(R u7 Z707 7)⟩,⟨(R Z1600 u91 91),(R (R Z5374 u90 90) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2491,(R Z6130 u28 28),Z2491,Z2491⟩,⟨Z3454,Z6990,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7216,(R u1 Z36 1)⟩,⟨(R u20 Z922 20),Z4658,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1869 u68 68),(R Z5547 u106 106),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2694,(R Z6727 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R Z3915 u91 91),Z7411,(R u71 Z331 71)⟩,⟨Z1115,(R (R Z4999 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2074,(R (R Z5753 u106 106) u107 107),Z2074,Z2074⟩,⟨(R u57 Z2948 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4274 u90 90) u106 106),(R Z7594 u28 28),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1367,(R Z5275 u106 106),Z1367,Z1367⟩,⟨(R Z2346 u125 125),(R (R Z5850 u56 56) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6901,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4458 u56 56) u120 120),Z7834,(R u71 Z746 71)⟩,⟨(R Z1654 u128 128),(R Z5393 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2538 121),Z6354,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,Z7262,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z4710 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u102 Z1953 102),(R (R Z5584 u56 56) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2740,(R Z6746 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z364 71),Z4072,Z7479,(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u34 34),(R Z5772 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6833 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z644,(R Z4308 u90 90),(R Z7643 u28 28),Z644⟩,⟨Z1485,Z5299,Z1485,Z1485⟩,⟨Z2402,(R Z5974 u68 68),Z2402,Z2402⟩,⟨Z3352,Z6930,Z3352,Z3352⟩⟩,⟨⟨Z794,(R (R Z4503 u56 56) u120 120),Z794,Z794⟩,⟨(R u65 Z1704 65),(R Z5424 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u98 Z2589 98),Z6435,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3572,Z7075,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z268,Z3810,Z7302,Z268⟩,⟨Z1056,Z4932,Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),(R Z6767 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4108,Z7513,(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5212 u91 91) u106 106),Z1182,Z1182⟩,⟨Z2245,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2245,Z2245⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6863 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z681,(R Z4346 u91 91),Z7723,Z681⟩,⟨Z1554,(R Z5334 u90 90),Z1554,Z1554⟩,⟨Z2458,Z6042,Z2458,Z2458⟩,⟨Z3412,Z6960,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4578 u56 56) u106 106) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R (R Z5468 u91 91) u106 106),Z1791,Z1791⟩,⟨Z2639,(R Z6559 u28 28),Z2639,Z2639⟩,⟨Z3616,Z7123,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,Z7185,(R u65 Z23 65)⟩,⟨Z882,Z4627,Z882,Z882⟩,⟨Z1843,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1843,Z1843⟩,⟨Z2665,(R Z6714 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R Z7353 u28 28),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R Z4969 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,(R Z5678 u107 107),Z2035,Z2035⟩,⟨(R u127 Z2869 127),(R Z6791 u68 68),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4228,Z7574,(R Z518 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5244 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,Z5830,Z2313,Z2313⟩,⟨(R u126 Z3206 126),Z6888,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4406,(R Z7768 u28 28),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u128 128),Z6219,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3470,(R Z6998 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z7223,(R u1 Z41 1)⟩,⟨Z943,(R (R Z4664 u56 56) u120 120),Z943,Z943⟩,⟨Z1897,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1897,Z1897⟩,⟨(R Z2713 u120 120),(R Z6732 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3963 u56 56) u120 120),Z7418,(R u7 Z335 7)⟩,⟨Z1121,(R Z5019 u106 106),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R (R Z5757 u106 106) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),(R Z6813 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4283 u90 90),Z7614,(R u76 (R Z598 u68 68) 76)⟩,⟨Z1461,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2354 62),(R (R Z5860 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩,⟨⟨Z754,(R Z4474 u106 106),Z7849,Z754⟩,⟨(R Z1658 u128 128),(R Z5399 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2548 121),Z6374,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z7048,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3776,Z7276,(R Z163 u12 12)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4722 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R Z5608 u106 106) u107 107),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z2748,(R Z6751 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R Z386 u68 68),(R Z4083 u106 106),Z7489,(R Z386 u68 68)⟩,⟨(R u7 Z1148 7),(R Z5194 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2197,(R (R (R Z5780 u56 56) u106 106) u120 120),Z2197,Z2197⟩,⟨(R u57 Z3020 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z650,(R (R Z4330 u91 91) u106 106),Z7668,Z650⟩,⟨(R Z1496 u125 125),(R (R Z5307 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2425 u63 63),(R (R Z5990 u28 28) u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3372,Z6937,Z3372,Z3372⟩⟩,⟨⟨Z798,(R (R Z4555 u106 106) u107 107),Z798,Z798⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z5437 u91 91),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2599,Z6506,Z2599,Z2599⟩,⟨Z3589,Z7084,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3825,Z7314,(R Z272 u38 38)⟩,⟨Z1067,(R (R Z4937 u90 90) u91 91),Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2803 126),(R Z6772 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z446,Z4114,Z7518,Z446⟩,⟨Z1222,(R Z5216 u91 91),Z1222,Z1222⟩,⟨Z2253,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2253,Z2253⟩,⟨Z3107,(R Z6867 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z686,(R Z4356 u91 91),(R Z7734 u28 28),Z686⟩,⟨Z1565,(R Z5344 u90 90),Z1565,Z1565⟩,⟨Z2469,Z6051,Z2469,Z2469⟩,⟨Z3424,Z6966,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R Z4590 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R (R Z5473 u91 91) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2644,Z6586,Z2644,Z2644⟩,⟨Z3642,Z7138,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38842 ok38842)
