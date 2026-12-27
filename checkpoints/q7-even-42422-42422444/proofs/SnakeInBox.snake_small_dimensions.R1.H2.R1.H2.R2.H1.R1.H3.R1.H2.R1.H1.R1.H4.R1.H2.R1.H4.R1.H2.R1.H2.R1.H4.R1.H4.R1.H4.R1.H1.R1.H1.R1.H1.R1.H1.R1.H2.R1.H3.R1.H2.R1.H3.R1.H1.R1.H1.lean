import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 1044939578966261808) (lf 90117)) (node (lf 53330676293649) (lf 900805692481929244) (lf 53330676293649) (lf 53330676293649)) (node (lf 7084410014100092207262) (lf 13422477384) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805324288167) (lf 6272586620770541846548) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13490004101) (lf 9060122664) (lf 127556502880324) (lf 13490004101)) (node (lf 100617059360931) (lf 105558888153128) (lf 100617059360931) (lf 100617059360931)) (node (lf 113812943986883) (lf 114361021456432) (lf 113812943986883) (lf 113812943986883)) (node (lf 2023651) (lf 7453277321781414592534) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 425995) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486564) (lf 9150449846254446313516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791167120) (lf 1044925282630533128) (lf 114912791167120) (lf 114912791167120)) (node (lf 3326217) (lf 6125057710773940551712) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1117012563684425818) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091763) (lf 15435874356) (lf 105015777091763) (lf 105015777091763)) (node (lf 123160269373598) (lf 5682272791614206427148) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359031) (lf 1044943976207532068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3252619) (lf 1071953475720118320) (lf 1138823)) (node (lf 12953329809) (lf 123155772080156) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744817) (lf 15033172044) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899593) (lf 1044931880505704468) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 119855827861544) (lf 1071978771064406110) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 136347495530536) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147973) (lf 6272523563778688778248) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986667575) (lf 936856484699471894) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 12214919222) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 1605780) (lf 7453277314084833198088) (lf 1605780) (lf 1605780)) (node (lf 3211543) (lf 909828290536620064) (lf 3211543) (lf 3211543))) (node (node (lf 51129237069845) (lf 15435874315) (lf 51129237069845) (lf 51129237069845)) (node (lf 7010591510958326464662) (lf 1116992771199696950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345375905) (lf 8191048000041778364428) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506497) (lf 8781442903887011250214) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 13960151128) (lf 1409392645)) (node (lf 12013887651) (lf 1116987273641295912) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 125359358771296) (lf 5033730115) (lf 5033730115)) (node (lf 129757540335786) (lf 6272586621870053474326) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 253963) (lf 837764098019508268) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 1117019159478976552) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 7010438362724686807048) (lf 50032947060803) (lf 50032947060803)) (node (lf 140754200477880) (lf 6272631660065350516762) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256632915856606773254) (lf 981894678989979720) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362477609) (lf 12214255668) (lf 4362477609) (lf 4362477609)) (node (lf 1794139) (lf 8191210127429340741640) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 6272640672762163413028) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 774704902915325980) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559979) (lf 1008908577555447866) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859779) (lf 828753600296828940) (lf 1859779) (lf 1859779)) (node (lf 3244363) (lf 891803991590617126) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 85770967285788) (lf 1044943977952362558) (lf 1105927)) (node (lf 125905692565637) (lf 900819985864507432) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 891789700288266252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911055) (lf 936838892513165334) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695879) (lf 105562176487476) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786243596) (lf 7379517379178834346028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 8781343808202534502408) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 792718202718519322) (lf 3187075) (lf 3187075))) (node (node (lf 12416458901) (lf 1105996) (lf 12416458901) (lf 12416458901)) (node (lf 12550856883) (lf 123151745384500) (lf 12550856883) (lf 12550856883)) (node (lf 6241869901) (lf 5682263784414951669772) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 7305703376888051138596) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 10469408796) (lf 6375858207) (lf 6375858207)) (node (lf 12953559197) (lf 981890277923455040) (lf 12953559197) (lf 12953559197)) (node (lf 1062977070778040484) (lf 999900281742016524) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473755) (lf 127555698245674) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 936857585955946544) (lf 155659)) (node (lf 10625756967207516209168) (lf 9150485866255372320796) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 864796144030826654) (lf 123158724870216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941383) (lf 693635712381304852) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 100064618266664) (lf 999913479773864006) (lf 106507)) (node (lf 1035923583015338118) (lf 1035933474257109032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 13960151157) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859763) (lf 1044931880639922198) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 864791193073483830) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 7010510420318724866056) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7453223284083444187168) (lf 3293453) (lf 3293453))) (node (node (lf 120409073885339) (lf 14630871130) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 8412553067204515938358) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 6493929530858903093260) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 1071971071530221604) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1071961177267748926) (lf 1204363)) (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 16643981388) (lf 106115288670369) (lf 106115288670369)) (node (lf 136355080077512) (lf 936856484565254164) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95117487743109) (lf 125353386082344) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994520702001000833034) (lf 126450683002920) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 128106595147913) (lf 1044912088490803208) (lf 128106595147913) (lf 128106595147913)) (node (lf 136356019617974) (lf 999913476552638486) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 7748434236364146507923) (lf 1008908580441292858) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8486529189186280128556) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 8781442887394336833544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 936853186835628064) (lf 3326231) (lf 3326231))) (node (node (lf 51129237020685) (lf 774704900767809564) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076653869361651826838) (lf 1035927976699150390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564843680) (lf 7010483400919983849484) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195205) (lf 909828290939273254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 9060401163) (lf 122058139484248) (lf 4630683653)) (node (lf 29139809902627) (lf 105557411659816) (lf 29139809902627) (lf 29139809902627)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 893005) (lf 936833394954944534) (lf 893005) (lf 893005))) (node (node (lf 647215) (lf 94563771711499) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 837764092583641132) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 1044917586049024008) (lf 14698537163) (lf 14698537163)) (node (lf 1007675) (lf 936838892781600794) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279781031942) (lf 13422362631) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 12482723892) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 936857583271591944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293473) (lf 7305658340891777351716) (lf 3293473) (lf 3293473))) (node (node (lf 846763051944411276) (lf 8486276978811053899804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911276699) (lf 12482953274) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134604257418382426148) (lf 7010528436916257636364) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457357) (lf 114360350081062) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 981870490002604060) (lf 999903577189843006) (lf 581639)) (node (lf 125355399856260) (lf 1035927976698888232) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369576645) (lf 114359142359060) (lf 15369576645) (lf 15369576645)) (node (lf 202317522370608) (lf 828753600967917590) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 7600842271574581133446) (lf 9328754740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577771) (lf 8486322023603420708908) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 7305631303900850290696) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 114361558581274) (lf 3260675) (lf 3260675))) (node (node (lf 87970997764232) (lf 123151745466379) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550824083) (lf 123151745466420) (lf 12550824083) (lf 12550824083)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 8191147092427720228900) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 8264961085922410414108) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 8265123235300205346880) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 8191246158425383026700) (lf 1892455) (lf 1892455)) (node (lf 3211615) (lf 891813893100847152) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8781541988576371720240) (lf 548883)) (node (lf 12953329823) (lf 1035913683047907356) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 119852807929932) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 720657310145576980) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155211) (lf 102263909990440) (lf 127556637098054) (lf 1155211)) (node (lf 26940786663461) (lf 109956934729768) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 114362497851462) (lf 1646665) (lf 1646665)) (node (lf 958565) (lf 101165136805910) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 100064618528822) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 1026915279751970860) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 1044926382142177288) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 15033171979) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669463) (lf 864791189114060854) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348696) (lf 6125012663782550487052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244351) (lf 936842192121839654) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3187075) (lf 909835988728627270) (lf 1597587)) (node (lf 3422871587) (lf 864785690750451752) (lf 3422871587) (lf 3422871587)) (node (lf 7121298999747529801888) (lf 15301640278) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906463915) (lf 936859783100186644) (lf 15906463915) (lf 15906463915))) (node (node (lf 702640716170477700) (lf 1105960) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745468587) (lf 14630469672) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 6493920521460625080328) (lf 128107132035209) (lf 128107132035209)) (node (lf 1693419988264583256) (lf 6051252716781923729434) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836931262867980292) (lf 1116994971498381370) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 101164197281800) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 936856485370560544) (lf 3277083) (lf 3277083))) (node (node (lf 10478164982626875768844) (lf 864776894657396764) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 6272631652368769122316) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 127555698212902) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 774704907143184412) (lf 130857454469230) (lf 11074084997)) (node (lf 29139809902597) (lf 119852807651368) (lf 29139809902597) (lf 29139809902597)) (node (lf 15235342531) (lf 792708309060026376) (lf 15235342531) (lf 15235342531)) (node (lf 7315497005) (lf 828750302432985110) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 1026915279751708683) (lf 1302673) (lf 1302673)) (node (lf 59926672416805) (lf 94563771777068) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601153092) (lf 6493947543058389352456) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2105581) (lf 828753601236353050) (lf 2105581) (lf 2105581))) (node (node (lf 819742003734659206) (lf 119852807847947) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864788446912544912) (lf 1116998268757737524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 936859782294880264) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 828755800930730020) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 864776894657495068) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221082) (lf 123157785346106) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474425541) (lf 8781415867995595816972) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178841) (lf 127554489614374) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 1116978478555529244) (lf 936857587298123844) (lf 1630343)) (node (lf 56628003282983) (lf 102259682132008) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 792723702222815268) (lf 1630279) (lf 1630279)) (node (lf 1007735) (lf 6494019608349008805910) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 125353386082356) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 9150422824656682041388) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 6272631650169745866760) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 7305766421785276301338) (lf 3482023) (lf 3482023))) (node (node (lf 101165808386184) (lf 136348502523990) (lf 101165808386184) (lf 101165808386184)) (node (lf 1387172460461703188) (lf 1008926169741606964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690001951) (lf 7231790286609372577804) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522861) (lf 909828290805055524) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 7379535384781250838556) (lf 12819095703) (lf 12819095703)) (node (lf 11732412989545260630046) (lf 9150611986836148224064) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400238163494748198) (lf 999913475881549836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375457) (lf 999900284157935664) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 127557308907568) (lf 1138821)) (node (lf 15100813469) (lf 8265123215508996046876) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421881) (lf 1117012562409111628) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 6494001592850987663380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 9060319272) (lf 122059750096984) (lf 1155085)) (node (lf 1333091880732508196) (lf 5771984936) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933166948361) (lf 122053643190360) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 855766398478565398) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1026920779659116598) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 1035922479141011500) (lf 7449468971) (lf 7449468971)) (node (lf 1720516) (lf 828759097586614280) (lf 1720516) (lf 1720516)) (node (lf 3195157) (lf 936845490254118944) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1117018061242564708) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 900819986804178998) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401323098144) (lf 7010456379322219577356) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3375425) (lf 7305703377987562766374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3416479) (lf 127556637884486) (lf 872488965)) (node (lf 15235063971) (lf 981879282806915112) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 123159932829786) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15235375275) (lf 1071971070456479764) (lf 15235375275) (lf 15235375275))) (node (node (lf 139275) (lf 94567328546860) (lf 139275) (lf 139275)) (node (lf 11745452195) (lf 15033172008) (lf 11745452195) (lf 11745452195)) (node (lf 1044949476249747592) (lf 5903633718300100444168) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905775456441) (lf 7010483408616565243930) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1286293) (lf 1116998269764829248) (lf 1286293) (lf 1286293)) (node (lf 3288719401) (lf 100060658843700) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248956297302) (lf 7231979435594699227144) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3440925) (lf 999913477223727136) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 136351656640566) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 7305649320498383061004) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 8191210143922015158310) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 8191237178713918963774) (lf 13221601413)) (node (lf 55528894341157) (lf 136347495333928) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 666609718919331852) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 11543085067) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292772) (lf 1035922479140732972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 7453178234893030866952) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 7010528444612839030810) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764233) (lf 125351037075467) (lf 10805764233) (lf 10805764233)) (node (lf 3691421747) (lf 1008916274136809524) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 127557308579848) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408169) (lf 765702102512386084) (lf 3408169) (lf 3408169))) (node (node (lf 4228112411) (lf 981870486713958428) (lf 4228112411) (lf 4228112411)) (node (lf 12953559227) (lf 900825483691229248) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132901) (lf 855785093665898508) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342681) (lf 1044931881982099498) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 10470121500) (lf 999913479639646276) (lf 9740205138888510980100)) (node (lf 88859811084653856798556166) (lf 1116994970222805032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 101166479269930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007667) (lf 828759098526138390) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 136348502523956) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 864785692227010604) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 7231862342004387381256) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211529) (lf 1044943975536443418) (lf 3211529) (lf 3211529))) (node (node (lf 50031738707987) (lf 1008926172627337306) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 15033172020) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 666609716570521612) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 127555698196516) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749213) (lf 102265050841116) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691372719) (lf 981894675969966152) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805726957799) (lf 5903633724897170210836) (lf 135805726957799) (lf 135805726957799)) (node (lf 3514795) (lf 7453340386469849055280) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 7305793455477668479024) (lf 155653)) (node (lf 10625612834976808796176) (lf 8043681221830785957916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144299327662) (lf 8265123239698251857992) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108608413863) (lf 7010456383720266088468) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13490069641) (lf 3489988619) (lf 936859786455629894) (lf 13490069641)) (node (lf 127005338427555) (lf 981890277923356712) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007083520195) (lf 96765278355504) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023635) (lf 936845489583030294) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1138740) (lf 11879456905) (lf 11879456905)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329751184) (lf 6272640657369000624136) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178765) (lf 6493992592248802672672) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 14630469639) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957927) (lf 16643981364) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008928926708908190) (lf 5903633720499123699724) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522871) (lf 114360215863332) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3375481) (lf 114361961480254) (lf 1204359)) (node (lf 15100813457) (lf 8486529180390187106332) (lf 15100813457) (lf 15100813457)) (node (lf 106115557171377) (lf 1117018059967332428) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093924) (lf 114361558532116) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 119852807553035) (lf 1071984269562069086) (lf 81000833945388945089052676)) (node (lf 32438613270563) (lf 622632) (lf 32438613270563) (lf 32438613270563)) (node (lf 110514274869385) (lf 6493884492663606050824) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130791) (lf 936857584211116054) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8486511174787770613804) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 936845488643506184) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 114361558630432) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 16644104312) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 12214435894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668560) (lf 1044919785340747788) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 855785095410728998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 122059750834270) (lf 2483134469)) (node (lf 15235113123) (lf 11543085096) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 130857051963562) (lf 828747003898052630) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385031) (lf 900814488306286603) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 15435874344) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 936831194992132104) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136905708339384) (lf 6493992588950267789338) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10256777031044682629126) (lf 981894675969933323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362477585) (lf 102259682132020) (lf 4362477585) (lf 4362477585)) (node (lf 51133398212635) (lf 1044939576281907208) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211553) (lf 6494001601647080685604) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 8043555121041219354652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105016045559963) (lf 1026922976333365306) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 936839991353720844) (lf 1859747) (lf 1859747)) (node (lf 3342667) (lf 8191246172719034187814) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 85767007469579) (lf 909831584239665214) (lf 73735)) (node (lf 94569074278532) (lf 100060658843688) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940559313576148996) (lf 114358605537292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911023) (lf 738672808166719510) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433759) (lf 109960223064116) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 819749695282135084) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 6051252706886319079432) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 1044931880908357658) (lf 3195139) (lf 3195139))) (node (node (lf 12416360585) (lf 622603) (lf 12416360585) (lf 12416360585)) (node (lf 12282388643) (lf 125351037075508) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 5903624713299868942348) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 7453277329477995986980) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 7379517370382741323804) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 1008911876090331200) (lf 12684992669) (lf 12684992669)) (node (lf 1044961022799544484) (lf 127555697999884) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490139) (lf 8781541985277836836906) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 891809489148756016) (lf 286731)) (node (lf 10805829789) (lf 109961632350236) (lf 10805829789) (lf 10805829789)) (node (lf 860289795624386718) (lf 125357748158536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805726941351) (lf 6272613642368306118676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 100059182333963) (lf 127557309087814) (lf 221195)) (node (lf 1035927981061849222) (lf 1116998268757737512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 13960151163) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1728691) (lf 8781442895090918227990) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 900819990092513334) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 94563771973676) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7305658325498614562824) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 936838893184253984) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 1026943867054456843) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505339063) (lf 9150422830154240180278) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690051105) (lf 936831195260567564) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473723) (lf 999889283538681892) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3473785) (lf 891820490707484740) (lf 1335435)) (node (lf 2617548835) (lf 94561490010152) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1035947767908483158) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960227) (lf 936857584076898324) (lf 16040960227) (lf 16040960227))) (node (node (lf 95118293082253) (lf 125353654517800) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520700901422022666) (lf 704552) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107132035269) (lf 5682263782215928414216) (lf 128107132035269) (lf 128107132035269)) (node (lf 2039929) (lf 1071971070590697494) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1026922976333217803) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150611975841031946284) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 855785093397463048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162395) (lf 855771896036704288) (lf 3162395) (lf 3162395))) (node (node (lf 10478164982626875818004) (lf 85765396955164) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9076653868811560468630) (lf 12214517814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589553824) (lf 7453205258689818394636) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342661) (lf 114361558679590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 136348770959367) (lf 15570763864) (lf 4630814725)) (node (lf 29140078370853) (lf 109955995041832) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 136354877866086) (lf 15235326147) (lf 15235326147)) (node (lf 892973) (lf 693636811892932630) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 864785690750517292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698504387) (lf 6051225685288554807304) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 738675007189975066) (lf 1007725) (lf 1007725))) (node (node (lf 12282159251) (lf 13422878792) (lf 12282159251) (lf 12282159251)) (node (lf 864788446912544912) (lf 105558217064500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584816600607743361050) (lf 891787498916200456) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195173) (lf 936839992964333604) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413179532) (lf 94568469331996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911211163) (lf 8265123232001670463546) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604253569890156580) (lf 7305676342096147333132) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490125) (lf 999913477626380326) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122439) (lf 1026906486007955484) (lf 127556100227134) (lf 1122439)) (node (lf 1026915284114751620) (lf 1116992771199516712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 114359142408212) (lf 13490495621) (lf 13490495621)) (node (lf 24696963120) (lf 7305658333195195957270) (lf 24696963120) (lf 24696963120))) (node (node (lf 1187857) (lf 9060401204) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 936836692550352904) (lf 16040730831) (lf 16040730831)) (node (lf 3285391) (lf 101165405241370) (lf 3285391) (lf 3285391))) (node (node (lf 101165808402580) (lf 125353386082390) (lf 101165808402580) (lf 101165808402580)) (node (lf 837769598262853778) (lf 125351037157428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 1044931881579446308) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 8412535038512355262492) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 119859653066816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 1044943974596919308) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 909828291610361904) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 936859784979234864) (lf 548899)) (node (lf 15100813471) (lf 1116978477548535836) (lf 15100813471) (lf 15100813471)) (node (lf 175926223028256) (lf 125351037157452) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 6125057704176870785044) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269899) (lf 105557411561483) (lf 1044957172628963398) (lf 1269899)) (node (lf 22542605918217) (lf 1008916274136809512) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 13959602264) (lf 48933166964805) (lf 48933166964805)) (node (lf 958517) (lf 999900282413105174) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 100064886964278) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1116987273641558060) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 6494019600652427411464) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 936839992695898144) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 15033524320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642841255) (lf 8412580088802280210486) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944728738600517664) (lf 6272586616372495335436) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277119) (lf 1044928583178731558) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3219847) (lf 114362498351174) (lf 1597603)) (node (lf 11208532131) (lf 900814488306286632) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 15435874390) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040878283) (lf 114359142121492) (lf 16040878283) (lf 16040878283))) (node (node (lf 774698310208405636) (lf 327691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102815948431523) (lf 1026943867054456872) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044949476249747652) (lf 7010429355525432049672) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 206716307144792) (lf 6125039693076896153626) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1243008891726479364) (lf 12483354682) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040583343) (lf 837769590141796404) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 999900281473581064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293467) (lf 936857584882204704) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 85767007567900) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 6493992581253686394892) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 85770967089180) (lf 7305793463174249873470) (lf 13221568645)) (node (lf 55528894308389) (lf 123151745187880) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 891787501265010696) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 7010483406417541988374) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 1026915282369413164) (lf 1433745) (lf 1433745)) (node (lf 59926672416781) (lf 981879282806980652) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153036) (lf 828747002958528520) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2105533) (lf 7305658335394219212826) (lf 2105533) (lf 2105533))) (node (node (lf 10805764245) (lf 119856096297036) (lf 10805764245) (lf 10805764245)) (node (lf 105564995960976) (lf 12885426228) (lf 105564995960976) (lf 105564995960976)) (node (lf 120410684874907) (lf 909801897425715208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 900805692213329948) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 125356808634426) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108474425509) (lf 7305703363693911605260) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227993) (lf 1044957170481479718) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1044943978355015748) (lf 1122313)) (node (lf 56628540153895) (lf 102260353220648) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834058006599) (lf 792723702625468452) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 7305676347593705472022) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 125351036878859) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 6493992579054663139336) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 855768597501820954) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1106006) (lf 1269787) (lf 1269787)) (node (lf 11363716796102272647188) (lf 1117012562409111604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909938719) (lf 7305577262904345001996) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178801) (lf 114361558663204) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 8043618171436002656284) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 125357211287616) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407277777123) (lf 999876089399148556) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408225) (lf 127555698294832) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1071971072335527984) (lf 1204357)) (node (lf 106113677893777) (lf 8412697168098940895260) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 14630469708) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 828753600833699860) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42334217707533) (lf 5100601355) (lf 15570960472) (lf 42334217707533)) (node (lf 1333091880732508168) (lf 119852807847976) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1477229061188665412) (lf 5460866824533992112136) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 8121147447) (lf 8191210135125922136086) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 11543429164) (lf 4228243495) (lf 4228243495)) (node (lf 1720468) (lf 7010555456314998652936) (lf 1720468) (lf 1720468)) (node (lf 3227925) (lf 1044931881311010848) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 15301927012) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 8265042165009354391606) (lf 135802505322663) (lf 135802505322663)) (node (lf 141302345490641) (lf 7305604284502109274124) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 936845490656772134) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1071965575314260038) (lf 1409359877)) (node (lf 11476983971) (lf 1008900880973791272) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 125358956118106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130857723248842) (lf 999880487445659668) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 253969) (lf 819749699241558060) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 1035953265466703912) (lf 12550791339) (lf 12550791339)) (node (lf 1044949476249731208) (lf 6051207670890045292552) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 141303956185273) (lf 936836693758312474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220741) (lf 12886007872) (lf 1220741) (lf 1220741)) (node (lf 35737416605737) (lf 1008906378532012084) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248486510664) (lf 7305766411889671651336) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3473693) (lf 1071971071261786144) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186389) (lf 1026906483658653724) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104751532957909034) (lf 7379562422871689527354) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892579) (lf 936838891842076684) (lf 1892579) (lf 1892579)) (node (lf 3490121) (lf 1044939578295173158) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 837755301926486044) (lf 936857586895470654) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 426024) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505150531) (lf 693631316683603980) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449927759) (lf 6272631657866327261206) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695883) (lf 100064618266676) (lf 1695883) (lf 1695883)) (node (lf 90673421184014633310388236) (lf 1116987273641361452) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6375989323) (lf 936833394015420424) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 936842191316533274) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458903) (lf 125353654517836) (lf 12416458903) (lf 12416458903)) (node (lf 3959857203) (lf 1026930672914726964) (lf 3959857203) (lf 3959857203)) (node (lf 120410617757850) (lf 999873890375893000) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424553) (lf 828759099465662500) (lf 3424553) (lf 3424553))) (node (node (lf 6375596059) (lf 1008892084880834588) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 8265042170506912530496) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 891813890684928012) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359067) (lf 855785095679164458) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 94567060045864) (lf 127557309071428) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 12482723880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 101166881923120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 7010555464011580047382) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 136348770959412) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 7305649318299359805448) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227913) (lf 127557308727322) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65425170161687) (lf 1035953265466703924) (lf 65425170161687) (lf 65425170161687)) (node (lf 123710025195679) (lf 8191020978444014092300) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 936853187104063524) (lf 3424565) (lf 3424565))) (node (node (lf 53328528793629) (lf 864776895462899740) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691372703) (lf 1008916274136842312) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777095) (lf 936831195797438484) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539297) (lf 936853187909369904) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 936856486444302384) (lf 286725)) (node (lf 10625756950164884652048) (lf 8265042150715703230492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144299327646) (lf 119860189937736) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 9328558120) (lf 1044946177512521798) (lf 900799099506311300)) (node (lf 127005875298467) (lf 1008911876090232872) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 999895882152001584) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023603) (lf 792716003695263766) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 837769590141796363) (lf 14026940553) (lf 14026940553)) (node (lf 8707709976289488486540) (lf 900814488574951468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 6494001586253917896712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195149) (lf 828752502127362080) (lf 3195149) (lf 3195149))) (node (node (lf 102814874558611) (lf 14630838362) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957911) (lf 837769591349788726) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269275294) (lf 6051207673089068548108) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359035) (lf 999913477492162596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3408249) (lf 104465953390654) (lf 1335431)) (node (lf 15101075617) (lf 9150611967044938924060) (lf 15101075617) (lf 15101075617)) (node (lf 106115557171361) (lf 15301640268) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108541542600) (lf 101165002588180) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 119856096297000) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 123151745466408) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 7453115184498247565320) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712130743) (lf 1044943975268007958) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 102263910219834) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 792708307113869320) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 101165807894560) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521685) (lf 16643981323) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361651925142) (lf 1008906378532274230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709957996704) (lf 8781343810401557757964) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 85770966892555) (lf 15570960568) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 100059182432296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 136354475212896) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 7010456384819777716246) (lf 1941613) (lf 1941613))) (node (node (lf 385055) (lf 94563100622859) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500754599946) (lf 675614716802023432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140754200363192) (lf 828752501724708890) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10256777044238822162438) (lf 1008916277022687304) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 91880723694654925561987088) (lf 981886979388424244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 936856483759947784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413228692) (lf 8264916049926136627228) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399583387) (lf 1116994970222952506) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1044926382410612748) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 1044943976341749798) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 85771235721244) (lf 114361960693822) (lf 188423)) (node (lf 125355869642914) (lf 1008906378532012072) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495683) (lf 127552745070604) (lf 13490495683) (lf 13490495683)) (node (lf 131407076245678) (lf 1044925283570057238) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 9060319284) (lf 1695903) (lf 1695903)) (node (lf 103915728511147) (lf 8264961094718503436332) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 6125039683181291503624) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 855785094605422618) (lf 3227907) (lf 3227907))) (node (node (lf 12416458889) (lf 119856096297046) (lf 12416458889) (lf 12416458889)) (node (lf 12282388627) (lf 136347495530548) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 6051198665889813790732) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 936845490522554404) (lf 3244331) (lf 3244331))) (node (node (lf 10805829783) (lf 819740899189112860) (lf 10805829783) (lf 10805829783)) (node (lf 864795044787617948) (lf 12885524544) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1062975421309026468) (lf 855760900920426508) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 855785096081817648) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 8191246178216592326704) (lf 548875)) (node (lf 106113677910173) (lf 85767678951452) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 126457259802696) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 7010483405318030360596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 100064886702120) (lf 1071971073811923014) (lf 352267)) (node (lf 1035927981531652230) (lf 12885426216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035941177416278150) (lf 12349038680) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135255098540210) (lf 891813891356016662) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 100064618446902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 981879282807177260) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 936839991085285384) (lf 1794259) (lf 1794259)) (node (lf 3211535) (lf 8191093047033168429088) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 1117015861950873696) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 102266795671606) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018337) (lf 8191029985643268849676) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 127554355396644) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3506553) (lf 114362364133444) (lf 1597579)) (node (lf 2885984291) (lf 819749693805658152) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 14630469718) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960203) (lf 8191246162823429537812) (lf 16040960203) (lf 16040960203))) (node (node (lf 95118293049477) (lf 126452897726504) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 1008926169741606952) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455598217) (lf 6051198663690790535176) (lf 114912455598217) (lf 114912455598217)) (node (lf 1693419988264583256) (lf 999881586957287446) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 1026922978950807610) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 125355869110316) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348809) (lf 891813890416492552) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 8191210140623480274976) (lf 3195163) (lf 3195163))) (node (node (lf 10478164982626875817996) (lf 819740897712603164) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953526455) (lf 119858981978166) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 936836692818788364) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 101166210547750) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 85770966990876) (lf 130854232637528) (lf 9463472261)) (node (lf 24741763391493) (lf 5100699688) (lf 24741763391493) (lf 24741763391493)) (node (lf 13624729795) (lf 693629117660348424) (lf 13624729795) (lf 13624729795)) (node (lf 7315693645) (lf 1044919786011836438) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 981879286095626284) (lf 1187979) (lf 1187979)) (node (lf 59926403964941) (lf 900814488306352172) (lf 59926403964941) (lf 59926403964941)) (node (lf 981897982089117834) (lf 6125012661583527231496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 893021) (lf 6272640667264605274138) (lf 893021) (lf 893021))) (node (node (lf 12282224791) (lf 13422362635) (lf 12282224791) (lf 12282224791)) (node (lf 105564995961004) (lf 1026926274868150324) (lf 105564995961004) (lf 105564995961004)) (node (lf 122610245066955) (lf 8191246156226359771144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 747687704002871332) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 819740897712701468) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076771388835266596) (lf 7453250294686092181516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539277) (lf 127557308825638) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1237127) (lf 1026906486276390940) (lf 1044957172092092478) (lf 1237127)) (node (lf 125355869642884) (lf 12214255656) (lf 125355869642884) (lf 125355869642884)) (node (lf 15369543813) (lf 101165137092630) (lf 15369543813) (lf 15369543813)) (node (lf 24696946736) (lf 936839992024809494) (lf 24696946736) (lf 24696946736))) (node (node (lf 1140957193) (lf 119855827861556) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1044923083607244808) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 999900282681540634) (lf 3318163) (lf 3318163))) (node (node (lf 101165137297544) (lf 125353654517846) (lf 101165137297544) (lf 101165137297544)) (node (lf 1387137825643986964) (lf 136347495612468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 828743704692031500) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440941) (lf 855785095276511268) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 9150404801462079504412) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893935505438) (lf 8412724209487914467392) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13208400242012121219142) (lf 8191264172823892541452) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 114361558761520) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 114361021169712) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 10469605404) (lf 10805813393) (lf 10805813393)) (node (lf 1441187619047604256) (lf 704588) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 6493992585651732906004) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 109960223064104) (lf 114362766000202) (lf 1400971)) (node (lf 26940786663433) (lf 1117002666804314152) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 13959651416) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 7305766419586253045782) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 11543347244) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 1044926383752790048) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 1035953267681312868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015642841239) (lf 105565330604086) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457348640) (lf 6493947545257412608012) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309887) (lf 828759099599880230) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 108863999901766) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 94563100622888) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 16643981398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040878251) (lf 999913476418420756) (lf 16040878251) (lf 16040878251))) (node (node (lf 774704907479523466) (lf 1138728) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11611234467) (lf 1035951066443415592) (lf 11611234467) (lf 11611234467)) (node (lf 936859236700815496) (lf 936830095480487944) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303956300009) (lf 6272613645666841002010) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1220755) (lf 12482723851) (lf 1220755) (lf 1220755)) (node (lf 1450033) (lf 864791188308672564) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 127555697967112) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375389) (lf 1044943975939096608) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 85767678656540) (lf 88521223397517) (lf 88521223397517)) (node (lf 136352328261814) (lf 125356540198966) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876195) (lf 828752500785184780) (lf 1876195) (lf 1876195)) (node (lf 3293511) (lf 936853187238281254) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 85771235524636) (lf 936856487383826494) (lf 10000375941)) (node (lf 55528088969221) (lf 125351036878888) (lf 55528088969221) (lf 55528088969221)) (node (lf 15235375299) (lf 114358337101832) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 7305631311597431685142) (lf 1941677) (lf 1941677))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 1695889) (lf 1695889)) (node (lf 59926403915789) (lf 1008900880973856812) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601103884) (lf 7010456377123196321800) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941693) (lf 6494019610548032061466) (lf 1941693) (lf 1941693))) (node (node (lf 10134659209) (lf 123154631229516) (lf 10134659209) (lf 10134659209)) (node (lf 105564995944592) (lf 109956263641140) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060489244874) (lf 114358336815112) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309863) (lf 7305676355290286866468) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 85767007666204) (lf 6375612447) (lf 6375612447)) (node (lf 846779546229620890) (lf 126456320278586) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 125909316706469) (lf 792710506137124876) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277145) (lf 7305703380186586021930) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40134926016521) (lf 10470088732) (lf 936859786321412164) (lf 40134926016521)) (node (lf 56628540203047) (lf 1008908577555300392) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 114360216150052) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 765694405930991638) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 125353654517812) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 7379562415175108132908) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 828752500516749320) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 936856484967907354) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 704523) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387172460461588500) (lf 14630469684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 105784551419033653416149022) (lf 7453151215494289850380) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 101166076330020) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 8264979100320919928860) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 126456722931776) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108608643271) (lf 127552744783884) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 1071957878195994672) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 999895880608448560) (lf 1335429)) (node (lf 123705863938193) (lf 119857237147676) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 1026943867054456908) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608659657) (lf 936839991890591764) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42334217674757) (lf 9328754728) (lf 130855843250264) (lf 42334217674757)) (node (lf 1333091880732491784) (lf 123151745384488) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1477229061188648968) (lf 5534653800828964536328) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7986798679) (lf 1044939577221431318) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 7231916385199915925512) (lf 14094467220) (lf 14094467220)) (node (lf 3277077) (lf 855785095008075808) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 15301640203) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 109963377180726) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025113761) (lf 7453178237092054122508) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 792724799788285990) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 114362766786634) (lf 2483101701)) (node (lf 12013854883) (lf 1026915279751708712) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 130857723248810) (lf 5903651740395191353366) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 385041) (lf 819749693805658123) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 1117018059967332392) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (node (lf 140754200477928) (lf 720660608680460314) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312389) (lf 12885426187) (lf 10537312389) (lf 10537312389)) (node (lf 3288703017) (lf 1026920777309929524) (lf 3288703017) (lf 3288703017)) (node (lf 12691900407449987498056) (lf 936853185225015304) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3490077) (lf 999887084515426336) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 10469310492) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104751532957909018) (lf 109963645616186) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 738667310608580620) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 936856485773213734) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 891817185730150462) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 837769590141796392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 792710508485935116) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927727) (lf 6493992586751244533782) (lf 7449927727) (lf 7449927727))) (node (node (lf 1302663) (lf 100064886702132) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 11543150636) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 693629115311538184) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 7010555466210603302938) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376969) (lf 126452897726540) (lf 12416376969) (lf 12416376969)) (node (lf 3557187603) (lf 13422362676) (lf 3557187603) (lf 3557187603)) (node (lf 999919527894007962) (lf 127552476348424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457321) (lf 7010555471708161441828) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 1026906483658752028) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 8486403099391829803072) (lf 12685107357) (lf 12685107357)) (node (lf 130307497435301) (lf 114361558466572) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 114361558712362) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152082650513412) (lf 94567328481320) (lf 1071971073677705284) (lf 9740205152082650513412)) (node (lf 88859811120685952419553286) (lf 900825483422728232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 891809491497566256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 7231916392896497319958) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 425991) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 8412580083304722071596) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751240) (lf 936838891573641224) (lf 123159329751240) (lf 123159329751240)) (node (lf 3260681) (lf 999883785980543002) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1026940571136852058) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578662) (lf 1117018059967332404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269373646) (lf 1044916486805815308) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473717) (lf 8191210142822503530532) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777233) (lf 8043645193033766928412) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911309487) (lf 13422395464) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 8191029990041315360788) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375461) (lf 855780692129726512) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 882802289893998640) (lf 548869)) (node (lf 10625756967207516225552) (lf 8412616103305648078876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144299262110) (lf 8486511190180933402696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526567) (lf 936833394820726804) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 100059182333959) (lf 114362497564742) (lf 1138699)) (node (lf 819750800901554310) (lf 1026926274868150312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927851487757353094) (lf 127555160989744) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859795) (lf 8191147084731138834454) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 837769595577647158) (lf 11879587985) (lf 11879587985)) (node (lf 8707709974640019669132) (lf 8486403088396713525292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329702032) (lf 828753600028393480) (lf 123159329702032) (lf 123159329702032)) (node (lf 3244301) (lf 7305649331493499338784) (lf 3244301) (lf 3244301))) (node (node (lf 120407060603027) (lf 14630469643) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 8264979114614571089974) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610177917086) (lf 6272568601973985820684) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 127557308809252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3424633) (lf 999903583229689918) (lf 1597575)) (node (lf 8265006124671624773776) (lf 125354795368476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 15435874380) (lf 106115557105825) (lf 106115557105825)) (node (lf 136355080093896) (lf 7305766418486741418004) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 123154631229480) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994466657705893576714) (lf 125351037157416) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 630578720528236552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781943) (lf 114359276339222) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 981886982677020730) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 1044931879700398088) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 999900283084193824) (lf 3293463) (lf 3293463))) (node (node (lf 51129505521677) (lf 16644137080) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668512) (lf 6272613637970259607564) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178821) (lf 891813892429758502) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 102263641554955) (lf 130855843856494) (lf 2483200005)) (node (lf 1351717) (lf 102258474123304) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 893029) (lf 7305604289999667413014) (lf 893029) (lf 893029))) (node (node (lf 647199) (lf 94567328743468) (lf 647199) (lf 647199)) (node (lf 59926672416811) (lf 819749693805723692) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198019) (lf 8191029983444245594120) (lf 13893198019) (lf 13893198019)) (node (lf 1007707) (lf 7305649328194964455450) (lf 1007707) (lf 1007707))) (node (node (lf 10256777044239291965446) (lf 1117002667811340360) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106114751783085) (lf 1035930175722176564) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961290) (lf 1044942874816839688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277089) (lf 7010510435711887654948) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228684) (lf 8412490002516081475612) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015911276715) (lf 12482871354) (lf 105015911276715) (lf 105015911276715)) (node (lf 13134604257418382426180) (lf 828755799320117260) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391821) (lf 936859784308146214) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 85770967367708) (lf 999913479236993086) (lf 319495)) (node (lf 1026915284114751620) (lf 1026920777309929512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543875) (lf 1071933685383413772) (lf 15369543875) (lf 15369543875)) (node (lf 24696963180) (lf 6494001593950499291158) (lf 24696963180) (lf 24696963180))) (node (node (lf 1695919) (lf 5100699659) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 8412535047308448284716) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 6493974564656153624584) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 891813891624452122) (lf 3252619) (lf 3252619))) (node (node (lf 828750302433935496) (lf 123154362794070) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12550824099) (lf 622644) (lf 12550824099) (lf 12550824099)) (node (lf 6510321693) (lf 6124985642184786214924) (lf 6510321693) (lf 6510321693)) (node (lf 3260715) (lf 792723700276658212) (lf 3260715) (lf 3260715))) (node (node (lf 12819112095) (lf 819740899860201500) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 12885606464) (lf 1564735) (lf 1564735)) (node (lf 1062977070777794724) (lf 936857583540027404) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162463) (lf 882806693846089776) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 1044943977012838448) (lf 286739)) (node (lf 123705863954589) (lf 1026906483658948636) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 136352864600136) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 936836693355659284) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 614411) (lf 102263641554984) (lf 999907975236354118) (lf 614411)) (node (lf 8486322024707295297670) (lf 109956263641128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 15570763899) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991349) (lf 114361558548502) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 100064886882358) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 1008900880974053420) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 747672310840082440) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 6494001599448057430048) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 15033491552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 6051225687487578062860) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162431) (lf 828755801064947750) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3539321) (lf 999906881764573252) (lf 1335443)) (node (lf 2886000675) (lf 837764092583575592) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 15033172054) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040960171) (lf 1044943975133790228) (lf 16040960171) (lf 16040960171))) (node (node (lf 6346382602072256233604) (lf 136348502523944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 1035947767908483112) (lf 96218878664867) (lf 96218878664867)) (node (lf 128106595131529) (lf 6124985639985762959368) (lf 128106595131529) (lf 128106595131529)) (node (lf 206716307161204) (lf 127553415872534) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004465157) (lf 1035930178205564986) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226791) (lf 126455380754476) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 114361558433800) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 1044939577892519968) (lf 3244315) (lf 3244315))) (node (node (lf 10478164980977407000588) (lf 837755296490520604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 136902151184567) (lf 8412724203990356328502) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 720652912099065868) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 85771235426332) (lf 1071978769453793374) (lf 10000343173)) (node (lf 55528357437477) (lf 5771788328) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 765686711698407432) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 6051252714582900473878) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 1008900883859898412) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 94563100688428) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 6272586614173472079880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1711434936395595868) (lf 6494001596149522546714) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615985488019) (lf 13422911560) (lf 100615985488019) (lf 100615985488019)) (node (lf 97318457409680) (lf 1035933474257109044) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066907) (lf 1044943974328483848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 1044926384021225508) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 837755296490618908) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 9150593969139103825978) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 13134604257418382180388) (lf 765688908372852748) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359063) (lf 999890383050309670) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 1035913685262712860) (lf 1071984267414585406) (lf 1368199)) (node (lf 1368103) (lf 864793387331960872) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 101165405528090) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958563) (lf 747680007421476886) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 119856096297012) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 837764093791649836) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 6125057697579801018376) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 7231979445490303877146) (lf 3449251) (lf 3449251))) (node (node (lf 101165808402568) (lf 126452897726550) (lf 101165808402568) (lf 101165808402568)) (node (lf 1387172460461703204) (lf 704564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690001999) (lf 7010429357724455305228) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457325) (lf 891813892295540772) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893667069982) (lf 123158187999296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219110) (lf 114358605250572) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342687) (lf 101166881636400) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 999913478297468976) (lf 1106053)) (node (lf 12953329821) (lf 10469687324) (lf 12953329821) (lf 12953329821)) (node (lf 175926222913568) (lf 1026940568519524428) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266164902) (lf 936838892378947604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 109960491499560) (lf 999910174259609674) (lf 1663115)) (node (lf 26940786647049) (lf 13422362664) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 15570960507) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147495) (lf 936853186164539414) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1008906381418037302) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 1026915279752052780) (lf 4228243499) (lf 4228243499)) (node (lf 14161584277) (lf 765686709349597192) (lf 14161584277) (lf 14161584277)) (node (lf 3178773) (lf 828759099197227040) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539877081226) (lf 1117018060974129252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 100617327796375) (lf 900819986133090358) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315872) (lf 828747003226963980) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 7231916401692590342182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3391869) (lf 999907981276201030) (lf 1089541)) (node (lf 12013838499) (lf 94563771711528) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595480224) (lf 9150593986731289870426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040681643) (lf 127557308678164) (lf 16040681643) (lf 16040681643))) (node (node (lf 774704907278172292) (lf 94561490010123) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550774955) (lf 1117015860944044072) (lf 12550774955) (lf 12550774955)) (node (lf 1044945627757707400) (lf 5682272789415183171592) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 141303956299961) (lf 828750302701420570) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312403) (lf 105562176667712) (lf 10537312403) (lf 10537312403)) (node (lf 35737416622121) (lf 900819985864507444) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054346977352) (lf 1071957875511640072) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3391773) (lf 114359947427872) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638235) (lf 981870486713860124) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 7010501415318493364236) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 855775194571587622) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 819740903148535836) (lf 882809986475393086) (lf 11074117765)) (node (lf 29140078338053) (lf 126450682724392) (lf 29140078338053) (lf 29140078338053)) (node (lf 8338874188302428700867) (lf 666609718516678668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676909) (lf 936836693489877014) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 11543830572) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 1026915279751774252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 7305604282303086018568) (lf 1695823) (lf 1695823)) (node (lf 17181802684) (lf 828755800259641370) (lf 17181802684) (lf 17181802684))) (node (node (lf 12416376981) (lf 125353386082380) (lf 12416376981) (lf 12416376981)) (node (lf 1466419) (lf 109956934729780) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 999913475613114376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326247) (lf 936842191987621924) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 85767678754844) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 136351925076026) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130307766132933) (lf 1044931879968833548) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293529) (lf 792726998811541546) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9740061023700435124228) (lf 10469212171) (lf 114362363347012) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 1035930175722176552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 792724802137096230) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007715) (lf 1044928582104989718) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 126452897726516) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577765) (lf 864785691555921964) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 7010501413119470108680) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 936857584479551514) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 1138774) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 1026943867054456884) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 936830095748923404) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 999900283352629284) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 136352327729216) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108608643239) (lf 5682272796012252938260) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490145) (lf 7305766433879904206896) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 127555160703024) (lf 1597573)) (node (lf 123708011454621) (lf 8412724189696705167388) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 1117015860944044108) (lf 106115691389089) (lf 106115691389089)) (node (lf 136904835915977) (lf 936845489448812564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 9060401192) (lf 127558248693854) (lf 42334217805837)) (node (lf 1400875) (lf 125351037075496) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 6051162634893771505672) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798647) (lf 8781505945485701529622) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1116992772206690358) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 119858310889516) (lf 7449600047) (lf 7449600047)) (node (lf 14094467220) (lf 7305703361494888349704) (lf 14094467220) (lf 14094467220)) (node (lf 3162391) (lf 891813892027105312) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 15436144742) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 1008906378532192310) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490593) (lf 693631314334793740) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473729) (lf 1044931881713664038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 999910180299456586) (lf 4630585349)) (node (lf 15235080355) (lf 1035922479140667432) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 136354072559706) (lf 4765294659) (lf 4765294659)) (node (lf 130857723052202) (lf 6051225692985136201750) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 647185) (lf 819749699509993516) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 15301640232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 6493929528659879837704) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153058410315186360) (lf 6125057707475405668378) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 109960223178824) (lf 1237015) (lf 1237015)) (node (lf 4362477613) (lf 1035927976698888244) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248956297288) (lf 855758701897170952) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3522845) (lf 127554086961184) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638221) (lf 774704901304713244) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104749883086422042) (lf 981886979388571706) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007331) (lf 6272640659568023879692) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 936857585284857894) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 900805696709787676) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 125905692565667) (lf 864791188308672552) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953832472922519257092) (lf 855760903269236748) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1648378493358686254) (lf 7305649325995941199894) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433735) (lf 102263909990452) (lf 1433735) (lf 1433735)) (node (lf 11068532857727317475340) (lf 6863008545114027376684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 1044919785072312328) (lf 6375989319) (lf 6375989319)) (node (lf 141303889002688) (lf 7305703371390492999706) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10805747849) (lf 136348770959436) (lf 10805747849) (lf 10805747849)) (node (lf 3959873587) (lf 119852807847988) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 5534689831825006821388) (lf 6510321755) (lf 6510321755)) (node (lf 3522857) (lf 7231916400593078714404) (lf 3522857) (lf 3522857))) (node (node (lf 6375596055) (lf 1116978477548339228) (lf 6375596055) (lf 6375596055)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 1062977070778040516) (lf 101164465717260) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440987) (lf 999900283755282474) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205152083120300038) (lf 3489988615) (lf 999906875724726340) (lf 9740205152083120300038)) (node (lf 88859811120685952352403462) (lf 105558217064488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 114361021407280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 111830139851395718072385586) (lf 7305703369191469744150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 1105972) (lf 14026940557) (lf 14026940557)) (node (lf 6936768500368374268044) (lf 8486367059599694495788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 738665111585325064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3293449) (lf 127553684307994) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 1035947770123173978) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578646) (lf 15301640244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926708908190) (lf 8781316788803793485836) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 936857585150640164) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 105563585773596) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309471) (lf 1008916274136924232) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288199) (lf 6125012668180596998164) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391845) (lf 8191210149419573297200) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p35164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c8c281428f63032c385870f1062208437b87b100f2001c23b520b80de0c8c074520583b2022c902520981aa039c1a7520789d2161a3aac3790ea9481608a920386f24692900c0d506a547fe37d8764a3fb032c38786fb00f51c5638a80caa3f70b041a751f981a2038c1a751f786ee0a1a373c0630dcd47d638580ca84db09b413c51f380c60a4c01e8076a3e303cc14a830f0ea945a60e680d101c60fbc20683528eab018c8c787ed0eaa09dc007800522d1463e03186ff0e4e463a8c1d18304f91e4e4088792a2e3005406591710dc51da63f68768a3df08d418247b78f2e1eda376c6ed019547b602b82ed23d708d4131470d8e1a032a8f4d1c5082d479e8d48202a2fb08cc8be51e580b646b28f1c6fb0e0d478608a8140854b0ee415251df8abe142c2b68548a3bb15b4620515780de455a8edc325080d476607191cca3af023415251d5820e10a48e451d386020c1c07e91c88f0f20e43c3471f8e3e20c438b8132a3a3461c3a251cf90221d9a8e6c0d106a5472e0838352890f01c42738445090d1c263b487ed0e1147261918352a38f08942d551c5904e1e728e1c05f0a3d47061918286a37f1abc8dec6cf104a20e441b51bb8efa1d7640d875ca2af0c8c8ab47dd90721f728dcc61b0bc146de1a08410904f20a441347138e26032a3c2c69306b60dc237ac4110dea1e128dac21f086d46ce1ad836ea36307b420551af89d603a2370c0f90dc146b611982628ec70a9c06591710ec51d864188760a35720843a851a98e8a1bee41086faa2c3019c14a9160a34f08642c151a580ca032c8c28148a347210c3c251a18d260dbc8a186aea2c300ec03b470590661c12868c67f0d9e434440f47fd8b9219fc8b087fca32b0234033822f232a0a9c3a7919f90661d8a8c1d1830ea11d3603391948ddb1c2c41887028dc3024402680ae84ab1d343aa86e10dda1bdc3da8254a33b1c3c06546e781961c2c38786e10dce1bdc3d8825584aa01ea8cdc0cb08f21c3c8ccc8210f61465e3aa87ed0f6946561178278a327110c294847ea3230454375518f80ee000c0a0518d80a243da8c5c09709ca03a28c4d18501951bae37580caa30f208439151858e46460e410870e8dd71bac38847758dda1dd212ac00708f10946418871e849b093412a825115ad4606032803d01e645fe03b915b8196456c37b517d865e01bc1c382868e4b204439846eb8dd61c940a05165a2ca1d328bdc1d7028145e630e8268a2ef20c43a6472d90661cb28bac4ef0b0d1eb641887aca2e7032c396917190661c328b7c741040945b607b82030196456c3a041938126064a8b5c72510221d4a8b4c14100ee459e38f916590621bda8b1c8330e314586421881ea2bf1bb43aa426d8eaa032c376871284cb099400e826c832f024c0cb515d845e09da0cbc11f032d1dce1a280cb0ee6456e418870aa2b30344069840aa2af08cc14348198cd21bc63788818a2ab1a6458d515380e211142455151803e00cc13150e180a6438241ac8350d9d453e2348518a29b024c0cb440589e6161a201c40501c6100a3c1c5330fe91bce3798782a25f44bc3c2514b847a08fc346514984e639ba8a3c61f0d790db6123836ca28b04ac0b45127a24e1e128a1c8250ef320e43bc46ef904e1bbc3ce8410a2830cd4208513f8212089a295c69d08ea14aa89bc50d0a3516563678595226e20da89ec6a50db60ebc3604799a20200d237ac6f50f3144ee3cc878190861e0289cc0e70b0944de41c87f2a26b07fc2095133842a44c609c81c4a25f210c3bb510386e21dee36791030ef51f6e1ac827306f91cd63ed88430e6944b602d8266a257210c3ed51298fb6449e4218822a24b087c2d547cf90861f3a891c8290ef5448619582bea23f1b6435e47f58d5a141e2c8882710521fd227ec4fd01aa141a88ec237046a0f5288dc23505d60afa871c44d21c5446636c86c4a22f0f6c1ea478f90621e3a88ac3df0dad444e0388486a2231ecc887c8110e49443624485f58bea17fc346510b81b6038401a51098c8e441e34885cf220b1b3c4009103905220ea880c23704721a3287fc07109da121a71dc0710d7a1a8c2474e2d89ee03a26fece3b1bfa149c71650fd83d215fa87dc6a30d851f9e41887e6a1f3033c06e8226a1ef01ac2588084a1eb1674879c4e90a0943c61a990ef81c6089a876c6290c4a1a8c34650eb80d6040c04250e980d612bc04250e7820e10a41a950e5864e1992871c09709da13322d0c5a10dad436e04b844721b516062738071093e1114244457d8b0203942be50e180d604142568084a1bf07a42ce84e90b05437603584e7094e122286dc4e50999436627384a7090d435e3678411106e20e43cd50d587c61b5a869c3e10dad151e2a386cf0fb643464218834a19f08ec15f50cd8d1e1abc2e490cb904a1ffe41c87fea1930b64863c6cf0ede206c41e50c58d161a0c0f581ed0749430e08e81270389430627c84fb01d142fe36c90bd87621b0285dc127032142e634386830c2a183c1988286a16f1a3c29986b28d631a3c34d86b0a16b143c2888034a167192c858c33f0cd942be364835f07d20eea856c23b06520a3a855c55f0d8e15b42858546893714b424d50a98c9215942684b9b97362e642998ba4973714bc2988b9aa14f0cfc32582d8a14b09cc14c46ad8d1e1ab224dc4750935) (ReplayFast.packedGroup 6 0x13a42c246058c0a182434652c78a82161a962c50d0ab51146228844f0d194b0e192841d25694b062f4848aa57f4afc213c42f084e1b5a95fc1bf0b420d4c95ec0e70a05108627384888837106c21086d685f30be405952bb8ada081295cc22b23e6459413b52b7849604c295ac10b06a54ace2508488a56301b40f880e8a55f108c36b51e380f2478c05152ada2761042955c5b50bbd4a7e203840907ba4a7a954c55f0dd14a9e193834ea46301b491852a582161402951c59d044d4a861dc83170e561d84950800f05594a861dc81d902f54a7e1b083d4a53b0c941a9529b87ee03a294cc32503ea489294bc1f51c594a5633292938b761902948c43f08ed4a3e32a8306a51b045c0a8524d83e201b4926528b807206748f3528989ee497a943c4f3091d38b61998e2ca50b13cc24652838b6a1902940c5bb0c2949fe222927d89e6444a1ddc35b077543de08290f6a4f700e403b527988de00cc134527789ce444a93ac36f24e71de4938c79b082149be8808268a4db050c8b5827ea4d7139c27f526981f61402933c55b0b0d0bf606980d1080d0bee17e82fb0dad49962229112a4c700cc23752618a5205228b7c7f922dd447688e8262a4bf0ccc332525d888a123a92dc02504c5496611791770ec209dc156837724af0edc2005255a3fe0a9a91ec4f5245311142445227833204ca909c65506010c0e3d186ce85ff0c0c36a82fea40b098c11c8640a3eb191c40645cda20a173238cc71900f147c62ed8264a32f03fc05951958caa0c12384c0a10e120a9a383c7070e3604ca8c9c6cf0f46104a224c44b08921a328c1c07722ce45ea8c0c3330811443641d90f18fee16421d4c7cb10750e861d086850751210e8cb84788e1f01bc38746ed81121bb2136c06704d921060339182907f01c4886425580d2095241ec1d123010a9604682a49073023c909457789c615da41bc31b240920ce26d91929063041c878482983a248f2410c0712451206e0389226902707448f84811862a4652407c05b04c501ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e8b971a442e545cd8d2217320bdc08b02f509de0338276814b022405242ab811a0aaa153c08d054d05f6045817c82ff022c0bf447b80d211ea23cc06908f1028604480a08987023c261447780d211da23fc06908fd11f6034847c84f7019c13d427f80ce09fa13cc06704f109f6033827c829301940a4414380ca050a0a2c0650289051e0328146828301940a040a38112028a053c089014d0dce349837286e31a4c1b843758d260dd21b7c69306dd0ab604682ac898b023c26246af8d1e1aba1ddc6c90775152e363854a8a931b1c2a443bf8d920efa1dec6c907791ace34786b28553023415445cf8d22173a2e3c6910b8d172634885c8901720a4405475b90521d6a400c8291001203641c88368f8f20e43e3476b90721daa39bc8390e6d1b9641086e48fa720843e9471b90421c6a3fcc83123e91ef6418880e8f4b20c43de47a38f4a1e8a3c6c7a50f191dfe3d2877e8ee31e943b8475f8f4a1d7a39fc7a50e7d1fde3fc87f68fc71fe43f147cb8ff21f2a3ddc7f90f751cf63fc873c9007206c40647c990361f223dcc81b0f711fbe40d88028cff210c33f47978f2e1fba3ecc7970fb11eae3cb87aa8fdb1fb440947eb90221faa3eac8110fa91d1e40887468dc720cc37147a990661ea23a5c8330e951b3e42086ce907720fc3674837906e1b3a40fc83d0d9d1ba641d86ce8cff207c33f40158dd20052372c6e500291b8e3718014a3cf03cc03191e6a4a70ee40ec831707d54576033915ca2f70454032917aa497073c925521789ce485a8e0c06f238146ce34991b2a3bf1b1c8ef52518d46451a890c0952241446e04a911aa1b301c486c524f821243d2266c097099902de04880b681670244059428780de0a1a147c06f051d0a2e037828a851301bc144428d80de0a3215fc095057d433e04a90ce891301c4244415180da0542058c091016102be04880ae816b024405a408580d6021285dc093217506460498190831f024c0c7419581260652245c07109151236038848ca1ff113487f50eb80a243aa8c6c105231942b603790aca49b0ccc8d747198df220cc38c8132a3cf479c03b524b8116044c0cd817aa493170401a52478efa1dbe40d876ea2c303d48b05245862203dc2078344a3a307648f091d10405490e06986648e471d94410872323c30764033837923c11cc60458730891f01c4247524183d2161a398c17f0e620ab28e7c1e90b091cc68e787308f2b042428047518fda1e5221cc75110421e42218c4390da610c23e1c7970f851cae418872aa47f022407882cf0086028291ec111028148ee183923981fa0d4a91bc10b075a0d4a91ac09303de4892919c119006948c60f280e8a45f034406a8586a45b01ac02880848e2313cc30c40cb8e22032a915c15d075548a62548084a44f042c27380e8a44b042c911c4e901d11bb637680a4a3ef0c9c1a9471d90221c72387c0630196018c38788210e4647dc0a05221811a469290fc7ad0ded487640e921b8f4a1e8c20b52198e5a1eba90bc06f094a180c2465215a3a2081a909c4430989460e8c180caa2bb0c548ae521182164832907c7af0f7f20cc3df520d812a0c84074470b80c6032c38588310dee01ec002826ca30b)) (q (ReplayFast.packedGroup 6 0x213c446932d1b1e4a0c133488d81b200ac1438095012639047668ed51db2333c1bc888c909f4f54112884e911b0a54446484f883e10a406c802b050e0b0404b809100320254131884f1b9222941dc928311ea36da6e4c6c90d1e223448b891d11ba159c125897d8ef646ca452c2c1003200ac1318091012a3d4c8df809f1b7e361c1bc8dc890cb0ecc4d393d50582006401588a504c63b0416080d9019a0d3c9e288650d3637e442c4865812e0254941897d10c94f7694a863e90cb21940ba895292fb19449f193e512f94f1606d80d7012e024c2c285589d830b0400c802b1d824f1499682631b1d3b0606c82c1019a024404a80931b264f4476082cf069e3b52996c09101260b241618d94909f0b0400c802b04c603641438091012a216442788550496363c7a983b91b6f36dc1628f5c914b0ecc4d393d5114a2164700c84f10aa1a6c12586f323652296160801900563804131842308323acc04b809527ce22946d38d9907724cb2452c2c1003200ac131842308320364143816327ae245445293dd11dd4f9e16080190056098c04b809502ea4cb66c7928311eb23d41258259115523d6442824f11e946fe44e824b11d1382e34791be8f134cb43c44e018dba0b0406c80d7019a0d3c20584369b4f02547008da7033a067c7054da79c02024404a8d690336369a9f2c09127c621a4452809f067a093c6d953e38d921a3c2b091bea78b0b049e253e1843e071a9efc2170272070a9eec0950496363c7a983b91e8e33dc14a8f5c9ea73d4c72d83791e814f6e0488093025607226fcc175122937de6fb8d5f033a37e29ecc98127af025c04992c49b1f024404a80931b1e3b041628ec2a7ab0f840488093042e071a9e9c3e10122025404982ff0852071a9e8c0190056098a71fcebf06f238fa6ffc379196e0a4c71f4d819bfe0de46fb8e3d03463602759c0d7005205422f9c5f30d1937fe04880931d6637fc0d18d90a79f207c9e6c6f10ccd3ad640f87ef0b8d380604880950126364c75a81a31c014f2e18293c181b203341a94e0d803200ac13448199032207a4adc097012a1924323928312b536a6364880c9b3302440498da91b310dfe34d837e9b534f04706819f1b5136666cc8eb89c07192441d46f38efe380a1bfc37f0d5a1bcc417491d812e0254327891c9e570d6c8814de59de63cac0ce8de4923b4a0c48e53c9842e10d29e3c091012608640e353c581b203341a753c38de2207a701c82f0d5d366670181a31b314f060cd819d1add36be0cf8daea77f0ca411d8288a77b459c0a053bb86464eca9dcc05901654ede3498779101a0b541ba42418482090c34653b5811a0c3438953b384660a229d8d19707c602c29d7c585275b0344281520f89b2110c23f920f09894eae0858502a5671114959434b820e10a41a553a989ba110c2f5847ea74f04548c253a5811e136c3fc53a381ea3d929d0c0fd05ce02ca9cfc1ed0796063a9cec10703ce03a29cdc42906994e6627a848ca72f0c841a7539589ce14029c9c235057d4e46323935aa197173c86586aea71f19a49c6c6f110554b869708476a717133432153898fb21c029c3c10901f635da0bdc1d7022a05ea9c2c32508014e0e2ce84fea7030124099537f812a0cac074537d865e0a1a38cc4990e314dee08881151ac14de6092914ca30b01948c25377858a08bc8eb537580be4dce2ed8268a6e3017c01a536f845a0b248eb536d8b7a1a9c346536b861a08b416182a6a6d3039c06a8289003a02129b3c1eb023e05429a5c4ed269546260e89189028d4d961e591208e7715a404f84d50e7606ba9b1c3e7053e0f3a1aac0fd01650d361aa80d306994d86891879ca6bf0fcc1b083cea6bb4d7421d5349844a4d229aed2990b554d6e2d785c88ffb16bc3fe53598db61b5a9abc119031d4d5639b87f2a6a71a1c2ef5351865610229a7c50d0a314d3607f8502a697113424453498b56169c21d929908694d1e32b86d6a68b194c36b534387c64d0632a86d6a67f207c378866ca67b0d643bf836ea677157c2c953398a1a147a99bc6490dd14cd62348520a6671b742d153318f12448c3c2532f856e445a996c8270d5d4cae2da863aa653087c21a53278fe61642992c1890aad4c8e33e83bea6431924269531f827a147a98ec5b90b6e00d297fc56725fd4c6e2868554a633062498bc50d0aad47168e28412841f087410780e8a62b04e428d5313867e0b72988c3db0dad4c3e15b863ca61b1b3c33886aca61716d42f0530987b21b5a983c2b7079d1f863e487e0a60b0d6c1df5303811e02242695301a37a1ab297fc08b011207fc0d647dfa3be1f7c41386aca3630cac1e591b08e771f2439d47b580ce1ed48cc915f233a002c13c52fd811e13743fc52fb8036098a97cc05901614bde02d8268a547042495152f588f2487c03d52f383d2042491152f180ca14a4419911102914bbe020806501de4bb441482510e054bb60d180a0a5d70c4420783eaa5d316ec31d52e781e2133c02280a4a5cb03c426780450dd94b8e01f849508f24b8690f8078a56f011c95b52df809a02c296ec1eb023e063a96dc54f21754b6606a85bb24bd4b5e08190e980a643a296ac1dd06f20502969c11903c606cc0c74709862a08bc38452838ca64a0a968c34f259f039c28052cd82160d3a924c5c324914b2e2a0857ea593) (ReplayFast.packedGroup 6 0x40dc0368e930a4e037c36086db126e4ad444f83411fe13d4e07080dd0b093d467e990930bd6428a78dc07100de1a8c9404f158522349a76cc0df019e0d4a76bc29505263d6a76ac07100de3b362d986149d8b0a547f44ec1802e00941344eb381c2033c2824e4183a64baa71fc30f04d9095612a82789c0344ec2094dff87b60f426fcc43f092611da6fbc22b1b930c7413c4d99803e009c01680331b2f42d428e4d83a216122263cc4f5091131be2dd864298db180c9d949999e360a5478a4993888e13324c0c31301e246724bec54f229925b68a5828692cb15140bf493183ae04540a4492f88aa1a32496c0cf019a111c02e8034925315448714927862a09fa48ec12302a1245e07c8084922b11b402d85e4922706ec9ab490f87c6071c0e581192299241e1ec935e91f701b4035822502d123d60378289005603a239ac8250ffe171a0d6c7350359233e32688ce91df1b7488a48d58a42143c23748d38cf60dca467c45d0b8d233646687ef0b9219cc33d86af22860dca466c77d10560dcc463c6750d5d230636a86d1236922fe40a866c91731b54446c1c7038a21f602a80b290db16cc43648798f962012439c5b5056218f242dc651013e212e40f87c909a90ea62b283a921511e3602c80b68f13025c04a92928e631a4c4be46bf9a0e3e9424a8fa6897f201c3af8298859b200440b417984e63ec20bbc6e922460dba04ec6db0d81026e04d809d12620d2c483869b1d6605e41f386af02ee1a6c34788c111ea0254049882510461e0440686c70cf231e46368c6f06fa0c5411781d7022a1cc20bcc09b0696241c4608eb301b203340158178854711a425b4179854622420bbc1791252249442d856302ed0a8e19e8287069e0a8673c8f9506f23f920bcc55f02ef4f5c493409d8136241c1a586db0f120a840bb86bf013a24bc04b8095250624b446080d9019a00640158891069e099c19e824f04e63d0a04ec8c101b6036406680190056187c30d8891069e14144968267067a093c7b2409b8696026c36e817901390a861a586dd02f31b040bbc0db01b2025c04a86810d46219204ec09b124a0b341a588d510e60244049895f013e4f5c43c898081370b343c6834b12be4f5c4c088d51096025c04880870032025401580932506266447d826b04b23b146da8f711ea205dc0bc809d01360a8415184be90f305d46cb486d8c3a177a434c24f0b9d1e363c6897690bf16bc34890d0909f025c04985588f1b213c3c64859a54e10ea42ac1cf2515213e1f0834b0db6036406b840b27911e361a580db01ae024c9eb857f0f1a3bb44c4817510f11e364c4856d13251e2606c802b050d13061b5868c859b0d2c3c493d5059a21649eb891502ea02440498d97013e243a166ceb306961e2426093d527ae380416689790c964f5c4778d990d1e1b24367877f0f0a04ac112816a859b1a3c06c8091012a00ac049856302ea0d7c3648ed71b2e390c16686cf0f1a0ef41bc82871da11306048809327be1e2442784c127ae1a3c36488690abe21f4367877f10be21b442a82592365217e9eb88690abe1a3c364887d101a2094367877f10aa1a6c3c286ad025614cc99a885e90fb025c04a864f250621b2260c58910b20f84260484f8f121a3c3648567109e247441a93d7225624540ba91df1225213e9eb87890d1e159c364884f0c9e2034412869b10fa05d4446487da7ae1e2434785670d92213c327880d104a1a6c43e888d92ca14bc356487d8f12159c34786c9109e193c41a912b23be25da432c6650c85213e34d85670d1e1b2404b80950c96203441286ad0a5e4a0c4b6478986960364048802b01264f5c4668287109e22fc1af869b1d66024c0ba8e431da20de43c44851904a1de43c2484fa7be21421a5ceb30766269c427888d122e22fc1af80d9003200ac049828710fa0d2c9ea8851118e1064212826311722194095816306e24f5c3bb88cd234605d41de8e3f1bfe3b3c14b8ccc918f1a6c36488c7119e1b746c193d7119a158c70548c78ace36dc46988c69b6f1a6c70548d3812e02544694da786e21dfc41786ac869710ac2118d830695234e326928311a5360e32286d68697245c06c834b084610740158287117e0d7c3648d8110a2219409593d7119a158c34786e922460dc445c4917922e19546c14d998ad2158c4a94d8387be024400c8095005609a41834917922e10ac1ef934690cb369c6cc83b910c9245e1ef8091012a0c1417f86571c19237e2e488dd8fde1df2446c84f1182223475983b3134e241c46e885b07be1a6c06c8091012a00ac049828711221abc415875d11be091c32a8305066a107421482991b3221941bc8df70336067c6c148df87be024404a928e911b0ecc4d38907109e230446e885b07be1a6c9eb89270d8e158c46f89290dba223436b48df8256245c412877911be363e1ac837091bb24949e98929048e237409588df06b20dcc3bf882f122d23761ef809101260722427c3b3134e213c46e89069b0302440498139039124961f0809101264f8248bc6b10a5e249247ac097012a193c941892c91bb224434d88df049622961ac91a0911b191470544c18d921a3c48e88dd122e4f6c3c2877f0d9e4f5c2af8914897f12fc260917090cb02440498d811b311e263c483bc909f3acc1d989a70582025c00c809500562194214841f02ca))) (q (q (ReplayFast.packedGroup 6 0x219c2ba8541032233740cf80b1194d424e036816ca10b077c29481429a9b141c0368d4d00d604ac0b64d4da85e50b424880e1019e01c40368027002e50dca1e9085201639fc804900f09fe11bc2ce85db201a3534a0c5085892250f4a178507285a00eca208111210a49a49fe91610df2458c0678017244e02c2842d44101ea04ac24880e1019e01c40378061282a422ca228fc5210a0c3c8b086f72706510c8495445a26e436aa0ac03b092201c49fa93fd052a458437c874b1d823dfc6f3822b004e005c1679414a887077c9d2544180e2124403693f51d4549a60709268a87f0b3c050543da872141aa1dc33f082d50e60958520a86f10a476c543583ba1d520dfc1bf0dad50ce0888132a5d70c4c97e4d4d9a9a01c4975943185263d82a17c507025601b40358168a4b7005c92d542d80e201ac24893f51a9150ae046822f0dc51c6e38d872ea85301b40b454278d06146a383c04101de1c1aa12c6870a3d508e1bc8812a83f0b3c052541d8b66177aa0dc7af282f1efc2614fd39fa64abe76c842b88564abaa07c77f06e9212634c86ac8a0f141c0358849281a503ca0b941d1aaa507c2b5806b0a46508c4b381612835507e038806b1a915076038806d283e4ff4a128ea320121494a0e542580e2421aa11c1610b49507e037806d092e3f24753941f2029450e357914306e1508607a8295061e1fe48c286f7000601daa0fc529283b0a5444f54198a4a227a424c849281a505e03894171c56125c719541780d632d2424c5071092505ca0c940ea8371634675541988463b62a0bc6d30daa15ac24880e101be033c28285a7084e4ad2424c49110924fd4a075413a81a503e038940f2066125c82053f980d63acc6ac48498a0e21242158ed8a0e741cc24c9090a103125424b9080909315ac36b81610b4e212476c4eb3892e426a424c4911d6601ac20e94131092505c1d98fd327f1505e0358d54a7cf14a44b3484989be01bc0368061092e3cdc7e48ea720ca03cc294884927cd504e2488eb300e2422c1d98fd2a7f3125c6ac50a3a1ce16aa2cdc22f04d9141e9fc85072826166c851541584ba1714237541191ba173a2cdc59b281a125ca089040a1474fe428394130b3601c4a06941120651d3618a874c9f870a4c95c4d4d866a0a54975459b81be01c436e8fc3214650542cd8d4ca82b01c476c9008a1471b7406f84972146166c76c9014a147428c84c4fc389220384067806f1f86125ca0a94170a024262a0bc6dd01be0374036859f0b363cdc753881306ee0de42049064a82b3f3c2cd8fc89f8701c403794151f86166c9fe5415852a22c2a09c50727f201c4035940d1a9201ac6aa940f00d601bc01284931a1a35646a293f319fa504436e8ed91a460a44458541182c216aaa07c06b1a5d503624893f49a8f353c2498d469c7f0a4471f540b87be0c22a04c1d1040d501e67d8cbb0a4e33faa02c6f31b1d500e16282cf19e150061648d12926f0a4c7b945078922038406e85070b0a24da283c0e101ba01ac28385851ab54a2e9458518a7ff19d41b845078a0e24444c6853112cd4ff6038806f1f7d4fee2488eb2a7f312449fc80e101ba44dc2c353f99c6a4fd607080cf0a014fc60fb8168a7cb1ecc8cc910f233a00240a145078b1224449f2850700d6038406784910a0a355278ac5b30bc1344678a8d10a7df18a431385b30bc93f4e06f80cf0c52195c1a74507a7de141c248802527e2125c9fa86b3104a20b43bc87f70b2e16442af85671fa6091c9f98375269e23b29fbc5af0b8d1d5618d87549fa703cc07080df019e01bc03685051d4e3f247c181d1007a0a4c115807723ce1bdc20691771fa601bc7e4806d1d4e0c3c409911584f20ddc88a53f5a7e2125c24a93ef0a0e124448880e1019e01bc01285051f9241dc9f98f83052622ba9f9c5db25ed4fc648893e509220384067807127e54fbe9f793f0a7e7141484353f192224f940389090a7df125c24880e1019e141484d45078922038406785070a0a38da30bc77906e9184e30b86810c25141e24880e1019e01c428385051c55141e2488495092e3acc7148507122218a2283c06f1c3a24442ed8e17052622bc44c86b30aca141a9f6c49720714fae24a902ca7d3003423f4ec18bb63b02383c1a30e0d4f9e1bc831b23114f96299852d12e14f8e1ee8406a74f075c9d353e1904a4f7e3bc836ea7b7094c8d953d584b2193c2e753d38bae11ba383c70701454f26009800525e9118623087a90df121a63278868a4eb0d6493a535f8682105a996c5271cb14b8e21f92e2a5d701c4037806b1a164a4e7a482971f314a2e286857ea37f24641398994a36b0a441498d24a2e34e4489dc8dd06dd445606e807100da3a9c84383790bd641948c0909c9fa70d4c80a4cc787ce0eaa488cf5312220ecc7e9806f1f9e01b4756909912e6331c48880df01ba0ec488a888906f210248345115852a428e95a901c9fa701b47e98ea901c2033c2814fd392220ecc037807112e6149c7e19089198e244406f80dd07623f4c44483790812417a7e9c06f00e23f0c06f82951a9b4ad48064cc780e201b40358d5b198e149c6a64f718c4209a2488cf53122124de036807101c2033c28290991d52422424b8527127d2446036807100de412482190371d263ebc29389370d461a944b7891104e6227a49bd04900e2) (ReplayFast.packedGroup 6 0x544635392d4942b28546108569144128562b285671429543e62085651849276ea878b610ad2276aa87c5650ace2752a86c50d2a17017c02d851ea67b1a4c99e550986c21a9434646ef8dde1abaa83c36107ad5416327880caa07094c93a4a3184b2094c5185501842e072aa7fc2870c3153ee3bf94faa9fb20043ce54fb8cea0dbaa7ccd730a5235eaa7bc69302ed53d61298a42a9e700748e054f18b5e1a5c866467f86b21a7c33f54ef8d2e2cfa8a0c3e7228153b646e8374a9d7154c34653e1a7c21ac2a74c6970d5d539e02b80b6a9cb08942d354e384b253861ac836e925f114c497540fa81e1b3a99ed33d0d9d537e1ec836107e60f42a6ec6830aad536e02b80b0a9b307fc8c954d791ba0dcaa6ac3350601534e27285a2a9a303fc05854cf8a2a06342ab54cd8c9a3b62a65c693260153261b083ff079d531e88b83cf03da0642a62d1050b914f861ac93e0a9871a8c30c54c18f0a0dc41ac8b88a97f03942045233812e146428d8447246552f61ef9358a9771a3c3488b7ca9070fa4a4154b98a0e252a4a3c507128d179e9f785e6a8eb1a64a3a54b7865652d60f68406a64f1f7499354b3820a0212a58c02f229952be0958370a95b0d641b954ab8db21b5aa54c335082d47a68f486aca94f19f41b754a5841603a2795c6c90d263caa121c243046a1782a51c3a5294307ac08f8190a93f0424282549da7c21aca9b0c34126c144d61f39134a937209435953ff901a1ba4412912327fe1abaa4cc61b0b66524aa4bc1ff036152562d786471d69507630d941ca9271a8c30754918c2e20929b0cd8f26c2105aa47c01f04d152369e4816e882b0d24184430386061052897d305225e46caa45c4750bd9522634c8b6ea90f1864308861f2225521606f8034a9074714358548184c217928c4c065231151fe1d683a091c7141c471547d86824cfaa3dc32106a506ae0ff81aaa6ab07fc2cc9355035551e60f18226a37b46f435954778d362d02a3ac52f2601216e2b4885aa8e707cc0a84e3f81ee38fa4c0c0891301233632388cca8a303cc10253af89d24eba39dc6510e754bc60ef92f0a857191ca284e2d812238b2913c655244d507e021941ea103019ca155073a10241ca4b2c1db12c951c610c85a6a8df042c9ca539d864a4e72976c04125d94c0e3249302854b0c5c152546d89b220e22bbc1e10aed20ce0348832a88308f4a2053f980be4fe24eec1ef13b9259e0f78966a8d70c9c87348738caa21ca04ec3b3013951a60fa9180a76303fc9d852a383d24a8a17cc0ff05f120a603288289043040c410532b8ca64caa4bec1ef12f945862fb9160922f013448b52db83de4b6a867c329219d519e2af856512a151962f58254a8c7155c34583d4a8c3022c0469304a8bf13dca2dc32d01d15126095851e8f9b1f34a2454538d8e261a3e6c64528a64c0c3e6877128b5517634986c9103d516e32286550ca6022404688d9133a516612c82dea8af08cc14354538ca6514aa2ad0c705b9514e4ac94530caa2312a29c645011a022412c82df0eda448c3b8869306de19e4367545184a61722a27c5190d061b02a24d4490caa22dc19e8882a89b1464a25c6830d79512644186450112023432a8653116e23cc12782db0ee220743365447849e193c9ad544386460a32970c02f003609a23d8c7b100020034970544187060a2aa1fc233051550f632385c6a86f16d432985e0a863032423e542f8cda4e34359542d81ea0952a0cc68b074d459e8b38078a35b01448d6447b887e11ea9e4d28d02e13af607f80b49b5f0b0c9224255a7920952493c22f124d165e2cb8daf1d79505608581070b49504e35385b30c1d503608183529d673564759908a92fb049c4be4e2d80d603e471653fd809a12c448b53fb84560c6c13b52df81f24b7a9fcc2e30bb64f9e11a8266a70707bc9ab52d58d1a112495cc5bf00694a4e205840907b20f5263cc5fb18f149a694982952861277627785510b05271e93489dd137e094c4e349dd8496093c4ee5269935226ec12c89aaa44f0adc18051618d021a1c8a5911586460a22868c74b0e9d3f4e32685c69db31a5c2d787350d5d3b061ac90d09b9319348664d4d8bd63722283c5071a9a01b4760849709224fd47534ec180da01ac24893f5198538fe0d1943e9b3f1bdc03b498d836a02c24b8c22b1c7d259e2a881909273074407b91848f2f475c3b493b48aff444423f45078a0e3534095806f0f2e125c24a857f281a4fe47e4907711f63b6480a80f522c20a5418786f722ee3b047c192b9045644522cbc1a30336367a2bfc5070f2e353401d8111282604ac06e80cf00da01ac2bf85970a524214390897102d2458c1d99227044d165e6a6857f12ce12443cb84970a0e0444a09812b00de01b4035891102d207dc2cb87fb0f464fec9fc8fc9131a24e47e9901522c21bdc12892d5082526360378fc90852405414a88ae92cf26349f389108aff124407080cf0a0a35343cb84970a0e04ac07080dd12ce14a484c91370afd259e28387971a9a00ec24b8111025601b403589670d6605a441681f70fee165c2cc90850ace1c7a3cbc7971a9a329e29389728f2f141c095806d00d605a40358d551a9a141c24880e1019e1e5c2824867882e16643fb87a08f2f044406e80cf00d6008c00b85890b3a356c0ef84df0a52421439482190f2e)) (q (ReplayFast.packedGroup 6 0x598e0fa8406acc31a9c30a565f8aca51d2b2ec50d0a224532b2dc5b904be1782b2cc1e32299595e1b2914cacab3e8c1498d2aaca700d40c29574998f331c3774fd19f1a35741498fd0aca304e410c85a7038625f428d564f949614cc529564d810a05a2b25c139226d592623a8c34ac8f1b245a4563b8d8e1b245e64bc188ce36625dfcbbf179615845e04bbf8abe15945df54b1812602541ea4fd78da6072a7acd4b1057d375604b963a9b9f07d41e84dbd9b7a3f5c6ea82c91ecd36f66de82c3059e373a6decdbd058a3d62b22d2c90ab1590e1f48b40abd7061caf5564186420c9c31e55a181a256826eccfe51bb20b3c7b6563f80be177ab1ec1ed22994bee01792faac77111c01a56398222050ab1bc453099958d66988fef052a3eb2b19c32f051158c60da81b902e158be29493a6ac5b060c2ab4ac18bd62b02b15c6a72c3a1a32afed5fd1491580601d80789daf29b453d83e9151933d6b008cf51dae3d12b14c24b0531589e12591b2ac4b0e9cb11c1230d1958761b1961cabe301bc06f95f0ac4301648cb561f83e605bab08cb27163e15b458d5601ac225802b0ec3650069586e8008d43052a3eea44ac507112958661988288a843019ca1056178aca1662b0acfaf1a663fc474988131e4d584e7d68f75052634c2b08c2970522341ab07c18304160712b06c98f130a15b44b9560b9a6a3fccb04c2951f61581e85a8035026e146ab02c1cb0392082c8a656038d160e8ab00cf951dae3462affc36b08911ec603487b0abfb46cc537411b8236047434654a5842a5292afdc1e7080d57e61a08b52abef0ec41d14b8786b60d645c355f5888e57ce27884cc98ff31fc99f55f180da037420383a0abdf02ac0e3490f841e03a4055890eabdb1a6455555eb8a2a155aaf4d4890d5d185e30b8814abcf192499f55e18c92549aa95d52b0d5d49d61f49274aa6704dc0e24b3384e62ccaa31c6491c153d4e1f185b50caa0adc31e8f532a660624a3183d3066607d494f55338caa16d415b86410c7a13c4266844708a614627a9c5b50caa0adc31e8641012e578c7a982b70b6a1954320863d09e2577caf0868b07c6025c2668027088e4a6c1e9818101d20d1ca998304a5370fd494d4f53abbe0f8c0c4946307a63d4c94b55e583020f4aaf1c65511dd578604b83e3222e0f3c0c0818907ea03a401384ccabbf0f8c055834906095046a08836eabbb1164aa055db8312156aaecc6830a3144c61ee9130abaf034c0688408abab08642d555d3864a1022ae8c6990ddd529e3bf94a68a93152441a51478d461b648a355cf88ba21a2ae6c459096d51d63479474a6c74d8c20841778d2205da89dd13b0b91572e343850f2ab54ae62de92b8ab9304ac22c85208fbf14bc3ef55c78ed61e6a3cbc30d0f2d57163508c2eab872a742b08aacab8320049c854f584b253d2adfc17303891eee3dd8804a9eb53d456e55bd868219a2addc80d2b731e6ca1d55b78d164c52adac24b1575515619f9454ab47568c336521da43a19b2ad9c33f216656c6ad18410ab5f0b3433655ad84e617ba0bbc25902ed4b160c492c4ab57094cad4c35922e1569e228848e8cd70cf433555a5866225b2ad1c6f10f3d1f7e34c87deab43039427f559f868250ba57ac34115e92a0e19f833d1505567619e8668a7df11649f7559b867a50baaccd1630f5d15268958548ab2f01640e4559584962ac2ac9d57b0ab54d461ea935107a1564619f8668ab1f562c57d83411475562e19f958aab1b08cc30a558b867a2a12ac4c331050d561e1ac91028bc716cc2f1549b838a072407d80b2a61b14cca4d5301a61a1dfc1b786790cea4c02ac2c67906dd560e19e82d8ab030cec208402181260084aba557faade0f3a993c55f264d55f634d8697176d44ce89993b903912d5e2978b56a64f477c2b69326aaf713bc2c253538a321b449a9557996ea15b45b751bd8d1e46f2abbc5650abe2d7aabac3d107a60254ab75573812602541e95571a0ce1634794556f86ce0da401a556d842a072c07c8168aad70c6c7e155698aca1642881c69322054c36417930caacf1a6434d8ba4aacb0f3c31a868caac714bc2998c00a32301948c855618c361b0a817d03f205e133c6f0550182725402a57c5090cfa52baaafc35706dd5576125836eaab71854308955989ea444aaabc12b1b4d52bea57851eaaab4404131555384965382a65c69b29955546406954f8f36105aaa6c1ff2a7e06c2269c09f09a5441e12c9106aa971b6c984554986261dcaaa3c33f04b249d2aa2c12b1199550e86688250cf64f7a89dc67522755246a4886b2aa8304e4290553f8d261ce439f91230d9e19e41b8553d91ba4d6a0d5c56703554d562b39354aa7715942af8c16986f09641298a3a983330642b0855f183d306661b85651831234e89188d2aa7304e428f55378d4e16fc346553584b2094c5204b7196c215845b855298d0e1a0ca9455338372147aa98d5310abe159460d55319842158461c552f9f560a546974be9aa5e2f8c2b08be8aa5f157c2b28be0aa5b1a64616552b8d2e1a646195529850a1862a93c68f260154960728190aa471a241e755218a1a146489b951f888e547602e846eaa37092c559551986c20ff41e75517aa2a363a50fca1f0aca159c5075515825644daa89c5650ace27ea4dcc5691371287e60e8569143d) (q (ReplayFast.packedGroup 6 0x550e01980312bfd48560e89215028153760fb86dd21c216aa9ead4d727a9534e1158278a867014413482630cae177aa16c3e30caa52aa9b0c6d90b554ceeab89064a37316cc8dc52af84760ca4143526182064722911c4ed089a123a8fec4a70109478e3da847904db0034009826ca2770c9c90090e4a26b138c2c8471d8ca61c7287cc4e30cbd43c6198828c9e4b15e4a6985549dd7377c7928e258346067471293831dd5425e84b86732275425eaa186ae9f7315b499d426b80be09aa3f4c57502fa1cb43f44eada16a14621fdc21107f610c2737c4cb0aa939ae1d68217086139562b1880c99d3017c6ea4cb98bd640e264ec30f28590056220804b0029267e03191fc931f452c14549858c064aca4b0d441091e569c019838f0515252e0ef85252c71250626f8df89223041403581f52445242604a832901d1238626c844308ed227e24f927e90eb044c0e7817c90db126426791e2908f047c4b3471980761c62422c1df24c11cde21f849308bd1c762da863c8b273eb41bc90248adf094c2e743a984a645c2053c4690cae21b2030c5bb261d009e013806d00d605a40fb80611346029c488406192e6263c2978060814f44dcb064061909220b43fb91372c1a4cec4c24027804e23fc0538060868719241d440a792e6029c095898f00de01b409c88750686268c34c8da710920d5c1ac882f12421e8c1d683ab226a24ea1a1c98f013a0ec449d8921116207fc9b040a7931e01c4036852f134624440b085250a46163472a406192e6009c4c7806d00d6018429789a3013a04e487c816e80c325cc07080dd0b0a0d0c038806d1d2641242939036804f1a0c98a802721f20184036806b02de1ae4283969d129501864c7806129ba268a030c061014e24444d140a792e6029c03089a2868701c403690350a523a42053c6a50d4624844cf806f00da5a7c7374061804e24ec2c9960d131e164c47f802700c207fc341856b0d2a1ab441287870ef223843418875264a029caf840618d06164c2b58557131e23fc34a86ad104a1cdc3c38845004e018442340a7928222c2030c98f0d2a1ab441787a3082e0d04030856f113d01864c786ad105e1e8c20b8343068250ec2b2856708260c440f088250ef2141c03080cb0e1a1e4c38280a70e3a1e146d3835907e11c7603081e10ff21bdc389915f0196443c38e806f00da01ac4848003000a011c01d94e10dd609dc65e490983c201c4037806d00d601ec4848cb919d233941bc811124c124264c7856701ba033c036806b044e06d4a198c9c908f1a544c786ad105a1fdc2cc4845a5fe21122c9c98f004e038406e88470b0a24ec1bb86950d5a20bc3d1806f00da01ac47f8593082610440fb83352c2a0e2c7dc8d4110263a6a2c9c6950d5a20b43fb859310ea20943c3877900de01b41f383a111622504484898492831a0c99289330aae46ccb138173048e094c46b930513360f8c32b829f255e0c02484d0f10d59211e47f8847131e1a54356882d0fee164c013868311c301b4035931521f2215c0b483592aad211e01386950d0601b403588e112120d6498a90f9228a369a13ac4e10456210a013d6a1108e258473580e101ba161434180cf00e201bc036806b00c2009c0118017128212447e78ead1ab6423c98a84cd0162064484b8df31dfa023c22184d9007203b40eb80790dee1eb412887f908f209d48bd4941931e1a5428386ad128243c6416855f21e124fe283893ead4339aca6e898e908f263c735884729bb14bc4b94847a9ba23fc7358695108e24841ac9557226d211e06e806d00d6008c1d6884707e6063c10b813902cd537607080dd0b0a5372a3fc86b04a62132423c06f00da51fa422c84528c24c9442355e186b60ef24b0c973131e39ac29788ff0d06141c424894b104a1de4af089330d921e14095851f08d225844cd85650c9a51d2af0ce6b131e14bcb06856b11fe1a54341932510ea159ca8a8da70cf257844b05149a35201e2737d149116139ae038806f00da268c48886a50d4624844b9969f133e22c41398e6b1cdd5a7e038806f0a5214944cf88b104e63f02b4ec0e1019e01c4035850309715a6e06e802326121b5c1f0818ead33000c0a15697a71a1abab4ac06f00da1a2434083a6ad27341c2f58d2c9cd7148c735437d86be0fa41be569180e201bc03686a72cc21a241d5530787b64c1ab47c657284a1792b46d30f056e548a987c655261d5a2e234934ead1311a443656878c1a586271fc0411c7d008600c80209c5b07d4716522787b6489aa0fc0f1283d51c636c9470a8df1294a3752ed81de4bb2981c5652605596e32b965aa9771a4ca5d50bf8d4a42fa760c6931d8145a618f91688dd7019437553498dba4d2295fc0ff257d496618a9258a7cb01949f248438bd6210c6a6554f83a258e23a9c7530dfa01dc0028278a74f022c9d353b780a21e62169c6cb05a64edcaa755058d225412b42c349068e03a2b41c5610dd15a0648b82feacff04248d751c5a38a1aba2c9c1ff0ace164a20ac0ab082959f631e90cf0c3159eeb20834eacf3024c04b855aacef41cc6ae5675a09214a481a567382960e9ab38c6830d0a04a2b37c3dd0126025406b80d9253e0082abbc0f901652dc6abb8b70acdb16dc23385deacd705340b7548581b25212b34c6890d020e92b33c72d0df159961f0821f0395) (ReplayFast.packedGroup 6 0x34523cbcd2128da347a19cc6450672149c68a82c5061a4dbc8eb8cfb0452177497b43398286051c29c800f0d36305404f83391c16475c627458181de33146a58d531a4a345c03281d109b20b143cb8229045e0a1c687426782ae0174248858104ce00e4077889f092e502403b82071cfe39cc37f80c5058a1dd41a2489f807203bc03b82070dfe03140e887751d0a39d416283448b0300e407787450df6160403b462f858a0c341a2458180ba1244133c26707f3194c321844b08dd099e248928925aa194c32a85f90c1611bc019826724d2125c7e843eb82ae1244274805d01de16241f5806503a2081c3a287430e821bec8cf858124ca0fe22c0ccd10b02333c318862f19b24bac6704581858a0c3415444738dba5a7401094dd0332067413581f70b4e4e0c2398419113e334c0ce8e25092e3b9a239c6dd03ee169c0cc93832d3a008424880ef29ba067413584e9254a017420685890dae10ec0ab83eb03a2081c3a286fb0fa6121c1fc8cd719ba2bb429385d70a721aac31443f980ba124401c83f915da125c2eb8cb708de00cc9f943f9807201dc76f83f9052a45f476943eb89220fac22293d31c9909ae010969d03ee1b7413584310b4e13a408584910a0109ae36e81f704d6169a1bdc5f70d1909ae01084912d3a068c0ce819929ba09ac28d848725b6381465584971c1109ae36e81f72d3a0084248819909d24a9421b83d927061b740fb969d00421244a6e819d09d24a9421b805d07be1b5428381a7081a1624135846706f611cc72192fb0bc22e642d985809c87055c1ef86d5069616e42f091e52226335c7238edf1de2508c76944738b121034a6e819d034e0084b4e86dd092213a495281f7086e0f7c135837b02ae5a740108491033a03bca6e840d0b1211cc3a28207281231360e98e4488e7176c23386fb24ee0fe2238c379028d0dee077847115da176c0ab83eb08e6074400182070e8a1d0c37d91870fa61c1465b84970a4e31346688ccb19aa051c29c941f06f6518a65bccdd1dc20fb47654b99821e045c239434b87b200d41d6834a84d70174283849101de10342378033005a00c4222826b0766055c1f581d1040e1d1437d83f90c522bb677f849719bd11ce077808907d601940e882070e8a1d1c37d918702860fe429384731de63b8418880ca87f3335c7638edf00720fb614b807687d732dc72584971c8d008657686d52d3a1b740fb96a50b4e145c0ce83eb004210dc21d815707da0fe42558e4c87f307d427485872d4e54842ad43ed83ee1b7457686d5004210ecb52843702ae169c0fa94dd00ba0facb4e81990132024c08c9357273e0fd41f690c12c2a195c93c82fe87db03bc01293f508d212ac97b8cc92d561bdc3b08e891cee4dac73240218b12103407794dd2d4a01741f5969d15da1b5436e81f70b4e13a40ce81990216140423284ab00425aac37e8747040e074c1fc809307da055c20e8e9c87f310343a3820703a60fe420e8eea87f30fe472143ed886a05bc19292b080431b740fb85a709d2042c2c48021064a10746698093256205ba010c1f7081a10d45cc80212706055c65b4021876e00841f680dd03de55d25ccc15719810fb608584e92416074c10387490ea20fb4185831b244a01b465e43ebad3a2bb436e81f72d4a169c27481a7033203bca6e8089081a1624032813f03a2583404981ef02324d5c4b383b702de0eb410387450e861d243a086fb0fa6467c3a896ab173211a427d849f2806107490583eb18a634fc6a98d0f09b20c6c3fc43eb9a1634ec18d837907d5500e08c80930daa026421b929b273e009497b82ff2d52314c68f940311ad5aa66928d1726d633fa5ccc6dd0b4e259c03286d50c8a13a40448589090e14040858437273e2e646298d251aa6345c26c830d0ff1314e29385369733352c629853f1732382ab53c6572c2958360e8813f033a03bcb5382070e8a1bec3e996ab0a6e149c66b8ee5893e121a576d69d0dba07dcb5285a709d206740cc80ef29ba10342c4930927061b5c57684fb093e3b94b5396a928121d1437d87d32d5614dc2938cd69dcb06649c1819d01de055c1fc86fd2d590fe60f9840d0e8e081c0e9928d1dca07cc1fc960d25615aa6206819d01de32dcb5586fd0e8e081c0e996a91c852bb636e80ef29ba06740fb96a50b4e066498493830dae10342c48aed2d561bf43a38207039a074c0e896a91dca1b742d3851700ba04d40b7806d251a0e541ce960d08921a342e180349c4b066471256a988323bae0ab8e4495db3bac36e80ef29ba06740fb96a50b4e0664984938311de1b5c02e81a3081a162466e96a903a6081c3a287d30a6e1a6457696b119a20b141678ccf23d6332ab57c44309b211e2576caed2d5e2b32b58c42b19a55abe3798784ad53335420c8cd29dd71b74a6e81f72d4a169c98486d70b1206649c1819d013207dc20696a91dd6055cb5356a981de07dc206853f0fa61f543a286fd2812081c0e996a902ae5ab666996ab807201e2b54c16f08323912b53c0ef19ba392c01c81d12292081ab52d4dd03ee5a825ccc69b0d322e62b51c0d101ca1402b50c6dd02e2169c0b4851b075a5a7e0f9891cad3b07dc36e85aaac2b2c2404f8bfcaaaf006caab43bd86be0ef2b06c0db27ae161a135c05f006a119c13555ff811a022c6c955718baa09aaaabc03108dd))))) (q (q (q (ReplayFast.packedGroup 6 0x3382704c21f0b4d381615b89069b9f0c3c13c4dc5896e348497c4d5383ba58e2609c6470c92304a6a5c69b2389348607f80f909711cde02487369a2f1a9c1d54d158caa34462dd863c9a131a7cad64d03a37658a21e6c3cd25b6559267bc32f12d933be08d803499c3096484b4cd78d1a18648a58cd699bf0acc88b4cdd99fa125c7bf4cd9803a498a66bc32f07260a1a669c055016d33461299096999f195ca054ccdab5e173a665c4f709de4ba2664c1ef1b9d3316b0e9510996f32dc6888d00996f32dc14a82931ed532de7a782971f3d32ae7bf84e11f11313e0798f18973300cc0158025003a0f74abf4b7d84664bda576c04d2aed2b9e174834c958f017428c4a09a9d60f52503c69b0d5d16c632a82b707a60f3c344812512ce190222dc2cf01e2004c003874f0e0a1d2c050941f04ba15a432385b108b63ad24f8c095065a59fa4f1c1a303363642489c6832c05227e119839926f921c6270946490c310a48fb4461807e1104267846101da01ea42ec69f04e60df237ad0af07d21bd23a1cf791fe60a447d8462f8b4604242d3460ba50219922c0d27708e7007c04244379af238240ce8e108847138421f849310850fe655e8a5904b229021f6c24b049e2df21f5d6970cd90d2e1a58b3d04962b9a1a5c253049e2b1a155c0512aa9099e14a8dc4841300f41f6417b807a01e2010c02102f61b7436b81f729ba5a9431784230b02099c10484310a0e0174320844b0b8604d41a54209883205ba010c17b11de1b7436b81f701de537401096a50c5e10342c482090e8a1d0c38284230b02217443085a70df64c249c182672356145c02e816f0832141c09a83ad07660aac1148241122617a435442ab812a00d415f844b065a18ea133c42b02dd05ee430885d0b02182c211840d0b12008407782090e861c14396862f03ee1b74b5285ab0b4e13a428b94dd0daa4fd4952843b086e227c1db83f30a0203341fc82ab247e21c40bd83eb02320f241e5826708e521c67428cbf092e39fa155c4e900ba0edc396851701de0aac8d883eb02f6398c65d84971cbd0fe602e85dd24f10aae155865308dd0aae1db81f507f2497c15588710bf211242c383c90ab50aae382919f0142001401c82ab19e1274e016846e913f1b742d385ab0a2e4e0c2ad889e918300e40504871813221c46de489f89d248bc28048719a02125c7c048618c16108c0fb86dd2d4a16ac2d384e90a2e017404c813707c224941fa81ef0dae4a949fa88c108761954329846f0a0200cc069936507f2497c430840b07025442430d5db245d217630581f70dba121c2d54749822a050a2c0c60b03ee1b742d5848701de10342c4802104121d1437d96ab0c161f4c31794dd0e92171442e86ab0c52160242ec0210c1618bc0fb96a529ba21723a4c0ef081a162401082090e8a1becb55860b0fa618bc0fb96a529ba1d2442ec16f02720ecc5044749825605bc1d6813913c6274c503869b0dba16243578581104a175c3bc93090f0a27c2305c40d0b12008407782090e8a1f4c37d862f03ee1b742d594dd092212ac24f96ab0b0333246ae8c531a9d108e0fb80990dba5a942d385ab21b615441fa8447081a162401080ef04121d0c382872d233e1d143e991ab0df618bc274851700ba537409a816f075a0ecc211860b24461d2423484ab0f2e16043188241261223bc6ea80df057d1e5e88092f68b031244b5584690b121e5c32a89c7280e16023cbc4912d5611a42c488ef0856271c2c08cc92d52149c67d4749888e11bc32985b526121a341b591010c4e4c2a305c0ef081a17a42dd868d0c16121c952846f0ca64c2436b836b083208a4120914b22021d243cb889f1cb23d1c7a08ebf077205ea305c4ab093e1854ad2860e88475a9431794dd03ee05bc1d983ad026a026436e85a70b56436c2a883f500ba008422c86950d52108c42988710a0e218442e846910d651fc32690ca88471a0434286dd03ee169c2d590db0aa215ec2a08447012e375421186d70caa194c318846f04ca43041418244884708a42f48681081a162407782090e861c1439687452356461c37d87410daa0f7c1ec842308320ae48608487122618f42fc860b15da2e647678e67039e04540be4b9981de2e6401c80772c363a248e88ee29733346c66891d1197d2bb6576830f04f20a546648d4323c2337a576caed1a0633349508d0895db00e405082c51f25244e07790cf23d61d243cb889f19de3d347a484972d55227e1878279052a33dc65d91d119951e5e72e8f5d1d8647447a1474981de48fc3a48d1b19a232fc8e88d048e93010cb55807723e649a424b8f9c8573198c15c863c8c5f1b740fb96a50b4e16ac28b805d00da045c0f981570c5e025c2238dd50b864a349a4961d0daa1a341ce84312c824892317c6dd0b4e07cc03685170c5e59e42ad934907b2244a317c6dd0b56169c0f992068b03124423496ab0a6e271c67f4473808648fca0080a087eb0f840e34339847617f4144402180425a92135c5410321008613594dd0332067401084912d3a07dc36e840d0b12017428b85a709d207d49528473076e0f6498483f507e610ec9fa815707d6024c08c939f03220f244b38541090e099c2c083391992175c23784490d7218a219cc1a701de10340e894090e8a1d0c3a491870fa6467c3df87750f2e0ce455585270c5e) (ReplayFast.packedGroup 6 0x326c6b682971ad610a420e817b82f6358ab4ecd730a5235fc2f481cd06ee051c39487b72df211fc03a800d00221bac18f83192d3a35ba888d111028d5bf607196dd05111fae3f587b2adf7113c28f5169a2d235aab7cc52908f94a3e1bb92af1ad20c6404680e3050e08cc6b2801d051a0344b6b928eade712c46be528f993620f46be84e10c0635ca0bdcd7d193603cc6b781cd01c6018c947837728ae4abc1468d651ad2180c2fe8d731afe138454286fb2a3605ea947cd7d193603cc6b780e52de6359414b8d6b1ada4a3c6bf96f71ae6180c4b0528f81a2038c2fe92a706a64efc1ef928eadef073418f84e12dea14a46bd81ef1ac24dec04586eaadeb4f948c4808d001a35a423f85e9277d5bce6be8c9b01e6038c1198c6d276635cc2f485fd1afe138497193751ae11c3e08a808b039a038c38756f186ee0a1ab77c54d27155bb60f88150ad3b5a746b456eb84664dca86ed0b50d19244619781052d4e358c0e896d921c202144888d71003a35ec21f82890a5217a42bfc57f028d11ce253847321b94ed62f483291ad20c8c6b583311afe019418593b524db1fb432f400f881e081a005c1dd00ca0de4004919d234a46ac007827e80130024005926c92630c2c19183251ace35bc117837904fe45ac49854d38526534ab74c2ff05860a5c51956e7881e1fe43a087130ea20ddc1c68e4124a6357c1db8d610dd64f7c08796d0adcb07440e996e39abe0e646b75623873205440909622a2cb459403d56e1821635dab6fcd75244635cab5ac5292d695b762fe8d7ca1b343046bb4471a1c235c40828085245a43646b28d73052253746b68d6b0f664b0c88784711add436600f90d91aed5b6e254860326d21222b6cc019019a5b5e6be8085096235dab6ac06b020603a2b69c377073245ec6af56d18332063ab67c1d306221fe2542c08d062e467253eca7d150a056c6b65211861e0c546b592111ad129f60ac8d7714fa35bc1ca839d2d9635cc2709603066635fab65c45121b12a160b883891ade35dc53ecd63029a01b46bc96cb019a034c08581051ad6326c0b8840f071a0eb41d88d67052a2a2c540852f0a622a148608a7cad97053403683771af253ac64d8171071a0e441c28d672d9635cc22892772d9b12946be56cb817e032426b849709b213846ba8d7f012e03a419683271ad235ac117829504ee459403f56c985265b1e6b6838d1acd4dc62249370ad8b01bc10480771aca00dc119803f006a11246b856c383ba35b4b60c38d1abd5afe1cc8d66ad7b19946bf56bb81a60354332433986160c3418783131ad2359c19c8d7ead73148c6bc56b7847608cc1ed928ead6b05446af56b3ad6a0074b598084ad6b0354b5896b3895235f2b58c0332225580e26f96031af55ab66fc90e11ae15aa62148d6cad4f05946b656a5871a35b2a79d4f301095a769579697870e35b22cdc08d0b355a1e08f939eacf302340478d691aea13949bf4d9f84fa21048bb80011b3d58a68c68d7cac2b0a4414a8d7d1aca326c8c68d76ac1b17ac2709199235611e40098d4cac0713646ba8d77012e2442ad6cd6d2aef0574ab2cc9b2a37125c6bc551182b6358c0e793671ac153ae0ae8d6ca9bb17ac21f84e108fd448699895e08bf30f041f191208be717e42f954d9894231e2a58c3e30156072aa40c51b262a4d5aa3fd077092a35525eacbf517aa0fa45db5465976a2fcc1f48bd295e72c0c57583e915e51ac63588bb4a7bf03cc1014d8987b64f7a6c2cd8505920b0c6c44d859b0a0b1472e540b81620bfaa03ce31099e35da306c4f52d0e1834019848ea80707442938146a4c7023493152bb83ae443c392874702864aec0be540189ea123a433c56710cd4fd68c293e527e7004423b53dfa22e07b41e753d9842616929e9c2130b4d099e6eb8267195126664cc8ceca78b091c913537d8b064f140745349824a063a985cbc917560fa45f352eb949228c454352a18ca20b7a893c6c9177942be029808492f3127c2ef4955812e025404983d70d16156a2cbc6b1224e42ba21bc597086d22ae76f88aa92a725e44aa855f12a525e62b0856512f14a0604880950da21b4c1835263862e1baa90cc6d324a147461ec94b0a2c315849ec51098caa1e22637c097012a31ba87ec6850d12183a865c09f09a93f462b394d89f27195c4774f8986c252c2678c09501260d8488b4c9f99e23e2464f82c319453e2616282c919e5219606d80d9012e02544324f4f833a08127a4c0db01ae16127a3c3d907a5344e419921912c933c66508cf1059e344a7a0c35305fd3c66019803106d52f2e1ed82e7064a0f540f680e893eb1b3466849f393ea2f2c2b389f293eb158c2af89f49de328742b38c389dd70f6c77182b32afd3b8e01a818d2ae93b862da8031056e0da49879283222e13c40c684cc9dbf025404b92829da7195c23694809d9f0adc1ed92271d8f0c1c75fc0fd016139de1ae812d06e139d69df91610c7939ce2b3880c8dc30b9c3704e65866618f2731c7ff27be19ec2e54e5f8aa243f272cc64d212d05160888144846308ac118836e84f708ac149827a986f289c12989bc914b1a6c4524b7794a62ddc1278ad4964330dca8d8b209c9b191c86548798c9a135443c85ce9c9719ec1b74e478f5a1f42721c6470b9e201c3bf95852211389632390969c23487c4704ce18c9e)) (q (ReplayFast.packedGroup 6 0x53c2759210a3c3129493b51d78c4635f28eac3632a5254da8d7c06500ce5afc6af518389c213746bb8d731aea025c40d517b83a2043c001937b2da2479a840c15b1ac51c3e37b87ad0df2124496184a5095635bc6b98d71063610fc1718d69045e4204087870f064e35fc27085eb08f11c3e1718d69258635bc37e87470dee1d840a792b5259a439c20682c11ac6475c15281d3076e3584b68820285c70c8417144718bd21c3a006cd67045635cc6a6875723561edc006917b2d7235ea006c4e1063a17ac03394dd08fe35c4006805308e235ec8bdc60d1aed11c6b538d6303aa46740758084884712c4085814f00d65b648b48d7f010a007c96b8d71231a35948bd8d670456108c93b8d7288475a9c6b1860d1af6075421194eb1abe14a42384423884635e28bdc10b09624984a7983ad1ad945a619391aea2cf0a44b148d649b5f10fc27084930bd211e43db8701007e29bc6b18daf1ace2444b0a8d6a9b5f00fc21f84e1092617a423c87b70e0236bc6b580f500f136be249803f14de47546b14a6f81e601e2488c6591ada439c9cd83211a2921864be8cd68fb335a4114875586320a9a387c5eb0c1f4efc6b3460d9af235f408284e90c1a35ccb538d6300d6053c8c68d650c1e35ac96b96d91ae203a49059299087e124c1938d671ade35fc0e9827529d6357c29384708c1f43848c6810509d218346b9806b029e35c421f84930e1e35d404b80e91ada0ce4b538d6301ee0cd46b2815d1abe0744293875509c235fc198832d1ace35a417f82910c1d1d569f284768e1f18346b98d7109260ce4b538d6301ee023c26c8d6d02ba357c0e8852727e9183e1618a328c1b49f400f8d7d21ee35da243d15f124d053e0a78d76800f01e40038478872f17a4b5e42098e521f6429b414f829e35f20f3d4eb1935053e0a78c9b09625a8a0e6c4df0c1e35ca0a7c14f1ace019c0e68d7d041235bc0f381f103da07d46b18d5f1ac24dec6bd80f301160e5c3068d730c1e35b496184871ad635c41878295007e45fa307c4e309b635fc3878d748c1b08246b781ed1ac2022c0f38d6301e607d46bd81f11abe4dec0a78d67039a038c26f8529210a5084b17910f1ad60c5437e8d6923e60b8c6b24397892212ac2528d711ae600fc8b39084841335f40a78d67039a038c18d83971abe07ac0f981e51ac235ec6b1808b01e608246b5860f0eaa1d043064755829e359c03381cd274a1fe46ba84e309be35fc6b984a50e1f113463c460f881a4ad2104c3971abe07946b180f303e635ec0a78d67039a0a5420782090c1b081c2c68d7884130e5c6af81e51ac603cc0f58d61011607cc6bd814f1ace0c6c03381cd0e821d1c3fc875309be17a41048d72872f053c6b38379039a0e5c8f081471ac207bc6bd85251af10e5e0a78d6706f20c6c0e680e30e4e1d448af8397052a35ac95a83ef881a0fba1cbc14f1ace0de40e680e30eaa4fec8ae80f51aca35a46b582e385c64b32165c6f700fd084631b8d748413136c9118d74836303dc07a8d632d4e326a0bdc0f50411053e0d8814f19365a9491b414f829e06c40f28d6301e607ac6b081f11ade05ec06880e300ee1bdc37f87610eea084414392af045208cc6b48d651b5e0a948fd8d6a84235a940d8414f8362038c06e80d7007a00fc6b28d7104660a2414386a7072e053c9b841b182f6357c1088d7f0c1e326c165928f03610b2e6af817b039a038c64d81b101e635e43068147221e1bf403f8077092e00f46be8d7318da3592108d6fd0c1e4fc4119823b1ad208f40bd80d11ac6078c0f38d6107ae35bc6b683b910c235a46b28d6b05fe0b0c51741b19ac6079c6b781e91af6078c6b080e303620a1cb7e83771afe45ec271831f0e4e1c3c3a880f522d106c66b181e71ade078c6b0817b01ca038c06e80d718ae316411e8233047635946b483d70772084ca52821114ea26bc537856703621cfc39e86cf0f420b2c51794a905fd183664d817b01c635e429285271af635cc0f781e90c1a35846b18d7d1afe03cc636928f230600f46b2460fa46e5a9c0b58383071e183c22896c88c1f5a9c0b58d791abe48dc1bb8d6302f635cc29394030e521edc3078d7b09be1634b5693d91549183e6b99237071e0e0c1c3817b2d3a08ec9df96fd0b7635fc488860ead3b07bc6b08d6f2db635a291bc17b01c60a1c957823d2d6635a46b992371abe35e4293969d03ea07bc6b78d612db70f5c1dc8a72ad3b05ec95780e3050e08f4068801d2d6635cc91b8d5f010a35e429396a71ac635ec2c68aa52de6169291bcd6903e207ac0f98d6f1ac20f5c6bd8d790772148c539417ba46e357ca75817aa46f5a7491b817aadaf1ca43db847cad935b6c6be569d81c60a1c00e80d12dae05ea91bd69d1afa17f43018d7f1ae6244627083772d4e358c0718d77096224446b796f701ee35b491b8d6aad3b03440718289003a5b5a0bdc0e3193605ec9d9828d1aca0a5cb648d6b1abe5bfc95a8d7682f735f464d8063039a034407185e90bfa180c3008d7f1ae613840bd8d5f03e207ac0f28d6f1ac2358c18f808b01e64b8c3868d71233e5a7414392af045235a415282c1067a0d3c6b5569d81ba035c14296c9072e053c9b88d6482f735f42fe8d7f0c0635cc2708c9b2e025a746bd81f503d205eab80cc9b01a2038c14382331aca0a5c6b583532dff) (q (ReplayFast.packedGroup 6 0x35dc08293871936508c6b1400d836200146bf81291ace001c6af81d7098a35cc8f3810f029e039c199832d1ade35a41bc83b9001a25940bf84df0a8247ca002c1291ace001c6af81d7011613146b991e70bd6138400289311ad606c4385897119360de42cd8d6e926300142628d730252359c2f580071abe0c846b489311083149c6bc4005898a35cc0948d670bd6001c6af810f004600a40a78841000a03ac0d8842901d235dc6b5837909d213946b78d6d1af635d420e92571a2500162628d7309c204a46b380071abe075c045806523ce1c4c8af8aaf1ad658543858d4d193600148bf4aaf800e357c0948d6712e235b41bc8d6f1082053c3994841898a35cc27081291ace17ac0038d5f03ae022c8f3810f06ee1bac214c4c51ae6001c6af810f004600a40a780eb01d235dc27484e51af64bc46ba4129805e10a409481b1222a35aa094c173085204a4017812312c904a62628d73000e008c014802f029e135c27084df1afe35ec198828f01d20d940948515245d10a60178429065e5a5c1434429800e05ccb38802f1afa21040d88d771ad647041918423256a0d941d28c9b085203cc6b148419ade35f42fe8d7f0bee21044b8c4c51ae613844b2c0071abe022c0eb8911821e479c3754841898a35cc6bf84e1000e357c0eb808b00ca479c0878031005e0ddc0f38d6b03620a1c957870d01ce35a439683b902fe1fb62a0938a8e671074204459b864a0cac6b58d6903620a542cd472f800e357c0118029029e4a640858d6f24160de46b344c5898a139c6bb45f5ad9a35da262c0311aee5b34889437ba2d6249a0f3c323005e5bc2091c3770515003639987510ed21cbc8d5822f06f20a9413b833b24a5001e018800d1afe048c3f68007001a35fc1938d6b0662359c0f3811f1ac20ccc6b7832d1ad20ee411781b123ce35b40ae8c9b2aee01fc37b87610559079e14a81e6824700346bf8123024248da006c4c5000e047c6b0808b024604848f3800d1ad60c8c1bd884129d6326c6be89110bea35ca488cd6700ce138438680f31222358a420c37b000e00346b583231ace019c08f8d61098a022c8f392110e1a53ac6b68c9b01e642021bdc11f1ac2001c0068d6b064a35bc1908d6907720c8c6b3822f23ce43e2006c00d1ace00bc09081231afa35b41c6828b0c020dea006d61500191c2e0d885eb12e23594b148d76801b00c400684e123c1003613781b1000e039c091812100621c2c64d8d7d1aee46342588d65107e0032385c4c500ce047c6b0808b23ce467400380e700621c2c6b995ad2c191c2e24791130bd2124438544c5800e039c069811f1ac2048c09091e70062008c01480bb03b6073c0ec8d7b1ac635bc94b96a7273a0cbc6bf8c9b1ad6359c14a84c51ae617fea8d8870898b35f42fa848e800f00a4011814f098a03a48f188411ae62abc6bf80290046053c018800709c635ec6bb927721b24eba003c11f1ac2073c4208d73000e35d42ff85e9244517fe8fd8d6723ce00a4011814f098a03a407588411ae6001c6ba8c2b02460484018859b1ad218e43468d7d0bfe123a420caaf1afe30ac0148023029e131407480eb23f6359c08f8d6123ce17ac2708964800f49846b98aaf1afe137425e8c2b0052008c0a784c501d203ac0038d6f23f6359c08f8d610246479c0878031091e17a442092671af549865578d7f23f6359c2f58c2b0052008c0a784c501d203ac8fd8d67023e35848f384d912cb25940e791e3a70e358a4b2d5ad23c52106033808b03b6210406583770e4a102c1db8964985700a4011814f098a03a40038d6f23f6359cb0a8d6b1ada0e2420e95d6955f13146be8123024217cc332455d871235b2262c4c5000e35bc8fd8d67023e358409187eb1aee35fc27384e909ca35cc6bd855d1aea17ac2a29261155e326c07a80f31ad6358c6bc8523122230aa557cd611aee13946ba84e91af615142738d7f2d4e358c07b8d6b155e108c3094aaf9ace35dc2738d730bd62aba930d6151ad620e69618d6c898b001c6b784c51ada0e24a8844c5898a13946bb44c5823e358404591e709ae47ec6b380670e2a1f0c41c8d7509ae022c8f380670e2a1f0c99584c50a8a35ec860c4e91aed131626b80310036131422184411ae635c423784a11af920e626b84f509ee13c46b98d7b107235d2003d1fb1ace019c08f8d610116479c0ec80070fd6430426b84f509ee13c438a8d731af635d43e188398a8a20e2860c0070246048486092378be635f287cd19f0559430633280068fdb50046b947eb804600a40a780eb01d215de2758d76800f047c6b091fb1ace008c014814f1afe001c07580e91aee139c27484e51ae635ec6ba85452d724ea43f58576800f35fc860811f1ac2022c8f381d923f6359c03392110e261fb401880071af643e42f591e19ae635f48f08d76a1f3479c87c4007a42200c49438d731ada47ec6b385eb00ce047c6b0808b23ce07648ce86fb23320574abb80071935484627084dd2dbd43066bf91fb1ace019c08f8031004600a40a7921109ae138c2708d7b1aee35cc2c290c124ed48462f48d7f1ac2076404591e724da1c4a8fdd6a523f5479e9088d7f23ce5b748f3830b005e0a22573d2e90caa2b9c1f982bea423479c185802f050e0c7c6b7969723cd47ee0178286a3e7161c6bd51e78046359c6bb831d1afe) (ReplayFast.packedGroup 6 0x183a007c37b1af235f42fd8d730bd2003c0828c9b04da35ac2758d6d04220b1c6b38295061e358c0d8865918ae316420f807f0ea6327437b86ff0e8e031c01491770eea11c46bd827d081a103c1bb94691add0dee00784eb24850b1e06985fd0cc9003e2758d7d029e0fbc6bc8d7d1ada09b46b5837b0852326c18780670422358c0d884eb0cb2053c62b8c59083e01fc37e86ff0e8e1dd400784ab1ae200fc16384871ade50a407484c50126073c6b044c589d6053c0749679001245fa238c4710689121e0e99245081e11c63258470858f06c432c8c5718b20ccc1968d6f1ad2074c922840f058e11c6103858f279d003e0d884eb029e141444b88950b1203a41998d6f03a6003a214d0f7096243a400f8d7902ba35c463c8d5f1ae6124c2938a9086f713ac0a7837b1ace0a548b38c9a842313ac0a796a70212326c108829507df359c1bdc3310bfa23d2108cd79021206c42758211085235a437b876107de359c198837a88535a9c64d84eb00fe107e24c84971ae235cc2fd92b287df053c8bb915d02b6357c1bc8d6f0666107c92c4211ad4e326c08484eb029e025419689f1246201c42838d5f1ae635e4293807f243e2384108437b829e01bc2fe8909276635a49b58d64855b1114a6c426d9afa13ac085826d0a0217f46b38423193617a424884ab1ae200fc6b6946b2586358c6b780f314de0c6c37b870f22ee534c6b2426d89d6439211dc37707324ad41f78d6e83cf5aa46b141498ec2053c19781491ad2079c6b9860318da35949b58d6b051200ac40d8d7682930cbc26e8659097a08ec0a48d6b255e2b9c9df414984760254197808f000a0cd40d88149276642b41cc91af1abe1fe40eb8d61273e4d942fc865506110526197806f0f5a023c0a785e90c0617dc3008d7300d21fe4b118d5f106607440a48d7a83cf0cbc3de876109ba079c9b58d6504da4eca0f3c4dd0f4a51b42a087bd1ad6079c136c5e90cbd079e19782510ec200140a79443051208a415683b7229a5b4c6b04129888613743d684790bd6359c2f480690f4a1d840478005029e04a46b4946d0a82079c6b58323051208a415683b7077245346b041e78ec2053c0d8936b0ff25b3c6b281dd03c207646b193b31abe35ec6b080e7234e5282094c44309ba1eb423884788053137c6b984a50399002e0859168801300140158019005a025c6ba8d7d09b235cc2fd84a51b05001e09f8168800b00c42628d73000a358400384d709be13646bd84291ae9001e0028d61000e357c8f3810f004600a40a780091af61c5400581291afe09b427b80e91aee4e1c91a8d63127235aa094c0091af6002c0028d61004604a46b592351aed04a62628d7306f6359c2f580091af6002c0f38715000e357c8f380230052585409481d102931c346b1400b8e2a0dec6b384c51ae6001c6af91e70e1605243968d7f0bd6002c6b78325065635ac6b496150e9a35dc3ab87b7275253746ba90db1ae10526073871506f6359c0048d7b098a35cc0038d5f021e02ec0d88d771ad61cbc1938321029235fc6b487270bd6121a396c71506f6359c0038d5f23ce043c199832d1ade35a40ee837924411c2e38a837b1ace00246bd80051ac2001c6af91e7021e15446ba808f0e161cb46bf83331ade0774901472d800a35840048d7b0aa235d42a0871506f6359c2628d730bd6483a385c0e70e2a00246bd80071abe043c05d81b11aee35ac39781490e421efc3854715898a35cc00388411abd1c369798d7686f700246bd837b065235a404691e7064635ac0d880071abe01941978d6f03ba1c543e1870b01ce053c2c3470b800a35842628d730a821544a368d748b3713bc72f457789de10a62a884cc86f700246bd81e7098a35cc0038d5f004600a40a78d7725e613a46b180e903a2041464d8841001235ec0028d61098a35cc0038d5f23ce043c8c287b1011e12546ba8d710aa2436a0f3c0230052053c07590c101d100260048d67005e079c1bd81b11ad60c8c21485e905110dee2628d73021e001c6af81e703be14a48f389752349079e0048d6703ce35ac0d88377000e357c0ef802f05164ed41434009800e357c00483790e1635ba004c5771ad613146b9859b1afe17ac1bd80071abe077c29491e7021e10a400491a48e1715dc6b584c51ae6166c6bf85eb06f6053c1bb87331ad90dee2628d73000e357c0878321064a35a46b7837906f621122cdc5771ad6001c6af81df098a35cc29491e7021e0c9c3f5859a8aef001c6af81df098a35cc29491e7021e06c42bb8d7f0b3709b48c245778362001c6af81df098a35cc29491e70bd65854094426d811a023c1088d6882531ed4136847e800b13146b980071abe479c04589651ad606c40028d7b001b137cb1740058b3635bc01489651ad60034011814f0aee03a40028d7f0252359c0038173098a35cc6af803100361c2c26c96031aea4e1c64d8d6310260ddc498470b8b3635bc01489651ad60034011814f036215dc07480071abe075c045806523ce043c386872d12220ddc20583b70e1605fa488c08b000e357c0eb89651ad606c4488459b92ca35ac0948d67000e357c1bc859a92cb00146bf80230052053c19385772dc203a22bbc0050aee35fa498c637081655bc949459b801a06c40948d670b362592385c541245d166e0038d5f004600a40a784d701d2)))) (q (q (ReplayFast.packedGroup 6 0x4a6664957a8247196425e932a81c307d42c240c78caa0adc320407b8d121a041d1403781ee0ce2004c66509e21902003c0fd05ce4e5a002c009270e048c00280071abd00a60698286801f08cc9b84005800a053c0a896c7005235cc01b800f1aed00de01b8d6b061e048c64d8295005235cc002814f02a229f400480eb2b5a095201bc005029e054401b855d1add00de00480291ae600140a7815114fa0ddc06a80d300f6359c01b85eb072d00de00480eb0246326c18d8fc31aca041c6b181d300c64b8c6b88d7d27f200dc6b4407b800a053cb528150805300140a7815114fa0ddc00480eb01aa048c64d8d77270e042c6b181711ad60e341c48391070a359c6b795a7052a0c3c0e985e91b3d00266bb80091ae6139c28080092d9a35ca007c5eb001d00266bb8009001f003c6bf40098246326c00480291ace0c3c14a81b10bfd00a66bb80e1065235a41988d7f001206c40918c9b018e12440a48d6500f635f46b684a5095635cc6bc8d711b5e00a203dc491065235a4046832f1ade0cc46bf830b0362048c64d8d7d094a12ac6b98d7109c200fc03d899f0dee07840ec81d3025235ec6b08d631aea16742cd4149807a0a5c03d86f70ec24daa063cd7d018e485c6b940c781c20cc46bf814901ce00240918c9b0422079c6b281cd018d08460918c9b052e35940f3c23326e905260918c9b1ae212540a480e1065235a4004833503ce50fcb748d6483cf048c64d8d71092a00fc0a480e1066235fc27083291ad202341978d6f061600240f382971aca00a46b641e78362048c64d96c3133d052607083311afe138407380090362048c64d85e9050609d46b8803f087e125497a812319360a5c6b28d6d26ea35c46d78d7881c301bc00481b10246326c031814f1aee462c6ba808f029235cc07084d908860a5c0078d651ada35fc9d9917d28ae0e3418985e91ade357c0ee919d2332546c23c41499aee01bc0a784e701d200b46be8603094a1082070cd7700de00240918c9b029e03846bd84e901d2003c6bf81490922031c6b28c6f276505260918c9b2a36225a070c1231936546c26c808f1aee00240d88123193635f40078d7f06260384373899f0bd200f49d98d6481c3048c64d81e11ade052416540099aee35ac6be946f073e35f46b980091aee003c6bf80e10a0212ac6b8843f0246326c2558d71007e124427084790f6e1c040f340e181c235f46bb80091ae6048c64d82751ae212546b98d7d001235dc13a8d71087e003c6bf84e1073e048c64d806308f208ec8cc883904ba0d4c6b78d63064203cc10842758956140212ecd731aee003c6bf84e11afa00241cf812319360a4c41c834d1aca35b46b782f705e6168428284ab02b635e46b88d5f0a4e10fc1bc81dd0afd08ee270884304ea08bc6b282e31ad10736091956481c347246b34037950a46ac493400981ce00dc1a784d701ce048c64d8063000a053c16080e10daa0d4c17482f71ad23594046822d0526359c6b690e7083a358c0e58d6f01e6074c00483170e2647043b496b7054a0732070c0e701c100de6b980371aed03861a9842b1ad900de1cf84d701ce038406d8d7d0246326c0a7800f256a48942728d7f069e35ec6ba83df006e00fc01e8d711aca12ac2ed82f726b218a201bc2c1256a00dc6b3823b1aca0b8c4088d68847737dc868825c806f110c1c7847f0f5e1ecc8cf910f0f260ee41bb80370476051c6af43b9a3824abc3ec423b806e08ec1cc831f1add0e3e002814f071d097622182c11bee08ac13a874f04ba12448cf85c50c521d54a5e82e91ad10e7e1cf8d671afa0ee48fb8d7f0bd635cca378d7687730e7c6b385e91afa0ee4953834f1afe0c842f58d730bea18949a5928283cf29bc0f343b9873e359c1a38d770bd235f40a7800f1afe17ac6b984e7103612940168488873f17a419193bb277e510c6bb92b5069e0f7c1838657227a475a1c7cd6d0a525b04b5a427b84f600f48b24383a2960a22091c1231af90dee082847286730c4c8ce4123824635da163c4a90c0609f69b4848c8247048c2118d6a8247048c25881050b01048e19c81b1001e35fc25894eb1abe5a9c6b1860d1af6138c0e88d7321ee14a400e805327ca35c4a6e843f1ace11fc2f481232de907360c78d60806f077c0f096e2801335b401b8d6b06460c5c04696e501e60ddc037814f071a357c6bb80092312498c9bd8093246a206ca7c400982160c8c0a784d72306482c0048d7e806f0c5c14f808d2dca03cc1bb806f00c600140a7833504fa0a5c6b68d7d1aca5b9c11984d7058e00dc03c81cd1ae2017c1bd403789ae01bc0028037007e35c41bdcdd5130a35d426c8d72858f103c37b82c70f1e0edc72041cd892212540e68d731af6180c94242c7800a053c37b86fd0f1e1d1c92993df2da2358213ed6e506ee35ac0d88005029e5a5c6b7840f058e09f46b6838d071e0e0c6af96c522f64ef2163cd6f1ad2024c6b095070772224213ed6e506ee06c400283b706c239043c887510df6463cb62839f1abd00a62708d79062606c424b80291ad2023413e8d672c2a21c213ecd79092e45f4a1f8d6f071a357c29381dd27e900a618981b100524efcb0a8d6684db16d42f240c7807a0c4c0d8887100f6359c37b806f0ec2031a108cd6903a62a12063c14f06264dac4388d691212359a014c49710e2) (ReplayFast.packedGroup 6 0x9a28c7c4e12dad46360288268a30b00442314f4fa56a039c7a741e98b5607a42d151838b6a35a4196517b818e13c4987516b80ae09a28b4c335278926e62b289b8854f1b245eb422f845e0c541535167862e0a9a8b2c55d2cce3f0a41cc0d5107138f632a85c3056a18f2626cc4d03ae07440ee8eb8989b31340e781d91ca531366268e3ca2bb0f6c15b9194a22b0254a2f50f98a4a1d224fcc1ed07924d224f7c9ef13f1439e2b68c00a1b317042e18ce6a1a30f641e7402980520212677c06b009e33ba863d4f514b64146127825315b932e68288cb91f6143062e084cb0c85420606d84c90ab2156c94b86870c8541c629388e09f8700ec07980769e9f042c2824f258da25752787c08d0112372a766d1bb053939c64be93830a35397e29185251d29396e34286890c21391e7238c230ca22caa723c64f0c9a2c4a720c2532a7a4f6a42fc64d10bd382632488349c0316bc4674daf856a09126cfc4510c31361e2d7943c968b1b1c3648b449b0b0fa4956885c9b07380442e4773862644d43b94d7fac824ad26bec3412a05214642890b69af71a6c8a14d798d1e4ffa6bbc4450a31274e080922c9087193442140198032274a6bacf751fde0a447d64d7388b209b26b8d2832be61c726b7c6490c8e30926b6c6470c922f0a6b5c6470e2935a633192e892f312944bc49ff93fe1d126b3c2cb065e22424ffd1870e9127be4f789fe9acb03b493d4d63ac862d225e7c6c907d2464a4fbcbcf0ace27da6b0ccd114f50ef61f483bc93df0fa44f743a58d120e926afc647153d353634d8ba29a8b0c6c18b8f8e9a273c943b1412182425bb2684c69b1755339e09a813b006933160a58cc491eb073c47a4ce58c965642671c30f26ed327626f96f8993707440a345b187b616c263cc2252d4110561f08414825b042c0964c6f8dba5392636c6dd1c110fbe1d883ee857316fc15c4c59847255c2627c0f5189d263607696aa928313949a648758a4625022aec19b10e90fee1d683fa898b00b44c641bd837a13120d9c1b30ab9315e32992aa98570224aff419783d6065a573c0ff25f12abe03593b686071a4c1814a9187ba594a542c3652c4929f6349930089a7159c26949f18d46521a4cfc64f28b1263600c966e930b1594990497186c654da4b2c63b0c8213d4a2d493187b255d248ec0fb25f1244624f926a921303ec4c6479980b61e6247ac0ef1e9d1d260eb874891830b1446048dd80b2111c237489789ca140244ac3cb01a2034cb1e8f59023252c2448c6832831219e433947f092e124c6a24867a10e41c424c8d4890b31b642d1447f8d021a2423f48499a6246348204845865e0a32421c68f0dd2549c4008673119d1eee0ff886689371eec24d46a1a8964c522f8c6a108ea16bc13985f090831a8ca4c8ecd1e2a0cc4a2b4735aa4e1ab433b8734907303442c2483387621dea409c13b08d614723f5c6490ccd1f6614282448f8708649b047bfa17e05423ded0bf0f6b2474946851a84eb1b741f0935d04e91ec623285188f4b4e3c3574791825656fa3c7c5af1a111dee30f90fa8ed3192cac147638c5e14042d1474b8b56116e870816884b709648b8412d89d61412021c2910456019c167804301121d3c22d87050e961b8c91f941f04b60d742b48649025a440a3abc09f0ad2431c170475587ba0624a4d432d8c8218ec19686648ea702343b1470d8e1a36146c34751857a09123a6d4ed26b51ccea769390874f094ca76942a874b0e941d3832f07051cbe1a0921a8e5b175c31247238aca579a38cc1ff243909b6329826c8e2b094c205c693103e1b3c3f7877f0815182e32782590ffe1de4205ce4b0b91101e297884887eb072c0e183dd2cb90e0619981f507ea13dc38c840b0e2a0ccc0fa83f5080e0f8427b83f312fa038436e92890d4e4b6434683810876042c2d5440b83ea13dc2c29289080e1b7419981f507ea0f84067969b0caa216419981f507ea182c27b858703ea0ccc2a781890be60e0420547198b0e0624205460ba51201c403781f5066613dc2c3818908161a9c3054407866607d41fa84f7080e06242c343f5838e0fd49f1471583ea0ccc27b929726fe024c1fa929e8e270d6ca08470f8bfa43c20cac18f032a07bc2aa470d8132361472d82cf1ce1114622891128e1703ec05a46e78dba4c22334c4df0b1a148c23b8e470a6d197e3d786f908ee02fc03c460f87d22f7a2bac4db0b1a15d2306c1130e31180607293ac8bff071c02a81c48bf3016c02b81c88beb08bc39182a48b97033406b82268b431ba433b85c68b370f6c15b8ee11ea6531a2c7c655297915fe08c81908af70154a68455d8232078c0c844c581f6121e02a80b088ff11442454473abea1902238c57b2c590e5e129839706e910a6214847119ce0a4c7874471852e0a4467244299e06338c14a8f008847195415b83db060d107e34990d687df1a9436143b98cee43321cfc3e303890e5e46e85ca8723016c028816c871f15a499b43858c8e334219cd5b10cd10ca636886d508650b8e1ec843485af07bc8a642cd86c2595a165c6830d160e92141d6190c7909d636e83e12651097632385af0cce0b342e3400f80de003a12ac2d7248e0dba11dc6570bc9084633381e18cb21c720e6c77b2aa504a61ee81288363120c22b414f852e1272094d3250252576a0a4c6832629)) (q (ReplayFast.packedGroup 6 0xd64363910290a719b440a87791b1e214c47288ed0ad21b1c99f40dd924237c4011806b00da0a840b4812b076a366406e884d81be033c1a9806f10d6362c4788957115246fc1ac887b0ad231dc88140dd804637c449082a100da01ac0b4812b076a366406e44138b5e0e5a06ec87b01ba214c43795ab1099037606e85c727ee19dc4ae88ad11ee15a438a40dd9276201c3ff877f102a363c33683411101008e1508dad1be20a840b09137266a008c437895d132a22b44bf85690d8e35ac47b40239be20a840b080dd0a361a2c49081f7226e4cd429084590046064406f80cf06a601bc209879b0ffe21ec9fb886b1b1623c44ab88a9237e15a43498c77101921ee323864912ad104e49d943b082e104c1a083e707d221ec6ff888e9be301b4035813902d208640134de787ea4c526d6c3b51b33187c78d4d8b92760d044544d0f8a523a124b9c34110991bae05d807885430a8406e80cf00da01ac375816f0272089a150c97311fe0a8434c806b00da52e40b7821903ee1bac095807100de343c1d08d991b5a362cb3a4dad80e201b47468e910a463a4a6ccc69900e201ac95184b508b211a48a186af0cf60d64412890d12321ffc7e94d8b80e2149c2929037254640ca687c93b07ce4712150c2a11345164e2c98e90854301bc03682a111225a54a8495f099df1a8c36042a181be033c1a9893b01ba01bc0368409124222c41a082a099af0a5c6874c9d9ee23a625ffc13902d12dde10d95ee96430af41ea49d380ba565a4b4c2b7265e0f4c344836103ea4604987489f8d225252430c50d2175212634486850d161854ad290fc8dd701ac849460799024cfa2fbc62108d24d4c35e457f8d4a42f223dc101215e14821c9c683229d046e08d85170f310bbe2dc82330bc1079e027808482972c845bb40c9aaf22de2032d0ff25d100a602882330296021406980d5276600a41639265235d00a603580510466052c0148085019a034c9d986a700ca181c2fe91af04d2177486e966d2c3901961198051029600a404280d3276604144e9891700d6469c2fb80c92dd60bbc42480650d4e17a41bb80eb0726395c7988dad1e76149c21f84930112138464e9179274e3ce40ee8ebb19ae079c4be43938d4e17a41bb80eb01aa03442bf839303ce1bac29394030e521edc23d84e127d2462223dd07d092611ea375c5e91d56362c7508089092646640e981cf1d2e218472443938b4a0e4c29184df17fe25a424991891d4115fe1bb85890b1a4a2c1c9cea9214237c429384e101124622032c0510466052c014808505de034c9d991a72dd6041406a80d113a63ccc03285890b1a4a2c844406580a2052c0428105211a274c79990eb2012034c9d982330052469c4248ea30bee0ddc07580d501a2019427184dd2112420c44f905b0b0e103c2a89215022a3bda032c06b00a2052c04280d3276608cc01491a705de21240828ea313a63ccc0e889171bce022403280c90bee1a9c1bb80eb21d646243fc86eb218a1d040888ef7040a50247158199233e058c1c9857e909301440a5823300520214b7580cd1b310bbe17780510296245c1198029010a034c9d991a706ee04144e988491e6e37bc719826305824bba424c07302c62122177c0510296021406993b3046600a48d382ef00a2052c04281051d4d0bbe039815d109103260a590eb01923f8c028808501a64ecc1198029234e17dc8d682ef020a18ec44f908d063e0c4c7fb489f846601440a58029010a034c9d986a713a6227c8be839319de05aa0f3c0cd06c24372064d1ad00a2052c04280d3276608cc01491a7020a3fec0f3909d019203141bb8527028e1ca43db8df926e641f20f3cffb00a2052c04280d3276608cc01491a7018a17a41bb810521d60c4c81485271e52124c0f39004a053052c875918f00a2052c04280cd046601ac06993b30052469c2fb86a72051463e189831f1ff940a685a8cd69ff740a4189831f00a2052c04280d3276608cc01491a7231e0bbc2fb86a721d6274c7fd8e7b22fa0e4c0b58cef0c753fee189831f02960144042810521d6227c7fd5029829643ac8148e8b02ba3fd2814c3112322227c0ae9028a32301440a58085020a3aaa8c7c051029602140698d1527653f8e7f1901106323f527f1c30d06263f8a888c5271e5115fe2bf8cd69e53463c0a34c9d83be14a48888c9c83bb07440ee8f289b3b02240478d9ca18b022c8c84cef812e1a342298cee8a9b153427796368aff024c86291d70afd479eb6b814288fb138423e447ba11a11ec83e51bb87b60f3a684c6991a1126a61a0833f1351466e5f383411555466621f9178a01b149c292900c801b022c0064f719ee214a4292905c9ee3417c2939068829746641198f71233646bc119805100d650fc144814b04d2036498e9432a3373dc48cc8233233650fcb1991e702c646ea8f3cf7104664664a129432a37759a4a19519b9ee246ea8bcc06909c2466a7b8c23300a245e47b882332c324efc38e86229b3301ac0aa814b1b3200d28f1c04908c54786024843f08c545e60289178a3af1a348e0c5152381472610c839ea383144c01a51bba33208cc8d7c05104d216cca195179846645e28d5c1d10281469e119941304d139e67f485271cf146962939032a33f467c293840f2011467e74b852720b54676520833f15154666028823308d2) (q (ReplayFast.packedGroup 6 0x6b60d6854a94671cec28d4a078ac615a45fc4a018ac22802502ca050ad2159c5fd4a05940a159450049f981a64b3a4d1c0d321dd266e0c088f0932b44dc28d85112c090e9e2d783a692ff265452542bfa26e146c29085110a1e11bc4bf8059057d265ea9092c48e13378c01c80ed0e11265612c8a3292ff274c2374973856a19024b7d23b060125ae19f87a492d33c6422849658d0e1a2c6cf495d873e58824abd651262a04e410c85210b56169c02c897d00e11d7e07e80b48237093ca23833b100e1d7c85240038006046a4a7c0031b2d253600191149293000c86c479980061e624a3c00319cd24fe00190809277000c66249338006259213ac00304e924c600192b89243000c8c5491f80064dc248cc00319d1002e001800a921f000c5e5490d800658aa485c0031dc523fe001931c91f7000c9be48f980063ab247bc0032afd23c6001968491db000cb3f48eb80062a42472c0032949238e0018dd491b7000c94d48bb8006581a458c0032c3922be001890e915b000cab748a1800648ca44cc00325a92226001920c9103000c9bf420f8006083a42bc003252d03a600180e8806b000c01a473b800642d2386c003217116c60ff935e88af109498743cda1fe18621e2c5bb2cf90f0607180d1069e0fea0ecc3e921ad06361f48fd082ff0f6c4b4410f856e548c06340b78006449c3638c050782143438686530b6a215c4408a0b129a253c4a486c917fa1cec2d88b09016e027c62f818d0992132c2a8956f1262316c1eb8bdf03b2444c15e82bb0c6e0cfc630803518ce317408784e1063e0d440bf80eb22e50636001850d0ca616d442b888125064cac2ad82bd05760f141e684f7031a00d4332860908ce115a440c00307ba062496284cb2ae91cee5fe86c7180a143438686530b6a215c1e0894f224e533c2aa93190a0e132c5058367057a1cec8688b09016e2f7c04f833f069a317242bc46d122a147a39dc0031da63baa356c0b70f1a015428f43c3816e1e3402b826c8783000c3638c05129e449c35683c1078607d4286870d0b6a44dc28c805d08ce55bc34686a30b0a4a24264932a8e1b1b1c602850d129e449c5fe9521226e1464962855b0256017422c8a0b02e60634212873b0e190f0e35686c7180a449c28693172636062c1e183cb2a42194c2da871d26b254248c0470d818e2c221e0c6ad0d8e3014893870d0a1a44dc28c805d078211bc22392c50ab627e41e5844921821a8c94443c18ca616d437394ab2a1251a41e0871c8e1b1b1c60286ad0db2143468946ad8d8e301489b8b5d0256303c2a3c6790ce2450a283c003238239bc01a44298d1a1096001924886730d0419c44198caa4c420f0c29f03c10afeb2c81ca83271b1c2a340cf8796064a013c10728f5008e356938d0fd5000e00180230766226401340038006033a06fc6dd044a10d2067c8af0046009c44c88fb075a04ac44080dd111102be255852080df40d47d685eb209901ae326884c8007000c4a38003127e000c34c8027004601ac44c8c79075a04ac28388e3280a242a012cf8b1ab60a4c7e740038006009a00bc6550c79000e0118003075a008c36e801707be4d0200bc0df019e01bc0358017004a0d3c1318cf4800722840018857015e246448f88db11ca094caa240af804601b61f086dd2689000e450800300da247c01183df0dba236c486864919a21b5c32b891880db22b444c400381be033c037806b069e496c67a806f00d6037c067834f24b622c400b8199015e228401186dd0b12124403680250dae4c24b4d842508320afc2148c4d1176008c206806d00d6327c38680f3242a081c00191489177008c1d688ba91cb23ec01148b19162089401148d79c3232c41498e1491631b5406f80cf069e228401186dd08762484456c3ad004522a634d83ea9143008c47d812b1346281c41287791b1e23fa44cc02300da01ac112816e911f0a4c733486ba84e447a429c54109990a8632b90d480e307149d881c280470a84038806b00460ec4a5c886b10a6223c45788a9115a191c31195cd1db1223e01280170542008c429826910d60ec406f80cf00de01ac1a98623196d214e458888f10a61a5449d86af105e1e8c412877901be033c1a9806d00d623fc9af81f702d204ac1ba8785048e092c499922711ad214e429888f8542008c1d889a290a722c44358023127601b4035888f11ee0d044298899104a20bc3d1935f03ee1de48a2837091331abc34c896e911f24ec458834129d220bc3d194b9004601bc036841107ce0eac345914e90df11a4136486ba972008c353886b0c3a3b52435c2a1004621ac1d8893b10de265c45483410dde1a644b5486f927622c41a088b10542008c43583b1127621bc47c825308221e6c43dc7ff0ef2392ca15486f927622c4435864719a25744475486b916224ec1a0806f00461a9c038806d07ce345c34486190cb252e4b48861d05420ec443788f911e223ac323886a90df008c038806d07ce009400b94b92d22187413480df019e0d4c4cd82531ec239746538f6690d71a643d2485380de01b41ab8675198d008e01194b8909b1b1cb4142a39ee23a6a011c023109a01c403582a2909b008c1508621076903761ac8d7a80470a846f8802300d601b40b483b51b3204ac490884d01ba11649a78691127621ec429834112e6226444088a10ad2) (ReplayFast.packedGroup 6 0x48c6b248c0ea45f570437445cd8d22173242bc63d0c7e1704266405590e20154211414da45e161c42b814c97f333fc04a842517f200d2915cbe119ca27ea90dd3d72435489633991aea3e713dc196437f80b247ca1afc35f07d20dfa910cc250ca22cb290fc533161d486e2128de686a3042c1a85217879e102490ac3cf03da0f52908d34b247a18ea147c0e7051d483e28d86832b95482e0f287b48c57170c3154351ac820d428d6d20f241646b2907d0531a72125c82b520dac3e5232905c499092634ea39ac6710e6935a62dd8d6927261902901d2dd251a07cc2ab462b884a18ac04a8cfea3f7526c8f9d605016603448a651dd8312144c265855aa3af039ca5f510b820a140a31acbd117de0fa45d9462b884a18d431580d92215471e226848106593b1e7638300a38319243238c22a37f161c2d248658d0e219439d51b58db21b028d7c691298946b669f849520b9469e8ee8c3aa33f0394196519986660022885c5c119fe442c3325021ab26155a79fc6c917a52c4632586490c8e2c4277fce8f20460de47d5496d864625b26a3cd472ced37de4c9832c995f501c7144cad995a0a446574d5da13641ec24c8d5890ab357479f8df510aa3bfa18ec293063909e66fb8279061e40828c8c5692a0926664cc904aa2db45b4820518fa1fe4e64995518ba55e1c3c38e4cef8db633ba8c4c30f001945fe00f848aa2fb002431e5179a1fe17ec99544c7898e18ea083c1072cf53d3667f90e5001217048854cff8c7a18fc04b842499af335c8da8cff052a3d9a66bcf9d19ae3d3221acc170869439e60290e7181141ce07982069a8f41cc6a34d3589d2169a4ccd3ed1a691c3634386830e19099e4cc802104cd45d608592d0a2e740cc9f58d2ea2db34bc24b90328a3b1a2c28e516b8212140a608c46d027a4ce2506cc110ac628328a7d3b9232e48bc2d24a198aca15842b48a1896bf083c2ff49d993b215a45af4be197c215a42b089c297c327042b18b0c93fb1a64a9685630ac228324fdc9fd17c2158c4fd48d5827223528a4d36d12622432892d1252d1d16863578825104e1ffc2d05145812a02449e5513f877a06846d451278c921facb0b95690cda44d418981d522d94496130894ea22b02540488306a1fb091c45249fd8ad215844fe50ef8a622c2a4a9d3d712a5437648b92d7061127664ea856113b119fe285867ea1b31b7c86a4d4b87d20ef40cd8d4aa1af15a46db50c18aa207bc8ba50b5a16a42f636990b987ba255a46ac21907c6072c05688d5262942d610c8139266a0714290936708da55b4b2650a580b64f9a850c25329c12be619e8af8a13b04f409b88fe969f09cc5a75093852a3f92846c567237928c651892eb049e2b2a841c56921954206245907d889e1462436c0ed10d92dde1ef8b76918303b446043b98ce20ee2229c4ef08a533169eb8cc49b3b1b748e340cf83da033a087c3db021d0e560458d9c82430e54090447388e618f22d0c6910b414136031917ea06b045495d490f8122243a436c04510d91fa60ed87e89083191c86646cb8c3621021dcc6cb077115d60ea85749d9f03dcb67445388a65bba13dc29304f52556b2e94809217255448548718caa3b3a18ec31d10e119fe349867e802b023c00a47318d921cc2269c65109a523deab988f6a05350ec56e4b5f8ac62d7a4b2c68312c9401610781c49ff719640114ff78a2e1a32778cef11fc7157c2b18a209f9f3f3caa04fd382720e7a513cc250ad2289a7e8c6d10da60c027e7c1390dba44948708c789ee306249a8435585ea0d5260bc16f1e765bb2507ca0f0ad2305a54fc9bb0ad22a7a79dc171022e05ba79cc1ed2301396e345868512da396a79bc73b0f63146c3d88946971346cca708b889e671a6ca774f31962a15945934f2997a215945e34be597ca0fa45e34f259e4a159c2b48b9e937326e454e856713651c36ac6870c98bf0f6462f4f2593ca15944f44e999d320c0278dc0fb06093c668a5955a9dfb04ac28d4ef7941615a45fe4eeba45e16a250dcae70a31283e50d8561141d305e2b18c169dc71b5410c8f252c42072a76ac05700b6072a753c4671d4d3aee36e90d29d5b1cec6c543a387ce0e8a755c0e7091d3aa606992bc9d4f16cc2368dac9d4713dc2d14df39be63bf40ce8f3c85074efc1414ea188d255020a6c14d07413a6ead0913e9d33536c1824e978ada310a748c0d501ca089a662d137198a4d3a746c46511753a161f0950085970b2c1c14e5782d605bc724c04f296537fe0cf8efc9bf3289c596809f184937c61f081ca9bcf14343464de382d20e240b84dd596ce15945bc4dad8e7624326cfc46b097636660278520874748ac1d143ff87fa0ffc07448a1958e22822dec5bf0b79365e2c281ef0ab516f634385bd1b17251c28d4d778a1e35da6bdc30122d60c12563cac70a35345e27384509a270d841f994a329bd33a6364950499cf11ac98f4cc78272379a3abc6510ead0b8e1f982e2998b11944a34ca786ca59ca63bc649109931b6142966098cf16ec4864a07826e00d2501c3db2d1928065038a011405318619a83ea98bf236c47b4c5b856e0f4a626c5691b512fe6265863a9797303c492cc0b16ba191c6688a9684eb087c492827518d92eee6d48824971f198433180e88c1f2a445c78a910c1e2eea548cbbd07d22e721e6c3cd25d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2814a65414f8d5609e40fe86570bce1acc412864910561ee43bc845900461a6ca70814f07d507f601181a104f20f7c56489db03fa2ce459d8b37216e14cc41287c70cae04be3558649285e0cd409741fd96ce09e4564869b13b6008c0d086490d56195c35788250f8e0f7c0fdcc61025f0c241808099122e4abc26a93ef196d008e13c843705822b240d0840d025e14cc3598023105620b4531888b135a221c37887f70c92585cab487eb0cda07ec0fe84e32a9104be4dc80b7151e192452540238d361abc41586f104f2008c21b8657159206840978335069219b434d86af105a1fdc412877909fa26e46c78649136639dc13685990e0e4be42158ddc825f1a6c357882d0fee20ac37888250ef2008c56484fd04f210dc4dc865703420f7c18483010132245c14f85930c0e26cc44d866d0cce363c09794cb0b3203dc89a831318aa07ec82646078d361abc41287c7137209b422c84d48b2720b43fb88250f0e1de41ac8d8f0c9226cc913859914e2066c1df4437959226e43478a65153a1a6c357882504da28e453a86491b51008e56489b904f20b040d0840d2c9e294c43f88831356291452686b30d3620b43fb961703f607f4359882d0fee1924a178773004509e65648279086e0cd434785930a6602dc50286072bce2e5a303c533140a02dc5418db68b272b2427e8a0d04f210dc3af83350b26181c5728b9f13d2092c04f8dba8c0f1a6c35788250ef2554c62689c48b2729844548b3a84f32b245b48a0d0c0e2b2413c8a0c886f283456484370b26181c63a89c5938a14cc05b8a051b6e2b824e2c9c515ca2c3c2b4869b280a36dc09586c7226e2c7263acac909fa0cf41258f648c0f13f435988250ef231d43038c95191a46f2303c9c515ca2c3c2b48c952995164e27e868f13b609e4303833d159a14cc56a443795922a0c5068aad0d5650dc313826d08da0f0c8c58cd70d6635d4042816502c6209406980d101aa44dc3bc899326564a0c8df8f5924c610dcb138592991b3c9434d908c98eb092caa98f2514f93136324864b161d09e63598aad13b620ac3dc84fd04f246f413684590ce20fac0a78c7496c3566c56a4aad8c92192c5674a618c922d82506cac9246613f44dc8a0d14961b1c3388679016e450c0958c95226e14cc5564a4ba37a36dc532853314c128369198a5314964c343e38d7314192b7e7ba8d31052e3fba564c86f034231bc6ce84e90a02042c07f8ccf0342367463784e90a02041463c812b04da194c22c86e716d22b2468483eb228650141ad8a5d067a2b7a564c68f28ee1abc1f588250f8e283419e89bf159e31345644b698c92192c58a4b578d9229ea506ca4d1456420c4d54a01941a14c45004a838c92192c90f8b0493831b1c54180b690b713ac27b93329023216c2998b568b2719244e04473856e11ca0d0c59304da068451c94371dbe1aac2348467076a462c5b4913724ce100c35586270bd2204415a894690233e8c1608c8d1fb649b44084daf856a38f494186610999369e985860f08ea2f526b8c4fd2081323648b92d705fd164e0d0826d08ce16d47698edf0b2600bc75645938d560684a1b8d0923160ed45b4850d04da119c2da8ed31472100c76f80351b5e0d5c89b812b2406369c2c98b4096d309b42338d7104da119c2da81a11da60ad45accedf1d5928e643880590845216e5b4853116b109e605b8a05237906865e394372316216c1a686ab076a187413685b51dbe119c0d08cf5215e575c51c910b226e251c8779266834309b423684670f1a2f1ca1b834d0d560ed430e85b51dbe2a5c0d0853104f243bc75642798806499c6ec8a3683431aac5e3943723161acc41287870ef209b4236878d069a0ed42f4868f1eea32347d681a11fde377c11591bf008609e251ccf6d1f460a447f2485b978e50dc1a6918b0d560ed430e826d08b2216c67a90af00a603544c98a390dbe4cac32991bf07ca1b5a8dfc26d08ce50dc2da8edf115a43bc39d85f2947350dc5e3826d0c3a462c35583b5069a116442d8cf5215e035406890e1044646fa42dc68f069a2a8c52189bd1472216a885c6ab0d6620943c38779076a09b42da8edf08ce11b475681a121df0d9c93d50a99546213455841e5849622920b6c17102da07940a84a838a6630e251cc6c718f62a0c51c50258c9619248778b04978f50dc13686ab22150b5685481230fd50686201826d0f1a32347ba8ddf204a2bcc4f782c905aa027c5b391bd17462f1c6c781a1260936be8c58daea50b17ec871932a97f302ac0568b8f17f149eea1b918b0ea149b6b2a8f6ca4cf4c2c298860ea4c7192c3248aee8e97084c9e981f30e95467615a847296032c048ce4245848a1a327a0c0950122033406c8f40848b091439d52619d524ad292dc70b1d7a16aa685d2691a160a4468f43cd8b760f32580c34116010b6616c95c72b010b6e19e82daa4b336240c8435580ae0d5260ec64918392a6e54d95c296030cf45804d5f8c92357a92bc4bd250520663478818a4a745e431452498c96191c51e52478c3a45e2922c24f235d490e329932b078a5a2487f471986821c6291ec6870c7548ee329828b23160bba91bd43704da442e2348626a11b4234a93856513812a6e2af8565153528be19f8a2e896f12cc25b84e5221548d63258649162548ce325864914690dfeb02837f2265) (ReplayFast.packedGroup 6 0x3f448747639b522d0a3abc52f15a1181e12781e489ab15a45dd441586b20d6c52e41fd867a1d5a05ad5ed1c1502be30384d50c8e1c2c26a860703fa02d43b183df0c8e1a3c05786c919a22ae42b28e0328ba1f2c3788414815f135430381fd016a1d8c1dc83df0caa29ec7948253119a04ac3b9842b1ee63de405784fc8ee7195486a928106020c2415a8099015a21e422c894e8ec707f426a8607142a191c3b18d6119a21b2455c947515551d8e02a80b48e17334455144d5816a008c0fe8c412a1e35bc26a8bd30d9251d461844d58772015220ac65521aa4a0433685650fd60cd432c83091c7a0264056898509aa1cec25e84590c76147c09b8424877319549138423082a024405683b911b645ec3448425030a4cba02ac2b710e228e402a801b003e4ce4383868924b24cba383c0c722f61332303cb670c0e07f45bc8565033223f4480840d29122dbc357852f105620b437887f7224d181e0118b7f16ce02d44f081fd16f215a432687070c0e2d22383c6c928ea2dba303ce05244e51dc63042e3875a0b8a213d4891c150ee615b810f1e8e280c278899a83fb578c05a41078cb2280a05ac023016a041c5888ce119a2290a083c023016a2c4452d8b6720a2041c5bc856503cb0ee49128e0a820f041c01180b514b641441dc8b6716221a3c4f08569220a15a41dc85c90ce6382a05ac1e5084e008c5968b7f157e092c5888a27016a310453e852f186102d601181e51bf22cb45bf8abf049602d41d68db4816b1e3475e870b19a602d499c81fc874716ec6f341e580460e8c011870703ca2c4482887630c0e20ac378875e8ec70ee4798840b15b907960f283a28ebf0cf433647078e0e008c1d147078ebe414401181070ec61c1c1dc87730c1646444f04773904a181a3b1c10720a20ee458889cb15d6435c58a475f804607965bf8bb503ca2cb2383cce116cd181e3578ce128ed0eee19e82e08747290c55f8ce114b509d64f0809f16cd08ee870812f82c61482083c13904ea31e457681632cc9008e0118107178e04bc2d9823b1e8209e62d98ed308ce0e7c6d78ea6825f2f1c0978278873f4f5c286890c857308648a781ca84f3008c5e386a70b66041c32994371dbe09b4753846d22f200bc15c8363050a47543a8921b1fee1964330963b04f240941d1839f07762f844fd89fd12d50e8e40c8e0b0d32466a13ccbc70b66008c1368edf1d4e0d8c142875108da1a9c017921b2c76041ca1b917923aa198432c814d053e3fdc32982b9069a1acc412882b104e1de43c386f1074646f413c922b077723944ab914f1fad0e8e556923324c6335c1d183ba8bc70d0451742798d1e46f45df8b7104f2589c54d45938af2132498d449d9a6a16aa21bc6c7163d10be2a6863a885b49a46858cfa874b1a1c1d24281920e537c9df8280884f0eb409c82171d0a2bb40b8439faac60e7c60442d5803604f4b024281a9420e820fec6dd1dd505361b187d8820f008c32994371dbe09b42da814d08ce11b445883ad05024b5c0fe8bc70d4e36b47fb8daf020e05c20fec3ad03fa109cb354281804609b4234814d0b6a119c76f846d11620a04a1b86ab0d1e0fec0fe89c1178e1a9c6d692531fee00bc8ea8daf050a1d4432c8a8305aa4f3c50c8a00873f14c461741fd8a1a07f44aa902085ab0f848fd428184da11a40a68d71075a008a0fec3d907e6241c15e890a83430a048be414d84da50dc01186ab075a16d42368edf08ce22c432986e711de11a436e86270d4e36b46f39243050a19840a687628047008c13681fd03410a862b2933e834311a422c82a1176606845d142a197361aca13cc39f0aca157c586402383fa09b422c80230d361abc55c81a1154507ee11d909d2d1d008e0fd869b00461aac347943704da462c22c84690c4e42d43578825104e1de4aa98279250a0b541508a83073e14cc0d08b04873f2c744268b0e85ab50dc355826d08d2189c23684671dbe36bc45d42a18b6a0e7c0a48b0f1ff6186213cc6ab004642d4a1b826d08d2189c8c58edf0ca610b41f182a121ba1b7c20a827902720b52216c1fb0d361abc41287792aa609b401190b508b22c9c1cfc1a116290b561f18df1073e583c0c38bf9171e38f213cc42f085a33d2097c469025d07f685a802283f71a6c01186ab0ca607ec85a86af21b209b42348023216a13f4a1b918b155a20440fe8b6083f709b432980231d7611a4408869b0046194c1368ebb0d5e11a427e9437231607ec5bc81fd90561ee41368459034212745aa41fb8d36194c357826d1d7611645308b67034320ac37888250f8e0b520a7c6490cd9008e4378022825f18742f14023959204bc5cd812f1592008c610853317f9008e34d86af104a1de413c81fd00462b24324814f0d361abc41287c70cae06841ef86ab03f5053ea8b8a18825f09e432b81a107be1aac2f3846d1d8e4abc22c8ac909fa07f401186b3104a20ac41687790f721fdc09784371e4a2e7c5cb89e5056e2e14428814f236510de09782790cae06841ef86ab0bce11b476392af159207f421b8022893b1274a178297052a3d2a21bcbfd0d6620943bc94e110561ee435586570bce116427e849d052e0a4c7d5842b1f35053e2cc849d03460a5c1498dc31d7e3e6a097c6b3104a1f1c13c865703420f7c0118ac9029e3c94097414f8c9207f4564814f016e)) (q (ReplayFast.packedGroup 6 0x325480a8def1f92324c5a6471199ba3e0a321c50d1a6a14843ca90df0d061b6485f8687248213bc7518711255e190a3cac683217e451c34388591dca351c3ca80e709d653fa6a3d14719b12bf6543833d15f934d62e5800f8a1e1a0c34383930c36556c288868b0d7a1484368800f2371172e04a80972506036c28692410b96451c36c87950b45172e2e58d812a821b4c92880189a6304048744d1596ba46cc5de4d0ba2a24beca9284cc99f7098412f803484eb09d456e43d7915a0f5a667d00f1a9e0a547e24cc596c6402a560c68d2202049448c42779ee634bc7d59033208e0a4c560404384560a44021830f04ed2d3611580430522373a4e1c9c325d62d341258afc997b0c1c1848cbb86425032500cffd1f6e0a5469f48898da61b441a691d911120c1a1bfd1370a361484288837e938b3e244e2497f940225fa64cd1a7186110866ae84211a8d3236323922e990333242c34c7f9dfa440a63ad32f0d12031a630d2830bee4e4a626c6930496503a61bc2470e6125a64b4911298471a4ca074be1827242f410c81ca977f33649ba42838bf64e620d0d3bf03420a0a5ddd1b3173f091c01143c987924de226fc2510f5a14a426f93f321092e6e80e8b63a01a3a1c2918e7e911f223c5b18b9b0522342c2938cbc973733ec2938cba96c749a414b82952659223e5b185271cba223c65f42a39cbe0a8a5cbd385064a473217bc2f7069916a62288d170b512be66ae8d171a8d2a0657c8a37067e2a0257cc34115f10b6619d82d89723039c9004b85a55e510c17f492f925e13325b1cd0b1ec12d8603180691a592d5627184e1206d2d2e27586649687194c53a4b3b8a2e12d2388c4f70e212ce61a0833f147916a627985a8966f2b3c5648518804f009c763414d85660532593c61d24462334a00932a963b0c1c013c02706112bae9df9633079d2b8628c8467128d2b3e32b85b904be1792564c6871da61cea547cf1b1d3127ee88089fa95073ab439d84670a3129fe35291b494fb15a46114a758b6a45f252ec50d14b929866408c7e94bb5434aaa42c985923f52529c64b27865672528c6c7185911fe23f91530bbd24ce2768932949715f434980c9193128c63498a54945f59047a64a278c463daa506c34d14190ae685e964b057128662858192941b18a47b5417d8ace157c0be428185021a9c6894a0184a6093c566409d8afe1a9436986d1013a146c2908cd90a221a2c39d891f00b2014c1848307004e05c2165c6a505960e8221dc6d10daa10ea28fc13d13a6147a24dc45d093638024fec361260d27ee1208ec693eb48c462549c9988a159461447fd8d221ff2469c2591392572446949e98336477a4f2cb8f0c21234e34888d29393193c88349c586c245224e1c5c51461270632a95412c964c542358687233a1cea16ac0ad05a926de68a86410cc258da47cce8d11f10ae6aa0813908d60ae23c8c7790f0e1e424d9c2bd242d266e0c283d492d747cc31d493fabd6141a469c6e911a646ba487c1852a65242e15e917c91fb091c72648cd8906471a454c89f0f3122560578247112a22a446686471a9a4332466c64d1a124332454c6730cf6468244ac0af048e151c32394770d5e20943ff8894913f00cca47489babbe236a44ad5dd0b9d1e463c287912bc11c2e38588ea911712ac28c487f84ca02ba428c64f24891d8e83085eb1f751d4615b92168e170af447b46f3856e018433192168c0f1b1c55845478a8e02d41238e248a8f2d9c05a82470c9a425c32680b5048e10440f240b5804610dc05a8c24886f02d40118a27004602d43248c310d32382c3638b7f0a8e04ac21b45ef86ce1d422d0c46b0a4113561398b7a886f44dc61d44278cb617ba1d1c50d12e2331205ac0b5070b191c3858b6681fb4c1c8a09226816b03f405a864d070a15a42b0841119c2109c76c836100aa270c4e486a70745109e67085610ad2116402a934f13850e1605a84270c9a01542d084590a8e04ac99c8ce1086e0e12213c64d0b42116421386c7269e2dd205ac4d50c9a425c05a8569004630da05ac64d19a216842a3845902564ce4b1d80b489ab19345a484110d92109a208c56913c10e1667091551c1503f643f80fd13ea13545b340fd8de6135443f80af070a1a6c3578825105e1de43d190a10ec6181c211922701fa0cd48fb88710821181e56788510c0d1d8e011868f0fb21d8a1c2c3851671221e2a090e28de7135443f80af17221a6c5a586f32141135626a85690c9a21fc66889e089ab193443f81e519a2193426a805520a121fe43f8a630d3602bc53f89b30d1e1abc4128787110e29346709405146a015489f8a70910f21fc531869b015e29fc35788250f0e26cc0119249149a501402a8d4b14e121fe43f88870ad215844d689b70d365454a02488790fe19342d095c90a8d21fe43f8569135521fe32685a108b229146db86c7269e2942438c3e71405168634785a10ce619c475a44d58d1e2d24a3b89e109aa1aba421c3611bcd1cd6299864d1086117439a47d98c8e1f621e6c65907992146327864d159d151e2a38d788fb319245b147518b861d422fbc6530fb105362df814c88a71a1c2294393872617da15fc3e3057d06b62b181ac85a71b34169484f8d92227a283c84f0a0d20660eb90c48fb3039c8c1447b82be11ea3dcc0d5127d033e44a80ce8ee7) (q (ReplayFast.packedGroup 6 0x3e92052c6fd0e8e1be438286f70e56041468381091e2203fc6e0810b1f2a03ac06980a51c36068c71f92ed040623047a282c1081e3e3c9c982351f460edc9b2924b1da102960fc80a48507259c76841f98df21c1437b876101423ecc0828d0702123c4407f8dc102163e5406886371f1e0c3446082c5033206741548ed1076e3cec0c740a58df21c140828d0701fe37040858f951f5207e47d380a5094a127cb058fa5099e4b9c230941f05820b142e28f45214a3e3a052cfa903f202947d341f99f5a1bdc3d680a11f660414683806301fe370404481091e22042c7ca84d911c25abc76785230bd23e8c9448fae814b3ea437e87470df21c140508fb3020a341c0848f1101fe37040858f95014a07e42c49073067e4b9c7728fa4814b582415680a51f4907e67d680a11f664e641418c010c121b0c549852f1529029619e92e681433eb42248fa502163e5418981051a0e018c07f8dc1007202240848f1101d6126453786f701423ebc27181d50ff10286075810b020a03fc6e081091e2211247d28d070072126453781f90dfa1d1c37c87050df6018c7ca80d501a60294768819d039e21b446080a1040618344c08fa91f1e0b042078e1b09c215349c98fa300b63e9c1e386390c624f9c2268979107e177a052c6f90e0a1bdc2248fa502163e5418981051a0e018c07f8dc1007202240848f1101d60d1476787f91f460744734811f0146133c7d48551108e065c0cc88c107963e3a051c0a501460b140cc939f1f1d0d1627084dd1f4e24a47d441f98dfe1dd437c87050df63e541898d0700c633d47a28e3f283e48fc1678e1b099e06640ce83451f523b440fc81191302259c2718fae8893042c7ca8313020a341c03180ff1b8200e404481091e2203ac7728fa709c23eb424b8a6f0dee1be437f8ecf0ff21c143ba8fa3039e07447688e6902423d1491f82cf03f233d41a24121820a04240b8811f020a042406880cd279204841ce891f089208e4001479585de56223c4d4fd288d12fe25f94468e5f1a94afb4713902a42ca388c6a30d7919860e987f88a7b590474c4507831205fc98c43f9a1ca3a621f9c655260e0adc344917c8777192caa9824b0efa1dbc1dd43ed853e495c2a543a1a1b6225c66c9557125a44da1a7c0f322dd0ca63c48b8e85c73f2480a82951aa90a8e4478cd685030a8c64e42778a46124c43a87b30faa14f210dc5410af906462a287e881bf086c074407b80f6241c15e8e0501be02bca86826281bf241c15e832900f609dc2da86531c0a537c05792fb01be0644685919e81bf0f6410b80de84ef01ec702887e84430fb41fc40df9daa098a03dc90705760d848e88e0507e60eb41e082e300f6037c73584310502088426480e881bf0f641b083f3075a241c19482bd15d6244c98a8907057638141a7810b06c2474490483c12daa0b8c1f983d9057a0ca457583ad29be037c03d89dd244618dc89e83a1023e0a04283950d04ed0b8e1d683f305c501ee1f983d9120e0af41b0832915d60eb403d89131c0a25ac1968555241239ac1404329920e0fcc3538329075a344c73580071d09190e09e873a87db190c1f6953515b50ca62dd86a710850b8e3688329069e08841714643957a0fb459545cb8d1e172a0fac1f51101183e35195608b971b3ca7d8e0a8b2b3d4c51c826c882b16cc30d86a32ab6515c07383312226526215fc33d04e6340caa9416d913e1c1a064c2530ed21db489188012aba19eca15409dabae4a72032c5230a523aba013c0650c8634d42e581f70a1a0274928861f0da21b4c29083ef132a116423588311e6e3bc40648027046a2a3a064d63b0afa2c4433086910d9e1dfc0b680c91ad63b5c20a919313860dba0b6c691103e1fbc201816d15e621a476b416d84ca3df48c989c2813b1434321857d0a220194b2c8d350b96143c34586870d06165415f8e9113461144a4f95fb013a05b40ad81650c1e3264a3290668c1f3a44418963b0c1e091c17f92af13e2196477886910c8e4f3a307ce91293e58ec2be860f0192439c32388670816116438989f28c1f268cafd90670c1e27bc31a930b0a5a37f46ff8dee813b0ec404e466188060d342be8c9928ca1bcc7ff45958cc205b40b28d350c8607dc2ca85208cc334d403286430a1a1a2c34183b10afe1c44369847b132a13f4748845122d901963218d350b9614343418661076215fc361877b0da211ec04e85210e2213f48b682ad00c91c46132834d0afa439c7f88f7712fe1bca330c6610d0e4c3c29087110a1a1a1c928861f0da2524c87192e88e23190c69a81f708f6165627e834d0a1a15f422c85951932405c379cb3915f91656588850d0d22165406486f304a6173c72188070e5e2fa2379c50d0192181c54d88d32c211656132834d162215f480b86f30c0e2a6c7c2859502951bce6ab82971f0919862e58d350c861984379868b24a21b4c290846b0e76198c4d946f383ee14343798c0b17fa439c05b864d2a62165460446f38d221a4c5ad46619a6a190c28686f30cc21a443498a4b0a5a2daa330c49102da059428795590cb2190c2e58d350a1a17a434384fd1d66219c2fe946b177e1e54379852d14a21c1c33186611622199c47288151de22032379c49102da34d428795590c8613f4345871107b61bca0b6c51108f605b2388c16504ca052c38847958e22) (ReplayFast.packedGroup 6 0x39a47d582091f523e9c26c80071e22013c70d8ae7036a3b440eb800b1f2a4384683803b01ea3eb424b852700f2050c37b400b95ce016417c92be800f3eac7d680071f4a08247d4804f1c36137c00a8ed1011e136c0ea800b0a06341c32e80410a8252840cb8fb107ba07dc9fe81ca808308247d4808f000e3e9426f84db03aa002c7d685031a0e163405e87d101861244020853681873eb405e87d1009e386c1048fa909be001c7d280151da21634050865d018614dc24993951f4d030e0f5856b0412148c9b38fa709ce49dc246844f26da155416640bd84123ea404780071f4a137c26d81d50016140c68380a10f5a1f9c43a85751f4e01049ca40158226066c2a293810e361572005c4df0142002c00a8d07008202f42c08fa6817b045c26f4041894e010200ac00b09be00540d98041822e3e9a00ac007009e3e9426f80151f4e5bec93b4015817a0c2c1048fa909b64b8c2f48b4b0189002e05e804f1c36001c7d2804904123ea40208e690016341c00a80c31f4e1afc0f340c3861602842739277091a00b49588fb11f4617ec18f8fb2802b013c70d80071f4a012426f849100f21bf43ea8fad0b1a14da005c2091f52001c7d2844109be002c24884a71f4e19a47d6400b808239a40908f950616001c7d2804f1c36002c0898ed1012607ac40d8fa71802124c7d6400b808239a40908f9521d63d1406180bd000e3e9426f81d504123ea40278e1b0142002c7c78d45063208b47d18fb3002a49340968747012602442c489e30409002e0208e6902423e5418580071f4a137c0278e1b012a002c7d9831f1f4607c440d8fa7032204747d64191809e386c0cc81a30dc23702005c2091f52137c26d804f1c36002c09681eb0b123b440cd819082430284188830d06263e8c7c78fb3012a4932020c0071f4a013c70d84df2a9e048468380411b82245c0278e1b022208247d484db0922129c2308fa68243443c37e91870e8a02f4185804f1c36001c7d2804909be0754050807300f23f0c35f849109ce14142c486ff040d001e26f81d5009e386c33080071cd20484aa79187221e1d1437e834f061602f4101840d21c2341c19b8fc2824314a40904007a1c21c1476881f7000e0d3e1048fa908be438468380630922198426f84db03aa023c1a7858909f9001e08f81eb0126013c050830b01d213ac7d98313063e0c647ca8fa31f1e4ad49cf83e1000e072a382cd0701e6013c70d80630cc208247d484df09b60754047854522ca1574392872b01961d0418582030dff103419bc337256a3e5222fcfad0cc2137c0ea804f1c36163422f803b0df729bc8d494508cc3013c70d819903462b9c6e0465d809e07dc0b5450380c61264079915b0505137e0fb804f02e23ebc7d584e901423ec4258850088ef365c2be4461a10a14a439487b7252111262ce85028413013c7d594450a41079e7088078837b238c31d4041809e386c08881a300821c7caa74037839e022c03484e1006d054e2a090da823b21d4acc9380822f148c7d6404f837a045c08e8fa7009e39a40f3934f02a616940f9840483cf04747d384e703ce444c08e8fa7022e41f20f3c11d1f4e06ce2528fb0809f045c7d28fad0142013c248849903cd013e09f811d1f4e045c0de804f0366341c28c86830d165b2c2d284f308a212a47d841b380e605ba027c1bd009e3ebc2ce8faa809f013c7688fad037a1624292820921f1013e08b804f269e06ca027c4491f5e3eb4292811d1f4e045c7d281bd0b12028478885a5009e341c14186fd0faa14da027c04f23f9112608b813925b61462141c03f14dd047608b8fa51f5a04e40de85890926146408e84491cd2149c62987d10f5a094426f88e10e923ebc1418fa8889306f408b934f1f4a3eb424981390b1202840a994a11e223b440aa8d07007e03cc03c86fd0e8e23d422441f993fe23d208bcfad027206f42c480a108c23e9c0348fab15ce370404481171f52136423b81f91a0e263407683450dee1bf429185270e8e3ebc73484e90b3a07cc788920d11ea3b44049935701d20ffc18586611f4507e623b84611f4e3eac7d684ad02aa07e4734447788c23e9c7d58fad092e117a08bcfab08c23e9c7d690e11a0e125c7d590e11a0e04e45738dc108c23e9c4c686fd0e8e1f547d68139037a162462985371cd2148c08b81531f5e259c76888f51e2111867728faa88bf438468341438f5a094423b8011028511262438dc083cf079c68341bd837a3eaa1e3c46918ad06f605081bd1f4a0f1c93590f31f5e3e9c7d684930a4630021e3c1bd1f4a0f1c7d48441014212447d68139090e370402284cf08be1e9c3d587ad0e02263468384a702aa3e9c8388e68878f02841e341bd814206f41e3c4e50a0506f627e84ad1a0e124405089111f4e3eb47d481bd1f5e13a428141bd8886148c33483451e2206f46e04345892e0aa2156c4970a4e0aa6708898c83f3149c60041219dca3e9a062c65d1f65029670688a8814715044c940a19f5603ac08580ff020a3704683803901423ecc05180791aca0294b1a40a381423ecc0828d0701463eb4052c499092e3e947d882ad1f4d028e37c87050dee1d840508fb3020a341c07f8dc100720424788810b1f2a03ac05280c503aa074c0e781d11f5e3e8c7688e6907024b74b43811f108e0edc7c780a31f524dbc2678f450242)))) (q (q (ReplayFast.packedGroup 6 0x293c1278ad08023002ca5d8265069a1bcc00a80410c4618a42f4801100260ed41bb80771e0605840ad81651c2a3974679803b0a4e3d8425085208077044401d8491028a443c37e8079017602fc9d191e7094a3d8203bd4bb0016010431480110de6270c20b879b0f3a209c35786710cea1a6403e80770296488420b879b101a0ae489b8a0e80fb1de403e40138de609941a68f5b1e2e270c20b879b0f3a1de441386af0cea1a64009807d82560dc45b5401398f609947ad8013029601de89b8b112a762032009c265043202d2008c0410c52124431185e9002a1bcc0058265069a01dc03e80a1076a030c67980c914de1bdc37c91770f52004472e838d02ae0e247a18e151eba0c6c13f801323c60312008c49114de1be43d486f704a246aca0180111ec212842318f5e819300fc062cf5f09563d92061c0c3049a28f412b8a548187124405081f70bd2030c0b4838d071203140798a6f04f61be470c87a91f3612ac2528f9723c23e62062ccb11a0a346c115831b04fe1d3c3d48d23092212ac2528d1d23c2347a061c0c301d603bc079887d1945030e24880a102ae17a406180c5019232fc6948d1f0bfa500c2938d050e4e1ca4115915f0f6e50c413f40c98bd229bc13d86f704a203242fe901128063a2a064ce6728063e62062c5e90bf6180c694827b1f41030e24880a102ae17a40618cbf03a2444468f84a51a45030e0ab84910bd229bc13d86f704a2030c06480c5094a180c7cd40c989c2500c9718e7c818b29bc37c87a90dee09448018e7f230a46aa061c49102ae12ac250900904a21eb432c85e92d5e500c7408097088e47544a340a183ee17a41328f5b02de05c468c803d01e629bc13d86f7000e1eb42fe86031fea3fa423e84e108f25abc29192e3087a3fac7f88fe7012e04ec9068517127501f60fb826506ee1a6c1da86af1eb605c441589c302561bc406e90b315ad01de02086290de60d342588fed008218a4023c4af025d0106379800b04ca0d347b58ff3190e270c1da8377008e0284020807d1d12030c0b180771c41030e1328ff300fa07dc0b480bd827202d203ec38d02ba32da03bc24d03ee17a4a5d813f022220a40b487210e4e01cc8b1915f00ee02f4357807d10562b5c3ae82490dde0a6c18d827e817b1a6499f864b162d01061bb8c871fe609947b58a3d14aa492412b80411a4e058c0ae8e211d120444414872122c62a9c34c8e0b00ef0694099404183ee0ddc7f9807301e6010403b81691d121bdc09581d104a2326c0a0869906ba450a050c34d0de6002c1328f6b1386105c3ce88270d5e1a643cf86f121662c5a023c2651ed6011c20b879d104e1abc34b8b292b6a2dea023c377008e028455d9249017902861328f6b01422ca41258b7a81433fcc69381631c42057474488290e42458c08882651ed6321c34b807d25de2bb46eb407d8c964adc0d28e0a808f07dc7f982651ed601cc03180f3008205a4744812b03a2011c1378387277e40047ec808d062e01f40508ad716f6192c05ec69707d50286116824b16521a5ca74914310561d4c33d8803084d01f655d9249107a1a5c32d87a4808f01cc65b8f9f157650d434b86ee80830ddc1c683891f3e55ac80040158de6002c588942e80170d341328b01044228345138e472976002c0208b01069a0054580804715b62904027c87b117d011e580834d1eb60ed40238b510c1622fa023c04f008e2962027cf670b120ddc24885e9009e158c29f87d722be01f41d18b7280fb182c0648759124e0a62027c0470572277a023c60b0e250106580826504420d34506800b1c8e52ec00a8a7d0572289200acc73267d002e1a68265160208847ad8a0d076a31cc5138e472976005440f800b0de22cac3af8abc802b0e8c60c400b869a0994580822118e6391ca5d881f0816002c37890b315b5002e5458b511ad62fc2003c00b000e06cc7d5400b9f56001c0509394800f001c788800b02b23e9c6838015092e3eb200ac04f1c3600ec7d58041033200541048fa91f4e110c03480071e22023c15488e10cbe37043db9163036a1c04768807d2c02044c07a86e302623e5412492bf1e8a015c17c40419f5600540038f11001608247d48fa70886013c70d80a102b2341c01d8fad068a125c6e088e10cbe2b9c3d987a91f4a1f5439b853b29b610da00ac0071e223e9c0278fad0a463ebc7d5913721bd002e7d38e69002a002c1048fa91f4e110c26c80c504123ea47d38e69001602f4470849108861364020804f1c360444034808f014205143a48d5306ee3b447d1922d1e8a011c26187c10dca08b48d88f8e817b08247d4844309b2506a020ce691f4e08247d4804f1c36341c01d80bd0186010447040c3809e386c0058e69022208247d48fa7088613642488fab01863ebc84280c5a82e1c82061c007249e3c4205ece691f4e00562938fac8017013c70d8e69022208247d48fa709b2001c78880a11f56002c7d284cf1b82005435f84611f5e13a422440418f661edc88787010dd658e200ac04f1c3604441048fa909b2001c788804d25be24240cc8ed11f5a075c24985272702050c38b400b9cd23eac7d380071e2202840058dc1002a341c25690f51f5e077c00a8d071f5a149c256804f1c3608247d484d900d20284b1c91871f624b5c7ca8501130213ac7d9401584123ea41568fac8017) (ReplayFast.packedGroup 6 0x1d9c392903502fa1fd231fc63f11ba2464211463f856e19540878c751e7218fa16ac6870a221434287861d0e0e0b5401a46618fbe198485546e18a8e225435fc6ab059919a62a38669112a19fe2e286738d56002a334c3e31b022702330c173097a31d232fc655001505160a28ce12bd1051641586f1104a33846ea8b6719d2053c5a4833f028a2d4a32ec6f1216504a61ee850d23ba0624094851f1159196e2f58b4c812b025404b80d901b64f72321c61d04d118ae222951c861347bc184461d8066178632a85c30bc1182e04a85be8bc30ad42df45cd806a22b466f45c1aa1609a22dfc63d2be619022dbc6cf22061dfc1ad837514f2092c578458f80be014425a458b8b5e2142029c52100a628ca2c0cd571f960a5480b45759b1a149c6f4453d8b1a3e121ecc3d924f914de250927c8a071434903443b851a039c4b04433a55e510c18043d989e64a1c30f8e3a87671b1c33f43a784a61d32188cb33168d0a862ec862480270a840098b6a8543094c28142059d66454c6ae42038766081489e8b41040a080c36d86c50542188452d8b7f0b5e15d45bc831107c20f641ef89e116922b742b386c910a10c46101820514b609cc89e86db19de14f2150c205040633bc89e8b6f16ba0a8452d8273062215d45bc431188ea14b48c7923b1f810a86101820516de2d745bf857516f2126c5b342058866116410186db0d8a1b0434086850d0633bc89e8311074e18841508abf0c8e361c40287ef0f9615d498a8a15154626f4a2e838314f6081452143a7874e10cc36d86c525ae1b04341913d0a36057c21d84312a96456487443a78aea0c441ac8537074e085c2c0857519de10cc8a984fd22d9160605b8a0b1812159c88184358c922ff21d3c6db227a305ca46843508620f7c8fc43118db61b0434186c5227a0c4410186db227a2eac36283a70c422e7423a8cef0866454c5d9852d09fa421a1d3d13d176a080c89e8537074e29b22aec6170cd510ce36d944e854309cc003870f215a10cc36a863c851f122c2468033051d080e36d86c10d06080c28c4205a2f64c3c92f93068407163c2ae85370db61b14677913d040a1884255826508b20a845948ae9147e0d6410142a188b20a84534858115750a861258f72840b163c2ba855d0db61b14677913d22a618942ed82a117622ad4603820516450a8636d86c519de189439686db19de454c2c7855d0d2614dc89e85b7016e2c1c5ce8a970c960d6419e91030542162a2dbc6db0d8a176c2c7855d19de44f42db852d15862cbc1258f748b6f2ea45548b19040b0d6412582051ede125c7ba458b8ace434c508458186b209649ea45758db61b04341913d06221b122aeccef170114f60038433908a510c21945378db61b0409594268a531a44518450384962c5a275c5110a1e33ec01144df91ae32b414b82951c2510162028a6489b32a5c19e8af4898724dc69744bfab1628ea253c6cf0b9a1dfc725447d8b6a005c53a96bb0a7911e61a08d6b0c8e162c90e44738d2247d2231c9e91f7111862d790a104a6237a22fc33b049e12fa22ec7892b011126323845d1999110eb3688ba8883448c41388c706dd0be617c91b8887b19342b28714886f4c2c8d68c00884f186c88f440594be07fc4d643eb8da22c747eb42499dbe0922088d1d1022102fe1f180be879b1c3c3ca43c9a87e2e121d2c469166d0b561f182d487470f74487439b8d020e921c1c56907050a0e24c8282871316fc63641ed83da0f221c3c65517f10e0e32890ca86bb1954239434f8c964c4a1a5c5c111990cde2dd862a863f2b3c89243198db20c5e88c90bf26c2169c90684b121ee395c00d9472862308946ce8c6f158e43dc90642d18ace0b3c168954c860b0d84061859a85f3186c20a91510cae59b2166c65521b1072632181c885730f6c3a842ad8d3a522a154c6af104a20ac14dc76b04f71bc412bd0a703c23392126c26f079906a63238c1c834f039c26641a3849a193c12c833f05c21a4c0d38375034606a4add41a78efe1de4367879b034e50ea126c2590c9e1a4c3b687710ede448c3cf837506de50ec33c81a50d9d092606185948457192c5304209867a0cfc546420797224a92102c33d04963b34aae42038c8e094ca6b85ce83e30d0433641e784a60d0414e887b0eb1079687e802283af1de485041cd89424d3a0b7c46902dd06ceaa1951c83370d3463e419190ce4d3c202416f8c3a315a0acc61b0e21051603d88948287590491c4141ac7e178209fc5b70bc904ce6f58497195104c68498d2a825b403c7e28ea51e6a4184a118d4e82430d2c5228a2d04b2299a08ed0c7157e2cb41258b7e822f052c0ff89c28223236c86840ef87360e0a064cb8f00c103162a990ba818716d4063825f04c23b842658034817f02b418240bb9a6e0a547fa40a1ad2634da03ec6470932333203bc693039900ee32586930496294c0f090c8802b191c12987150cf245c2008c4a122a5002e00a803b0016004467080410c8e01dc33995af0b9101de32383ea80830cfc19e8a48807700540088647001600ec03b8041285e191c668875715a90106323804080ef099400580110c8e005401d94f100ee0ed47128acb15b20d0450682b9074626fc569856303c901de132800b00220054323803b069a3d6c020c341212e2b2a01dd0971455005686380108027)) (q (ReplayFast.packedGroup 6 0xd5c344837106ba51220e0c779000206ec3ee836f0cf619f433a8841037f022c0478959024a25ea0ddc595048e0dbc0dcc3570492166a0d7c6cd0a95060e0448183017106b63b580b9011202341a788d0832f022404692a0824b15842a540b9800202e4061c6af00021a644ba40b9927a02e44128125000222543e3808f0112030caf1898b130a25620b6c2470169030e4808125104a05b43bc80870b2a030c123955f0b3505b63c394610ef200044828b9f29c104a615b847c824b000444a812511a222f401188250ef2091ca7088b6824b04943258001112a20943b58089011a0b7c123812902da1dac325808d01120b7c123878728c2000444a87c70ef202d401183e1123624ac4ac8d8f03124c0c09581c5043e262a0b6c001004625ea094c001104e1a3c63b802312b104960008895104a23cc441864b0ed600045cf8124817324f4412876b01120234094888302da02e445b416d904a1f1c04780892bc62de44c288e6825320943c3946100f624d2092c089011a0b6a05cc64b067a0b72000c35f127a02e400088d8817322cc05c824b0b2e239a05cc19712021a4c19f8089011a0d3c3b7879f082e1db4891825506ea19e40d280b8800326940b689910db2000443b8125130e158c045808f011225d4285854b035a1f940fb873f035e04ac094416d800221dc1af81250116023c0448987127a07fc0d6850b12e904960cb89a506be24f409286d913224bfc0ff873d0f424d7c4594125824a24d41ed8001037205b44c841b9824a24d41ed8197134a52ac3e6856912c5065e000887682db1b5c0e787cc824b44dc0958124825316ac290851b15ce436c2d392db072902e6044808d02d900064d2835f0002264405c893d0252261ca298089011a157c46c89010d2605b63259454825305b40438128830702343b5834e82db02e4044808d127a236449a84bf120102e6b2580b902da060c0478089037237b20b6c18302da592c05c808921c606fc0cb8975037215d44c8946703761fc42c841bf8306592c05c808b011236840dcc975132215b44c34183ac9615f20b6c16d011e022405c808d056e37320b6c2b72c9602e46158181037205b40f691d7030506e6044808d0762371a0c1c92f22ba1a94ae9416d88463d4c501863302d904961008900817302e44c8812512c502e605c818307c6022c0468edb05e21b5c77486bb1df5060e4a086012c8902e69a186d1017206e40c18187015602b419b863b0c820ad44a6893e8373023c04481b91322519c0dd87c5130a258a0ddc987234644ac045808f011a152c9918934837302e49a186d1015a06140dbc337018d0496045808f0112261c4ba89850fc2477a05cc0b9268627740da81b9015a04942a9893f22021a9435b936702d504969a180b9037202b430e82ed0da2021c09289a10d4616ec4db8ac1129d04962f488650a3502e69a186d1010e030405c8990818302ac05685070302061415b92270192187419b8a2e8173021c9a189dd12821b440da81b9015a030405c89410da20d2c2658447032e12cc35d816a818306d40dc80ab015a030426581972c990306043934313ba250436880ad017302e47e880c1127e2e4426640c18156178471e818309920ca487240b9836a02b41f182b505ce0ac431c8035296a430c092868d0d6a1a9435186b7215a1d0c76b933a800350b41af87c3036e130410c84fb228e1b642c481990b4e22e40dd81b9000212c4256944c8003124400085510aee1154019854d1252046405c8089011a0b5c32986310c5a44b4a848ca11b623c3c6e8828b063a36fa000c0010182023c0448dab0df632920ddc4fb11721b540e58aed232e006c36c85a703de1efc0b441b78982451c36c94ab043a13e40db85a7037e06ec0f781c102d212c435e85870d02154419641c1823e1efa0dfc6d90b4e0f748a381bf03822bb48cb801b02d207cc3df41bf9342022c044808d1b260e5486786371b2236942f58d9b094a368a0dbc4f9010e52ac36c808b011202340df81b7041e364c1908d9511b20cfc49e421da9560f744d086d90116022404693610b4607a410e81bf036e364c1ca894d219e36946c885eb2446366a260c4c11201165e32886688983165ca5587cd098252ac37086530dd625642b0899712f51bae2e2899712c60224046899f0eda20042b089432b9e228a370c653118a265c2b088ca8983165c46c94ab0c8a130449186698cd21dc440e90b08cd30224046834e8b2f1b6485c44c1811602240469461225e1e2c125876f069e224a25fd4610f161dbc1a743bda2f60df632a82b711350d7e10189a484034cc4a3041cf8ace1594431417d8bfa58620a4c1cf03aa3bb20a2c5c50d5619a40be8bcb040205f42e286690d5622540a2854707c6360416a953919b2555c31f8bcb2ace1abc41287ff119e16b40a484c0828b05f43268145112a0d7c57d8ae50d361abc41586f10cda0d0425f435f82fa19a42e289250403159439a417d828a22542a3866903321b845828ae3161e1a6c357882510461e1c3c0817d040215ac98c8b0d0ada2c2a100c547028a22540cc86e10cd22c145718b0f0d361abc412878710461e040be83dd0b8a08042af8b0d0a1a47740c495390a3e11ba100c1450dc219a45828ae3161e1a6c3c1417d8a661a6c57b8aef0b2e0df41de948306be08bc0e78201022a) (q (ReplayFast.packedGroup 6 0x2a5c0f0c66b03c21da20dccb0916ba303c19b81ed104a1de45cf836f0372345219bcb9d181e07945ae408b8d26022a194c693016e39cc3cd85b1152d022e3248c3701150c861be85bb22f50c761a68f5a8413194c2da86ab178e189c104431b86ce2c82176c5af1d810b9e363854885bf17ac81942dd8d8e395216dc0b5048e1de4347880d0fb246cc6b642d7955a46cc93142cf8c92075a03bcbab00ee2dba156c28118661d8c837427f96f246cc5e8427984222922138ca57236629da12dd3bf23a509665e088ba84ab1b1c954423187ba1c2a10fd06d0b1a3cba10ec64b04961cc2108cb4f166904fe233813e841305048f5414d87ba06242fc875480db01b42d986a706c21a341048cf1029a2b22104c6a700da16cc01183610d1a143c9e88de70ca616fc11a8ea7101e14820a6c25f029901b60368edf041101b60b7806d03da20943bc85b30046091c35386531ad243fc1e2863706ea04ac5e08a5d0b7d01b60b7806d03da20ac378821121662d4a108c21100da2ab45658ad1159a14c4acf8a2a84233b7c2d980231da6097c541406d8422578c01181ed104e1a3c10e806d00f62d1455686e880db008c10e821100da276210ec6a714b9084601186a703da20b43fb8b791022084452e957916e21642108cb791022008c0f6882d0fee097c10895690b2223a44ed8ac91d4e54e2108c5b31da62de42b595790a1a39bc1cf41ed8d5e1a645b781ed16360844618864719a22aaa108c6af0d2e1a646198977041309e4275851883db1abc34c8ce1186207b4011420184c2008a0f7cb092aba2a5a0f6c2470882205c3258211058247ac02d805f0a41075e2e586710cf24682000c0011d9d074e0008938839f000437141cb80021fe20e0c0010dc906fe81685db1ee506ee1048b030682290a0d7c253152d06b6a428288832f158c8d1912b02ea0fb498241839ad6094cac2413da87e10ca092cac915c2146a091d1d701c1041e28587fc8197085c7e940c384e60d047cc40b981a60354457407d8c92597a03acab101862c7c03e8c3f00ea30141c98c3b0c8e2dd41018beb01722eb48508d7d0efa0f9c1f486f1179a041cade40c380fa30fc1018beb018630e403a8c05072630ec5ba80b9175a0d6412d833f04b2538caa38c3d24ea1df43bc83e724a22f343b7879b0da6429ca1d829f03fe0f3cadb8a1c818701f461f8075180a451c61e807d187e01d4602839318762dd405c8bad06b20ea455840b980fa30fc05c913d17d502e65ba80b9187a030c61d85af1562191ca1583412b5d030e03e8c3f00ea0e4c60240b980ea301403e8833187d01f65ba80b9163e01f46708c3a80fb01d460284692872030c1ba877f105e01f2061c0b92b2a2c7a05cc0b9187601d46028989074901f6a9686ae80eb2ac40618c3f00ea30ec5ba82531cb2306a03ac0c3187e01f435988250ef201d4065824729c22dd2065c0c3004630fa03ac0c3187e048c5e38ab1018630fc03e86b3104a1de45ba824723662f340918c3d175a01ec5f5834100022ac40618c3f00fa1acc415875d053209c414e8075104a1de48d9869710461f3c4018983293a47a4377867b0cfa074c1f88793185a032c15684e30a55048e5d685e9018630fc0928123004504965f58b7515620d040618c3f00fa1acc41787a310561d74412877926be46dc0e98b9f053246cc118831b07e210e413f4123848e030c61f807d0d6620943bc8b75236601ec5e640c381862ac41018beb0682048c36c815918762dd412984491835048e558820317d60d0403e849116ea048c27e90148247030c61c8ab104062fac03e849123b22e447a78583192a426484d84790c3630ea061cc3d018630ec0918bad217e30e4616849b1835048e55880c3187630f45ba81d7101217c461640cf87ba52aa061cab1187a01f40618c390db242fc1018bad17d609cc1a086530b6a48ec7ce80071afe590485140c3987a12446168475231e030c03e90868187162424884fc80fb01f461f8531185901f655880c31876080c5f5807d16e9030e558820317d6030c5d68491185a14b461c86d902b230f41a0827308ea36145e686532476463c988834d1f31030e85f8c390a5a30b203ec34104a601f40f340b98c8e334455840878c9607fc04340b3858a0b3c7aa408f811e0414822408fa15e3664042408d86124632045c64904da11641a18123279d022615b85bb01920ef4af240879ce656e2035cb6513be027c56d4001800201ac41280c280d701ac061800080d72404035878728c224d2035c7dd0ef21dac045808f011202340dd80b300d6091c1ba836f025619f499c8087032e0b7c0d78950810f022c04788c5024a232a035c0b30376000441387dd0ef21dac3478089011a008c05a94af010e06fc4cf88c500d6232a043c3dd010e4ce40c491dd027a04dc4568b21006902ce0dd80b90002209c3b5840d0d1e021c044808d08b202cc01180b507ba06b44cf88c50c9a533442689a1119616ec0c491dd2632274c456839f19923dc2059c45900021de43b58087048e316402f83750256398c0e0865308ce11a40c188c3119214c40e580b329ce03ec1ee875522661c2c06785be8397176c0448df4838323440cb895883771de405c8001037610340e08507016a091c1b7867b0cea26746e48962838302e441787a30ef2070412380fd0d16) (ReplayFast.packedGroup 6 0x50c18340bd8a3602f41c2864d03da20943ff82470b9e116428c44318b8202ba213d36d18cd103699c80748173034405c44079c1a3d021ffc5c510fe19fa1f8c55500e90fb698b807487d31a3cb23880c87c31164426934f00e906be2a381af17250b4e02f9278819f033c5da42d18d9a0b4ca4b87390e7a448c3d0837505a2105a1e6c69310690f160c482b70a0e3d1c5bb87b911b50ef61ed951912dd064600a86d910b216ac0f4847b0321046e56e8a5b16822d4c08d8b8085db142c34e82ec87671b1c29483af2b6628ac5168a3d147e28d451b85af0ac20ecc70443af9386297c5438a492b522a221d4c867096a00521cac403055a4c2c31a8bd50ada3d4218fcc232b0e0482133c40722521982099cb8b13ee561a047cf0d1d621514784402187520084028808f04c6051476f8124811f0ea411a81450b7200cc329871d0b7e00841d48145046e1aac286808f0be6189a096cb59005b00cc0168a82813715a40eb4021828a0ea41e2802109fa176c2ea85dd002a026c9088eb2813700540a283a9078a008427e85db08ce068c096809b1d6504b62ed84670baa556a04dd1130c1213b49954021828a0ea41e285db08ce17542ee83af0d5600841de8593076a444c1ca4021828a0ea41e285db08ce17741d7831f002a10347c986dd044a31bc6ce86e718f2539c24e8e7101361404541810b22b208cc218826702ae444c42a812d0266125c0108cec878b0ebc1d48145002a14649a786830d0e1a2c2878af90bb20ef676f85bf046a2a0a1d7c3a9028a11b41cfc05b0a410c7e1d481450d56005476f85b50ca642d409c84fd17820ef462b831f26720ebc2df91ed23d63a141cf43bd828a11b41de8edf027209621dec145075204e45e086530b6a08d489b85be875f491c8c743a9804605121cfc051076a45ca1cac145002a023c4cc434f8552290a0a2c0dd028a151c09c931517c20864aa090bd278e2354771868711ba0164b1081c50c8228cc2d282bd12f903761a78bf3069e19cc06e835f835e2ed206ecbb51a120f8c357882501ba47140fb835f16fe1e445e9435f96fe22948b486ee81bb0d3c1f39465260e2dfc345836706d2037431f944886bb1b743a58520869f21fc1a78895002a578c1ae80b5048e0d7c299837d914a2eba1afc0b5048e22549f08bb486bb578c44a86ab027244dc2be8c9909fa18a484f434f912a2dfa047c023245a035401485b50ca6315c0478163226e483c6fb434ba23645f20d1c653079a068a19dd17300290ca631086530bbd0be61f193151b020b52126c24d068222fa16cd3150d161b6485e821912ae51c424e8c80857f339c47c41a78b6a194c2df9393034e31820bbc64f02ed09ee2b482ce84df0f6c9a3424d84a621ea0dcc16d114906be2a380b5048e033a0d1d2af1a21033e4528b7e816f0394802403b856259048ca4015802a30340d7834f03720be40dc8b5d035e2a5c01d86d9069e02dc6058b9d04062f7c6be8a91019e4c4450581a3161106be0d7803b14fe06e20d7c015181a06e41d78a9716ba06bc6058bdf009f094c02741af837200ec352842680772d7400a803b037206bc1018bdc807709bc54b81af049a00ec60580b7087a2f62137c1b9152e00ec605834f016e1b6c137403b837209ec01d41af802a303401d81b9035e09ee30d83ee835f06bc54b8c0b009f191c1a0804e835f0d3c0dc8247237206ba126c1b900762de44a28015180e0d3c05b824d181650748dc85b308da119c1238bfb073e192460185610e62308c5e8812b001e5422126ca97037200ec5bc827b17b6191c00a8c070d4a0d3c129834110f61d6440a8299049a56f213dc1b916f20d3c05b86db152e09be6b590d3140900ee0dc820300762f7a07ec2d926bd00ee5ae8b9d06b2302405b80fd141610d401d94f70abe07beb25807480772d7421a803b035f06bc605403b973a0d64604803b069e06e405b91b9048e53dc2b28bfc81fb10d4194408b8682568c8db403b981a005600a81ef016e022c605803b17be09bc13d8361057e03f416cc4730f350afe0458c0b0d2207bc05b8247191909ee54b8b5d177a022c6058e410c9a2ff2137cb5d152e2e7434f803b17be022c605801521421df43bb88030f021e3c42e87db0cb221c45de408b802a07bc2f4834f02522ef41378bfd16ba0d3c05b808b11de3022137c34f0bd200540dc8129177a2a5c0f780b717be0d046c28b9d16ba2ff404590bf181104a61ed8f530251095e1ed8128807700540dc834f2979005600a825716120cfc0f780b7152e00ec5ae401583de02dc6058a970b162b340f78c0b002a2a5a12bc34b17bd07be1a581ef04ae01d42b08bfc84af0d3c0dc825729560f8c77b4257981214342b39315141507be15f8bdf03de2ef41b08b0916ba2a5c13d866b0cb2092c19d86cd06ba302c12b871d0eda0a7c3ad826f05b109ee125833b102e20743ad87a32b0209be1f3826e83df2c245ae86cd06b62a5c0f7824b1c821df413d8c0a857f0afc5ce427b8ede09ea15fca9716ba0afc584426f837209bc14c435da88e201c3bf955d06ae06e422e845f07ce09be137872e869f2d741a7865512fe2a5c1a5864509b2013a1a7c65318150d2e10181b88687027c1dd4337815602b44fe836107fe4cbc8bd8185084906e65e58c0f066e06e40f6882b0de220943b58023048e))))) (q (q (q (ReplayFast.packedGroup 6 0x29e2074c021145103760108aa0819f008456d40bd8042296205cc02114d502de01089ec816b0f2ca5b40afabd601d204dc50d00e9008e1d690448043026c01080b9004501f61a08b94804302f4010807d2a5620ac37880af1ade07c45f940af804254ac4128779016a02f4057824717a646cc5bf403b8caa170c71e82b50076002204dc26100421aac5e3809b016a45443548a5d034d026e05a809b016e007c13080231822069a05bc6ab04b2008c8f5871d0cb2008c05a81ed104a1de412382d7279a20aa05ac09b016e3a8405a40b784c20adc32a809b0332008403e86ab0c4602541e2952b10561d7405b83b9019e02fc32140cf848e0adc1608335068e0bd414c829d07e610743848fe0816f1aac01080bd0c46195405b809b07ba04f403e83b5188e05e45da40b781360f74010807b1f12033c06e80b6819f1aac03d865e816b026c1ee8021016a051403d8f89019e195406ec507056e0cdc8ae913b1722215a067c0b5028a02de03d8672816b026c1ee80210d56194c2da8f5303ae08243138a750e3a050419988f6813702d404d80b70173097c100812c816f02dc05e80cf017206e45d340b9819e02e405b809b0caa02f447780b5048e0374297837c81bb02f406786b1104a1de405a8247016e53845da40cf8172026c32a80bd03da01ec4128f3f11de287c16d40b9817207b44128779019e02dc05e8bd302da46ca067c0b903da20bc3d180bd013601f44fe83e7236e2fca05cc0bd06bd023648b90eb011902de05e8b7f016e07b4412809b0caa008412b8b670c9210441f440b7817a2dfc0108f3301722d243648b67016e278205cc09b0caa008412b40b78ad2518a04dc07d004254ac41586f1104a1dac05a826116d2091c0f089cb15ba026c58a40a5867a0d0457f402184ce02dc05285bb07b60adc05c80bd0042442444f8707078a0d7a05cc0af028502de01080a5016e02bc05e8247019d02de01080bd014a0d7c05b8021017a029430e80e928ca02e405e861d2212195406e85bb0c76438c30c8683057d03a62dd92af050e198c00b40b78042029405e9465016e02e632c807d017a2fcc6b78338816f02942dd801700fa008432a91090562079431d84c901721a0c34a80bd28ca1aac3578825105e1de43d180b70dae1b7c107847101d252c409594c104f502e62dd80a5002e4abc01080bd01ba18440e68618816f46dc0d740a58042098401080a504920d84884836506ae07b441287870ef2209c2dd827100ea09fc14d87d906de0dc4123812b015e02d41f181432c0a0a7c15880ad077e22c40b980b701710a6e03a81ed104e02f4347884d184909fe05e868f178635b442640b9a21202e432a85bb115e2e3c26342718042029412491090caa0d941b183570d1607b4412877911de09ec1b78247016a4d0c238838704e109ee05e8b7e84e30f8c1b78371048e04ac1f540a580420984124836506c61a2c353802104e202bc05291c304d109c61248361004202f40f6882504e23cfc35f82da84e309241b1868b004202f43558a1f08620b34133c02104c10926010824904c31aac12cc87f001501b6346917b018e01b4b1b4249a21216ec353868d0a22379c28782d50c3a00d405a891f073d079617583e3016901b61ed80c7056e2822010c06d0041075e8a88022804305bc010414d8842005203ec1e514da1a6c0eb8307004601f40a6868f0d5e209441588270f8e1bc4521864b15461fac32c932b097a134c12c89bc83cb075c52183070046091c03e81ed00f62094415829b1519075e03e814d060e092403a8267155501f6183807d03ae00840f688250ef22eec53d41d783ae01f40f2814d08d2008c3598247104a20b4a48934f0ef21f743fb8075236626bc2318a7283af01f40f2814d0b1214bc01182471372075c3248a9883cb3a84011824700fa053401081ed104a1de48d98a710aca0b3a03eca4d148e1b240a6807d149d05360f28271029a07b4413868f04c226ac5238a4d0d920e3a130c26103ca07b4412877904e201b45e38247029a46cc13f89ae84e309c413d8261029a07940f688270d1e02d413f8885149229341c78671060a0aa456e427f829a02d4123826103ca07b44128779104e1a3c1b783750cf204ac1c7889d0a3644dc275807524660b7213dc14d137909c603d81e484c3053405e8a55016a2a7c1238d5f03ad053605e8abf029a3f3c13883e30cae45140f2806d074a008c12f82610cae1aac313844284e307940369233004609ec011824703ca07b4412877904e20c04afe427b83ca07b4413868f04b309640c490a884b30f742fc911c829b096451d80bd156607945bc81ed104a1de40118a9d048e194413f837503ae04ac0a68a9a84b3229c05e8ab303ca2de40f688250ef2008c123825f04c20dd4095825883cb0ffc1a7838510fe02bc52d8247086a079413d89ac886b29340f28a62870b0d3c05e8fcf16f20e14559434f869e0ffe18380bd11560ffa219c60704922d5a1ffc3a500410e160f28a64869f0e141838653069e28b401096892afa0aa21c2c3071492079452f434f8d36079451582a98046091c1544307817a2afa180c697069d0b56286850f0d0e0b5205ec0bd0a1a143c34383ff0a8e0b5632a860b05a902f61ff85c5017a051444a854719ce14641f1840708b223e468482b50b8623f40a1c6550602) (ReplayFast.packedGroup 6 0x546432a8095036e049c08f8427073645f20dbc361265e0adc1ed95192992195404a8425036e45f406284268037195404a810f057200c400d802f0caa025475642b986c20adc4fe838b0caa01b421280570779043e04480b90181032615b8a03021e13c41ed865501920fe2060c2b70caa02541ed80c10d120da4320829b07a60ae416e80d1015209ac1da88ac85730d9c34585c108450a6e15b80c10d12005c8bd95d724be032416e91d922b9030615b865507b60ae49838d8901a6574c74c40b98cae0f6c04a82b71dc203040168cfa816f561c05c406b8b9e201440387cb0efe0a6c43c838300d652b405b429b849252b41044133869e3cac14e81328533547428c419f9bba3ba40cf8e22838b111c6324193869a1bcc1828f42831335442a28d56816736f464f841d0165061688a89fb006905b614d82988287308c76185431ec504de27e86291f0d0376284809b0ada157c0c94075817e194c03a40c18b6a050a057d3db03c902ae06e820902da10f43984075817e02ac123813f011202542da85e508da01d41ee80af293604dc0fa40af817e02ac12380950b6a1794236813f030a01d2055c1890c96071475d80c1015e05cc03a842105ae2de4055825885af1b1c34986cf294e0b9a0e2c075038a08362b081b8838b01d4363818907ba05040e68693267a1b3c0bc8361038906160c281f4838b0cfc3d18771041902fe05f83dd011201ec0e242d5812e0f120e2c21702723a140e28aed26ce05a2060c0890402254c06042bb82f211840f241c7838e169a106d363214d07d601a82bd19fe19040e4c4f110a5071e24e92c6831302240eb40df87d64c9a060c3dd0312026c28f83dd0312030418d8a07293501d60c48074815f02241ee80af01aa085c44640af812a071c06f913080eb01d404b80cd01ae036406d84c507963aec47d407587ba1b5c05781c90636030403a868b070e0f441ea803506562d7a03ac3dd01820c6c03a859f0bfe0e8c01a41c9874a0b52057c3dd0dae071c05783bf07960f1427b923c838f0f7415d83d507a61a2473240af81820f7418d81c70bfe23ac456803507aa02bc41c81f4838f1b7c06fc20d01bd03061c783b5078902fe044800a815b0f746c0818901360f1418d851f076a22ea055c35f02e60624363855f23be15b43f187dd10761fcc09c94bb266a0fac2c8408987ba02247e784c5015606040c280c1016a02b405f83fd066e45748e583531daa115c1c09414817f195426295d3230202fa060c0891f9e02ac7a983dd056e0f3c5cc868b0b8202b632a84c50182108a055d3150d1602247e784c507ba445c15981c9015a1cea044c2db01121b7c1ee86d70156026c1e2807509de03848e783d305e2071a044c0ab05ae09fc5bb83dd01110b6e36380ab1ea600840dc864d05520b5c1ee8655056e4cbc1e9835707ce0c8416d8141039a091ca6a841e81570b5c7a9818103120adc2dd8655019245ec32080ab10a6227c21142d79ea600840dc864d0caa0afc13f82d7102a1ffc9c8824721aa0ee436f42d7856e0b5c32a8667029e196419a80bf817e115a22fc45f20790f2e0c483ca874f25c43d842c5874e21bc6ce83a72bc616d4329832d22a210c41624455854e0d3c22a447389de25aa238c0e501aa036c49943a780420a7c0f282bf06ba0e9c0a04443888606e2231c14506e103c60788e1e86bb31bc0958d9d0a360d74281445fa0861514774445d84063a6a22acc2300d511263da8168888f06e40748443813e075a220c691094d10f60108253028110e623484fc886b026c28d443189ca214a217c4e9259510860cc856d034d08062af856104010fc604d83f080f3124403c407f892201fa13dc49104f509c6248827084cf12441334015892a005220ec4970029104624c801487ff124c00a43f388ea00521f5c52d00290fa62a0914c80eb155c03a43cb8ab201d21e2c55b00e90efe26480748317062c03a43b5899601d21d2c57900e90e7e2a780748313062403a438f8a2601d21c3c51500e90c86884832086cb16d41b242d9ac960b6219bc091066d032688480c881df03bc42243858ace525a194c5b5065100b600f802c8347068c91d437d8caa02521b7c4450a6d0b5e1ee82d686cb194c59343638c8e3332077c32f01dd04a632b812886bf192410442c98d260b3a0f6c1ed0aca0372162d68b00e90b0e27e8c9681670b140598dcb0586374a059c0b305910d3e074856903710d1e83585271d3901960328ea50a4a424219ccff91dba15147ff43078d0e10ba182c9eb137609cc5114205840a0052180d1010b8105161ad835902890b167aa8db9058a3d82175cb7922422f4216ed4db00a90b6ea7b814085af0da44cd4187830e01d216ad31900e900860108c4882670084099406b804201aa167c0210b6d0afe0108c4a844300841104277804209da158c02113e90aa601089c8854f008491a429f8042470214ec021054d0a6e0109160853300844af427f8042269a13dc0210a6909c6010853a84cf008429f4261804214e212cc02116d909260108ba0841f0084589420980422d92100c021183d07c60108a1283db008455b41e580422b120f0c0211649075e0108b30839b00845fb41b9804230a20d7c02117ad069e0108c3483330084622417980422ee20b6c021178905160108b8a828300845c1412d8042)) (q (ReplayFast.packedGroup 6 0x2fe00582030766103c1d740bd9ec638547b38db31ec233cc1a2815716c502ae005820304ca0d3436380ab1eca002c1328b110d8e080c37980bd08162de205ec00b040607fc20582791e9502ae132834d03263d944d480aa8173002c1018e9122d6569c1d440b7835251f455940af87d62a02055c9b11ad62742053c00b072613f204cc163040901b6047853d212a3e2c2a28eca80c3422484c841d1aad008e00586bd0d46081200dc00b0db24d84b5181c6801702641a780610046006c07481af028206e4324802300c2006c14e800b00da0f34284819701350266030800b1ea606e413f81af00ea002c030864902821a4c7a9829d07c630dc79581fb0256116442580991329025e1f587ba80eb15840f7406180ea0a9c030809b012e1ab41a781410372075c0748693013e0cfc99f800b0046318c08786530b6a0d4204bc06103dd01ee04982d480c30a9c03d80610282075c36386930cba207a03dc20d025a0502010d0ff07e1002e011807b00160b34010407b804202fc00581392a82086498a91c912aa07ac4be816921c21692010c0230016006c14e834f00420a7c0a080b900421a4414e86e9224602ba03ac023039901b61ad8c7e80d70c2402940558d16485443083d48017002c011c02306ba01b404d80550dce191403d865500ea194c1a780210442146422c806b03ad01560a0805500460d7404b82a7069e1a4c14e82ce80db008caf181d7012e01b4363802306ba0d3c053807b054e0b2410440a7869e01b4363802306ba0a9c10481f1049202dc22183ba812f3f3c011406d8282008c1ae86510ac201b43638c4d016d01b601186dd044a0f040e3406180ea0d3a02ad5e30047069c03680610046108402a829d0282066434983eb0abe037c886817302ea0a9c06580e880db01540d74061817a05bc14f802304020154a5d8141053a1b3c010877f03060792011c09b262a018404d8055053a008c05e834f00da0f7c0a080a70d26051414f86cf0efe19541be88130f6210d415a812b06da3b1a036c2a700aa008c0a08435025604ca030c06d00c202aa036c2a900da1a4c0a0406d80c20a9c04d953908b2015414e81b910960264742406180c20f7c011834f02da01b432b9347012e097c10b81391fa64d9c0b5842b056a3f4204bc09b2a72119c2368035042e061c7e9406d869e026ca9c80bd0caa01b446e8e8480db026c04b4061818a015401181410d26026c14e86cf0efe3bf42314055826e02f42dd80c7097a01d40a08693069e03140d38111026e0504011869300ea01541be80bd0b76031c03080c502f20d640cc84bd034e03748bd82b7076a01b4a8588ad18be18142f9834922ba0b0c96f8dc4818b19240dc406d80ea0d3c34986cf0efe0314036413780ea02ae01181b903ae05040f28179068603a2011c07b0046194c05e813f069e05b4100809b12e217040f6843d026e339c63385bb08ca02aa09fc1e50282008414e8d6a81570ed40d840838a1e1cec4a385a0804702f4041809b0046025e1f88ccb08ed008e05e83ad010602ac04d8023012e0e9c31490448157026c4b893af07e222841f64083875a008c14f80bd0842086c10081b709fa3aa430080ab012a16ec09f863b171e23b404180ff02e20e9c28b902e827f13f40a98887086212dc287888a804702f42d9968909fa008c2f3813f08da07141d681b6838b026c48680931e920fb20dbc4210436410a011c0bd2d1213f42d986a70046245c875922d00523a141d683fb10722a14821818f08420fb2011c0bd2d1213f40db85db004506de05e96890b66177c1d684fd017a491c19d419581361e6420641118842286205ec0bd2bc606540888469159e3b7c2da8ed31e6d044632b862708fe06da067c2050bb60ea205ec195038a11a410e80bd0cb2194c2da886f0e3a0d94995915123d6245420684310b1d02f60e28259017a216c16240bd838a065412c886f22a2091c10e83650b6a194cb5d92a708d20ae413191eb240a08dc8be84f103920444754840d053a04ac05e81ed019e1594104855d041d033e5bc855d03c102f61538c23017a033c19e822a857307140ca886f22a216d43298469122a014420681c90bee2d2c1d44259843a065412c92368563143c28c4259838a06542e985d90e3a47ac48a9334843b07141e38194838b06543139437057e189c8a8848b043a079415883f3038a0962158c35d1c5e40e48f28163199e45d46ce41c5a2a2122c31381e5043a0d7412381d7054e0cf41ba877d0ede0b8404c8e85038a115210ec627036f13f4158908a832b0afc01085af02820794a15843d0c8e201c3bf91b3035e01ec15d416781c644e2036c373048e01b2096c1d703ca08740d74127832a0f1208fc50f0e7607d436a831a821f0f0c62e40c5825610d205ccd6b025902a66bd82331fa1022674b8c3280db006c03683f707b6062c62d406d80da1a2400d922722f623c2036c01b07b6195415b93070836484a00dc089021e0d84997801b084601b408c805b036d01b600d915d056e0f6c0879519084627f41b0932f2992195405c808900da0e2c5c893dd018a0c02036c01b22ba0adc1ed810f2a3250340a0806d2396059a036c01b0846091c087836113fa02e40108089069e0e7414f806d0b76188c647840a8037022400d80a905b9006e044810f00360d8499782b707b6) (q (ReplayFast.packedGroup 6 0x116421a812b158e01ec92890f102fe04c4b5d8799281505fe074840308b205fcb0d4131801603a420186b9000e04c40bfc9ef28ca2f54209802c82f303a404d8ac70a32119403d808307b605dc14d800b0d4a15fc36889fa82ef22b415991ba82eb03a421a813501362b1c5c8800b013601ec04186551c7a05d434289fb243243920bac0e9001638f421486a3227500ee005809b00f6020c28c8435095e4b7c0b1877b0d8a1b4c01d41718016026c28c846524a20f6491183f082db026c03d812502d7002c074809b158e596c12f861b1c7a0ad489d96bb281504b6074800b03de026c03d8087025a0e4c0dd834d086a1464563813508ce00d4010816b02c643847f6416b80160e4c0b5815702d9008693f802082db1e340b68d251a3e31446518cbf0a4e09d458d8c15142e092c0fe416d801605b420e901f0bb61ae48a58cd682db002c80785db0d72452c934416b80160e4c68c860f1fde025c20e8fe8825b07bc096813f813614643c68435023a0994099813f029f055c0a0c0e904ca04740dd834d018e36cc72e8cf301da00e403c86fd0faa09c413385250b123d949d78f68827f058c099c0e903760c72096c00b0136146421a811d04ca04b423d90af02c6438418c8f051eea01d441c853c825b002c0f7809b0a32555c21a878d2a3a3364315951f0896049c1e2950903161ed408741299f1a340420e8f80821f021c056810f002502b60748265023a06ec1a68f64810f021c4de81290d8e02b45ab4129810e26f40f7809f8016022c55c855f010e26f408d8a5b2a82116404f839316d22afc08e8440813f002c04389bd2a822aac0458ab90ada086c2af811b1486296c1f59049076229b41ac8177157e10e484c408781d2046c5218a5b0d262a340458ab9013e04ac21a86c7010d027e0748a8d01162ae452d811b148607fc2b382d12a7e0e1404f8aa28237002c0748a8d01162ae417c89bd0ace195452d88b51546046c1c98083157e00cc2e18e3d056a193432081c9086a04aca9f81ab1e5604a208dc0e901162ae45468aab05f226f40ff856714b60fac2cc87f30ef2046c21a812b26aa1e14094c17314f605fc1f6411b80160fac10d856d1e7a117484c40fd81d2099408e81bb069a31ca063c0e904ca04740dd834d1ecd022e00580c7157e2a8c3268a5b05b2022a063c00b0726002c0748aa30c921b640ac8ac3012e2aac34e83f30ca6030ca5584bd018e03f432c8129023610cc0dd819a82531a4c52d411b81d2194c324881f267e1f240dd84d1025221cc22c812c81fb199c40b880b0bda19bc33b93ce818f002c551856905b226f2061c00b0b6a194c36c8159265617dc4b58b4b10b1022e074800b0db215fc5368aab137a022c095851b0a4210d43a5813f038e2b0c48e8026811715a43498d8f2b0e1df489186770fde0f842e340758116030c03a8c20818703a404580c717de2de434980c31841031e36386c9015a2f42061c1371571022e074800b17de2de4617808b01861e7c55c8341236e031c30d8c43012e0fcc07e80e92b424b2421c8f4f0a4233140ab8fe881fb002c074903320121aec1d8834d04de18d2063c0e915722fbc34980a7142a308464b8136818703a45f78b791442310455c879f0efa060c9af8253034a0dd204bd1532101022e55c86f10682053c610402d81d22d4c074800b005a022c5b78a5b012e2de436c815916fe1a44351816b217e0d040a0814502da2d9cb5189f9040e3b941698cd90ad204dc3de8c83050e223a045c00b01d20e4c8a38b7916a6296c0998b7e8107020c3d8402d81d2002c5a98b6f01162dfc1c9802d16f2159c0ff83eb0b321fec3d1935f14b500b600580e917022dbc1c983f316a642fc0168b4114b6122c1a08d851692194c12b81a3069a030a045c00b01d22e045a985c50c8e03f40fb81ff16f21b6485f93610b4e05c488f8a5b0c4a046c045888b1ac6153434380c682e303a42d7864716a61a0c34085190a362b1c22c81350b8e09743ff8659102a42cc0b840fd8b5e05d407e8b7882e32b7471e8655037903f6074800b217e2d4c0b884590a32026c363856301f905c60b8856916cd05d600585af1206159c0ba85190a361164427817116922524a84417581d22d4c04d86c701fb03f452d417181d2191c5a08b530d222f3c5a485c50b8e201c06087a3205105be005816d02de1894435951d029905be00580e91dbe194c38e94ab060e362c71e82bd07c905b600586d908f6006c18b8163086905ae8da800a828b148428c81610036026a0a0c0e900161a8c8da9361032224740b080270a35025e1a08096827f1b1c2b182ec826f1924a3e41338c8e1c62096c5b5069609b2088c35b06b22e32087c9f9050d03a6101800a81bf062466d40dda0ea151477a40cb851a0a2c071802f02a1031606280cb1a76104482e40cb87fe005469f40c5a0ae34e420e9052817f0d341408a81067102f668c84111fcd02ae1a681bb1ed5004e005826504060d342168cd705462a040098f631b660d14679408f84ca02f4055808e817b002c1328203069a221c1d48ea9085e248407580bd017e3d9c7b08f5f1ed2163413b40bf80160994101834d15020a8c05f40bd9e063c047588e4f1e0e462478640b982c2147405c408f811e10bc78540ab8156002c1328203069a129421780bd150202fc26f81570545) (ReplayFast.packedGroup 6 0x4b8444f8e0d01ea0cd403180731f9a1ae435d861f0f2e000c0ca82fb16763ef44438dc307b2123c01f8fc7099e160426b80170ae61bb200fc00b01ea001404382971f0e3d2c30f93bf1eae0c34057803308ca007a057c00b0c3e003435c80af158e14644c7914b010a12841bb838d02fa04647308cab10323b22057c00b001a01cc59d83b108750246005800d02ae187c35c8519131e12847a58fc91f7e39b401e8527002d02168a581ac80cf002c1d8800c803f002c039800d052e3e1c7a586b90c3e0a24a2083a901ce569a002ce370016007c290851b1c6600342508e2b0762001429385231bf65a7c71a4005801603a400f851b0d061a1c345852108d6187c0338005001a0ec40428e1f095e32d435d8e3304e21f5437e8a8102f60bec70b408581224e84a2183550489019e0338e0f003e14842578cb501da00e42508e2b1c6600340ad80791bf61bf429387d504e1019e005801f0a4212bc65a80ed00721284715851b1c66003403c86fd0faa099c138858d0a4e38d46fd83b12d3d007e005800d1c6e1aec719801f00ce38ac20e8cb51a62245c874815d1c1e001406880d51bf6149c21a851b0b560fd428892cb04d638d4703858d03f1019e00f915301d238dc00f8067196a31ac3018e1d086a49945c88e1f052a027a033d0e901aa499200fc00b001a38dc7198e2907fe38ac2088cb5058e38740578e1f061e245c00280f100ce1ae400f8165010a057470780d31bf60744077844f089a38c465780f71c7217ec0bf40f7a5fa137438192e5283e0b041558e1681df38cc7148411196a021406a83ff222638aa00fc0af1c3e38dc7198e29082232d448b800507fe38ac1638e1d18d231ac00f80511c2e4b045a640af81d238a471b8e33082232d41ff8e2b1042007c5c89112811b0e4c005405f81d2048a02dc0e917cd015e006829302c63562025c09b053210d2018c6d522f9003600580e900624114310861f001a3dcc043811d0096411c02d8253188e015c5f9405b801603a4025904700624114310800d1ee60474043861f17022d4c02bc3411fda195473a8007098617ac25490328097002c07480870062411430f800d1ee644ec0258fed04a657e2025c00b01d2021c01890450c42187c0068f7322763fb414886f3000e19540be90f1008b08fc0d0400d801600c43bd800c802f01e49c48270801b002c01890450c42227c970800d002e07ac9b387bf0d4a011482192870436163c1cf926e808b002c074803120824114310889f008a148c81984a9091e039c5c893b31fda54bc0434045986601147f6804981d2466a022c00b01d200c48228621113e44ec9dd8b91208e001c24782de802f002c01890450c420114a1f8265001a41041c88269046a08e400b9043218219544b540179fba001c74782c103be149400b8655045e00243b28333230e3bfc0a3404580161a941c8926f04d208cc448400da08a002c0188621001a3dcc08e800b001a00c43bd80451fba4efc003808701d23dcc14884c319763fb2022c0e9058200347b980311dd208b40438045000e019c14884c31fda12bc254940d00b640b48198325009610fc81181c10eca0a92022c00b01d2003401890410ef6195402186d307b61b0434186a501de0a2c065828d204600cc74780e72616123c8d2404381d2096a006c00b00621884706889f25c2099416080430b9a00d4114823504663f74003800d1a5e015c02286f700fe359407a8ddd05ea3fb2022c761045d0036074800b0062188470692e1113e010c01a8233000e019c11a8fdd045209942e682c120823ba425784a9205a40cc21f805b001a07040e787650f5e0a9443a90232086100cb3190bf02cd0036774805b062a0b0482080450092377471182f502aa057c7f68e8f1e4603dc29385f5001a074c811904309c238b4823405b822a044c74781551c45015e07482c100623ba4697952f1fda476417a91db1bba408c0768039054a47fc03c404380624104774808100be015c02d8d2f205a37740cf8e2301da1832018c00b01d200c4351860f0d821b443698043122e023465e800b01d200c430780430d461b0436886d3011a3dcc8da9041069a052c0578fec811b0234132404381d2002c01886a30d82183c87d90411a5e104420e902d2066555c010926506de43fc22f80e504d64c5409c9631004e3f5a018d04102f200c409b8d2e806303a40bc827d000e060c7b9804306ee123424580e523ae00c40a88efe830705e424680d52459010e48b8ddd1912322c0c1810300863fb20c1c17922fe02120bfc4f50cc905e68209033083a34bc48b9041083a34bc1ff902d1bba42bc822902d25ae3fb46448c8b01a65aec3129047037e196c00393bf168504de20891532059049e043813700ea13f464a812702eb086c060413781d201d41f58be716de30540ba86930aca04dc98a86c70135049e0748087192a324c84c80c10ada157c093417581d22f9c50b8c150c921c62096c1610035049e5f381371829030607481ef025a05b409383db0076026c5638435026a030400583ef138a1892093c09b03de04b40b684350076146409a951f024d04c6074811106e20e5c3bc8bf328ca49c201dc00b02da10d409a809b158e01ec0438083007605d40bc86551c7a0ad40bf857f026105fe00586d31d3227ec35196ba8263002c04d851908ca)))) (q (q (ReplayFast.packedGroup 6 0x42408083a901aa034c8e78067086a0fb496982bd1685019e051832c80bf007c312405d8ada01d200fc10902020ea4019801d023211ba002c0d52d61000e006800502c207340438005001a000c0b1801f0046064402b8b790d26017c22c805d01ba191403385d70a2e555c074825f113218ac1ab813901160dc43be87ef0ade287c05b815e81bb001402f805d00ae00340018163003e008c0c8808700c6037408c85172aae037c074825f262222641b5817b0412452c7da8d3d05263dea074c14b04da02ba06ec003001a00140b180dd0116017c02e805716f2007c011819102ae018c3128139026a145c2e884670dae3fdc1ab80e904363f8c881816b12b622b20b5c17b04120a0461740e980f600d4456816b0335037602f800322a5017e02f808680af0374001800d000a058c00f8023010e015c0068191000a058400181630a2e037c0748cfd1e1614f420e927f1efd03a6002851700060fac02d800d0322021c0b0806302c607fc11a841d052e03a48048603051d08d66758d230522103c6868cf71a7907fe002851700060fac02d8139001a0644043816102ae018c0b1833512da03a46618ceb1a1a07fc4f389d71b1e0de493940e9883a0a4c7898fbf0b1a0dbc7e540dd801a000c0028163003e008c0c8808700c6355406e90770a2e037c7c18297052640544b68fc881bf176c3cb40dd800600340028163003e008c043845900ad022e62a8c95083a3242033c003001a00140b186d10046025c39683a880bf000c006800502c6007c0118057801a06440b183a90272146404b90ff0d16026c301845104360394113886105c6037420880de803f000c002800d032a062c006806302c604ec09a80991ab2426c20e8411211641ec22292652ab2145c06d80e71cb62262001c005001a058c00f80050006015c6614003803e35540018005001a022c02f8067046a355c074816119d508d604481151ab1019e002800d09722cec0c881152296019c145405f811635540068d0d04ea33ac0318139046a0de469e80e900be355a074c5250b1a2a92001c01f000a03a4137800304ea0732044c4f304ed000e02b8cc304ea000c675405782ae0032001cd551a1a00341388003244609dc2798d5707e20224292858d04e6018c5d240039a1a023400681150346015c36886d3000633f213bc48f24ba0ac2138cd551a9212e4293811504e230cc3e8827304a2500a13ac161001909be00280ef82c60032074c00d000a058c07440dd81ba41e2074c005003e00346ac8191022a019c077407d81d201f205fc0e9017d09b6074958e815703a4055426381d225ba12fc0e9080d029607480a484bb03a45f2400b8652002a12dc2d900150966074839484af03a46d3424b8d42002a124c3ef001509160748a80816b03a405a423981d24f0211bc3d9001505660ac800a846b03a420241bb81d206ea103c0e9040d08ce0748436808303a4020422f81d2574a08bc0e9022d003e007800a845b03a44444027801603a4013422b8e5e002a114c4150015089e0748b90844b03a476b422181d2476210ec60f0015086653f800a842f0b2c005421181d24512107c0e924c1083607491d6841303a431a420381d24c2a100c0e9242d07f60748e9083f721ac00541f981d227ba0f8c6cb001507b642c800a83cb1ef400541e181d251920efc0e917a907760748af283af03a4a0641d381d2270a0e7c0e9227507369b0800a838b03a417e41c181d252d20dfc0e92bad06f6a25800a837303a49a841b781d2544a0d8c9f1001506bea61800a835b524c00541ab81d251e20d4d4ab0015069e07491ca834b03a495a41a3a4a2002a0d0d1190015067e87d800a833703a41f241998d8a002a0cbc6bd0015065635d800a83271b6400541918d72002a0c5c6b70015062635a800a830f1a9400541858d46002a0c1c0e917c505fe07489d082f703a4201417981d2089a0afc0e917d9051e0748400826f03a4204412381d22d4a08cc61b0015045630f800a822703a41a640f78c42002a076c6c300150276360800a812303a45ca403d81d22fd2001c00b25ee227c706823909761b5c35b8002803f03a4005801f007a01cc002800d097612e402e844501221b4436986b7069a0e4c09c81350a2e1e5c0c24091801603a45c88e3a80ff03a404e401f807a007c80c40638762002a01ec00b003e0014006807f0762002c30f8621001a1aec35c815702c2018c78980f3007a1e5c048403d81d23e6c1a6803d05ee0bcc36b403d81d21a2c7cd834d01e62e44076803d00f21bdc3b0811301ee2e5c3b9842282270ba417286d681ef3ed41608f91045a459a031c00b0c3e188400686b900c6510c5be93bf0e1e263c422828d1eca3a0c627901b061600f40ee80790dee072c97e84e32026114c80b40ef88762cec4c740ed9e96510c7b2407f803e0014043807f00160a4c30f8621001a01cc057806702c203b432383630cda116440a83a90ffe4e442e48b3f0b5a1954077847101e3227c24740ef81d2084416082931f063c2c14186f70ec208bc37a8f57056e0c42076c4d5167902be074834d04ca3d9203fc0870526007c30b866d001618846b7401f803e0a54043401f801603d40028393003e4bdc5be8265045208d41608f91061a02bc92a807e815f002c1c9800d16fa4bdc11a8f91061a09941608fc90472) (ReplayFast.packedGroup 6 0x1166138b81188e00f4324824c8073083c27e80b31d52021c0058009009a2d2cb05874300a238f4134400b816603dc0cc80ed0da21a040c385df051a4384b05400984ca04740994001808a01a401480b300de029400693af1d52180481f8009124225045aa831301d604140848de11a66002c01c80790dee1d840e5800103a205248138e93016a070409b83991fbe0edc67180068013413c81f862d0c6618dc004400b80163c9c790816709de277407085851d6e3c740f982171ca20a342938837000d02967f893af001901be022800b0a4601bc7f5800d09ca45ac78b858d185d01be01480b3008a002c2918c33048a00340598ea9169601340038cb90bd612c405d8086809b4efc14693b3030e3f4404e4045805202cc7f4800d275e3aa43009037169640ec5aa8313008a40c44a089211bb603ac082810916c234b478f803903aa0132022d039275e40dc05980451d522d2c81d831316aa12c425580a516c234b481580f500de15c460a40b3822a067a022c0451d522d2c81d83132072029626d8601096212ac5b08d2d205603d42678ddb01fe01bc0ea81db1e3e3b9c0da817880df00fc026c1cb0dee01e2022ca9d0682060a021c10321d6245c116400b8016067c08a802989fa0032005c00b041e0032005c00b010e3fbc0528043005201bcb1a8105208100a69df804500525a02022cadf2766034c07385050019010e0228087018e013456f904b287e03dc0c3809d0da2010a026c00b018e4efc0438fef014a00a417f8fd1009a02cc0cc40c7810e58d46ba8051209602ce87b9040808b021c0e796bb018e0114037963520960256258800c808b43c4022961880df58d49168d748017412c03781cf1fde02cc00380c701ba062404a80b32d76073c04381bb2c6a35d413990e9245a014403e8ca700161094134926f056a466448940dda09601bc0598007039e3fbc04e8187010e09cc03e40c78ca6195406340b3a77e1c3c0be8331030e08fc00486d1013901be059806f277e1c74063865500874efc021809d0d0218f2021c6d3277e031c02193bb015102ce82580e9030e027436886d301ba123424780b301ee227c02180c681d3412c04280b301bb139c82040b3891a123c07b84a9113e584c043408585160a340198eaa80cb064c2d3406182ee012a02bc13903f90156018806100ba080a025c17b009500c669e905b083a4192015cd630245007e019802b003a08c2007d06520b60ffc82a4005800a041400f80d501a2034c01781cd001e10d42c2805507da063c0b180570492067c0df803080af00cc00e802b005e0344002800f086a015406a8105003e07342c283ed031e22b40b1809b0a32034c02b88ff043a175c4854057805e00ac00e8625126243b202ac00f03dd012e15681df040601947a8400f801e035401980050096214c0698163043a1994995400f800a03e4082804b0056035400f81cd01a24b2c019911301a6146c00783f5001a02140de86650da21b4c12182ef00aa015a042c5210096175c01980d50a3600ac0078853003a00bc47f832c8097336402540578492057412c404b800a04140778520800b007c06a8033003a001424480570ca6012c237801b09fa0ea202bc057057a0074015802f084a0014080405f81ba03a407d8d24806300cc00e802b115a00bc21282bd00620f3a02bc00500ae03540698665040a042c0e2803309120344017824902a20a3402f80b30b0a0ab41128257199d017e02b8005006633640a64057803a00cc01580571162061c002801f01a200bc02f819303ca07140e383ab01360212080c0d322f903ee00a900a80bf0074019802b00ae22c40c380d5000a122401784fd0752336447f805f1fee10d202fc02f01aa00cc002848909fa0ea406883e92596028c031845e80af017c06880d500660014244801f005e02cc07d81510b0a05a40b5812b00ad03ee02f84fd0167001406a80d30cca00cc0c9862f216a05ba045c25d1745017e312800580be0464019801d08de061404586d1013a00141d4814509f9022e0458285003a00cc01588b10456022c14280b301fe042c02f8119038a17bc8ae82648167022c142801d006600ac458802f1262061400f80d522260ea434685171bc608aa045c0d50066444c045801f01a202cc28b84488167022c00f80d501a2034c01783a9021603fc05983090da60f8c1ed818f028e031404d820303f2071c963805d1be60fac10440b3875203fc085808b00be046406981bf018a03ec11281e103ba093c0598265085a335c20e83ff19f102ce9579457016503ee0df868b023200ac017801d1262034c019826501f606bc957820107ae2e6436992db0c5e13f207dc5fd0bdd03a61ff84111a3d037668e9003083a401a05bc02d02fd022e02f8119005600bc00e8931030a007c06a80d101a600cc8a5868d04824404456911302a206c494a81690256022c0d28002811706fc03388dd07420432033c233018a0a8c112405f805600bc00e8931030a00cc78c80d50066017c889838880bf06140cb86d30da200ac017801d1262035406980332226556c38681f1255e098c08e8128803f00cc06a9113003e042408080fb01aa034c017802b003a092402f8665030a067c424842902c2009a02fc02f0056007410289310359007e00f810902020ea402f85d704460074015802f11fe)) (q (ReplayFast.packedGroup 6 0x336400c851b003e28ca020c00102c2148201eccc517362d8c6874027800200f40b085210a362474013403d830a065c369800f0da2084401c803d001a0bbc092403d800205840078185032e1b4c368821102b6082cab681850b76279201cc063000100b64b480548047157c2b08c20803f016401340138ac61b1c6b5811a801f0004089800f0026008c00f852102c6017c0a2826c803f00040118013003e0654031802d0bae174423381f10072006c1098161086a00f423992c6807b07b421880c28073004c00780748037073424e801b0a02026c03d80051b1500b608e801f23e206ec00080230026044c7b38f61083a02bc11d8cf28047004c00f80970232008c77280ac8047000400f8013012e046413290ff0bf6180c0ca8191001e044c28c95410a421a2c04d8965025605842d48b110d8e03941368b79029621840a140138002007c0ca800f00c6023408a802300261294250817104ee021404485192a82148407281ed10c204ac0b0815719a6052c7f1808e8047011c000401380020234132801f022a06440078113002609b40a58f6719e6099c3ea86fd004612acaa080b91ebe0a0c7814023801e004c136808d029602ba009c001011a007c08a819500c6096c92d802303d207342d181e502c210d428d92c70a9a039c1468013010d008e000825b003e065492d808d0956053c290401f8002008c046801f0326096c0fd925b02ae058c0a040298002128c0974023805210d404d851900f6008401684fd0002146409d813502c6018c01180990316212444c402d800200a404d8519004210d409c807b027604d40b1806302ae05840c9925b039a12742808005150624b408740298002007c09681fa803f003c089826d003e029c80c401f84ca052c055400f801e00460468010801f007c0078113162203f4000858900c600a43498039025610d4290855f04aa116440691230f3600b409089c7022e074c0c685e3082d00b62208b88805300041328063016e00b44e689bf0082276c4e789c718e2076200fc00f0226004404682651622007c095803d007200b44df80410052271c6388722807b004404680fc807300042c48063063e06dc50f804f137100a601689d4803f0044046800f0b1210d4290851b08d61a1c288801f0052035c0728601014600e401e81ab023d00f621a826502d207ac0f9811d00d900e62c4800f0022007c01480d70a36144434386830a4211ac2328435095e065c36881f48053000428d85110d161a0c290843500c61ed4135817902d212bc0cb86d30371007e28d85110d0e0044290846b001e10d406680d104d6047a008c589024d003eaa08139003e003c1ee9132801f000400f8589001e4c5404d821b0272550403181dd02f600a401c82150272550498a93b906fe009c3698011049500e60009541262a026c2c4821b003e018c00781dd02f604e4014815b007205940fb855f0d8e0154140808d00b609145688c13060500e67728153017d00a699d895d0385007e0008589001e4c5404d821b027255040319367003e07740bd965d041605a4870933a803f00040498589262a026c287868700c60604014801f0106049a014c20d026e46c419987ec801f000432593150136157c3638509027255042c480630226086c007833f010e01dc2af86c70ada407464282e707d655440b9846b03ee01c480b400f8b124c5404d821b0226016c2b681bb00b640741f5808d04ca074c7b4400d8da61b4495780a90646455c131400b89ce09da004c031215e003a003c2270085000600480010166073c0898227044208e400380ed03421a0c0c3822f2886161413b8083158e1ed40198060800f002c00480f7000202cc0e781130442021c0c98219013a08bca218683000e00341398b41176a094c77e8732801b2e0401e8c47176e35f450181de80130004103800c800300040c2819f022a02740c980288003021c000803d00120d047f780391fd201441bd800c80730ffc20e800d1fce438468c4009801200045c0803d010e03dc0278c468013000401e8b81010e0684014804f011a311a000c04501ce00e40cc80ed03421b4434080090bbe497400084bd0bed002601c80ed030e066436986d1010e002409e80072c1609cc039806e807301a407b8009010e01340038273008a034c06c803900e643a40378187013a020403c8fd1055e3cda03cc087000e09cc039806f030e329c06c889f155e359c0aa8520807301e403480f70012021c026800704e6011407180d319ea00e412383330016086417c8b41176a0324088917080f301a407b8087009a011407384a901e233d2034c069009b01141978331277e039c026807900fa1c74312407d9fca3fbc145823d00664efc07b80092376123c0658e79040501e6022804d05160cc471e81ba809b4efc0c38219013a00a436986d101ee02a40044045808a013414693b3030e086407681bb1eb6047407b8028808b021c0038273008a03b40c3807d1fe50116022809500d101be5a08bb503ce0242034c087000e09cc0148219175601f41f980971fd101160228b4b0019011604396352c16001c1398039008a0144252800c80a3003405e84e724510116043807d0432003425284fc8073001c02880ba8017021c006820f09fa3aa40598b4b0016002402680070072129425880bb008a014605085eb1d89) (q (ReplayFast.packedGroup 6 0x2a001c001001216240bd8003001a4cec002888b041e180404d850f2cba15b421880490671003600180010012080c2b6800b8136023498a803b027d000e000800703460234004817b0016026c21a85190256116400181e1004e077a005c6c70002001c0d1808d001205ec001820303c2077c045850b0d3a1934015822504a604443fe40038b124cec8348f2d0006350407980050956148482c804f007e00cc00b4003800e12c425695d9032d00060038003032e1a0c0c2851b0002001c0018197030a025c004858902f60104002820304ae0fac8484005843e41aa001c0090b1205ec0058003000a086c99d800d00a205a4ad087b4801b002c0048589000605ec002821b2676010c05381b2800b00242c4817b086a008402684fd0061000e0058459008600242c4820300560fac002809b00f610d4aa1812b009a037c1128139026a251c8a5800d0082000a006ccd7066a10d409583ed031e47e40b680c10cee04c2002c0090406002c2c4821b0ada003400990af019a001402940138012080c2b685890436002c006804302f605a43da80d101ca13fc016400d8012080c1f58043009e013428b8d5b01be08940128f8b131e25b414b86030079002e02180090b1205ec28c85210d16026c026821b0016080c1f5856d1ab641fc00a90991a2e423a005d33b1a2e0312004c0070012082400581cd005600a400d851904b6026c0fc800d02b2003c00981e0801b0024104800b039a00a4003801d008a0194006804f1c92006c28c809b038e038c0d2813b01ae1cec12d817b051a019c15081a903362b3c31240298012082400581cd003a01940068007032e1a0c0c282571e6a096c50d81f91ce237ac0ce8ef8803b00241048007011a068c0f081df003a065c0fd86830256146422c80278056104c112401d801202340f0808b0c9a080c00381a303be1a74104800b039a0194006888b09620894284809b2d3e1b1c0e380e304420a3415182470ffa0444015400b803a0024104800b003e07ea005c01f001208240058019012e095c290804704b6003c112862515ce0f242ed82070859002e00c80090412025c9058203000e168c0f4800b003e10d496380e7034e011c1128625051a033c151400b8032081402681fa801305ec004800b005200649058097005e0064013402fa49e007c21a85210a36054c01b804b008e00ba025d06320d21514779403783c65972017c2610fa20944017841d20be3a544a58e26805f3504660894b196500a6005817b006e00bc0328045001a00a4724801b1a8641ac20e9060808b0194290851b2d3e116a01bc1cd005f0024617400b8012002c00e81cd185d002e00381a302f600240058c2f09f612ac290804f1116026c25884a5003e169c12d800f038e25f424383c901c608845a5804504f600bc3e98e451ca63a5473d80371d3d01166f28a01136900be13d87d10faa094437e874919aa01944be8eb905063bba005c007032e1a0c28d8519009e007c256906b1d3a350c797827b01e607443e8801704a25a62004c17b000e0024005802f0066013c290851b095606f2019c033094a4ebc1404033800e065c3418519093e00ca017c02f00110106ad092c880670d1c830402f801613f2011c21b00ba3504834841d20bd002e0bd800b00ca0034011802f0037010c2559543000e006a017c1fb20c2013c1a3402382f6002c032800d000e148428c809b0a1e071c06b80e300462d2c4a38e3d001d00a672480c48047148400381a3009a0312006c0071dca0ac411b400b80321674905800b050100260bd8007001a006401185a30112088c0238009006a0ea2011c00d02f600649058023006a009e04b80470061008e00c85190a42026c02b821b04ee0a02006c1cd16f207345e886c902f62e1c013800d0a16001c03a8bb3011a068cae28c4118863084011885e801b07341f6843502e604ac006402797a21b240ba400da6760baa003c00f000e003400ec0350081003600386d10da608440418033003a023401c800d004e01140c98029005e01fc11093ab02ee1ed42c284b903ae0c9c309804a805f001c36886d30422020c00e8027008a0c2469089c1016100a600386d10da608440418033003a00e406a80e5041a089c0bb830912aa3f4c0584027800e00e436980450da2009c044922304ee0fc406d80d501ca083411384e70902367c0078083005200bc184817700aa4be41f480351fa5009e36986d1004e08440074027801e001c24284830032023401c8045004e020c01485bd001a0074308805900be034c07180b10f6a2ffa02fc0070106007436980270da2270415a89fb252a072404d405980aa007401c86d3004e1b4418482210f6a331c0b4851713f5015600386d3008a064c36895410a4212ec107857b0611001e01c86d3008a009c368800f0422001c02a85bd00be00346bb955a800f016436886d3001e084402282050002001c48b806a80bf1b443698039001e0844022802700aa16f4006861480b3064c27e4055808a1b440468f152cda08a201ac46908ca11ac00f851b0a22003c12f80351c7a11ac00f851b0a221194234800f04be00d43438435039219544b9400181320002028c23b0001013e0ab8000809b058c000404782ca0002022c1950001010e0c88000804f062c000401f82c2000200cc00102c2009c08a81190082) (ReplayFast.packedGroup 2 0x78001000e1062000c0390006000400c81f7001216240bd8047003e10d429086c7006a025c011805b18662eac5e48d83013d000e004800300220782001c02b0222022c32680010056080c00c81df0d3a007c112843504a61b1c0834001800200242c480030436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35164 : (runProg 6 (evenMask 217) (s35164,get4 s35164 0) p35164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h108 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7703 u52 52),(R u1 Z4 1)⟩,⟨Z778,(R Z4991 u102 102),Z778,Z778⟩,⟨Z1600,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1600,Z1600⟩,⟨Z2648,Z7056,Z2648,Z2648⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4126 u84 84) u90 90),(R (R Z7813 u52 52) u108 108),(R u76 Z182 76)⟩,⟨Z954,(R (R Z5118 u84 84) u107 107),Z954,Z954⟩,⟨Z1792,(R Z6515 u40 40),Z1792,Z1792⟩,⟨(R u121 Z2955 121),Z7242,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1124,Z5245,Z1124,Z1124⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z6804 u52 52),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3359,Z7398,Z3359,Z3359⟩⟩,⟨⟨Z628,Z4644,Z628,Z628⟩,⟨Z1368,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1368,Z1368⟩,⟨(R (R Z2450 u107 107) u127 127),Z6901,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3572,(R Z7550 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7729 u108 108),(R u65 Z24 65)⟩,⟨(R u76 Z801 76),(R (R Z5041 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1641,(R (R (R Z5737 u63 63) u102 102) u127 127),Z1641,Z1641⟩,⟨Z2706,(R Z7126 u52 52),Z2706,Z2706⟩⟩,⟨⟨Z268,(R Z4158 u84 84),(R Z7847 u40 40),Z268⟩,⟨Z1025,(R (R Z5146 u84 84) u102 102),Z1025,Z1025⟩,⟨Z1847,Z6719,Z1847,Z1847⟩,⟨(R u57 Z3034 57),(R Z7267 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4366 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6833,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3424,(R Z7447 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z659,(R (R Z4707 u63 63) u127 127),Z659,Z659⟩,⟨Z1388,(R Z5462 u102 102),Z1388,Z1388⟩,⟨Z2500,Z6929,Z2500,Z2500⟩,⟨Z3618,Z7587,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R (R (R Z7759 u28 28) u40 40) u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5071 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7176,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4200,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R Z5185 u84 84),Z1076,Z1076⟩,⟨Z1876,Z6755,Z1876,Z1876⟩,⟨(R (R Z3120 u108 108) u122 122),Z7308,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4482,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u56 Z1200 56),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2295,Z6853,Z2295,Z2295⟩,⟨Z3469,Z7489,Z3469,Z3469⟩⟩,⟨⟨Z695,(R Z4926 u102 102),Z695,Z695⟩,⟨Z1475,(R Z5535 u102 102),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6961 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3665,(R Z7614 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R Z4078 u102 102),(R Z7780 u52 52),Z88⟩,⟨Z909,(R Z5090 u84 84),Z909,Z909⟩,⟨Z1735,Z6075,Z1735,Z1735⟩,⟨(R u117 Z2863 117),(R Z7210 u40 40),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4262 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),Z5210,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),Z6778,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R Z7349 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4550 u63 63) u102 102) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1274 121),(R (R Z5366 u90 90) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2356 62),Z6885,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,Z7515,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1542 126),(R Z5600 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2608 u122 122),(R Z6998 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3738,(R (R Z7650 u28 28) u52 52),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R Z7713 u40 40),(R u1 Z12 1)⟩,⟨(R Z784 u12 12),Z5000,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1604 u127 127),(R (R Z5692 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2656,(R Z7064 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4130 u84 84),(R Z7824 u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),(R Z5122 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1814,(R (R Z6549 u28 28) u40 40),Z1814,Z1814⟩,⟨(R u121 Z2962 121),(R Z7246 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4318,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1128,(R (R Z5257 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2083,Z6809,Z2083,Z2083⟩,⟨Z3378,Z7405,Z3378,Z3378⟩⟩,⟨⟨Z635,(R (R Z4648 u63 63) u127 127),Z635,Z635⟩,⟨Z1373,Z5425,Z1373,Z1373⟩,⟨Z2454,Z6906,Z2454,Z2454⟩,⟨Z3593,(R Z7560 u40 40),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7740 u28 28),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5056 u63 63) u127 127),Z811,Z811⟩,⟨Z1649,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1649,Z1649⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7147 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z285,(R Z4166 u84 84),Z285,Z285⟩,⟨(R Z1047 u53 53),(R (R Z5160 u84 84) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1854,(R Z6729 u52 52),Z1854,Z1854⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7284 u40 40),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z436,Z4396,Z436,Z436⟩,⟨(R u71 Z1167 71),Z5298,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6838,Z2207,Z2207⟩,⟨Z3430,(R Z7456 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z670,(R Z4904 u84 84),Z670,Z670⟩,⟨Z1392,(R Z5476 u107 107),Z1392,Z1392⟩,⟨(R Z2504 u110 110),Z6937,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3633,(R Z7591 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3939 u107 107),(R (R Z7763 u28 28) u108 108),(R u1 Z44 1)⟩,⟨Z866,(R (R Z5075 u84 84) u90 90),Z866,Z866⟩,⟨(R u65 Z1694 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7183 u40 40),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4219 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5194 u90 90),Z1082,Z1082⟩,⟨(R u117 Z1911 117),(R Z6762 u52 52),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7315 u40 40),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z519,(R (R Z4509 u63 63) u127 127),Z519,Z519⟩,⟨Z1222,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨Z2318,(R Z6864 u40 40),Z2318,Z2318⟩,⟨Z3473,Z7494,Z3473,Z3473⟩⟩,⟨⟨(R Z703 u110 110),Z4932,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1485,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1485,Z1485⟩,⟨(R Z2582 u52 52),Z6973,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3675,(R (R Z7623 u40 40) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R Z7791 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5097 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1752 106),(R Z6149 u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7217 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4272 u90 90) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1106,Z5217,Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z6786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,(R (R Z7357 u28 28) u40 40),Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4595 u107 107),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u121 Z1280 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2368 62),Z6889,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3524,Z7519,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),Z4959,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,Z5625,Z1554,Z1554⟩,⟨Z2613,Z7019,Z2613,Z2613⟩,⟨Z3752,(R Z7690 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7717,(R u1 Z16 1)⟩,⟨(R u76 Z790 76),(R Z5007 u102 102),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5717 u102 102) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R Z7078 u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4136 u84 84),(R (R Z7828 u52 52) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,(R (R Z5129 u84 84) u107 107),Z971,Z971⟩,⟨Z1818,(R Z6635 u40 40),Z1818,Z1818⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4334 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5262 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6816 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z647,(R (R Z4671 u63 63) u127 127),Z647,Z647⟩,⟨Z1377,(R Z5432 u102 102),Z1377,Z1377⟩,⟨(R (R Z2475 u40 40) u64 64),Z6919,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3609,(R Z7573 u40 40),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7748 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z5060 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1653,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1653,Z1653⟩,⟨(R u117 Z2755 117),(R Z7158 u40 40),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u117 Z1053 117),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1863,Z6737,Z1863,Z1863⟩,⟨(R (R Z3094 u28 28) u64 64),Z7293,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4416,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1174 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,(R (R Z6844 u28 28) u108 108),Z2250,Z2250⟩,⟨Z3446,(R Z7463 u40 40),Z3446,Z3446⟩⟩,⟨⟨(R Z678 u30 30),(R Z4908 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u76 Z1430 76),Z5489,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2515 57),Z6947,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R (R Z7595 u28 28) u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R (R Z7768 u28 28) u52 52),(R u65 Z64 65)⟩,⟨Z878,(R (R Z5080 u84 84) u90 90),Z878,Z878⟩,⟨(R u65 Z1701 65),Z5985,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2792 62),(R Z7192 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4231,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1089,(R (R Z5199 u90 90) u107 107),Z1089,Z1089⟩,⟨(R Z1945 u40 40),Z6768,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z3201 126),(R Z7322 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4523 u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1232 u120 120),(R Z5350 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2336,(R Z6869 u40 40),Z2336,Z2336⟩,⟨Z3501,(R Z7502 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4939 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u125 125),(R (R Z5571 u63 63) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2589,Z6981,Z2589,Z2589⟩,⟨Z3725,(R (R Z7628 u52 52) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R Z7798 u40 40),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,(R (R Z5104 u84 84) u102 102),Z924,Z924⟩,⟨Z1765,Z6357,Z1765,Z1765⟩,⟨(R u57 Z2938 57),Z7227,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4290 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z5233,Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,Z7363,Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4614 u107 107),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2408,Z6893,Z2408,Z2408⟩,⟨Z3534,(R Z7525 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),Z4967,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u63 63),Z5641,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2637 u52 52),(R Z7028 u40 40),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3758,(R Z7694 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R (R Z7725 u40 40) u52 52),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),Z5029,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1633,(R Z5730 u102 102),Z1633,Z1633⟩,⟨Z2665,Z7096,Z2665,Z2665⟩⟩,⟨⟨Z247,(R (R Z4146 u84 84) u102 102),(R (R Z7843 u40 40) u108 108),Z247⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5139 u84 84) u102 102) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1833,(R Z6689 u108 108),Z1833,Z1833⟩,⟨(R u57 Z3021 57),(R Z7261 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4346,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5280 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6829 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3413,(R Z7439 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z652,Z4688,Z652,Z652⟩,⟨Z1384,(R Z5445 u107 107),Z1384,Z1384⟩,⟨(R (R Z2480 u40 40) u64 64),Z6923,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3614,Z7581,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R (R Z7752 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5065 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R (R Z5822 u63 63) u127 127),Z1657,Z1657⟩,⟨(R u117 Z2764 117),(R Z7166 u40 40),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4192 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1062 117),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1869 u108 108),Z6749,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3106,Z7298,Z3106,Z3106⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4462,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u56 Z1189 56),(R (R Z5316 u90 90) u102 102),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6848,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3454,(R Z7480 u40 40),Z3454,Z3454⟩⟩,⟨⟨Z683,(R Z4914 u84 84),Z683,Z683⟩,⟨Z1461,(R (R Z5508 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z6952,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z7602,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,Z7773,(R u65 Z68 65)⟩,⟨Z882,(R (R Z5086 u84 84) u90 90),Z882,Z882⟩,⟨Z1712,Z6031,Z1712,Z1712⟩,⟨Z2825,Z7202,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4251 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1098 u30 30),(R Z5203 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),Z6773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),Z7334,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4531 u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1239 57),(R Z5356 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6876 u40 40) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3509,(R Z7508 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z719 7),(R Z4944 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1530 126),(R Z5587 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2599,(R Z6992 u28 28),Z2599,Z2599⟩,⟨Z3732,(R Z7641 u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4120 u63 63) u127 127),(R Z7809 u40 40),(R Z163 u12 12)⟩,⟨Z940,(R Z5113 u84 84),Z940,Z940⟩,⟨Z1788,(R Z6455 u28 28),Z1788,Z1788⟩,⟨(R u57 Z2944 57),(R Z7238 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4306 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,(R Z5238 u107 107),Z1118,Z1118⟩,⟨Z2061,Z6798,Z2061,Z2061⟩,⟨Z3352,(R Z7381 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4624,Z618,Z618⟩,⟨Z1358,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨Z2429,(R Z6897 u108 108),Z2429,Z2429⟩,⟨Z3564,(R (R Z7529 u28 28) u52 52),Z3564,Z3564⟩⟩,⟨⟨Z761,(R (R Z4978 u63 63) u127 127),Z761,Z761⟩,⟨Z1584,(R Z5655 u102 102),Z1584,Z1584⟩,⟨Z2644,Z7038,Z2644,Z2644⟩,⟨Z3763,Z7699,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,Z7705,(R u1 Z5 1)⟩,⟨(R Z779 u12 12),Z4994,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1601 u127 127),Z5680,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2649,Z7059,Z2649,Z2649⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4127 u84 84) u90 90),(R Z7818 u40 40),(R u76 Z185 76)⟩,⟨Z956,(R Z5119 u84 84),Z956,Z956⟩,⟨Z1794,(R Z6519 u108 108),Z1794,Z1794⟩,⟨(R u121 Z2956 121),(R Z7243 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1125,(R (R Z5246 u63 63) u127 127),Z1125,Z1125⟩,⟨(R (R Z2080 u102 102) u120 120),Z6806,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3372,Z7400,Z3372,Z3372⟩⟩,⟨⟨Z629,(R (R Z4645 u63 63) u127 127),Z629,Z629⟩,⟨Z1369,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1369,Z1369⟩,⟨(R Z2451 u127 127),Z6902,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3579,(R (R Z7557 u40 40) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R (R Z7736 u28 28) u40 40),(R u65 Z25 65)⟩,⟨(R u76 Z802 76),Z5042,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1643,(R Z5741 u102 102),Z1643,Z1643⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7132 u28 28) u40 40),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R Z4159 u84 84),(R Z7852 u52 52),Z269⟩,⟨Z1028,(R (R (R (R Z5147 u63 63) u84 84) u102 102) u127 127),Z1028,Z1028⟩,⟨Z1848,Z6720,Z1848,Z1848⟩,⟨(R u121 Z3046 121),(R Z7273 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5293,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,(R Z6834 u40 40),Z2194,Z2194⟩,⟨Z3425,(R (R Z7448 u28 28) u40 40),Z3425,Z3425⟩⟩,⟨⟨Z663,(R (R Z4730 u63 63) u127 127),Z663,Z663⟩,⟨Z1389,(R (R (R Z5463 u63 63) u102 102) u127 127),Z1389,Z1389⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6930 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3619,(R Z7588 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R (R Z7760 u28 28) u40 40),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7178 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),Z4207,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1077,Z1077⟩,⟨(R Z1894 u53 53),(R Z6759 u40 40),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7309,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z515 u12 12),Z4483,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u56 Z1202 56),(R (R Z5329 u90 90) u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2304,(R Z6854 u52 52),Z2304,Z2304⟩,⟨Z3470,Z7490,Z3470,Z3470⟩⟩,⟨⟨(R Z700 u110 110),Z4929,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1476,(R Z5536 u102 102),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6966 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3670,Z7615,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4079 u102 102),(R Z7783 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5091 u84 84) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1736 u42 42),(R Z6083 u40 40),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2864 117),(R Z7211 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4266 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5211 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7351 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4551 u63 63) u102 102) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u121 Z1276 121),(R (R Z5367 u90 90) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),Z6886,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3519,Z7516,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),Z4954,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),(R Z5601 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u122 122),(R (R Z6999 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3739,Z7672,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R Z7714 u108 108),(R u1 Z13 1)⟩,⟨(R u76 Z785 76),(R (R Z5001 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1605 u127 127),(R (R Z5697 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2657,Z7070,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4131 u84 84),(R (R Z7825 u40 40) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),(R Z5125 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1815 u107 107),(R (R Z6551 u28 28) u40 40),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2963 121),Z7247,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4322,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R (R Z5259 u102 102) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6811,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,(R Z7406 u40 40),Z3382,Z3382⟩⟩,⟨⟨Z641,Z4651,Z641,Z641⟩,⟨Z1374,Z5429,Z1374,Z1374⟩,⟨Z2458,(R Z6912 u40 40),Z2458,Z2458⟩,⟨Z3594,(R Z7561 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5057 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R Z5791 u107 107),Z1650,Z1650⟩,⟨(R u117 Z2746 117),(R Z7153 u40 40),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z287,(R Z4168 u84 84),Z287,Z287⟩,⟨(R Z1048 u53 53),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1856,Z6732,Z1856,Z1856⟩,⟨Z3071,(R Z7286 u40 40),Z3071,Z3071⟩⟩,⟨⟨Z440,Z4399,Z440,Z440⟩,⟨(R u71 Z1169 71),Z5301,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R Z6839 u28 28),Z2210,Z2210⟩,⟨Z3441,(R Z7457 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4905 u84 84) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1393,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1393,Z1393⟩,⟨(R (R Z2506 u108 108) u110 110),Z6940,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3641,(R (R Z7592 u28 28) u40 40),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3966,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u1 Z45 1)⟩,⟨Z875,(R (R Z5076 u84 84) u90 90),Z875,Z875⟩,⟨(R u65 Z1695 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7184 u108 108),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1083,(R Z5195 u90 90),Z1083,Z1083⟩,⟨(R u117 Z1914 117),Z6765,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z3181 62),(R Z7316 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4510 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1229 u84 84),(R (R Z5341 u90 90) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2320,(R Z6865 u108 108),Z2320,Z2320⟩,⟨Z3489,(R Z7496 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4936 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1487,Z5559,Z1487,Z1487⟩,⟨(R Z2584 u52 52),Z6975,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3677,(R Z7624 u40 40),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4098,(R (R Z7792 u52 52) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),(R Z5100 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1753 106),(R Z6151 u40 40),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7220,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4278 u90 90) u107 107),Z334,Z334⟩,⟨Z1107,(R (R Z5221 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u71 Z2013 71),(R Z6788 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3324,(R (R Z7358 u28 28) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4598 u107 107),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1282 u90 90),(R (R Z5384 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,⟨Z3528,(R Z7520 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),Z4960,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,(R (R Z5631 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2632,(R Z7020 u52 52),Z2632,Z2632⟩,⟨Z3754,(R Z7691 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7718 u40 40),(R u1 Z17 1)⟩,⟨(R u76 Z791 76),(R Z5010 u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5719 u102 102) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z7082,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4139 u84 84),(R Z7830 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,(R Z5131 u84 84),Z973,Z973⟩,⟨Z1820,(R (R Z6673 u40 40) u108 108),Z1820,Z1820⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4336 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5266 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,(R Z7418 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z649,(R (R Z4672 u63 63) u127 127),Z649,Z649⟩,⟨Z1378,Z5437,Z1378,Z1378⟩,⟨(R Z2477 u64 64),Z6920,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3610,(R Z7576 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R (R Z7749 u28 28) u40 40),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z5061 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1654,Z1654⟩,⟨(R u117 Z2757 117),(R (R Z7163 u40 40) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1054,(R Z5172 u84 84),Z1054,Z1054⟩,⟨(R Z1865 u108 108),Z6739,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7294,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4418 u63 63) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u71 Z1175 71),(R Z5313 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,(R Z6845 u28 28),Z2259,Z2259⟩,⟨Z3447,(R Z7469 u40 40),Z3447,Z3447⟩⟩,⟨⟨Z679,(R (R Z4910 u84 84) u102 102),Z679,Z679⟩,⟨(R u76 Z1439 76),(R (R Z5493 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2535 121),Z6948,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4058 u90 90),Z7769,(R u65 Z65 65)⟩,⟨Z879,(R (R Z5081 u84 84) u90 90),Z879,Z879⟩,⟨(R u65 Z1703 65),Z6003,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7193,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4232,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1092,(R Z5200 u90 90),Z1092,Z1092⟩,⟨(R Z1948 u40 40),(R Z6769 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z3203 126),Z7325,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4524 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2339,(R Z6870 u108 108),Z2339,Z2339⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4940 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),(R (R Z5576 u63 63) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2590,Z6985,Z2590,Z2590⟩,⟨Z3727,(R Z7630 u52 52),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,Z4116,(R Z7801 u52 52),Z141⟩,⟨Z926,(R (R Z5106 u84 84) u107 107),Z926,Z926⟩,⟨Z1770,Z6359,Z1770,Z1770⟩,⟨(R u57 Z2939 57),Z7231,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4291 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1113,(R (R Z5234 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z6795,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z7366 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R (R Z4618 u63 63) u107 107) u127 127),Z599,Z599⟩,⟨(R Z1312 u28 28),(R Z5395 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2414,Z6894,Z2414,Z2414⟩,⟨Z3545,(R (R Z7526 u28 28) u40 40),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),Z4971,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,(R (R Z5642 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2640,(R Z7031 u108 108),Z2640,Z2640⟩,⟨Z3759,(R (R Z7695 u28 28) u52 52),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7726 u40 40),(R u65 Z21 65)⟩,⟨Z798,Z5030,Z798,Z798⟩,⟨Z1634,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1634,Z1634⟩,⟨Z2694,(R Z7097 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z263,(R (R Z4147 u84 84) u102 102),(R (R (R Z7844 u40 40) u52 52) u108 108),Z263⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5140 u84 84) u102 102),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6713,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3022 57),Z7262,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6830,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3415,(R Z7442 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z653,(R (R Z4690 u63 63) u127 127),Z653,Z653⟩,⟨Z1385,Z5447,Z1385,Z1385⟩,⟨Z2488,Z6925,Z2488,Z2488⟩,⟨Z3615,(R Z7583 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R Z7753 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5066 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,(R (R Z5827 u63 63) u127 127),Z1658,Z1658⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7167 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4194,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),(R Z5178 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1870 u108 108),Z6750,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3115,(R Z7302 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4466 u63 63) u127 127),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1193,(R Z5320 u90 90),Z1193,Z1193⟩,⟨(R (R Z2266 u12 12) u42 42),Z6849,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3455,(R Z7482 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z684,(R Z4915 u84 84),Z684,Z684⟩,⟨(R Z1469 u30 30),Z5509,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6954 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3658,(R Z7603 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R Z7777 u40 40),(R u65 Z69 65)⟩,⟨Z885,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z885,Z885⟩,⟨Z1718,Z6039,Z1718,Z1718⟩,⟨(R u56 Z2831 56),Z7203,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4254 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1099,(R Z5206 u90 90),Z1099,Z1099⟩,⟨(R u7 Z1992 7),(R Z6774 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R Z7338 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4532 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1242 57),(R Z5357 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6878 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3510,(R Z7512 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z720 7),(R Z4945 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),Z5591,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,(R Z6994 u28 28),Z2602,Z2602⟩,⟨Z3733,(R Z7643 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,(R Z4122 u84 84),(R (R Z7810 u40 40) u52 52),Z164⟩,⟨Z941,(R (R (R Z5114 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨Z1789,(R Z6495 u28 28),Z1789,Z1789⟩,⟨(R u57 Z2946 57),Z7239,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4308 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1119,Z5240,Z1119,Z1119⟩,⟨Z2074,Z6799,Z2074,Z2074⟩,⟨Z3353,(R (R Z7390 u40 40) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z620,Z4627,Z620,Z620⟩,⟨Z1360,(R Z5403 u90 90),Z1360,Z1360⟩,⟨Z2431,Z6898,Z2431,Z2431⟩,⟨Z3566,(R Z7534 u40 40),Z3566,Z3566⟩⟩,⟨⟨Z762,(R Z4980 u102 102),Z762,Z762⟩,⟨Z1585,(R Z5656 u102 102),Z1585,Z1585⟩,⟨Z2645,(R Z7048 u40 40),Z2645,Z2645⟩,⟨Z3764,(R Z7700 u40 40),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R Z7707 u40 40),(R u1 Z6 1)⟩,⟨(R Z780 u12 12),Z4995,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1602 u127 127),(R (R Z5686 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2651,Z7061,Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4128 u84 84) u90 90),(R Z7821 u52 52),(R Z190 u84 84)⟩,⟨Z958,(R Z5120 u84 84),Z958,Z958⟩,⟨Z1797,Z6521,Z1797,Z1797⟩,⟨(R u121 Z2957 121),(R Z7244 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4315,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1126,(R Z5247 u102 102),Z1126,Z1126⟩,⟨(R Z2081 u120 120),Z6807,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3373,(R Z7401 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z631,(R (R Z4646 u63 63) u127 127),Z631,Z631⟩,⟨Z1370,(R Z5420 u102 102),Z1370,Z1370⟩,⟨(R (R Z2452 u107 107) u127 127),Z6903,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3589,(R Z7558 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R (R Z7737 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R u76 Z803 76),Z5045,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1644,(R (R (R Z5742 u63 63) u102 102) u127 127),Z1644,Z1644⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7133 u28 28) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R Z4160 u84 84),Z270,Z270⟩,⟨Z1044,(R (R Z5158 u84 84) u107 107),Z1044,Z1044⟩,⟨Z1850,Z6725,Z1850,Z1850⟩,⟨(R u121 Z3048 121),(R Z7276 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4388 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R Z6835 u108 108),Z2196,Z2196⟩,⟨Z3427,(R (R Z7449 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z665,(R (R Z4731 u63 63) u127 127),Z665,Z665⟩,⟨Z1390,(R Z5474 u107 107),Z1390,Z1390⟩,⟨(R (R Z2502 u108 108) u110 110),Z6931,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3620,(R Z7589 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R (R (R Z7761 u28 28) u40 40) u52 52),(R u1 Z42 1)⟩,⟨Z859,(R (R Z5073 u84 84) u90 90),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2772,Z7179,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z314 7),(R Z4211 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R Z1897 u53 53),(R Z6760 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7310 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z517 u12 12),Z4488,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1203,(R Z5332 u90 90),Z1203,Z1203⟩,⟨Z2310,(R Z6858 u40 40),Z2310,Z2310⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z701 u110 110),Z4930,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1481,(R Z5540 u102 102),Z1481,Z1481⟩,⟨Z2560,(R Z6969 u52 52),Z2560,Z2560⟩,⟨Z3671,(R Z7616 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4080 u102 102),(R (R Z7787 u40 40) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5095 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1740 106),(R Z6095 u52 52),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7213 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4270 u90 90) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1104,Z5215,Z1104,Z1104⟩,⟨(R u71 Z2007 71),Z6780,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,(R Z7353 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z589 76),(R Z4592 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1277 121),(R (R Z5371 u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2362 62),Z6887,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R Z7517 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z736 71),(R Z4955 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1547 u90 90),(R (R (R Z5607 u63 63) u102 102) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2611 u122 122),(R Z7005 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,(R Z7688 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,Z7715,(R u1 Z14 1)⟩,⟨Z787,(R (R Z5003 u102 102) u107 107),Z787,Z787⟩,⟨Z1606,(R (R Z5701 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2658,Z7073,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4132 u84 84),(R Z7826 u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1816 u107 107),(R (R Z6555 u28 28) u108 108),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7250 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R Z4326 u102 102),Z386,Z386⟩,⟨(R u7 Z1132 7),(R Z5260 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6813 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3384,Z7408,Z3384,Z3384⟩⟩,⟨⟨Z644,Z4666,Z644,Z644⟩,⟨Z1375,(R (R Z5430 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2461,Z6914,Z2461,Z2461⟩,⟨Z3596,(R (R Z7562 u52 52) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R (R Z7743 u28 28) u40 40),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z5058 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1651,Z1651⟩,⟨(R u117 Z2748 117),Z7155,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z290,(R Z4170 u84 84),Z290,Z290⟩,⟨(R Z1049 u53 53),(R Z5165 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7287 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z446,Z4400,Z446,Z446⟩,⟨(R u71 Z1171 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2247,(R Z6841 u28 28),Z2247,Z2247⟩,⟨Z3443,Z7458,Z3443,Z3443⟩⟩,⟨⟨(R Z676 u30 30),(R Z4906 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u76 Z1426 76),(R (R Z5487 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,(R Z6941 u40 40),Z2507,Z2507⟩,⟨Z3642,(R (R Z7593 u28 28) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4050 u84 84),(R (R Z7765 u28 28) u108 108),(R u65 Z62 65)⟩,⟨Z876,(R (R (R Z5077 u84 84) u90 90) u102 102),Z876,Z876⟩,⟨(R u65 Z1698 65),Z5967,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2789 62),(R Z7186 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4224,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1086,(R Z5196 u90 90),Z1086,Z1086⟩,⟨(R Z1919 u102 102),Z6766,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z3191 62),Z7320,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4511 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5346 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2332,Z6866,Z2332,Z2332⟩,⟨Z3498,(R Z7497 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4937 u90 90),Z705,Z705⟩,⟨Z1490,(R (R Z5565 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2585,Z6976,Z2585,Z2585⟩,⟨Z3679,(R (R Z7625 u40 40) u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R Z7794 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1758 106),(R Z6195 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R Z7222 u40 40),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4282 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5223,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6791 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7359 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4600 u107 107),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2402,(R Z6891 u28 28),Z2402,Z2402⟩,⟨Z3530,(R Z7522 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),Z4964,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1577 u63 63),Z5632,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2634 u52 52),Z7024,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,(R (R Z7692 u28 28) u40 40),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R (R Z7723 u40 40) u108 108),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R (R Z5724 u63 63) u102 102) u107 107) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,Z7084,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4142 u84 84),(R (R Z7833 u40 40) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,(R Z5136 u84 84),Z976,Z976⟩,⟨Z1822,(R (R Z6675 u40 40) u108 108),Z1822,Z1822⟩,⟨Z3018,Z7258,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5267 u63 63) u102 102) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,(R Z7421 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z650,Z4674,Z650,Z650⟩,⟨Z1379,(R (R Z5442 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2478 u40 40) u64 64),Z6921,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3611,(R Z7578 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R (R Z7750 u28 28) u108 108),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z5062 u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1655,Z1655⟩,⟨(R u117 Z2758 117),(R Z7164 u40 40),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u117 Z1056 117),(R Z5173 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1866 u108 108),(R Z6743 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3102,Z7295,Z3102,Z3102⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4419 u63 63) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1182,(R Z5314 u90 90),Z1182,Z1182⟩,⟨(R Z2263 u42 42),(R (R Z6846 u28 28) u52 52),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3451,(R Z7472 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z680,(R (R Z4912 u84 84) u107 107),Z680,Z680⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5498 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6949 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3649,(R Z7600 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4060 u90 90),(R Z7771 u40 40),(R u65 Z66 65)⟩,⟨Z880,(R (R Z5082 u84 84) u90 90),Z880,Z880⟩,⟨(R u65 Z1704 65),(R Z6011 u40 40),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7195,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1095,(R Z5201 u90 90),Z1095,Z1095⟩,⟨(R Z1950 u40 40),Z6770,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z3208 126),Z7332,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4528 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5352 u90 90) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6874 u40 40) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3505,Z7505,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4941 u90 90) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1498 u125 125),(R (R Z5580 u63 63) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2596,(R Z6988 u108 108),Z2596,Z2596⟩,⟨Z3729,Z7636,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4118 u63 63) u127 127),(R Z7803 u40 40),Z160⟩,⟨Z935,(R Z5108 u84 84),Z935,Z935⟩,⟨Z1773,(R Z6383 u40 40),Z1773,Z1773⟩,⟨(R u57 Z2941 57),(R Z7234 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4292 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5235,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z6796 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,(R Z7372 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z609,(R (R (R Z4619 u63 63) u107 107) u127 127),Z609,Z609⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2423,Z6895,Z2423,Z2423⟩,⟨Z3550,(R (R Z7527 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),Z4972,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,(R (R Z5646 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2642,(R (R Z7032 u52 52) u108 108),Z2642,Z2642⟩,⟨Z3760,(R Z7696 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7727 u108 108),(R u65 Z22 65)⟩,⟨Z799,(R (R Z5035 u63 63) u127 127),Z799,Z799⟩,⟨Z1637,(R Z5732 u102 102),Z1637,Z1637⟩,⟨Z2695,(R Z7102 u40 40),Z2695,Z2695⟩⟩,⟨⟨Z266,(R (R Z4148 u84 84) u102 102),(R (R Z7845 u40 40) u108 108),Z266⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5141 u84 84) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6714,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z3032 57),(R Z7263 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6831,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3417,(R Z7444 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z654,(R (R Z4691 u63 63) u127 127),Z654,Z654⟩,⟨Z1386,(R (R Z5453 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2489,Z6926,Z2489,Z2489⟩,⟨Z3616,(R Z7584 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R (R Z7754 u28 28) u40 40),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z5067 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z5831 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R u117 Z2767 117) u125 125),Z7173,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4195,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R Z5181 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6751,Z1871,Z1871⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7303 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4467 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u56 Z1195 56),(R Z5321 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2267 u12 12),(R Z6851 u40 40),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3456,(R Z7483 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z689,(R (R (R Z4920 u63 63) u84 84) u127 127),Z689,Z689⟩,⟨(R Z1470 u30 30),(R (R Z5531 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),(R Z6955 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R Z7607 u40 40),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R Z7778 u108 108),(R u65 Z70 65)⟩,⟨Z887,(R Z5088 u84 84),Z887,Z887⟩,⟨Z1724,Z6059,Z1724,Z1724⟩,⟨(R u56 Z2832 56),Z7204,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4256 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6775 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),Z7344,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4534 u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u57 Z1245 57),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2347 u125 125),(R (R Z6879 u52 52) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3512,Z7513,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R Z4946 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1536 126),Z5593,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2605,(R (R Z6996 u28 28) u40 40),Z2605,Z2605⟩,⟨Z3735,(R (R Z7647 u28 28) u40 40),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4124 u84 84),(R Z7811 u40 40),(R Z165 u12 12)⟩,⟨Z942,(R Z5115 u84 84),Z942,Z942⟩,⟨Z1790,Z6507,Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z7240,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,Z5241,Z1121,Z1121⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6801 u40 40),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3355,(R Z7392 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z621,Z4628,Z621,Z621⟩,⟨(R Z1363 u28 28),(R Z5406 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6899 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3568,Z7536,Z3568,Z3568⟩⟩,⟨⟨Z773,Z4983,Z773,Z773⟩,⟨Z1590,(R (R (R Z5662 u63 63) u102 102) u127 127),Z1590,Z1590⟩,⟨Z2646,Z7050,Z2646,Z2646⟩,⟨Z3775,(R Z7701 u108 108),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R Z7708 u108 108),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),Z4996,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1603 u127 127),Z5688,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2652,(R Z7063 u40 40),Z2652,Z2652⟩⟩,⟨⟨Z194,(R Z4129 u84 84),(R (R Z7823 u40 40) u108 108),Z194⟩,⟨(R Z964 u84 84),(R Z5121 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1813 u107 107),(R Z6527 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2961 121),Z7245,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4316,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1127,Z5253,Z1127,Z1127⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6808 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3375,Z7404,Z3375,Z3375⟩⟩,⟨⟨Z632,(R (R Z4647 u63 63) u127 127),Z632,Z632⟩,⟨Z1372,Z5424,Z1372,Z1372⟩,⟨(R (R Z2453 u107 107) u127 127),Z6905,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3591,(R (R Z7559 u40 40) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7738 u28 28),(R u65 Z27 65)⟩,⟨Z808,(R (R Z5046 u63 63) u127 127),Z808,Z808⟩,⟨Z1646,(R (R (R Z5746 u63 63) u102 102) u127 127),Z1646,Z1646⟩,⟨(R (R Z2717 u84 84) u120 120),Z7138,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z271,(R Z4164 u84 84),Z271,Z271⟩,⟨(R Z1046 u53 53),(R (R Z5159 u84 84) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1851,(R Z6727 u108 108),Z1851,Z1851⟩,⟨(R u121 Z3059 121),(R (R Z7283 u40 40) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4392,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,(R Z6837 u52 52),Z2198,Z2198⟩,⟨Z3428,(R Z7450 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z667,(R (R Z4732 u63 63) u127 127),Z667,Z667⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨(R (R Z2503 u108 108) u110 110),Z6934,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3632,(R Z7590 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R (R Z7762 u28 28) u40 40),(R u1 Z43 1)⟩,⟨Z864,(R (R Z5074 u84 84) u90 90),Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7181,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4212 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1080,(R Z5193 u90 90),Z1080,Z1080⟩,⟨(R u117 Z1909 117),Z6761,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7313,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4506,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1210,(R Z5335 u90 90),Z1210,Z1210⟩,⟨Z2316,(R Z6861 u52 52),Z2316,Z2316⟩,⟨Z3472,Z7492,Z3472,Z3472⟩⟩,⟨⟨(R Z702 u110 110),Z4931,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1484,(R (R (R Z5541 u63 63) u102 102) u127 127),Z1484,Z1484⟩,⟨(R Z2581 u52 52),(R Z6972 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3672,(R Z7618 u40 40),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4086 u107 107),(R Z7788 u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R Z5096 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1746 106),Z6099,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z7216,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4271 u90 90) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6782,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,(R Z7355 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z593 76),(R Z4594 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5372 u63 63) u90 90) u102 102) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2364 62),Z6888,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3522,(R Z7518 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z739 71),(R Z4957 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1553,Z1553⟩,⟨(R Z2612 u122 122),(R Z7017 u40 40),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3750,(R Z7689 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R Z7716 u52 52),(R u1 Z15 1)⟩,⟨Z788,(R Z5006 u102 102),Z788,Z788⟩,⟨Z1614,(R (R Z5707 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2660,(R Z7077 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4134 u84 84),(R Z7827 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R (R Z5127 u84 84) u102 102),Z969,Z969⟩,⟨(R Z1817 u107 107),(R (R Z6563 u28 28) u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7252 u28 28) u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4328 u102 102),Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z5261 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6814 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩,⟨⟨Z646,(R (R Z4670 u63 63) u127 127),Z646,Z646⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨Z2467,Z6918,Z2467,Z2467⟩,⟨Z3606,(R Z7568 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7745 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5059 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1652,Z1652⟩,⟨(R u117 Z2749 117),(R Z7156 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z294,(R Z4182 u84 84),Z294,Z294⟩,⟨Z1050,(R Z5167 u84 84),Z1050,Z1050⟩,⟨Z1860,Z6735,Z1860,Z1860⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7288 u52 52) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z457,Z4404,Z457,Z457⟩,⟨(R u71 Z1172 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R (R Z6843 u28 28) u40 40),Z2248,Z2248⟩,⟨Z3445,(R Z7459 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z677 u30 30),(R Z4907 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1427,Z5488,Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z6942 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4052 u84 84),(R Z7767 u28 28),(R u65 Z63 65)⟩,⟨Z877,(R (R (R Z5079 u84 84) u90 90) u107 107),Z877,Z877⟩,⟨(R u65 Z1700 65),Z5983,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2790 62),Z7188,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4228,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5197 u90 90) u102 102),Z1088,Z1088⟩,⟨Z1931,Z6767,Z1931,Z1931⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7321,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4512 u63 63) u127 127),Z531,Z531⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5347 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2334,(R Z6867 u52 52),Z2334,Z2334⟩,⟨Z3500,(R Z7499 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4938 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u125 125),Z5570,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2586 u52 52),(R Z6978 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3716,(R Z7627 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R Z7796 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5102 u84 84),Z917,Z917⟩,⟨(R Z1761 u102 102),(R Z6255 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2935 57),(R Z7223 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4284 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R Z5224 u102 102),Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z6793,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z7362,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4602 u107 107),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2406,Z6892,Z2406,Z2406⟩,⟨Z3531,(R Z7524 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4965 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1578 u63 63),(R (R Z5637 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2635 u52 52),(R (R Z7027 u40 40) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3757,(R (R Z7693 u28 28) u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R Z7724 u40 40),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5726 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2664,(R Z7090 u40 40),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4144 u84 84),(R Z7837 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R (R (R Z5137 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨Z1827,(R (R Z6683 u40 40) u52 52),Z1827,Z1827⟩,⟨(R u57 Z3020 57),(R Z7260 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4344,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z5279 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2171 106),(R Z6825 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3412,(R Z7434 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z651,Z4686,Z651,Z651⟩,⟨Z1381,(R Z5443 u102 102),Z1381,Z1381⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6922 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3613,Z7580,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7751 u28 28),Z35⟩,⟨(R u65 Z845 65),(R (R Z5064 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1656,Z5821,Z1656,Z1656⟩,⟨(R u117 Z2761 117),(R (R Z7165 u40 40) u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4191 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u117 Z1058 117),(R Z5176 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1868 u108 108),Z6748,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3104,(R Z7297 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u106 Z473 106),(R Z4434 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1187,(R Z5315 u90 90),Z1187,Z1187⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6847 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3452,(R (R Z7479 u40 40) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z681,(R Z4913 u84 84),Z681,Z681⟩,⟨Z1447,(R (R Z5502 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z6950,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7601 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R Z7772 u108 108),(R u65 Z67 65)⟩,⟨Z881,(R (R Z5083 u84 84) u90 90),Z881,Z881⟩,⟨Z1706,Z6029,Z1706,Z1706⟩,⟨(R u126 Z2816 126),(R Z7197 u40 40),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4250 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1097 u30 30),(R Z5202 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1977,Z6772,Z1977,Z1977⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7333 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4530 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1235,(R (R Z5354 u90 90) u107 107),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6875 u40 40),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3506,(R Z7507 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4943 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R (R Z5586 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2598,(R Z6990 u52 52),Z2598,Z2598⟩,⟨Z3730,(R Z7639 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4119 u63 63) u127 127),(R (R Z7808 u40 40) u108 108),(R Z162 u12 12)⟩,⟨Z938,(R Z5110 u84 84),Z938,Z938⟩,⟨Z1787,Z6407,Z1787,Z1787⟩,⟨(R u57 Z2942 57),(R Z7236 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4294 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1115,(R Z5236 u102 102),Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z6797,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R Z7378 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z615,(R (R (R Z4620 u63 63) u107 107) u127 127),Z615,Z615⟩,⟨Z1341,(R Z5397 u90 90),Z1341,Z1341⟩,⟨(R Z2427 u63 63),(R Z6896 u40 40),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,(R Z7528 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z758,Z4977,Z758,Z758⟩,⟨Z1582,(R (R Z5652 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2643,Z7037,Z2643,Z2643⟩,⟨Z3762,Z7698,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R (R Z7728 u52 52) u108 108),(R u65 Z23 65)⟩,⟨Z800,Z5036,Z800,Z800⟩,⟨Z1638,(R Z5736 u102 102),Z1638,Z1638⟩,⟨Z2700,(R Z7123 u40 40),Z2700,Z2700⟩⟩,⟨⟨Z267,(R (R Z4154 u84 84) u107 107),(R (R Z7846 u40 40) u52 52),Z267⟩,⟨Z1023,(R (R Z5142 u84 84) u102 102),Z1023,Z1023⟩,⟨Z1845,Z6717,Z1845,Z1845⟩,⟨(R u57 Z3033 57),Z7264,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6832,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3422,(R Z7446 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z4706 u63 63) u127 127),Z657,Z657⟩,⟨Z1387,(R Z5457 u102 102),Z1387,Z1387⟩,⟨Z2490,(R Z6928 u108 108),Z2490,Z2490⟩,⟨Z3617,(R Z7586 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7756 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z5068 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R (R Z5837 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7174,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4196,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1070,Z1070⟩,⟨Z1873,Z6753,Z1873,Z1873⟩,⟨(R Z3119 u122 122),Z7307,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z493,(R Z4478 u107 107),Z493,Z493⟩,⟨(R u56 Z1197 56),(R Z5322 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6852 u108 108),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3458,(R (R Z7484 u52 52) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z692,(R Z4921 u90 90),Z692,Z692⟩,⟨(R Z1472 u30 30),(R Z5534 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2548 121),Z6959,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7613 u40 40),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,Z7779,(R u65 Z71 65)⟩,⟨Z897,(R Z5089 u84 84),Z897,Z897⟩,⟨(R Z1734 u42 42),Z6067,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7208,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4260 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1101 u30 30),Z5208,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6777 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7346,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4548 u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1248 57),(R (R Z5365 u90 90) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),Z6884,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3515,Z7514,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z723 7),(R Z4950 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1541 126),(R (R Z5597 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2607 u122 122),(R (R Z6997 u28 28) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3737,(R Z7649 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4125 u84 84) u90 90),(R Z7812 u108 108),(R Z166 u12 12)⟩,⟨Z943,(R (R Z5116 u84 84) u102 102),Z943,Z943⟩,⟨Z1791,(R Z6513 u40 40),Z1791,Z1791⟩,⟨(R u57 Z2948 57),Z7241,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1123,Z5242,Z1123,Z1123⟩,⟨(R Z2078 u102 102),(R Z6802 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3357,(R (R Z7393 u52 52) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z625,Z4630,Z625,Z625⟩,⟨(R Z1364 u28 28),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2449 u107 107),Z6900,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,(R Z7547 u40 40),Z3570,Z3570⟩⟩,⟨⟨Z774,(R (R Z4990 u63 63) u127 127),Z774,Z774⟩,⟨Z1591,(R Z5673 u107 107),Z1591,Z1591⟩,⟨Z2647,Z7055,Z2647,Z2647⟩,⟨Z3776,Z7702,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35164 ok35164)
